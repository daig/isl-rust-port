/*
 * Copyright 2008-2009 Katholieke Universiteit Leuven
 * Copyright 2010-2011 INRIA Saclay
 * Copyright 2012-2014 Ecole Normale Superieure
 * Copyright 2014-2015 INRIA Rocquencourt
 * Copyright 2016 INRIA Paris
 * Copyright 2011,2015-2016,2021 Sven Verdoolaege
 * Copyright 2018-2023 Cerebras Systems
 *
 * Use of this software is governed by the MIT license.
 *
 * Based on the isl algorithms by Sven Verdoolaege.
 */

use super::{
    Tick, seq, simplify,
    tab::{Tab, TabSnap},
};
use crate::aff::scalar_expression_space;
use crate::int::Int;
use crate::local_space::{layout_for_space, local_extend_point_vec};
use crate::relation::{
    BasicMapFlags as F, BasicRelationData, RelationCore, UnionCore, algebra, check_named_alignment,
};
use crate::storage::DenseRows;
use crate::{
    Aff, BasicMap, BasicSet, IslError, IslResult, Map, MapSpace, MultiAff, Point, PwAff,
    PwMultiAff, Set, SetSpace, Space, SpaceTuple,
};
use std::rc::Rc;

macro_rules! predicate {
    ($name:ident, $fallible:ident, other: &Self) => {
        #[doc = concat!("Panicking form of [`Self::", stringify!($fallible), "`].")]
        /// # Panics
        /// Panics if the operation fails or is interrupted.
        #[must_use]
        #[track_caller]
        pub fn $name(&self, other:impl std::borrow::Borrow<Self>) -> bool {
            self.$fallible(other.borrow()).expect(concat!(stringify!($name), " failed"))
        }
    };
    ($name:ident, $fallible:ident $(, $other:ident : $ty:ty)?) => {
        #[doc = concat!("Panicking form of [`Self::", stringify!($fallible), "`].")]
        ///
        /// # Panics
        ///
        /// Panics if the operation fails or is interrupted.
        #[must_use]
        #[track_caller]
        pub fn $name(&self $(, $other: $ty)?) -> bool {
            $(self.ctx().assert_same($other.ctx());)?
            self.$fallible($($other)?).expect(concat!(stringify!($name), " failed"))
        }
    };
}
pub(crate) use predicate;

macro_rules! operation {
    ($name:ident, $fallible:ident, $result:ty, $pos:ident : usize, $other:ident : $ty:ty; $assert:ident) => {
        #[doc = concat!("Panicking form of [`Self::", stringify!($fallible), "`].")]
        ///
        /// # Panics
        ///
        /// Panics if the operation fails or is interrupted.
        #[must_use]
        #[track_caller]
        pub fn $name(self, $pos: usize, $other: $ty) -> $result {
            self.ctx().assert_same($assert.ctx());
            self.$fallible($pos, $other).expect(concat!(stringify!($name), " failed"))
        }
    };
    ($name:ident, $fallible:ident, $result:ty $(, $other:ident : $ty:ty)?) => {
        #[doc = concat!("Panicking form of [`Self::", stringify!($fallible), "`].")]
        ///
        /// # Panics
        ///
        /// Panics if the operation fails or is interrupted.
        #[must_use]
        #[track_caller]
        #[allow(clippy::should_implement_trait)]
        pub fn $name(self $(, $other: $ty)?) -> $result {
            $(self.ctx().assert_same(std::borrow::Borrow::borrow(&$other).ctx());)?
            self.$fallible($($other)?).expect(concat!(stringify!($name), " failed"))
        }
    };
}
pub(crate) use operation;

pub(super) fn empty_map(space: Space) -> Map {
    Map::from_core(crate::cow::new(UnionCore::empty(space)))
}

fn universe_map(space: Space) -> Map {
    if space.is_set() {
        Set::universe(SetSpace::try_from_space(space).expect("set space")).into_map()
    } else {
        Map::universe(MapSpace::try_from_space(space).expect("map space"))
    }
}

pub(super) fn aligned_maps(mut left: Map, mut right: Map) -> IslResult<(Map, Map)> {
    check_named_alignment(left.space(), right.space())?;
    left = left.align_params_to(right.space());
    right = right.align_params_to(left.space());
    Ok((left, right))
}

fn expand_constraint(
    row: &[Int],
    prefix: usize,
    div_map: &[usize],
    width: usize,
    tick: &mut Tick<'_>,
) -> IslResult<Vec<Int>> {
    let mut expanded = vec![Int::zero(); width];
    expanded[..prefix].clone_from_slice(&row[..prefix]);
    for (&position, coefficient) in div_map.iter().zip(&row[prefix..]) {
        tick()?;
        expanded[prefix + position] += coefficient;
    }
    Ok(expanded)
}

fn tracked(tab: &Tab) -> &BasicRelationData {
    tab.bmap.as_ref().expect("tracked difference tableau")
}

fn tab_add_divs(
    tab: &mut Tab,
    data: &BasicRelationData,
    tick: &mut Tick<'_>,
) -> IslResult<Vec<usize>> {
    let prefix = data.div.columns() - data.div.rows();
    let mut div_map = Vec::with_capacity(data.div.rows());
    for i in 0..data.div.rows() {
        tick()?;
        let current = tracked(tab);
        let row = expand_constraint(
            data.div.row(i),
            prefix,
            &div_map,
            current.div.columns(),
            tick,
        )?;
        let mut found = current.div.rows();
        for j in 0..current.div.rows() {
            tick()?;
            if current.div.row(j) == row {
                found = j;
                break;
            }
        }
        if found == current.div.rows() {
            tab.add_div(&row, tick)?;
        }
        div_map.push(found);
    }
    Ok(div_map)
}

fn tab_add_constraints(
    tab: &mut Tab,
    data: &BasicRelationData,
    div_map: &[usize],
    tick: &mut Tick<'_>,
) -> IslResult<Vec<Vec<Int>>> {
    let prefix = data.eq.columns() - data.div.rows();
    let width = tracked(tab).eq.columns();
    let mut constraints = Vec::with_capacity(2 * data.eq.rows() + data.ineq.rows());
    for (rows, equality) in [(&data.eq, true), (&data.ineq, false)] {
        for i in 0..rows.rows() {
            tick()?;
            let row = expand_constraint(rows.row(i), prefix, div_map, width, tick)?;
            tab.add_ineq(&row, tick)?;
            let opposite =
                equality.then(|| row.iter().map(core::ops::Neg::neg).collect::<Vec<_>>());
            constraints.push(row);
            if let Some(opposite) = opposite {
                tab.add_ineq(&opposite, tick)?;
                constraints.push(opposite);
            }
            if tab.empty {
                return Ok(constraints);
            }
        }
    }
    Ok(constraints)
}

struct DiffLevel {
    entry: TabSnap,
    prefix: TabSnap,
    constraints: Vec<Vec<Int>>,
    next: usize,
}

/// Visit the integer-nonempty leaves in order. Returning false from the
/// collector stops the traversal, as used by subset testing.
fn collect_diff(
    basic: BasicMap,
    excluded: &[Rc<RelationCore>],
    mut collect: impl FnMut(BasicMap) -> bool,
    tick: &mut Tick<'_>,
) -> IslResult<bool> {
    let original = basic.into_core();
    if RelationCore::semantic_is_empty(&original, tick)? {
        return Ok(true);
    }
    let mut data = original.data().clone();
    simplify::add_known_div_constraints(&mut data, &mut *tick)?;
    simplify::order_divs(&mut data, &mut *tick)?;
    simplify::gauss(&mut data, &mut *tick)?;
    let mut tab = Tab::from_basic_map(&data, true, tick)?;
    let mut levels: Vec<DiffLevel> = Vec::new();
    let mut enter = true;
    loop {
        tick()?;
        if enter && levels.len() == excluded.len() {
            let leaf = if levels.iter().all(|level| level.constraints.is_empty()) {
                original.clone()
            } else {
                let mut data = tracked(&tab).clone();
                tab.update_basic_map(&mut data, tick)?;
                simplify::simplify(&mut data, &mut *tick)?;
                simplify::finalize(&mut data, &mut *tick)?;
                RelationCore::from_data(original.space().clone(), data)
            };
            if !RelationCore::semantic_is_empty(&leaf, tick)? && !collect(BasicMap::from_core(leaf))
            {
                return Ok(false);
            }
            enter = false;
        } else if enter && !tab.empty {
            let entry = tab.snap();
            let excluded = excluded[levels.len()].data();
            let div_map = tab_add_divs(&mut tab, excluded, tick)?;
            let prefix = tab.snap();
            let offset = tab.con.len();
            for i in 0..offset {
                tick()?;
                tab.freeze_constraint(i);
            }
            let constraints = tab_add_constraints(&mut tab, excluded, &div_map, tick)?;
            if tab.empty {
                tab.rollback(entry, tick)?;
                levels.push(DiffLevel {
                    entry,
                    prefix: entry,
                    constraints: Vec::new(),
                    next: 0,
                });
                continue;
            }
            tab.detect_redundant(tick)?;
            let mut needed = Vec::new();
            for (i, row) in constraints.into_iter().enumerate() {
                tick()?;
                if !tab.is_redundant(offset + i) {
                    needed.push(row);
                }
            }
            tab.rollback(prefix, tick)?;
            if needed.is_empty() {
                tab.rollback(entry, tick)?;
            } else {
                let opposite = oppose(&needed[0]);
                tab.add_ineq(&opposite, tick)?;
                levels.push(DiffLevel {
                    entry,
                    prefix,
                    constraints: needed,
                    next: 1,
                });
                continue;
            }
            enter = false;
        } else {
            enter = false;
        }
        while !enter {
            tick()?;
            let Some(level) = levels.last_mut() else {
                return Ok(true);
            };
            if level.next >= level.constraints.len() {
                tab.rollback(level.entry, tick)?;
                levels.pop();
                continue;
            }
            tab.rollback(level.prefix, tick)?;
            tab.add_ineq(&level.constraints[level.next - 1], tick)?;
            level.prefix = tab.snap();
            tab.add_ineq(&oppose(&level.constraints[level.next]), tick)?;
            level.next += 1;
            enter = true;
        }
    }
}

pub(super) fn oppose(row: &[Int]) -> Vec<Int> {
    let mut negated: Vec<_> = row.iter().map(core::ops::Neg::neg).collect();
    negated[0] -= &Int::one();
    negated
}

fn ordered_parts(map: &Map, tick: &mut Tick<'_>) -> IslResult<Vec<Rc<RelationCore>>> {
    let mut parts = Vec::new();
    for part in map.basic_maps() {
        tick()?;
        let core = part.into_core();
        if !RelationCore::semantic_is_empty(&core, tick)? {
            let mut data = core.data().clone();
            simplify::order_divs(&mut data, &mut *tick)?;
            parts.push(RelationCore::from_data(core.space().clone(), data));
        }
    }
    Ok(parts)
}

fn disjoint_aligned(left: &Map, right: &Map, tick: &mut Tick<'_>) -> IslResult<bool> {
    if left.space() != right.space() {
        return Ok(true);
    }
    for a in left.basic_maps() {
        let a = a.into_core();
        for b in right.basic_maps() {
            tick()?;
            let b = b.into_core();
            if !simplify::plain_is_disjoint(a.data(), b.data())
                && !RelationCore::semantic_is_empty(
                    &algebra::intersect(a.clone(), b, None, tick)?,
                    tick,
                )?
            {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

impl Map {
    operation!(subtract, try_subtract, Self, other: impl std::borrow::Borrow<Self>);
    operation!(subtract_domain, try_subtract_domain, Self, domain: impl std::borrow::Borrow<Set>);
    operation!(subtract_range, try_subtract_range, Self, range: impl std::borrow::Borrow<Set>);
    operation!(complement, try_complement, Self);
    operation!(make_disjoint, try_make_disjoint, Self);
    predicate!(is_subset, try_is_subset, other: &Self);
    predicate!(is_strict_subset, try_is_strict_subset, other: &Self);
    predicate!(is_equal, try_is_equal, other: &Self);
    predicate!(is_disjoint_from, try_is_disjoint_from, other: &Self);
    predicate!(is_universe, try_is_universe);

    /// Compute the set difference using tableau backtracking.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible spaces or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    pub fn try_subtract(self, other: impl std::borrow::Borrow<Self>) -> IslResult<Self> {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        let ctx = self.ctx().clone();
        let tick = &mut || ctx.check_tick();
        tick()?;
        let (left, right) = aligned_maps(self, other)?;
        if left.space() != right.space() {
            return Err(IslError::Invalid("difference spaces differ".into()));
        }
        let left = left.try_normalize()?;
        let right = right.try_normalize()?;
        if left.try_plain_is_equal(&right)? {
            return Ok(empty_map(left.space().clone()));
        }
        if disjoint_aligned(&left, &right, tick)? {
            return Ok(left);
        }
        let left = left.try_compute_divs()?;
        let right = ordered_parts(&right.try_compute_divs()?, tick)?;
        let mut result = empty_map(left.space().clone());
        let mut pieces = Vec::new();
        for part in left.basic_maps() {
            tick()?;
            collect_diff(
                part,
                &right,
                |piece| {
                    pieces.push(piece);
                    true
                },
                tick,
            )?;
        }
        for piece in pieces {
            tick()?;
            result = result.add_basic_map(piece);
        }
        Ok(if left.is_disjoint() {
            result.mark_disjoint()
        } else {
            result
        })
    }

    /// Remove all pairs whose first element belongs to the supplied set.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible spaces or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    pub fn try_subtract_domain(self, domain: impl std::borrow::Borrow<Set>) -> IslResult<Self> {
        let domain = domain.borrow().clone();
        self.ctx().assert_same(domain.ctx());
        self.ctx().check_tick()?;
        let (map, domain) = aligned_maps(self, domain.into_map())?;
        map.clone().try_subtract(
            universe_map(map.space().clone()).try_intersect_domain(domain.into_set())?,
        )
    }

    /// Remove all pairs whose second element belongs to the supplied set.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible spaces or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    pub fn try_subtract_range(self, range: impl std::borrow::Borrow<Set>) -> IslResult<Self> {
        let range = range.borrow().clone();
        self.ctx().assert_same(range.ctx());
        self.ctx().check_tick()?;
        let (map, range) = aligned_maps(self, range.into_map())?;
        map.clone()
            .try_subtract(universe_map(map.space().clone()).try_intersect_range(range.into_set())?)
    }

    /// Complement the relation in its space.
    ///
    /// # Errors
    ///
    /// Returns an error if the operation fails or is interrupted.
    pub fn try_complement(self) -> IslResult<Self> {
        self.ctx().check_tick()?;
        universe_map(self.space().clone()).try_subtract(self)
    }

    /// Rewrite the union as a union of pairwise disjoint basic relations.
    ///
    /// # Errors
    ///
    /// Returns an error if the operation fails or is interrupted.
    pub fn try_make_disjoint(self) -> IslResult<Self> {
        let ctx = self.ctx().clone();
        let tick = &mut || ctx.check_tick();
        tick()?;
        if self.is_disjoint() || self.n_basic_map() <= 1 {
            return Ok(self.mark_disjoint());
        }
        let map = self.try_compute_divs()?;
        let mut result = empty_map(map.space().clone());
        for part in map.basic_maps() {
            tick()?;
            let previous = ordered_parts(&result, tick)?;
            let mut pieces = Vec::new();
            collect_diff(
                part,
                &previous,
                |piece| {
                    pieces.push(piece);
                    true
                },
                tick,
            )?;
            for piece in pieces {
                tick()?;
                result = result.add_basic_map(piece);
            }
        }
        Ok(result.mark_disjoint())
    }

    /// Test semantic inclusion.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible spaces or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    pub fn try_is_subset(&self, other: impl std::borrow::Borrow<Self>) -> IslResult<bool> {
        let other = other.borrow();
        self.ctx().assert_same(other.ctx());
        let tick = &mut || self.ctx().check_tick();
        tick()?;
        let (left, right) = aligned_maps(self.clone(), other.clone())?;
        if left.space() != right.space() {
            return Ok(false);
        }
        if left.try_is_empty()? {
            return Ok(true);
        }
        if right.try_is_empty()? {
            return Ok(false);
        }
        if left.basic_maps().any(|part| part.is_rational())
            && !right.basic_maps().any(|part| part.is_rational())
        {
            return Ok(false);
        }
        if right.plain_is_universe() || left.try_plain_is_equal(&right)? {
            return Ok(true);
        }
        let right = ordered_parts(&right.try_compute_divs()?, tick)?;
        for part in left.basic_maps() {
            tick()?;
            if !collect_diff(part, &right, |_| false, tick)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Test proper semantic inclusion.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible spaces or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    pub fn try_is_strict_subset(&self, other: impl std::borrow::Borrow<Self>) -> IslResult<bool> {
        let other = other.borrow();
        self.ctx().assert_same(other.ctx());
        Ok(self.try_is_subset(other)? && !other.try_is_subset(self)?)
    }

    /// Test equality as relations.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible spaces or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    pub fn try_is_equal(&self, other: impl std::borrow::Borrow<Self>) -> IslResult<bool> {
        let other = other.borrow();
        self.ctx().assert_same(other.ctx());
        self.ctx().check_tick()?;
        Ok(self.try_plain_is_equal(other)?
            || (self.try_is_subset(other)? && other.try_is_subset(self)?))
    }

    /// Test whether the two relations have empty intersection.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible spaces or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    pub fn try_is_disjoint_from(&self, other: impl std::borrow::Borrow<Self>) -> IslResult<bool> {
        let other = other.borrow();
        self.ctx().assert_same(other.ctx());
        let tick = &mut || self.ctx().check_tick();
        tick()?;
        if !self.space().has_equal_tuples(other.space()) {
            return Ok(true);
        }
        let (left, right) = aligned_maps(self.clone(), other.clone())?;
        disjoint_aligned(&left, &right, tick)
    }

    /// Test whether the relation covers its entire space.
    ///
    /// # Errors
    ///
    /// Returns an error if the operation fails or is interrupted.
    pub fn try_is_universe(&self) -> IslResult<bool> {
        self.ctx().check_tick()?;
        Ok(self.plain_is_universe() || self.clone().try_complement()?.try_is_empty()?)
    }
}

macro_rules! set_predicates {
    ($helper:expr, $basic:literal) => {
        predicate!(is_subset, try_is_subset, other: &Self);
        predicate!(is_strict_subset, try_is_strict_subset, other: &Self);
        predicate!(is_equal, try_is_equal, other: &Self);
        predicate!(is_disjoint_from, try_is_disjoint_from, other: &Self);

        /// Test semantic inclusion.
        ///
        /// # Errors
        ///
        /// Returns an error for incompatible spaces or interruption.
        ///
        /// # Panics
        ///
        /// Panics if the operands belong to different contexts.
        pub fn try_is_subset(&self, other: impl std::borrow::Borrow<Self>) -> IslResult<bool> {
            let other = other.borrow();
            self.ctx().assert_same(other.ctx());
            $helper(self.clone()).try_is_subset(&$helper(other.clone()))
        }

        /// Test proper semantic inclusion.
        ///
        /// # Errors
        ///
        /// Returns an error for incompatible spaces or interruption.
        ///
        /// # Panics
        ///
        /// Panics if the operands belong to different contexts.
        pub fn try_is_strict_subset(&self, other: impl std::borrow::Borrow<Self>) -> IslResult<bool> {
            let other = other.borrow();
            self.ctx().assert_same(other.ctx());
            $helper(self.clone()).try_is_strict_subset(&$helper(other.clone()))
        }

        /// Test equality as relations.
        ///
        /// # Errors
        ///
        /// Returns an error for incompatible spaces or interruption.
        ///
        /// # Panics
        ///
        /// Panics if the operands belong to different contexts.
        pub fn try_is_equal(&self, other: impl std::borrow::Borrow<Self>) -> IslResult<bool> {
            let other = other.borrow();
            self.ctx().assert_same(other.ctx());
            $helper(self.clone()).try_is_equal(&$helper(other.clone()))
        }

        /// Test whether the two relations have empty intersection.
        ///
        /// # Errors
        ///
        /// Returns an error for incompatible spaces or interruption.
        ///
        /// # Panics
        ///
        /// Panics if the operands belong to different contexts.
        pub fn try_is_disjoint_from(&self, other: impl std::borrow::Borrow<Self>) -> IslResult<bool> {
            let other = other.borrow();
            self.ctx().assert_same(other.ctx());
            if $basic {
                self.ctx().check_tick()?;
                if self.space() != other.space() {
                    return Err(IslError::Invalid("disjointness spaces differ".into()));
                }
            }
            $helper(self.clone()).try_is_disjoint_from(&$helper(other.clone()))
        }
    };
}

impl Set {
    set_predicates!(Self::into_map, false);
    operation!(subtract, try_subtract, Self, other: impl std::borrow::Borrow<Self>);
    operation!(complement, try_complement, Self);
    operation!(make_disjoint, try_make_disjoint, Self);
    predicate!(is_universe, try_is_universe);

    /// Compute the set difference.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible spaces or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    pub fn try_subtract(self, other: impl std::borrow::Borrow<Self>) -> IslResult<Self> {
        let other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        Ok(self.into_map().try_subtract(other.into_map())?.into_set())
    }

    /// Complement the set in its space.
    ///
    /// # Errors
    ///
    /// Returns an error if the operation fails or is interrupted.
    pub fn try_complement(self) -> IslResult<Self> {
        Ok(self.into_map().try_complement()?.into_set())
    }

    /// Rewrite the set as a union of pairwise disjoint basic sets.
    ///
    /// # Errors
    ///
    /// Returns an error if the operation fails or is interrupted.
    pub fn try_make_disjoint(self) -> IslResult<Self> {
        Ok(self.into_map().try_make_disjoint()?.into_set())
    }

    /// Test whether the set covers its entire space.
    ///
    /// # Errors
    ///
    /// Returns an error if the operation fails or is interrupted.
    pub fn try_is_universe(&self) -> IslResult<bool> {
        self.clone().into_map().try_is_universe()
    }
}

macro_rules! basic_difference {
    ($into_map:expr, $union:ty, $result:expr) => {
        set_predicates!($into_map, true);
        predicate!(is_disjoint, try_is_disjoint, other: &Self);
        operation!(subtract, try_subtract, $union, other: impl std::borrow::Borrow<Self>);
        operation!(complement, try_complement, $union);
        predicate!(is_universe, try_is_universe);

        /// Test whether the two basic relations have empty intersection.
        ///
        /// # Errors
        ///
        /// Returns an error for incompatible spaces or interruption.
        ///
        /// # Panics
        ///
        /// Panics if the operands belong to different contexts.
        pub fn try_is_disjoint(&self, other: impl std::borrow::Borrow<Self>) -> IslResult<bool> {
            let other = other.borrow();
            self.try_is_disjoint_from(other)
        }

        /// Compute the set difference.
        ///
        /// # Errors
        ///
        /// Returns an error for incompatible spaces or interruption.
        ///
        /// # Panics
        ///
        /// Panics if the operands belong to different contexts.
        pub fn try_subtract(self, other: impl std::borrow::Borrow<Self>) -> IslResult<$union> {
            let other = other.borrow().clone();
            self.ctx().assert_same(other.ctx());
            Ok($result($into_map(self).try_subtract($into_map(other))?))
        }

        /// Complement the basic relation in its space.
        ///
        /// # Errors
        ///
        /// Returns an error if the operation fails or is interrupted.
        pub fn try_complement(self) -> IslResult<$union> {
            Ok($result($into_map(self).try_complement()?))
        }

        /// Test whether the basic relation covers its entire space.
        ///
        /// # Errors
        ///
        /// Returns an error if the operation fails or is interrupted.
        pub fn try_is_universe(&self) -> IslResult<bool> {
            let ctx = self.ctx();
            ctx.check_tick()?;
            if self.plain_is_universe() {
                return Ok(true);
            }
            let core = self.clone().into_core();
            let data = core.data();
            let prefix = data.eq.columns() - data.div.rows();
            for rows in [&data.eq, &data.ineq] {
                for i in 0..rows.rows() {
                    ctx.check_tick()?;
                    if !seq::any_non_zero(&rows.row(i)[prefix..]) {
                        return Ok(false);
                    }
                }
            }
            universe_map(self.space().clone()).try_is_subset(&$into_map(self.clone()))
        }
    };
}

impl BasicMap {
    basic_difference!(Map::from_basic_map, Map, core::convert::identity);
}

impl BasicSet {
    basic_difference!(
        |set: BasicSet| Set::from_basic_set(set).into_map(),
        Set,
        Map::into_set
    );
}

fn contains(data: &BasicRelationData, point: &Point, tick: &mut Tick<'_>) -> IslResult<bool> {
    let Some((denominator, numerators)) = point.rational_coordinates() else {
        return Ok(false);
    };
    let mut values = Vec::with_capacity(numerators.len() + 1);
    values.push(denominator.clone());
    values.extend_from_slice(numerators);
    if data.div.rows() != 0 {
        values = local_extend_point_vec(&data.div, values)?;
    }
    for (rows, equality) in [(&data.eq, true), (&data.ineq, false)] {
        for i in 0..rows.rows() {
            tick()?;
            let value = seq::inner_product(rows.row(i), &values);
            if value < 0 || (equality && !value.is_zero()) {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

fn is_box(data: &BasicRelationData, tick: &mut Tick<'_>) -> IslResult<bool> {
    if data.div.rows() != 0 {
        return Ok(false);
    }
    let layout = data.layout();
    let first = 1 + layout.parameters;
    for j in 0..layout.outputs {
        tick()?;
        let mut fixed = false;
        let mut lower = false;
        let mut upper = false;
        for (rows, equality) in [(&data.eq, true), (&data.ineq, false)] {
            for i in 0..rows.rows() {
                tick()?;
                let row = &rows.row(i)[first..first + layout.outputs];
                if row[j].is_zero() {
                    continue;
                }
                if seq::any_non_zero(&row[..j]) || seq::any_non_zero(&row[j + 1..]) {
                    return Ok(false);
                }
                if equality {
                    fixed = true;
                    break;
                }
                lower |= row[j] > 0;
                upper |= row[j] < 0;
            }
            if fixed {
                break;
            }
        }
        if !(fixed || lower && upper) {
            return Ok(false);
        }
    }
    Ok(true)
}

macro_rules! set_tests {
    () => {
        predicate!(contains_point, try_contains_point, point: &Point);
        predicate!(is_singleton, try_is_singleton);
        predicate!(is_box, try_is_box);
    };
}

impl BasicSet {
    set_tests!();

    /// Test whether the point satisfies all constraints including local divisions.
    ///
    /// # Errors
    ///
    /// Returns an error for an incompatible point or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    pub fn try_contains_point(&self, point: &Point) -> IslResult<bool> {
        self.ctx().assert_same(point.ctx());
        let tick = &mut || self.ctx().check_tick();
        tick()?;
        if point.is_void() {
            return Ok(false);
        }
        if self.space() != point.space() {
            return Err(IslError::Invalid("point and set spaces differ".into()));
        }
        contains(self.clone().into_core().data(), point, tick)
    }

    /// Test whether the parameterized set has at most one point per parameter value.
    ///
    /// # Errors
    ///
    /// Returns an error if the operation fails or is interrupted.
    pub fn try_is_singleton(&self) -> IslResult<bool> {
        Set::from_basic_set(self.clone()).try_is_singleton()
    }

    /// Test whether the coordinates are independently bounded or fixed.
    ///
    /// # Errors
    ///
    /// Returns an error if the operation fails or is interrupted.
    pub fn try_is_box(&self) -> IslResult<bool> {
        let tick = &mut || self.ctx().check_tick();
        tick()?;
        is_box(self.clone().into_core().data(), tick)
    }
}

impl Set {
    set_tests!();

    /// Test whether the point belongs to any disjunct.
    ///
    /// # Errors
    ///
    /// Returns an error for an incompatible point or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the operands belong to different contexts.
    pub fn try_contains_point(&self, point: &Point) -> IslResult<bool> {
        self.ctx().assert_same(point.ctx());
        self.ctx().check_tick()?;
        if point.is_void() {
            return Ok(false);
        }
        for part in self.clone().try_compute_divs()?.basic_sets() {
            if part.try_contains_point(point)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Test whether the parameterized set has at most one point per parameter value.
    ///
    /// # Errors
    ///
    /// Returns an error if the operation fails or is interrupted.
    pub fn try_is_singleton(&self) -> IslResult<bool> {
        self.ctx().check_tick()?;
        if self.space().is_params() {
            return Ok(true);
        }
        let range = self
            .space()
            .clone()
            .try_into_set()
            .map_err(|_| IslError::Internal("invalid set space".into()))?;
        let domain = SetSpace::set_from_params(self.space().clone().params());
        let space = MapSpace::from_domain_and_range(domain, range).into_space();
        let mut map = empty_map(space.clone());
        for part in self.basic_sets() {
            self.ctx().check_tick()?;
            let mut core = part.into_core();
            RelationCore::replace_space(&mut core, space.clone());
            map = map.add_basic_map(BasicMap::from_core(core));
        }
        map.try_is_single_valued()
    }

    /// Test whether the set consists of a single basic box.
    ///
    /// # Errors
    ///
    /// Returns an error if the operation fails or is interrupted.
    pub fn try_is_box(&self) -> IslResult<bool> {
        self.ctx().check_tick()?;
        if self.n_basic_set() != 1 {
            return Ok(false);
        }
        self.basic_sets()
            .next()
            .map_or(Ok(false), |part| part.try_is_box())
    }
}

macro_rules! map_tests {
    ($into_map:expr) => {
        predicate!(is_single_valued, try_is_single_valued);
        predicate!(is_injective, try_is_injective);
        predicate!(is_bijective, try_is_bijective);
        predicate!(is_translation, try_is_translation);
        predicate!(is_identity, try_is_identity);

        /// Test whether each output originates at at most one input.
        ///
        /// # Errors
        ///
        /// Returns an error if the operation fails or is interrupted.
        pub fn try_is_injective(&self) -> IslResult<bool> {
            self.ctx().check_tick()?;
            $into_map(self.clone())
                .try_reverse_for_predicate()?
                .try_is_single_valued()
        }

        /// Test whether the relation is both single-valued and injective.
        ///
        /// # Errors
        ///
        /// Returns an error if the operation fails or is interrupted.
        pub fn try_is_bijective(&self) -> IslResult<bool> {
            Ok(self.try_is_single_valued()? && self.try_is_injective()?)
        }
    };
}

impl BasicMap {
    map_tests!(Map::from_basic_map);
    operation!(deltas, try_deltas, BasicSet);
    operation!(deltas_map, try_deltas_map, Self);

    /// Test whether each input has at most one output.
    ///
    /// # Errors
    ///
    /// Returns an error if the operation fails or is interrupted.
    pub fn try_is_single_valued(&self) -> IslResult<bool> {
        self.ctx().check_tick()?;
        if self.plain_is_single_valued() {
            return Ok(true);
        }
        Map::from_basic_map(self.clone()).try_is_single_valued()
    }

    /// Test whether all pairs have the same displacement.
    ///
    /// # Errors
    ///
    /// Returns an error if the operation fails or is interrupted.
    pub fn try_is_translation(&self) -> IslResult<bool> {
        self.clone().try_deltas()?.try_is_singleton()
    }

    /// Test whether every pair is on the diagonal of its input and output tuple.
    ///
    /// # Errors
    ///
    /// Returns an error if the operation fails or is interrupted.
    pub fn try_is_identity(&self) -> IslResult<bool> {
        Map::from_basic_map(self.clone()).try_is_identity()
    }

    /// Compute the differences of corresponding range and domain coordinates.
    ///
    /// # Errors
    ///
    /// Returns an error if the operation fails or is interrupted.
    pub fn try_deltas(self) -> IslResult<BasicSet> {
        self.try_deltas_map()?.try_range()
    }

    /// Construct the map from a wrapped pair to its displacement.
    ///
    /// # Errors
    ///
    /// Returns an error if the operation fails or is interrupted.
    pub fn try_deltas_map(self) -> IslResult<Self> {
        let ctx = self.ctx().clone();
        let tick = &mut || ctx.check_tick();
        tick()?;
        let space = delta_space(self.space())?;
        let core = self.into_core();
        let mut data = core.data().clone();
        let inputs = data.layout().inputs;
        let first = 1 + data.layout().parameters;
        let out = first + 2 * inputs;
        for rows in [&mut data.eq, &mut data.ineq] {
            rows.insert_columns(out, inputs);
        }
        data.div.insert_columns(out + 1, inputs);
        data.update_layout(layout_for_space(&space, data.div.rows()));
        data.clear_flags(F::CONSTRAINT_FACTS | F::COORDINATE_FACTS | F::FINAL);
        *data.sample.get_mut() = None;
        if !simplify::plain_is_empty(&data) {
            for i in 0..inputs {
                tick()?;
                let mut row = vec![Int::zero(); data.eq.columns()];
                row[first + i] = Int::one();
                row[first + inputs + i] = -Int::one();
                row[out + i] = Int::one();
                data.eq.push(row);
            }
            simplify::gauss(&mut data, &mut *tick)?;
            simplify::finalize(&mut data, &mut *tick)?;
        }
        Ok(Self::from_core(RelationCore::from_data(space, data)))
    }
}

fn same_tuple(space: &Space) -> bool {
    space.is_map() && space.tuple_is_equal(SpaceTuple::In, space, SpaceTuple::Out)
}

fn delta_space(space: &Space) -> IslResult<Space> {
    if !same_tuple(space) {
        return Err(IslError::Invalid("domain and range do not match".into()));
    }
    Ok(space
        .clone()
        .wrap()
        .into_domain_map_raw()
        .join_raw(&space.clone().domain_raw().into_range_map_raw()))
}

impl Map {
    map_tests!(core::convert::identity);
    operation!(deltas, try_deltas, Set);
    operation!(deltas_map, try_deltas_map, Self);

    /// Test whether each input has at most one output.
    ///
    /// # Errors
    ///
    /// Returns an error if the operation fails or is interrupted.
    pub fn try_is_single_valued(&self) -> IslResult<bool> {
        self.ctx().check_tick()?;
        if self.plain_is_single_valued() {
            return Ok(true);
        }
        let compared = self
            .clone()
            .try_reverse_for_predicate()?
            .try_apply_range(self.clone())?;
        compared.try_is_identity()
    }

    /// Test whether every pair is on the diagonal of its input and output tuple.
    ///
    /// # Errors
    ///
    /// Returns an error if the operation fails or is interrupted.
    pub fn try_is_identity(&self) -> IslResult<bool> {
        self.ctx().check_tick()?;
        if !same_tuple(self.space()) {
            return Ok(false);
        }
        let space = self.space();
        let layout = layout_for_space(space, 0);
        let mut data =
            BasicRelationData::new(layout, DenseRows::empty(layout.constraint_width() + 1));
        for i in 0..layout.inputs {
            self.ctx().check_tick()?;
            let mut row = vec![Int::zero(); layout.constraint_width()];
            row[1 + layout.parameters + i] = -Int::one();
            row[1 + layout.parameters + layout.inputs + i] = Int::one();
            data.eq.prepend_row(row);
        }
        self.try_is_subset(Self::from_basic_map(BasicMap::from_core(
            RelationCore::from_data(space.clone(), data),
        )))
    }

    /// Test whether all pairs have the same displacement.
    ///
    /// # Errors
    ///
    /// Returns an error if the operation fails or is interrupted.
    pub fn try_is_translation(&self) -> IslResult<bool> {
        self.clone().try_deltas()?.try_is_singleton()
    }

    /// Compute the differences of corresponding range and domain coordinates.
    ///
    /// # Errors
    ///
    /// Returns an error if the operation fails or is interrupted.
    pub fn try_deltas(self) -> IslResult<Set> {
        self.ctx().check_tick()?;
        delta_space(self.space())?;
        let space = self
            .space()
            .clone()
            .domain_raw()
            .try_into_set()
            .map_err(|_| IslError::Internal("invalid deltas space".into()))?;
        let mut result = Set::empty(space);
        for part in self.basic_maps() {
            self.ctx().check_tick()?;
            result = result.add_basic_set(part.try_deltas()?);
        }
        Ok(result)
    }

    /// Construct the map from each wrapped pair to its displacement.
    ///
    /// # Errors
    ///
    /// Returns an error if the operation fails or is interrupted.
    pub fn try_deltas_map(self) -> IslResult<Self> {
        self.ctx().check_tick()?;
        let mut result = empty_map(delta_space(self.space())?);
        for part in self.basic_maps() {
            self.ctx().check_tick()?;
            result = result.add_basic_map(part.try_deltas_map()?);
        }
        Ok(if self.is_disjoint() {
            result.mark_disjoint()
        } else {
            result
        })
    }
}

pub(super) fn graph(value: MultiAff, rational: bool, tick: &mut Tick<'_>) -> IslResult<BasicMap> {
    tick()?;
    if value.involves_nan() {
        return Err(IslError::Invalid("cannot convert NaN to a relation".into()));
    }
    let (space, elements) = value.into_elements();
    let locals = elements.iter().map(|aff| aff.local_space().n_div()).sum();
    let layout = layout_for_space(&space, locals);
    let prefix = 1 + layout.parameters + layout.inputs;
    let width = layout.constraint_width();
    let mut div = DenseRows::empty(width + 1);
    let mut eq = DenseRows::empty(width);
    let mut local_start = prefix + layout.outputs;
    for (i, aff) in elements.into_iter().enumerate() {
        tick()?;
        let (denom, coeff) = aff.finite_parts().expect("finite affine expression");
        let mut row = vec![Int::zero(); width];
        row[..prefix].clone_from_slice(&coeff[..prefix]);
        row[prefix + i] = -denom;
        row[local_start..local_start + coeff.len() - prefix].clone_from_slice(&coeff[prefix..]);
        eq.push(row);
        let divisions = aff.local_space().divisions();
        for j in 0..divisions.rows() {
            tick()?;
            let src = divisions.row(j);
            let mut row = vec![Int::zero(); width + 1];
            row[..=prefix].clone_from_slice(&src[..=prefix]);
            row[local_start + 1..local_start + src.len() - prefix]
                .clone_from_slice(&src[prefix + 1..]);
            div.push(row);
        }
        local_start += divisions.rows();
    }
    let mut data = BasicRelationData::new(layout, div);
    data.eq = eq;
    if rational {
        data.set_flags(F::RATIONAL);
    }
    for i in 0..data.div.rows() {
        tick()?;
        simplify::add_div_constraints(&mut data, i);
    }
    simplify::simplify(&mut data, &mut *tick)?;
    simplify::finalize(&mut data, &mut *tick)?;
    Ok(BasicMap::from_core(RelationCore::from_data(space, data)))
}

pub(super) fn graph_on_domain(
    value: MultiAff,
    domain: &Set,
    rational_domain: bool,
    tick: &mut Tick<'_>,
) -> IslResult<Map> {
    let rational = rational_domain && domain.basic_sets().all(|part| part.is_rational());
    let basic = graph(value, rational, tick)?.into_core();
    let side = basic.space().is_map().then_some(SpaceTuple::In);
    let mut result = empty_map(basic.space().clone());
    for part in domain.basic_sets() {
        tick()?;
        let core = algebra::intersect(basic.clone(), part.into_core(), side, tick)?;
        result = result.add_basic_map(BasicMap::from_core(core));
    }
    Ok(if domain.is_disjoint() {
        result.mark_disjoint()
    } else {
        result
    })
}

pub(crate) fn pw_multi_graph(value: PwMultiAff, tick: &mut Tick<'_>) -> IslResult<Map> {
    let mut result = empty_map(value.space().clone());
    for (domain, item) in value.into_pieces() {
        tick()?;
        result.append_same_space_mut(graph_on_domain(item, &domain, true, tick)?);
    }
    Ok(result.mark_disjoint())
}

pub(crate) fn pw_aff_graph(value: PwAff, tick: &mut Tick<'_>) -> IslResult<Map> {
    let mut result = empty_map(value.space().clone());
    let space = value.space().clone();
    for (domain, item) in value.into_pieces() {
        tick()?;
        let item = MultiAff::new_in_space(space.clone(), vec![item]);
        result.append_same_space_mut(graph_on_domain(item, &domain, false, tick)?);
    }
    Ok(result.mark_disjoint())
}

fn check_shape(space: &Space, is_set: bool) -> IslResult<()> {
    if space.is_set() == is_set {
        Ok(())
    } else {
        Err(IslError::Invalid(
            "affine expression has an incompatible space".into(),
        ))
    }
}

macro_rules! from_affine {
    ($name:ident, $fallible:ident, $ty:ty) => {
        #[doc = concat!("Panicking form of [`Self::", stringify!($fallible), "`].")]
        ///
        /// # Panics
        ///
        /// Panics if the operation fails or is interrupted.
        #[must_use]
        #[track_caller]
        pub fn $name(value: $ty) -> Self {
            Self::$fallible(value).expect(concat!(stringify!($name), " failed"))
        }
    };
}

impl BasicMap {
    from_affine!(from_multi_aff, try_from_multi_aff, MultiAff);
    from_affine!(from_aff, try_from_aff, Aff);

    /// Convert a multi-affine function to its graph.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid affine expression or interruption.
    pub fn try_from_multi_aff(value: MultiAff) -> IslResult<Self> {
        let ctx = value.ctx().clone();
        let tick = &mut || ctx.check_tick();
        tick()?;
        check_shape(value.space(), false)?;
        graph(value, false, tick)
    }

    /// Convert a scalar affine function to its graph.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid affine expression or interruption.
    pub fn try_from_aff(value: Aff) -> IslResult<Self> {
        let ctx = value.ctx().clone();
        let tick = &mut || ctx.check_tick();
        tick()?;
        let space = scalar_expression_space(value.local_space().space().clone());
        graph(MultiAff::new_in_space(space, vec![value]), false, tick)
    }
}

impl BasicSet {
    from_affine!(from_multi_aff, try_from_multi_aff, MultiAff);

    /// Convert a multi-affine function of the parameters into a basic set.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid affine expression or interruption.
    pub fn try_from_multi_aff(value: MultiAff) -> IslResult<Self> {
        let ctx = value.ctx().clone();
        let tick = &mut || ctx.check_tick();
        tick()?;
        check_shape(value.space(), true)?;
        Ok(graph(value, false, tick)?.into_basic_set())
    }
}

macro_rules! pw_conversions {
    ($is_set:literal, $result:expr) => {
        from_affine!(from_pw_aff, try_from_pw_aff, PwAff);
        from_affine!(from_pw_multi_aff, try_from_pw_multi_aff, PwMultiAff);

        /// Convert a scalar piecewise affine function to its graph.
        ///
        /// # Errors
        ///
        /// Returns an error for an invalid affine expression or interruption.
        pub fn try_from_pw_aff(value: PwAff) -> IslResult<Self> {
            let ctx = value.ctx().clone();
            let tick = &mut || ctx.check_tick();
            tick()?;
            check_shape(value.space(), $is_set)?;
            Ok($result(pw_aff_graph(value, tick)?))
        }

        /// Convert a piecewise multi-affine function to its graph.
        ///
        /// # Errors
        ///
        /// Returns an error for an invalid affine expression or interruption.
        pub fn try_from_pw_multi_aff(value: PwMultiAff) -> IslResult<Self> {
            let ctx = value.ctx().clone();
            let tick = &mut || ctx.check_tick();
            tick()?;
            check_shape(value.space(), $is_set)?;
            Ok($result(pw_multi_graph(value, tick)?))
        }
    };
}

impl Map {
    from_affine!(from_multi_aff, try_from_multi_aff, MultiAff);
    from_affine!(from_aff, try_from_aff, Aff);
    pw_conversions!(false, core::convert::identity);

    /// Convert a multi-affine function to its graph.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid affine expression or interruption.
    pub fn try_from_multi_aff(value: MultiAff) -> IslResult<Self> {
        Ok(Self::from_basic_map(BasicMap::try_from_multi_aff(value)?))
    }

    /// Convert a scalar affine function to its graph.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid affine expression or interruption.
    pub fn try_from_aff(value: Aff) -> IslResult<Self> {
        Ok(Self::from_basic_map(BasicMap::try_from_aff(value)?))
    }
}

impl Set {
    from_affine!(from_multi_aff, try_from_multi_aff, MultiAff);
    pw_conversions!(true, Map::into_set);

    /// Convert a multi-affine function of the parameters to a set.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid affine expression or interruption.
    pub fn try_from_multi_aff(value: MultiAff) -> IslResult<Self> {
        Ok(Self::from_basic_set(BasicSet::try_from_multi_aff(value)?))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Constraint, Context, IntVec, LocalSpace};

    #[test]
    fn backtracking_observes_quota_and_active_cancellation() {
        let ctx = Context::new();
        let local = LocalSpace::from(ctx.set_space(0, 1));
        let interval = |first: i64, last: i64| {
            BasicSet::from_constraints(
                local.clone(),
                [[-first, 1], [last, -1]]
                    .map(|row| {
                        Constraint::inequality(
                            local.clone(),
                            IntVec::from_ints(&ctx, row.map(Int::from_i64).to_vec()),
                        )
                    })
                    .to_vec(),
            )
        };
        let base = interval(-10, 10);
        let hole = interval(-2, 2);
        let outside = ctx.with_max_operations(24, |_| base.clone().try_subtract(hole.clone()));
        assert!(matches!(
            outside,
            Err(IslError::QuotaExceeded { max_operations: 24 })
        ));

        let excluded = [hole.into_core()];
        let original = base.into_basic_map();
        let token = ctx.cancel_token();
        let mut calls = 0;
        let mut leaves = 0;
        let result = collect_diff(
            original,
            &excluded,
            |_| {
                leaves += 1;
                token.cancel();
                true
            },
            &mut || {
                calls += 1;
                ctx.check_tick()
            },
        );
        assert!(matches!(result, Err(IslError::Aborted)));
        assert_eq!(leaves, 1);
        assert!(calls > 1);
    }
}
