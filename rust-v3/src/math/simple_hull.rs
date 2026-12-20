//! Simple hulls built from input constraint directions and exact tableau bounds.

use super::{
    BasicMap, BasicMapFlags as F, BasicRelationData, BasicSet, Map, RelationCore, Set, UnionCore,
    algebra,
};
use crate::int::Int;
use crate::math::{
    Tick, simplify,
    tab::{self, Tab, TabLpResult},
};
use crate::{IslError, IslResult, LocalSpace};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

macro_rules! hull_operation {
    ($name:ident, $fallible:ident, $result:ty, $doc:literal $(, $arg:ident : $ty:ty)*) => {
        #[doc = $doc]
        ///
        /// # Panics
        ///
        /// Panics if the computation fails or the context interrupts it.
        #[must_use]
        #[track_caller]
        pub fn $name(self $(, $arg: $ty)*) -> $result {
            self.$fallible($($arg),*).expect(concat!(stringify!($name), " failed"))
        }
    };
}

fn trivial(core: &UnionCore) -> Rc<RelationCore> {
    core.disjuncts.first().cloned().unwrap_or_else(|| {
        crate::cow::new(RelationCore::empty(LocalSpace::from(core.space.clone())))
    })
}

fn plain_pair(
    mut left: Rc<RelationCore>,
    mut right: Rc<RelationCore>,
    tick: &mut Tick<'_>,
) -> IslResult<Rc<RelationCore>> {
    if left.space != right.space {
        return Err(IslError::Invalid("simple hull spaces differ".into()));
    }
    let left_data = RelationCore::make_mut(&mut left).data_mut();
    let right_data = RelationCore::make_mut(&mut right).data_mut();
    for data in [&mut *left_data, &mut *right_data] {
        simplify::drop_constraints_involving_unknown_divs(data, tick)?;
        simplify::remove_unknown_divs(data, &mut *tick)?;
    }
    simplify::order_divs(left_data, &mut *tick)?;
    simplify::align_divs(right_data, left_data, &mut *tick)?;
    simplify::align_divs(left_data, right_data, &mut *tick)?;
    simplify::sort_constraints(left_data);
    simplify::sort_constraints(right_data);

    let mut right_position = right_data.ineq.rows();
    for i in (0..left_data.ineq.rows()).rev() {
        tick()?;
        let row = left_data.ineq.row(i);
        while right_position > 0
            && simplify::constraint_cmp(row, right_data.ineq.row(right_position - 1)).is_lt()
        {
            right_position -= 1;
        }
        if right_position > 0
            && simplify::constraint_cmp(row, right_data.ineq.row(right_position - 1)).is_eq()
        {
            right_position -= 1;
            let constant = &right_data.ineq.row(right_position)[0];
            if &row[0] < constant {
                left_data.ineq.row_mut(i)[0] = constant.clone();
            }
        } else {
            simplify::drop_inequality(left_data, i);
        }
    }
    let right_equalities: HashSet<_> = (0..right_data.eq.rows())
        .map(|i| right_data.eq.row(i))
        .collect();
    for i in (0..left_data.eq.rows()).rev() {
        tick()?;
        if !right_equalities.contains(left_data.eq.row(i)) {
            left_data.eq.swap_remove_row(i);
        }
    }
    *left_data.sample.get_mut() = None;
    left_data.clear_flags(F::CONSTRAINT_FACTS | F::EMPTY);
    simplify::finalize(left_data, tick)?;
    Ok(left)
}

fn candidates(data: &BasicRelationData) -> impl Iterator<Item = Vec<Int>> + '_ {
    (0..data.eq.rows())
        .flat_map(|i| {
            let row = data.eq.row(i);
            [row.iter().map(std::ops::Neg::neg).collect(), row.to_vec()]
        })
        .chain((0..data.ineq.rows()).map(|i| data.ineq.row(i).to_vec()))
}

struct Bounds<'a> {
    data: &'a BasicRelationData,
    constants: HashMap<Vec<Int>, Int>,
    tab: Option<Tab>,
}

impl<'a> Bounds<'a> {
    fn new(data: &'a BasicRelationData, tick: &mut Tick<'_>) -> IslResult<Self> {
        let mut constants: HashMap<Vec<Int>, Int> = HashMap::new();
        for row in candidates(data) {
            tick()?;
            constants
                .entry(row[1..].to_vec())
                .and_modify(|constant| {
                    if row[0] < *constant {
                        *constant = row[0].clone();
                    }
                })
                .or_insert_with(|| row[0].clone());
        }
        Ok(Self {
            data,
            constants,
            tab: None,
        })
    }

    fn bound(&mut self, row: &mut [Int], shift: bool, tick: &mut Tick<'_>) -> IslResult<bool> {
        tick()?;
        if self.tab.is_none() {
            self.tab = Some(Tab::from_basic_map(self.data, false, tick)?);
        }
        let tab = self.tab.as_mut().expect("tableau initialized");
        match tab.min(row, &Int::one(), false, false, tick)? {
            TabLpResult::Unbounded => Ok(false),
            TabLpResult::Optimal { numerator, .. } if numerator < 0 => {
                if shift {
                    row[0] -= &numerator;
                }
                Ok(shift)
            }
            TabLpResult::Empty | TabLpResult::Optimal { .. } => Ok(true),
        }
    }
}

fn bounds<'a>(parts: &'a [Rc<RelationCore>], tick: &mut Tick<'_>) -> IslResult<Vec<Bounds<'a>>> {
    parts
        .iter()
        .map(|part| Bounds::new(part.data(), tick))
        .collect()
}

fn translated_bounds(
    parts: &[Rc<RelationCore>],
    shift: bool,
    tick: &mut Tick<'_>,
) -> IslResult<Rc<RelationCore>> {
    let mut hull = RelationCore::universe(LocalSpace::from(parts[0].space.clone()));
    let mut bounds = bounds(parts, tick)?;
    let mut earlier = HashSet::new();
    let mut accepted_directions = HashSet::new();
    for (i, part) in parts.iter().enumerate() {
        for mut row in candidates(part.data()) {
            tick()?;
            let linear = row[1..].to_vec();
            if earlier.contains(&linear) || accepted_directions.contains(&linear) {
                continue;
            }
            for bound in &bounds[i + 1..] {
                tick()?;
                if let Some(constant) = bound.constants.get(&linear)
                    && constant > &row[0]
                {
                    row[0] = constant.clone();
                }
            }
            let mut accepted = true;
            for (j, bound) in bounds.iter_mut().enumerate() {
                if (j < i || (j > i && !bound.constants.contains_key(&linear)))
                    && !bound.bound(&mut row, shift, tick)?
                {
                    accepted = false;
                    break;
                }
            }
            if accepted {
                accepted_directions.insert(linear);
                hull.data.ineq.push(row);
            }
        }
        earlier.extend(bounds[i].constants.keys().cloned());
    }
    Ok(crate::cow::new(hull))
}

fn simple_hull(map: Map, shift: bool) -> IslResult<BasicMap> {
    let slot = usize::from(shift);
    if let Some(hull) = map.core.memo.simple_hulls.borrow()[slot].clone() {
        return Ok(BasicMap::from_core(hull));
    }
    let ctx = map.ctx().clone();
    let tick = &mut || ctx.check_tick();
    tick()?;
    let input = map.core.clone();
    let map = if map.core.disjuncts.len() > 1 {
        map.try_detect_equalities()?
    } else {
        map
    };
    let detected = map.core.clone();
    let hull = if map.core.disjuncts.len() <= 1 {
        trivial(&map.core)
    } else {
        let affine = map.clone().try_affine_hull()?;
        let aligned = map.try_align_divs()?;
        let Some(model) = aligned.core.disjuncts.first().cloned() else {
            let hull = trivial(&aligned.core);
            input.memo.simple_hulls.borrow_mut()[slot] = Some(hull.clone());
            detected.memo.simple_hulls.borrow_mut()[slot] = Some(hull.clone());
            return Ok(BasicMap::from_core(hull));
        };
        let underlying = aligned.underlying_set();
        let hull = translated_bounds(&underlying.core.disjuncts, shift, tick)?;
        let hull = algebra::overlying(hull, model, tick)?;
        let mut hull = algebra::intersect(hull, affine.core, None, tick)?;
        let data = RelationCore::make_mut(&mut hull).data_mut();
        tab::remove_redundancies(data, tick)?;
        data.set_flags(F::NO_IMPLICIT | F::ALL_EQUALITIES);
        simplify::finalize(data, tick)?;
        hull
    };
    input.memo.simple_hulls.borrow_mut()[slot] = Some(hull.clone());
    detected.memo.simple_hulls.borrow_mut()[slot] = Some(hull.clone());
    Ok(BasicMap::from_core(hull))
}

fn list_bounds(
    parts: &[Rc<RelationCore>],
    list: &[Rc<RelationCore>],
    tick: &mut Tick<'_>,
) -> IslResult<Rc<RelationCore>> {
    let mut hull = RelationCore::universe(LocalSpace::from(parts[0].space.clone()));
    let mut bounds = bounds(parts, tick)?;
    let mut rows = Vec::new();
    for part in list {
        for row in candidates(part.data()) {
            tick()?;
            rows.push(row);
        }
    }
    rows.sort_unstable_by(|a, b| a[1..].cmp(&b[1..]).then_with(|| a[0].cmp(&b[0])));
    rows.dedup();
    'candidate: for mut row in rows {
        tick()?;
        if hull.data.ineq.rows() > 0
            && hull.data.ineq.row(hull.data.ineq.rows() - 1)[1..] == row[1..]
        {
            continue;
        }
        for bound in &mut bounds {
            tick()?;
            if let Some(constant) = bound.constants.get(&row[1..]) {
                if constant > &row[0] {
                    continue 'candidate;
                }
            } else if !bound.bound(&mut row, false, tick)? {
                continue 'candidate;
            }
        }
        hull.data.ineq.push(row);
    }
    Ok(crate::cow::new(hull))
}

impl Map {
    hull_operation!(
        simple_hull,
        try_simple_hull,
        BasicMap,
        "Compute the simple hull with shifted bounds."
    );
    hull_operation!(
        unshifted_simple_hull,
        try_unshifted_simple_hull,
        BasicMap,
        "Compute the simple hull using input bounds."
    );
    hull_operation!(
        plain_unshifted_simple_hull,
        try_plain_unshifted_simple_hull,
        BasicMap,
        "Retain only bounds common to the disjuncts."
    );
    hull_operation!(unshifted_simple_hull_from_map_list, try_unshifted_simple_hull_from_map_list, BasicMap, "Compute a hull using constraints from the supplied maps.", list: &[Self]);

    /// Compute the simple hull with shifted bounds.
    ///
    /// # Errors
    ///
    /// Returns an error if the computation fails or is interrupted.
    pub fn try_simple_hull(self) -> IslResult<BasicMap> {
        simple_hull(self, true)
    }

    /// Compute the simple hull using input bounds.
    ///
    /// # Errors
    ///
    /// Returns an error if the computation fails or is interrupted.
    pub fn try_unshifted_simple_hull(self) -> IslResult<BasicMap> {
        simple_hull(self, false)
    }

    /// Retain only bounds common to the disjuncts.
    ///
    /// # Errors
    ///
    /// Returns an error if the computation is interrupted.
    pub fn try_plain_unshifted_simple_hull(self) -> IslResult<BasicMap> {
        let ctx = self.ctx().clone();
        let tick = &mut || ctx.check_tick();
        tick()?;
        if self.core.disjuncts.len() <= 1 {
            return Ok(BasicMap::from_core(trivial(&self.core)));
        }
        let map = self.try_drop_constraints_involving_unknown_divs()?;
        let mut hull = trivial(&map.core);
        for part in &map.core.disjuncts[1..] {
            hull = plain_pair(hull, part.clone(), tick)?;
        }
        Ok(BasicMap::from_core(hull))
    }

    /// Compute a hull using constraints from the supplied maps.
    ///
    /// # Errors
    ///
    /// Returns an error if spaces differ or the computation fails or is interrupted.
    pub fn try_unshifted_simple_hull_from_map_list(self, list: &[Self]) -> IslResult<BasicMap> {
        for map in list {
            self.ctx().assert_same(map.ctx());
        }
        let ctx = self.ctx().clone();
        let tick = &mut || ctx.check_tick();
        tick()?;
        if self.plain_is_universe() {
            return self.try_unshifted_simple_hull();
        }
        let mut parts = Vec::new();
        for map in list {
            tick()?;
            if self.space() != map.space() {
                return Err(IslError::Invalid("simple hull spaces differ".into()));
            }
            parts.extend(
                map.clone()
                    .try_compute_divs()?
                    .into_core()
                    .disjuncts
                    .iter()
                    .cloned(),
            );
        }
        if parts.is_empty() {
            return Ok(BasicMap::from_core(crate::cow::new(
                RelationCore::universe(LocalSpace::from(self.space().clone())),
            )));
        }
        if self.plain_is_empty() {
            let mut parts = parts.into_iter();
            let Some(hull) = parts.next() else {
                return Err(IslError::Internal("missing simple hull candidate".into()));
            };
            return parts
                .try_fold(hull, |left, right| {
                    algebra::intersect(left, right, None, tick)
                })
                .map(BasicMap::from_core);
        }
        let input = self.try_compute_divs()?;
        if input.plain_is_empty() {
            return Ok(BasicMap::from_core(trivial(&input.core)));
        }
        let mut all = input.core.disjuncts.clone();
        let count = all.len();
        all.extend(parts);
        super::integer::align_known_divs(&mut all, tick)?;
        let model = all[count].clone();
        for part in &mut all {
            tick()?;
            RelationCore::underlying_set(part);
        }
        let hull = list_bounds(&all[..count], &all[count..], tick)?;
        algebra::overlying(hull, model, tick).map(BasicMap::from_core)
    }
}

impl Set {
    hull_operation!(
        simple_hull,
        try_simple_hull,
        BasicSet,
        "Compute the simple hull with shifted bounds."
    );
    hull_operation!(
        unshifted_simple_hull,
        try_unshifted_simple_hull,
        BasicSet,
        "Compute the simple hull using input bounds."
    );
    hull_operation!(
        plain_unshifted_simple_hull,
        try_plain_unshifted_simple_hull,
        BasicSet,
        "Retain only bounds common to the disjuncts."
    );
    hull_operation!(unshifted_simple_hull_from_set_list, try_unshifted_simple_hull_from_set_list, BasicSet, "Compute a hull using constraints from the supplied sets.", list: &[Self]);

    /// Compute the simple hull with shifted bounds.
    ///
    /// # Errors
    ///
    /// Returns an error if the computation fails or is interrupted.
    pub fn try_simple_hull(self) -> IslResult<BasicSet> {
        self.into_map()
            .try_simple_hull()
            .map(BasicMap::into_basic_set)
    }

    /// Compute the simple hull using input bounds.
    ///
    /// # Errors
    ///
    /// Returns an error if the computation fails or is interrupted.
    pub fn try_unshifted_simple_hull(self) -> IslResult<BasicSet> {
        self.into_map()
            .try_unshifted_simple_hull()
            .map(BasicMap::into_basic_set)
    }

    /// Retain only bounds common to the disjuncts.
    ///
    /// # Errors
    ///
    /// Returns an error if the computation is interrupted.
    pub fn try_plain_unshifted_simple_hull(self) -> IslResult<BasicSet> {
        self.into_map()
            .try_plain_unshifted_simple_hull()
            .map(BasicMap::into_basic_set)
    }

    /// Compute a hull using constraints from the supplied sets.
    ///
    /// # Errors
    ///
    /// Returns an error if spaces differ or the computation fails or is interrupted.
    pub fn try_unshifted_simple_hull_from_set_list(self, list: &[Self]) -> IslResult<BasicSet> {
        for set in list {
            self.ctx().assert_same(set.ctx());
        }
        let list: Vec<_> = list.iter().cloned().map(Self::into_map).collect();
        self.into_map()
            .try_unshifted_simple_hull_from_map_list(&list)
            .map(BasicMap::into_basic_set)
    }
}

macro_rules! basic_hull {
    ($basic:ty) => {
        impl $basic {
            hull_operation!(plain_unshifted_simple_hull, try_plain_unshifted_simple_hull, Self, "Retain only shared bounds and equalities.", other: impl std::borrow::Borrow<Self>);

            /// Retain only shared bounds and equalities.
            ///
            /// # Errors
            ///
            /// Returns an error if spaces differ or the computation is interrupted.
            pub fn try_plain_unshifted_simple_hull(self, other: impl std::borrow::Borrow<Self>) -> IslResult<Self> {
            let other = other.borrow().clone();
                self.ctx().assert_same(other.ctx());
                let ctx = self.ctx().clone();
                ctx.check_tick()?;
                plain_pair(self.core, other.core, &mut || ctx.check_tick()).map(Self::from_core)
            }
        }
    };
}

basic_hull!(BasicMap);
basic_hull!(BasicSet);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Context, SetDim, SetSpace};

    fn input(ctx: &Context) -> Set {
        let space = SetSpace::anonymous(ctx, 0, 1);
        let first = BasicSet::universe(space.clone()).fix_si(SetDim::Set, 0, 0);
        let second = BasicSet::universe(space).fix_si(SetDim::Set, 0, 3);
        Set::from_basic_set(first).add_basic_set(second)
    }

    #[test]
    fn memo_keeps_both_hulls_and_invalidates_the_modified_copy() {
        let ctx = Context::new();
        let set = input(&ctx);
        let shifted = set.clone().simple_hull();
        let unshifted = set.clone().unshifted_simple_hull();
        assert!(Rc::ptr_eq(&shifted.core, &set.clone().simple_hull().core));
        assert!(Rc::ptr_eq(
            &unshifted.core,
            &set.clone().unshifted_simple_hull().core
        ));
        assert!(Rc::ptr_eq(
            &unshifted.core,
            set.core.memo.simple_hulls.borrow()[0].as_ref().unwrap()
        ));
        assert!(Rc::ptr_eq(
            &shifted.core,
            set.core.memo.simple_hulls.borrow()[1].as_ref().unwrap()
        ));
        let sibling = set.clone();
        let changed = set.add_basic_set(BasicSet::universe(SetSpace::anonymous(&ctx, 0, 1)));
        assert!(
            changed
                .core
                .memo
                .simple_hulls
                .borrow()
                .iter()
                .all(Option::is_none)
        );
        assert!(Rc::ptr_eq(&shifted.core, &sibling.simple_hull().core));
    }

    #[test]
    fn hull_and_gist_check_quota_and_active_cancellation() {
        let ctx = Context::new();
        let set = input(&ctx);
        let domain =
            Set::universe(SetSpace::anonymous(&ctx, 0, 1)).lower_bound_si(SetDim::Set, 0, 0);
        let hull = ctx.with_max_operations(2, |_| set.clone().try_simple_hull());
        assert!(matches!(hull, Err(IslError::QuotaExceeded { .. })));
        let gist = ctx.with_max_operations(2, |_| set.clone().try_gist(domain.clone()));
        assert!(matches!(gist, Err(IslError::QuotaExceeded { .. })));
        ctx.cancel_token().cancel();
        assert!(matches!(
            set.clone().try_simple_hull(),
            Err(IslError::Aborted)
        ));
        assert!(matches!(set.try_gist(domain), Err(IslError::Aborted)));
    }
}
