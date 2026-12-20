/*
 * Copyright 2008-2009 Katholieke Universiteit Leuven
 * Copyright 2010      INRIA Saclay
 * Copyright 2012-2013 Ecole Normale Superieure
 * Copyright 2014      INRIA Rocquencourt
 * Copyright 2016      INRIA Paris
 * Copyright 2020      Cerebras Systems
 *
 * Use of this software is governed by the MIT license.
 * Based on isl_coalesce.c and isl_convex_hull.c by Sven Verdoolaege.
 */

use super::{BasicMapFlags as F, BasicRelationData as Data, Map, RelationCore, Set, UnionCore};
use crate::int::Int;
use crate::math::raw_mat::RawMat;

use crate::math::tab::{IneqType, Tab};
use crate::math::{Tick, equalities, lp, seq, simplify};
use crate::storage::{DenseRows, RowLayout};
use crate::{BasicSet, Context, LimitResult, LocalSpace, Space};

/// Find the other supporting facet through the ridge by optimizing over the
/// sum of the homogenized disjuncts in facet/ridge coordinates.
pub(crate) fn wrap_facet(
    set: &Set,
    facet: &mut [Int],
    ridge: &[Int],
    tick: &mut Tick<'_>,
) -> LimitResult<()> {
    tick()?;
    debug_assert_eq!(set.space().n_param(), 0);
    let width = 1 + set.space().total_dim();
    let mut transform = RawMat::zero(3, width);
    transform.row_mut(0)[0] = Int::one();
    transform.row_mut(1).clone_from_slice(facet);
    transform.row_mut(2).clone_from_slice(ridge);
    // The inverse retains all null-space columns, so preimage preserves width.
    let inverse = transform
        .hermite_right_inverse(|| tick().map_err(crate::MatrixError::from))
        .map_err(crate::MatrixError::full_rank)?;
    let variables = width * set.n_basic_set();
    let mut cone = Data::new(
        RowLayout::for_set(0, variables, 0),
        DenseRows::empty(2 + variables),
    );
    cone.set_flags(F::RATIONAL);
    let mut section = vec![Int::zero(); 1 + variables];
    let mut objective = section.clone();
    section[0] = Int::from(-1);
    for (i, part) in set.basic_sets().enumerate() {
        tick()?;
        let start = 1 + width * i;
        let mut data = part.set_rational(true).core.data().clone();
        equalities::basic_set_preimage_mat(&mut data, &inverse, tick)?;
        section[start + 1] = Int::one();
        objective[start + 2] = Int::one();
        cone.ineq.push_zero_row();
        cone.ineq.row_mut(cone.ineq.rows() - 1)[start] = Int::one();
        for (source, target) in [(&data.eq, &mut cone.eq), (&data.ineq, &mut cone.ineq)] {
            for k in 0..source.rows() {
                tick()?;
                target.push_zero_row();
                target.row_mut(target.rows() - 1)[start..start + width]
                    .clone_from_slice(source.row(k));
            }
        }
    }
    cone.eq.prepend_row(section);
    let options = lp::SolveOptions {
        maximize: false,
        exact: true,
        witness: false,
    };
    match lp::basic_solve(&cone, &objective, &Int::one(), options, tick)? {
        lp::RawLpResult::Optimal {
            numerator,
            denominator,
            ..
        } => {
            for (value, ridge) in facet.iter_mut().zip(ridge) {
                *value = &(&denominator * ridge) - &(&numerator * &*value);
            }
            seq::normalize(facet);
            Ok(())
        }
        lp::RawLpResult::Unbounded => Ok(()),
        lp::RawLpResult::Empty => panic!("empty facet wrapping LP"),
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Status {
    Redundant,
    Valid,
    Separate,
    Cut,
    AdjEq,
    AdjIneq,
}
use Status::{AdjEq, AdjIneq, Cut, Redundant, Separate, Valid};

fn status(tab: &mut Tab, row: &[Int], tick: &mut Tick<'_>) -> LimitResult<Status> {
    tick()?;
    Ok(match tab.ineq_type(row, tick)? {
        IneqType::Redundant => Valid,
        IneqType::Separate => Separate,
        IneqType::Cut => Cut,
        IneqType::AdjacentEquality => AdjEq,
        IneqType::AdjacentInequality => AdjIneq,
    })
}

fn negated(row: &[Int]) -> Vec<Int> {
    row.iter().map(|v| -v).collect()
}

fn eq_half(data: &Data, half: usize) -> Vec<Int> {
    let row = data.eq.row(half / 2);
    if half.is_multiple_of(2) {
        negated(row)
    } else {
        row.to_vec()
    }
}

#[derive(Default)]
struct Statuses {
    eq: Vec<Status>,
    ineq: Vec<Status>,
}

impl Statuses {
    fn all(&self, allowed: impl Fn(Status) -> bool) -> bool {
        self.eq.iter().chain(&self.ineq).copied().all(allowed)
    }

    fn cuts(&self) -> bool {
        self.eq.contains(&Cut) || self.ineq.contains(&Cut)
    }

    fn inequalities(&self, kind: Status) -> impl Iterator<Item = usize> + '_ {
        self.ineq
            .iter()
            .enumerate()
            .filter_map(move |(k, &s)| (s == kind).then_some(k))
    }
}

struct Info {
    data: Data,
    tab: Tab,
    status: Statuses,
    simplify: bool,
    modified: bool,
}

impl Info {
    fn new(data: Data, tab: Tab) -> Self {
        Self {
            data,
            tab,
            status: Statuses::default(),
            simplify: false,
            modified: false,
        }
    }

    fn add_valid(&self, target: &mut Data) {
        for (k, pair) in self.status.eq.as_chunks::<2>().0.iter().enumerate() {
            match pair {
                [Valid, Valid] => target.eq.push(self.data.eq.row(k).to_vec()),
                [Valid, _] => target.ineq.push(eq_half(&self.data, 2 * k)),
                [_, Valid] => target.ineq.push(eq_half(&self.data, 2 * k + 1)),
                _ => (),
            }
        }
        for k in self.status.inequalities(Valid) {
            target.ineq.push(self.data.ineq.row(k).to_vec());
        }
    }

    fn cut_rows(&self) -> Vec<Vec<Int>> {
        self.status
            .eq
            .iter()
            .enumerate()
            .filter(|&(_, s)| *s == Cut)
            .map(|(k, _)| eq_half(&self.data, k))
            .chain(
                self.status
                    .inequalities(Cut)
                    .map(|k| self.data.ineq.row(k).to_vec()),
            )
            .collect()
    }

    fn underlying(&self, ctx: &Context, tick: &mut Tick<'_>) -> LimitResult<Set> {
        let mut data = self.data.clone();
        let total = data.eq.columns() - 1;
        data.div = DenseRows::empty(2 + total);
        data.update_layout(RowLayout::for_set(0, total, 0));
        self.tab.update_basic_map(&mut data, tick)?;
        simplify::gauss(&mut data, &mut *tick)?;
        simplify::finalize(&mut data, &mut *tick)?;
        let space = ctx.set_space(0, total).into_space();
        Ok(Set::from_basic_set(BasicSet::from_core(
            RelationCore::from_data(space, data),
        )))
    }
}

fn inequalities(
    data: &Data,
    own: Option<&Tab>,
    other: &mut Tab,
    tick: &mut Tick<'_>,
) -> LimitResult<Vec<Status>> {
    let mut result = Vec::with_capacity(data.ineq.rows());
    for k in 0..data.ineq.rows() {
        let s = if own.is_some_and(|tab| tab.is_redundant(data.eq.rows() + k)) {
            Redundant
        } else {
            status(other, data.ineq.row(k), tick)?
        };
        result.push(s);
        if s == Separate {
            break;
        }
    }
    Ok(result)
}

fn equality_halves(data: &Data, other: &mut Tab, tick: &mut Tick<'_>) -> LimitResult<Vec<Status>> {
    (0..2 * data.eq.rows())
        .map(|k| status(other, &eq_half(data, k), tick))
        .collect()
}

fn contains(info: &Info, tab: &mut Tab, tick: &mut Tick<'_>) -> LimitResult<bool> {
    for k in 0..2 * info.data.eq.rows() {
        if status(tab, &eq_half(&info.data, k), tick)? != Valid {
            return Ok(false);
        }
    }
    for k in 0..info.data.ineq.rows() {
        if info.status.ineq[k] != Redundant && status(tab, info.data.ineq.row(k), tick)? != Valid {
            return Ok(false);
        }
    }
    Ok(true)
}

enum Change {
    None,
    DropFirst,
    DropSecond,
    Fuse(Box<Info>),
}

impl Change {
    fn invert(self) -> Self {
        match self {
            Self::DropFirst => Self::DropSecond,
            Self::DropSecond => Self::DropFirst,
            change => change,
        }
    }
}

fn differing_divs(data: &mut Data, other: &Data) -> bool {
    let mut differs = false;
    for k in 0..data.div.rows() {
        if data.div.row(k) != other.div.row(k) {
            data.div.row_mut(k)[0] = Int::zero();
            differs = true;
        }
    }
    differs
}

fn fuse(
    i: &Info,
    j: &Info,
    extra: Vec<Vec<Int>>,
    detect_equalities: bool,
    check_number: bool,
    tick: &mut Tick<'_>,
) -> LimitResult<Change> {
    let mut data = Data::new(i.data.layout(), i.data.div.clone());
    let needs_simplify = differing_divs(&mut data, &j.data);
    i.add_valid(&mut data);
    j.add_valid(&mut data);
    if i.data.flags.get().contains(F::RATIONAL) && j.data.flags.get().contains(F::RATIONAL) {
        data.set_flags(F::RATIONAL);
    }
    let has_extra = !extra.is_empty();
    for row in extra {
        tick()?;
        data.ineq.push(row);
    }
    if detect_equalities {
        simplify::detect_inequality_pairs(&mut data, None, &mut *tick)?;
    }
    simplify::gauss(&mut data, &mut *tick)?;
    let pending_simplify = i.simplify && !needs_simplify && !j.simplify;
    if needs_simplify || j.simplify {
        simplify::simplify(&mut data, &mut *tick)?;
    } else if has_extra {
        simplify::eliminate_pure_unit_divs(&mut data, &mut *tick)?;
    }
    simplify::finalize(&mut data, &mut *tick)?;
    simplify::reduce_coefficients(&mut data, &mut *tick)?;
    let mut tab = Tab::from_basic_map(&data, false, tick)?;
    tab.detect_redundant(tick)?;
    if check_number {
        let old =
            2 * (i.data.eq.rows() + j.data.eq.rows()) + i.data.ineq.rows() + j.data.ineq.rows();
        let new = 2 * data.eq.rows()
            + (0..data.ineq.rows())
                .filter(|k| !tab.is_redundant(data.eq.rows() + k))
                .count();
        if new > old {
            return Ok(Change::None);
        }
    }
    let mut info = Info::new(data, tab);
    info.modified = true;
    info.simplify = pending_simplify;
    Ok(Change::Fuse(Box::new(info)))
}

/// Keep an explicit ordering for fused rows even when a directional test uses
/// the second disjunct as its first operand.
struct Pair<'a> {
    i: &'a mut Info,
    j: &'a mut Info,
    reversed: bool,
    ctx: &'a Context,
}

impl Pair<'_> {
    fn reverse(&mut self) -> Pair<'_> {
        Pair {
            i: self.j,
            j: self.i,
            reversed: !self.reversed,
            ctx: self.ctx,
        }
    }

    fn fuse(
        &self,
        extra: Vec<Vec<Int>>,
        equalities: bool,
        check_number: bool,
        tick: &mut Tick<'_>,
    ) -> LimitResult<Change> {
        let (i, j) = if self.reversed {
            (&*self.j, &*self.i)
        } else {
            (&*self.i, &*self.j)
        };
        fuse(i, j, extra, equalities, check_number, tick)
    }

    fn check_facets(&mut self, tick: &mut Tick<'_>) -> LimitResult<Change> {
        let snap = self.i.tab.snap();
        self.i.tab.mark_rational();
        let rational = self.i.tab.snap();
        for k in self.i.status.inequalities(Cut) {
            self.i.tab.select_facet(self.i.data.eq.rows() + k, tick)?;
            for l in self.j.status.inequalities(Cut) {
                if status(&mut self.i.tab, self.j.data.ineq.row(l), tick)? != Valid {
                    self.i.tab.rollback(snap, tick)?;
                    return Ok(Change::None);
                }
            }
            self.i.tab.rollback(rational, tick)?;
        }
        self.i.tab.rollback(snap, tick)?;
        self.fuse(Vec::new(), false, false, tick)
    }

    fn local(&mut self, precomputed: Option<Statuses>, tick: &mut Tick<'_>) -> LimitResult<Change> {
        let (i, j) = (&mut *self.i, &mut *self.j);
        i.status = Statuses::default();
        j.status = Statuses::default();
        if let Some(statuses) = precomputed {
            i.status = statuses;
        } else {
            i.status.ineq = inequalities(&i.data, Some(&i.tab), &mut j.tab, tick)?;
        }
        if i.status.ineq.contains(&Separate) {
            return Ok(Change::None);
        }
        j.status.ineq = inequalities(&j.data, Some(&j.tab), &mut i.tab, tick)?;
        if j.status.ineq.contains(&Separate) {
            return Ok(Change::None);
        }
        if i.status.eq.is_empty() {
            i.status.eq = equality_halves(&i.data, &mut j.tab, tick)?;
        }
        j.status.eq = equality_halves(&j.data, &mut i.tab, tick)?;

        if i.status.eq.contains(&Separate) {
            return self.reverse().separating_equality(tick);
        }
        if j.status.eq.contains(&Separate) {
            return self.separating_equality(tick);
        }
        if i.status.all(|s| matches!(s, Valid | Redundant)) {
            return Ok(Change::DropSecond);
        }
        if j.status.all(|s| matches!(s, Valid | Redundant)) {
            return Ok(Change::DropFirst);
        }
        if i.status.eq.contains(&AdjEq) {
            return self.adjacent_equalities(tick);
        }
        if j.status.eq.contains(&AdjEq) {
            return self.reverse().adjacent_equalities(tick);
        }
        if i.status.eq.contains(&AdjIneq) {
            return self.reverse().adjacent_equality(tick);
        }
        if j.status.eq.contains(&AdjIneq) {
            return self.adjacent_equality(tick);
        }
        if i.status.ineq.contains(&AdjEq) {
            return self.inequality_adjacent_to_equality(tick);
        }
        if j.status.ineq.contains(&AdjEq) {
            return self.reverse().inequality_adjacent_to_equality(tick);
        }
        let ni = i.status.inequalities(AdjIneq).count();
        let nj = j.status.inequalities(AdjIneq).count();
        if ni + nj != 0 {
            return match (ni, nj, i.status.cuts(), j.status.cuts()) {
                (1, 1, false, false) => self.fuse(Vec::new(), false, false, tick),
                (1, _, false, _) => self.adjacent_extension(tick),
                (_, 1, _, false) => self.reverse().adjacent_extension(tick),
                _ => Ok(Change::None),
            };
        }
        if !i.status.eq.contains(&Cut) && !j.status.eq.contains(&Cut) {
            let change = self.check_facets(tick)?;
            if !matches!(change, Change::None) {
                return Ok(change);
            }
        }
        let change = self.wrap_in_set(tick)?;
        if matches!(change, Change::None) {
            self.reverse().wrap_in_set(tick)
        } else {
            Ok(change)
        }
    }

    fn separating_equality(&mut self, tick: &mut Tick<'_>) -> LimitResult<Change> {
        if self.i.status.eq.iter().all(|&s| s == Valid)
            && self.i.status.inequalities(AdjIneq).count() == 1
            && self
                .i
                .status
                .all(|s| matches!(s, Valid | Redundant | AdjIneq))
        {
            self.adjacent_extension(tick)
        } else {
            Ok(Change::None)
        }
    }
}

struct Wraps {
    rows: Vec<Vec<Int>>,
    max: Option<Int>,
}

impl Wraps {
    fn new(pair: &Pair<'_>, tick: &mut Tick<'_>) -> LimitResult<Self> {
        let max = if pair.ctx.coalesce_bounded_wrapping() {
            let mut max = Int::zero();
            for info in [&*pair.i, &*pair.j] {
                for (k, pair) in info.status.eq.as_chunks::<2>().0.iter().enumerate() {
                    tick()?;
                    if *pair != [Valid, Valid] {
                        max = max.max(seq::abs_max(&info.data.eq.row(k)[1..]));
                    }
                }
                for (k, status) in info.status.ineq.iter().enumerate() {
                    tick()?;
                    if !matches!(status, Valid | Redundant) {
                        max = max.max(seq::abs_max(&info.data.ineq.row(k)[1..]));
                    }
                }
            }
            Some(max)
        } else {
            None
        };
        Ok(Self {
            rows: Vec::new(),
            max,
        })
    }

    fn add(
        &mut self,
        bound: &[Int],
        ridge: &[Int],
        set: &Set,
        tick: &mut Tick<'_>,
    ) -> LimitResult<bool> {
        let mut row = bound.to_vec();
        wrap_facet(set, &mut row, ridge, tick)?;
        if row == bound
            || self
                .max
                .as_ref()
                .is_some_and(|max| row[1..].iter().any(|c| c.abs() > *max))
        {
            return Ok(false);
        }
        self.rows.push(row);
        Ok(true)
    }

    fn add_selected(
        &mut self,
        info: &Info,
        bound: &[Int],
        set: &Set,
        add_valid: bool,
        tick: &mut Tick<'_>,
    ) -> LimitResult<bool> {
        let start = self.rows.len();
        for (k, &s) in info.status.ineq.iter().enumerate() {
            tick()?;
            let row = info.data.ineq.row(k);
            if (!add_valid && s == Valid)
                || s == Redundant
                || row == bound
                || seq::is_neg(row, bound)
                || info.tab.is_redundant(info.data.eq.rows() + k)
            {
                continue;
            }
            if !self.add(bound, row, set, tick)? && s != Valid {
                self.rows.truncate(start);
                return Ok(false);
            }
        }
        for (k, s) in info.status.eq.iter().enumerate() {
            tick()?;
            let row = info.data.eq.row(k / 2);
            if *s == Valid || row == bound || seq::is_neg(row, bound) {
                continue;
            }
            if !self.add(bound, &eq_half(&info.data, k), set, tick)? {
                self.rows.truncate(start);
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn around(
        &mut self,
        info: &mut Info,
        k: usize,
        set: &Set,
        add_valid: bool,
        tick: &mut Tick<'_>,
    ) -> LimitResult<bool> {
        let snap = info.tab.snap();
        info.tab.select_facet(info.data.eq.rows() + k, tick)?;
        info.tab.detect_redundant(tick)?;
        if info.tab.empty {
            info.tab.rollback(snap, tick)?;
            return Ok(add_valid);
        }
        let start = self.rows.len();
        let redundant_cut = info
            .status
            .inequalities(Cut)
            .any(|l| info.tab.is_redundant(info.data.eq.rows() + l));
        let added = !redundant_cut
            && self.add_selected(info, &negated(info.data.ineq.row(k)), set, add_valid, tick)?;
        info.tab.rollback(snap, tick)?;
        if redundant_cut || (!added && !add_valid) {
            return Ok(false);
        }
        for l in (start..self.rows.len()).rev() {
            if status(&mut info.tab, &self.rows[l], tick)? != Valid {
                if !add_valid {
                    return Ok(false);
                }
                self.rows.remove(l);
            }
        }
        Ok(added)
    }
}

impl Pair<'_> {
    fn adjacent_equalities(&self, tick: &mut Tick<'_>) -> LimitResult<Change> {
        let mut halves = self
            .i
            .status
            .eq
            .iter()
            .enumerate()
            .filter(|&(_, s)| *s == AdjEq);
        let k = halves.next().expect("adjacent equality").0;
        let detect_equalities = halves.next().is_some();
        let set_i = self.i.underlying(self.ctx, tick)?;
        let set_j = self.j.underlying(self.ctx, tick)?;
        let mut wraps = Wraps::new(self, tick)?;
        let mut bound = eq_half(&self.i.data, k);
        bound[0] += &Int::one();
        wraps.rows.push(bound.clone());
        if !wraps.add_selected(self.j, &bound, &set_i, false, tick)? {
            return Ok(Change::None);
        }
        let bound = eq_half(&self.i.data, k ^ 1);
        wraps.rows.push(bound.clone());
        if !wraps.add_selected(self.i, &bound, &set_j, false, tick)? {
            return Ok(Change::None);
        }
        self.fuse(wraps.rows, detect_equalities, false, tick)
    }

    fn adjacent_extension(&mut self, tick: &mut Tick<'_>) -> LimitResult<Change> {
        let k = self
            .i
            .status
            .inequalities(AdjIneq)
            .next()
            .expect("adjacent inequality");
        let set_j = self.j.underlying(self.ctx, tick)?;
        let mut wraps = Wraps::new(self, tick)?;
        wraps.around(self.i, k, &set_j, true, tick)?;
        let tab = &mut self.i.tab;
        let snap = tab.snap();
        tab.extend_cons(1 + self.j.data.ineq.rows() + wraps.rows.len());
        tab.unrestrict(self.i.data.eq.rows() + k);
        let mut opposite = negated(self.i.data.ineq.row(k));
        opposite[0] -= &Int::one();
        tab.add_ineq(&opposite, tick)?;
        for k in self.j.status.inequalities(Valid) {
            tab.add_ineq(self.j.data.ineq.row(k), tick)?;
        }
        for row in &wraps.rows {
            tab.add_ineq(row, tick)?;
        }
        tab.detect_constants(tick)?;
        let included = contains(self.j, tab, tick)?;
        tab.rollback(snap, tick)?;
        if included {
            self.fuse(wraps.rows, false, false, tick)
        } else {
            Ok(Change::None)
        }
    }

    fn inequality_adjacent_to_equality(&mut self, tick: &mut Tick<'_>) -> LimitResult<Change> {
        let mut adjacent = self.i.status.inequalities(AdjEq);
        let k = adjacent.next().expect("adjacent inequality");
        let multiple = adjacent.next().is_some();
        drop(adjacent);
        if self.i.status.cuts() || self.i.status.ineq.contains(&AdjIneq) || multiple {
            return Ok(Change::None);
        }
        self.wrap_in_facet(k, false, tick)
    }

    fn adjacent_equality(&mut self, tick: &mut Tick<'_>) -> LimitResult<Change> {
        if self.i.status.eq.contains(&AdjIneq) {
            return Ok(Change::None);
        }
        let mut adjacent = self.i.status.inequalities(AdjEq);
        let k = adjacent.next().filter(|_| adjacent.next().is_none());
        drop(adjacent);
        let Some(k) = k else {
            return if self.i.status.all(|s| matches!(s, Valid | Redundant | Cut)) {
                self.wrap_in_set(tick)
            } else {
                Ok(Change::None)
            };
        };
        if self.i.status.eq.contains(&Cut)
            || self.i.status.ineq.contains(&AdjIneq)
            || self
                .j
                .status
                .ineq
                .iter()
                .any(|s| matches!(s, AdjEq | AdjIneq))
        {
            return Ok(Change::None);
        }
        let mut relax = vec![k];
        relax.extend(self.i.status.inequalities(Cut));
        let mut can_relax = true;
        for &l in &relax[1..] {
            let mut row = self.i.data.ineq.row(l).to_vec();
            row[0] += &Int::one();
            if status(&mut self.j.tab, &row, tick)? != Valid {
                can_relax = false;
                break;
            }
        }
        if can_relax {
            let change = self.relaxed_extension(&relax, tick)?;
            if !matches!(change, Change::None) {
                return Ok(change);
            }
        }
        self.wrap_in_facet(k, relax.len() > 1, tick)
    }

    fn wrap_in_facet(
        &mut self,
        k: usize,
        wrap_other_facet: bool,
        tick: &mut Tick<'_>,
    ) -> LimitResult<Change> {
        let mut wraps = Wraps::new(self, tick)?;
        let set_i = self.i.underlying(self.ctx, tick)?;
        let mut bound = self.i.data.ineq.row(k).to_vec();
        bound[0] += &Int::one();
        seq::normalize(&mut bound);
        wraps.rows.push(bound.clone());
        if !wraps.add_selected(self.j, &bound, &set_i, false, tick)? {
            return Ok(Change::None);
        }
        if wrap_other_facet {
            let set_j = self.j.underlying(self.ctx, tick)?;
            if !wraps.around(self.i, k, &set_j, false, tick)? {
                return Ok(Change::None);
            }
        }
        self.fuse(wraps.rows, false, false, tick)
    }

    fn wrap_in_set(&mut self, tick: &mut Tick<'_>) -> LimitResult<Change> {
        if [&*self.i, &*self.j]
            .iter()
            .any(|info| info.data.flags.get().contains(F::RATIONAL))
        {
            return Ok(Change::None);
        }
        let mut cuts = self.i.cut_rows();
        if cuts.is_empty() {
            return Ok(Change::None);
        }
        for row in &mut cuts {
            row[0] += &Int::one();
            if status(&mut self.j.tab, row, tick)? != Valid {
                return Ok(Change::None);
            }
        }
        let set = self.i.underlying(self.ctx, tick)?;
        let mut wraps = Wraps::new(self, tick)?;
        self.j.tab.extend_cons(1);
        let snap = self.j.tab.snap();
        for mut row in cuts {
            self.j.tab.tab_add_eq(&row, tick)?;
            self.j.tab.detect_redundant(tick)?;
            if self.j.tab.empty {
                row[0] -= &Int::one();
                wraps.rows.push(row);
            } else {
                wraps.rows.push(row.clone());
                if !wraps.add_selected(self.j, &row, &set, false, tick)? {
                    self.j.tab.rollback(snap, tick)?;
                    return Ok(Change::None);
                }
            }
            self.j.tab.rollback(snap, tick)?;
        }
        self.fuse(wraps.rows, false, true, tick)
    }

    fn relaxed_extension(&mut self, relaxed: &[usize], tick: &mut Tick<'_>) -> LimitResult<Change> {
        let eq = self.i.data.eq.rows();
        if relaxed.iter().any(|&k| self.i.tab.is_equality(eq + k)) {
            return Ok(Change::None);
        }
        let original = self.i.tab.snap();
        for &k in relaxed {
            self.i.tab.relax(eq + k, tick)?;
        }
        if relaxed.iter().any(|&k| self.i.tab.is_redundant(eq + k)) {
            self.i.tab.rollback(original, tick)?;
            return Ok(Change::None);
        }
        let extended = self.i.tab.snap();
        for &k in relaxed {
            self.i.tab.select_facet(eq + k, tick)?;
            tighten_on_relaxed_facet(self.i, relaxed, k, tick)?;
            if !contains(self.j, &mut self.i.tab, tick)? {
                self.i.tab.rollback(original, tick)?;
                return Ok(Change::None);
            }
            self.i.tab.rollback(extended, tick)?;
        }

        let mut data = self.i.data.clone();
        let simplify = differing_divs(&mut data, &self.j.data);
        for &k in relaxed {
            data.ineq.row_mut(k)[0] += &Int::one();
        }
        data.clear_flags(F::NO_REDUNDANT);
        data.set_flags(F::FINAL);
        *data.sample.get_mut() = None;
        let mut info = Info::new(data, self.i.tab.clone());
        info.simplify = self.i.simplify || simplify;
        info.modified = true;
        self.i.tab.rollback(original, tick)?;
        Ok(Change::Fuse(Box::new(info)))
    }
}

fn tighten_on_relaxed_facet(
    info: &mut Info,
    relaxed: &[usize],
    k: usize,
    tick: &mut Tick<'_>,
) -> LimitResult<()> {
    let mut equality = info.data.ineq.row(k).to_vec();
    equality[0] += &Int::one();
    let matrix = RawMat::from_packed(1, equality.len(), equality);
    let (transform, _) = equalities::variable_compression(&matrix, false, &mut *tick)?;
    if transform.columns() == 0 {
        return Ok(());
    }
    let affected: Vec<_> = (1..transform.rows())
        .map(|i| {
            let row = &transform.row(i)[1..];
            let Some(col) = seq::first_non_zero(row) else {
                return true;
            };
            row[col].abs() != 1
                || seq::any_non_zero(&row[col + 1..])
                || (1..transform.rows()).any(|j| i != j && !transform.row(j)[col + 1].is_zero())
        })
        .collect();
    for k in 0..info.data.ineq.rows() {
        tick()?;
        let row = info.data.ineq.row(k);
        if relaxed.contains(&k)
            || info.status.ineq[k] == Redundant
            || !row[1..]
                .iter()
                .zip(&affected)
                .any(|(v, affected)| *affected && !v.is_zero())
        {
            continue;
        }
        let mut compressed = vec![Int::zero(); transform.columns()];
        for (j, c) in row.iter().enumerate() {
            seq::addmul(&mut compressed, c, transform.row(j));
        }
        let gcd = seq::gcd(&compressed[1..]);
        if gcd > 1 {
            let remainder = &compressed[0] - &(&compressed[0].div_floor(&gcd) * &gcd);
            if !remainder.is_zero() {
                let mut tightened = row.to_vec();
                tightened[0] -= &remainder;
                info.tab.extend_cons(1);
                info.tab.add_ineq(&tightened, tick)?;
            }
        }
    }
    Ok(())
}

fn all_divs_known(data: &Data) -> bool {
    (0..data.div.rows()).all(|k| simplify::div_is_known(data, k))
}

fn shift_div(info: &mut Info, k: usize, shift: &Int, tick: &mut Tick<'_>) -> LimitResult<()> {
    simplify::shift_div(&mut info.data, k, 0, shift);
    let pos = info.data.eq.columns() - 1 - info.data.div.rows() + k;
    info.tab.shift_var(pos, shift, tick)
}

fn normalize_stride_div(info: &mut Info, k: usize, tick: &mut Tick<'_>) -> LimitResult<()> {
    let col = info.data.eq.columns() - info.data.div.rows() + k;
    for i in 0..info.data.eq.rows() {
        tick()?;
        let eq = info.data.eq.row(i);
        if eq[col].is_zero() || seq::any_non_zero(&eq[col + 1..]) {
            continue;
        }
        let div = info.data.div.row(k);
        let defining = div[0] == eq[col] && seq::is_neg(&div[2..=col], &eq[1..col]);
        let shift = eq[0].div_floor(&eq[col]);
        shift_div(info, k, &shift, tick)?;
        if defining {
            info.data.div.row_mut(k)[1] = Int::zero();
        }
        break;
    }
    Ok(())
}

fn affine_hull(data: &Data, tick: &mut Tick<'_>) -> LimitResult<Data> {
    let mut hull = data.clone();
    simplify::plain_affine_hull(&mut hull, &mut *tick)?;
    Ok(hull)
}

fn wrapped_space(space: &Space) -> Space {
    if space.is_map() {
        space.clone().wrap()
    } else {
        space.clone()
    }
}

fn harmonize_divs(
    left: &mut Info,
    right: &mut Info,
    space: &Space,
    tick: &mut Tick<'_>,
) -> LimitResult<()> {
    let n = left.data.div.rows();
    if n == 0 || n != right.data.div.rows() {
        return Ok(());
    }
    for k in 0..n {
        tick()?;
        let a = left.data.div.row(k);
        let b = right.data.div.row(k);
        if a[0] == b[0]
            && a[1] != b[1]
            && a[2..] == b[2..]
            && simplify::div_is_known(&left.data, k)
            && simplify::div_is_known(&right.data, k)
        {
            normalize_stride_div(left, k, tick)?;
            normalize_stride_div(right, k, tick)?;
        }
    }
    let hull_i = affine_hull(&left.data, tick)?;
    let hull_j = affine_hull(&right.data, tick)?;
    if compare_data(&hull_i, &hull_j).is_eq() {
        return Ok(());
    }
    let space = wrapped_space(space);
    let local_i = LocalSpace::from_parts(space.clone(), left.data.div.clone());
    let local_j = LocalSpace::from_parts(space, right.data.div.clone());
    for k in 0..n {
        tick()?;
        let a = left.data.div.row(k);
        let b = right.data.div.row(k);
        if a[0] != b[0] || a[1..] == b[1..] || !local_i.div_is_known(k) || !local_j.div_is_known(k)
        {
            continue;
        }
        let a = local_i.div(k).substitute_nonlocal_equalities(&hull_j.eq)?;
        let b = local_j.div(k).substitute_nonlocal_equalities(&hull_i.eq)?;
        let difference = b.sub(a);
        if let Some((den, num)) = difference.finite_parts()
            && !seq::any_non_zero(&num[1..])
            && !num[0].is_zero()
            && (&num[0] % den).is_zero()
        {
            shift_div(left, k, &num[0].div_exact(den), tick)?;
        }
    }
    Ok(())
}

fn copy_inequalities(
    tab: &mut Tab,
    data: &Data,
    first: usize,
    tick: &mut Tick<'_>,
) -> LimitResult<()> {
    for k in first..data.ineq.rows() {
        tick()?;
        tab.add_ineq(data.ineq.row(k), tick)?;
    }
    Ok(())
}

fn expand_tab(
    info: &Info,
    mut data: Data,
    exp: &[usize],
    statuses: &mut Option<Statuses>,
    tick: &mut Tick<'_>,
) -> LimitResult<Info> {
    let mut tab = info.tab.clone();
    let nonlocal = data.eq.columns() - 1 - data.div.rows();
    let inserted: Vec<_> = (0..data.div.rows())
        .filter(|k| exp.binary_search(k).is_err())
        .collect();
    tab.extend_cons(2 * inserted.len());
    for &k in &inserted {
        tick()?;
        tab.insert_var(nonlocal + k);
    }
    let snap = tab.snap();
    let old = info.data.ineq.rows();
    copy_inequalities(&mut tab, &data, old, tick)?;
    let constants: Vec<_> = inserted
        .iter()
        .map(|k| tab.is_constant(nonlocal + k, tick))
        .collect::<LimitResult<_>>()?;
    if constants.iter().any(Option::is_some) {
        tab.rollback(snap, tick)?;
        data.ineq.drop_rows(old, data.ineq.rows() - old);
        for (k, value) in inserted.into_iter().zip(constants) {
            tick()?;
            let first = data.ineq.rows();
            if let Some(value) = &value {
                let mut row = vec![Int::zero(); data.ineq.columns()];
                row[0] = value.clone();
                row[1 + nonlocal + k] = Int::from(-1);
                data.ineq.push(row.clone());
                data.ineq.push(negated(&row));
            } else {
                simplify::add_div_constraints(&mut data, k);
            }
            copy_inequalities(&mut tab, &data, first, tick)?;
            if value.is_some() {
                tab.select_facet(data.eq.rows() + first + 1, tick)?;
            }
        }
        *statuses = None;
        tab.make_equalities_explicit(&mut data, false, tick)?;
    } else if let Some(statuses) = statuses {
        for (k, status) in statuses.ineq.iter_mut().take(old).enumerate() {
            tick()?;
            if tab.is_redundant(data.eq.rows() + k) {
                *status = Redundant;
            }
        }
    }
    let mut result = Info::new(data, tab);
    result.simplify = info.simplify;
    result.modified = info.modified;
    Ok(result)
}

fn aligned_data(
    left: &Data,
    right: &Data,
    tick: &mut Tick<'_>,
) -> LimitResult<Option<(Data, Vec<usize>)>> {
    if !all_divs_known(left) {
        return Ok(None);
    }
    let (merged, exp, _) = crate::local_space::merge_divisions(&left.div, &right.div);
    if merged.rows() != right.div.rows() {
        return Ok(None);
    }
    let mut data = left.clone();
    simplify::expand_divs(&mut data, &merged, &exp, &mut *tick)?;
    simplify::mark_final(&data);
    Ok(Some((data, exp)))
}

fn aligned_status(
    data: &Data,
    tab: &mut Tab,
    tick: &mut Tick<'_>,
) -> LimitResult<Option<Statuses>> {
    let eq = equality_halves(data, tab, tick)?;
    if eq.contains(&Separate) {
        return Ok(None);
    }
    let ineq = inequalities(data, None, tab, tick)?;
    Ok((!ineq.contains(&Separate)).then_some(Statuses { eq, ineq }))
}

fn intersect_data(i: Data, j: Data, space: &Space, tick: &mut Tick<'_>) -> LimitResult<Data> {
    let a = RelationCore::from_data(space.clone(), i);
    let b = RelationCore::from_data(space.clone(), j);
    Ok(super::algebra::intersect(a, b, None, tick)?.data().clone())
}

fn common_hull(
    i: &Info,
    j: &Info,
    space: &Space,
    tick: &mut Tick<'_>,
) -> LimitResult<Option<Data>> {
    let left = affine_hull(&i.data, tick)?;
    let right = affine_hull(&j.data, tick)?;
    let common = intersect_data(right, left.clone(), space, tick)?;
    Ok(
        (!simplify::plain_is_empty(&common) && !compare_data(&left, &common).is_eq())
            .then_some(common),
    )
}

fn independent_divs(data: &Data) -> bool {
    let start = data.div.columns() - data.div.rows();
    all_divs_known(data)
        && (0..data.div.rows()).all(|k| !seq::any_non_zero(&data.div.row(k)[start..]))
}

impl Pair<'_> {
    fn align_divisions(&mut self, tick: &mut Tick<'_>) -> LimitResult<Change> {
        let Some((data, exp)) = aligned_data(&self.i.data, &self.j.data, tick)? else {
            return Ok(Change::None);
        };
        let Some(statuses) = aligned_status(&data, &mut self.j.tab, tick)? else {
            return Ok(Change::None);
        };
        if statuses.all(|s| s == Valid) {
            return Ok(Change::DropSecond);
        }
        if !all_divs_known(&self.j.data) {
            return Ok(Change::None);
        }
        let mut statuses = Some(statuses);
        // Keep the unexpanded tableau for a later pair if this attempt fails.
        let mut expanded = expand_tab(self.i, data, &exp, &mut statuses, tick)?;
        Pair {
            i: &mut expanded,
            j: self.j,
            reversed: self.reversed,
            ctx: self.ctx,
        }
        .local(statuses, tick)
    }

    fn subset_with_equalities(
        &mut self,
        space: &Space,
        tick: &mut Tick<'_>,
    ) -> LimitResult<Change> {
        if self.j.data.eq.rows() == 0 || self.i.data.div.rows() == 0 {
            return Ok(Change::None);
        }
        let Some(hull) = common_hull(self.i, self.j, space, tick)? else {
            return Ok(Change::None);
        };
        let input = intersect_data(self.i.data.clone(), hull, space, tick)?;
        if input.div.rows() <= self.j.data.div.rows()
            && let Some((expanded, _)) = aligned_data(&input, &self.j.data, tick)?
            && aligned_status(&expanded, &mut self.j.tab, tick)?
                .is_some_and(|s| s.all(|s| s == Valid))
        {
            return Ok(Change::DropSecond);
        }
        Ok(Change::None)
    }

    fn substitute_divisions(&mut self, space: &Space, tick: &mut Tick<'_>) -> LimitResult<Change> {
        let n = self.i.data.div.rows();
        let m = self.j.data.div.rows();
        if n <= m || self.j.data.eq.rows() == 0 {
            return Ok(Change::None);
        }
        let Some(hull) = common_hull(self.i, self.j, space, tick)? else {
            return Ok(Change::None);
        };
        let local = LocalSpace::from_parts(wrapped_space(space), self.i.data.div.clone());
        let width = 1 + local.space().total_dim();
        let mut matched = 0;
        let mut substitutions = Vec::with_capacity(n);
        for k in 0..n {
            tick()?;
            if matched < m
                && self.i.data.div.row(k)[..=width] == self.j.data.div.row(matched)[..=width]
            {
                matched += 1;
                substitutions.push(None);
                continue;
            }
            if n - k <= m - matched {
                return Ok(Change::None);
            }
            let aff = local
                .div(k)
                .substitute_nonlocal_equalities(&hull.eq)?
                .floor();
            if aff.local_space().n_div() != 0 {
                return Ok(Change::None);
            }
            substitutions.push(Some(aff));
        }

        // The inserted coordinates are existentially quantified in the basic
        // map. The temporary tableau enforces the substitution equalities.
        let mut data = self.j.data.clone();
        let mut tab = self.j.tab.clone();
        tab.extend_cons(2 * (n - m));
        for (k, aff) in substitutions.iter().enumerate() {
            tick()?;
            if aff.is_some() {
                tab.insert_var(width - 1 + k);
                let end = data.alloc_div();
                for j in (k..end).rev() {
                    simplify::swap_div(&mut data, j, j + 1);
                }
            }
        }
        for (k, aff) in substitutions.into_iter().enumerate() {
            tick()?;
            if let Some(aff) = aff {
                let (den, coeffs) = aff.finite_parts().expect("finite division expression");
                let mut row = vec![Int::zero(); width + n];
                row[..width].clone_from_slice(coeffs);
                row[width + k] = -den;
                tab.tab_add_eq(&row, tick)?;
            }
        }
        let mut expanded = Info::new(data, tab);
        expanded.modified = self.j.modified;
        expanded.simplify = self.j.simplify;
        Pair {
            i: self.i,
            j: &mut expanded,
            reversed: self.reversed,
            ctx: self.ctx,
        }
        .local(None, tick)
    }

    fn coalesce(&mut self, space: &Space, tick: &mut Tick<'_>) -> LimitResult<Change> {
        harmonize_divs(self.i, self.j, space, tick)?;
        let n = self.i.data.div.rows();
        let m = self.j.data.div.rows();
        if n == m {
            if self.i.data.div == self.j.data.div && all_divs_known(&self.i.data) {
                return self.local(None, tick);
            }
            if !self.ctx.coalesce_preserve_locals() {
                let change = self.local(None, tick)?;
                if !matches!(change, Change::None) {
                    return Ok(change);
                }
            }
        }

        let change = match n.cmp(&m) {
            std::cmp::Ordering::Less => self.align_divisions(tick)?,
            std::cmp::Ordering::Greater => self.reverse().align_divisions(tick)?.invert(),
            std::cmp::Ordering::Equal => Change::None,
        };
        if !matches!(change, Change::None) {
            return Ok(change);
        }
        let change = self.subset_with_equalities(space, tick)?;
        if !matches!(change, Change::None) {
            return Ok(change);
        }
        let change = self.reverse().subset_with_equalities(space, tick)?.invert();
        if !matches!(change, Change::None) {
            return Ok(change);
        }
        if independent_divs(&self.i.data) && independent_divs(&self.j.data) {
            match n.cmp(&m) {
                std::cmp::Ordering::Greater => return self.substitute_divisions(space, tick),
                std::cmp::Ordering::Less => {
                    return Ok(self.reverse().substitute_divisions(space, tick)?.invert());
                }
                std::cmp::Ordering::Equal => (),
            }
        }
        Ok(Change::None)
    }
}

fn compare_data(a: &Data, b: &Data) -> std::cmp::Ordering {
    let rows_cmp = |a: &DenseRows, b: &DenseRows| {
        (0..a.rows())
            .map(|k| seq::cmp(a.row(k), b.row(k)))
            .find(|ord| !ord.is_eq())
            .unwrap_or(std::cmp::Ordering::Equal)
    };
    b.flags
        .get()
        .contains(F::RATIONAL)
        .cmp(&a.flags.get().contains(F::RATIONAL))
        .then_with(|| a.eq.rows().cmp(&b.eq.rows()))
        .then_with(|| a.ineq.rows().cmp(&b.ineq.rows()))
        .then_with(|| a.div.rows().cmp(&b.div.rows()))
        .then_with(|| rows_cmp(&a.eq, &b.eq))
        .then_with(|| rows_cmp(&a.ineq, &b.ineq))
        .then_with(|| {
            (0..a.div.rows())
                .map(|k| {
                    let left = a.div.row(k);
                    let right = b.div.row(k);
                    match (left[0].is_zero(), right[0].is_zero()) {
                        (false, false) => seq::cmp(left, right),
                        (left, right) => left.cmp(&right),
                    }
                })
                .find(|order| !order.is_eq())
                .unwrap_or(std::cmp::Ordering::Equal)
        })
}

fn hull_hash(data: &Data, tick: &mut Tick<'_>) -> LimitResult<u64> {
    use std::hash::{DefaultHasher, Hash, Hasher};
    let mut hull = affine_hull(data, tick)?;
    let offset = hull.eq.columns() - hull.div.rows();
    let width = hull.eq.columns();
    simplify::drop_constraints_involving(&mut hull, offset..width);
    simplify::gauss(&mut hull, &mut *tick)?;
    simplify::finalize(&mut hull, &mut *tick)?;
    simplify::sort_constraints(&mut hull);
    let mut hash = DefaultHasher::new();
    for k in 0..hull.eq.rows() {
        tick()?;
        hull.eq.row(k).hash(&mut hash);
    }
    Ok(hash.finish())
}

fn coalesce_range(
    infos: &mut [Option<Info>],
    space: &Space,
    first: std::ops::Range<usize>,
    second: std::ops::Range<usize>,
    tick: &mut Tick<'_>,
) -> LimitResult<()> {
    for i in first.rev() {
        let mut j = (i + 1).max(second.start);
        while j < second.end && infos[i].is_some() {
            tick()?;
            let (left, right) = infos.split_at_mut(j);
            if let (Some(a), Some(b)) = (&mut left[i], &mut right[0]) {
                let mut pair = Pair {
                    i: a,
                    j: b,
                    reversed: false,
                    ctx: space.ctx(),
                };
                match pair.coalesce(space, tick)? {
                    Change::None => (),
                    Change::DropSecond => right[0] = None,
                    Change::DropFirst => {
                        left[i] = None;
                        break;
                    }
                    Change::Fuse(fused) => {
                        left[i] = Some(*fused);
                        right[0] = None;
                        j = i + 1;
                        continue;
                    }
                }
            }
            j += 1;
        }
    }
    Ok(())
}

impl Map {
    /// Coalesce disjuncts that can be represented as one basic relation.
    ///
    /// # Errors
    ///
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    #[track_caller]
    pub fn coalesce(self) -> LimitResult<Self> {
        let space = self.space().clone();
        let tick = &mut || space.ctx().check_tick();
        tick()?;
        let mut result = UnionCore::empty(space.clone());
        result.disjuncts.reserve(self.core.disjuncts.len());
        for part in &self.core.disjuncts {
            tick()?;
            result
                .disjuncts
                .push(RelationCore::from_data(space.clone(), part.data().clone()));
        }
        for k in (0..result.disjuncts.len()).rev() {
            tick()?;
            if RelationCore::semantic_is_empty(&result.disjuncts[k], tick)? {
                result.disjuncts.swap_remove(k);
            }
        }
        if result.disjuncts.len() > 1 && !self.core.is_normalized_and_disjoint() {
            for part in &mut result.disjuncts {
                tick()?;
                let mut data = part.data().clone();
                simplify::sort_constraints(&mut data);
                *part = RelationCore::from_data(space.clone(), data);
            }
            result
                .disjuncts
                .sort_by(|a, b| compare_data(a.data(), b.data()));
            result
                .disjuncts
                .dedup_by(|a, b| compare_data(a.data(), b.data()).is_eq());
        }
        let n = result.disjuncts.len();
        if n > 1 {
            let mut info = Vec::with_capacity(n);
            let mut hashes = Vec::with_capacity(n);
            for part in &result.disjuncts {
                tick()?;
                let mut data = part.data().clone();
                simplify::sort_divs(&mut data, &mut *tick)?;
                // Sorting visits each disjunct through a finalized basic map copy.
                simplify::mark_final(&data);
                simplify::reduce_coefficients(&mut data, &mut *tick)?;
                let mut tab = Tab::from_basic_map(&data, false, tick)?;
                if !data.flags.get().contains(F::NO_IMPLICIT) {
                    tab.detect_implicit_equalities(tick)?;
                }
                let shared = data.flags.get().contains(F::FINAL);
                tab.make_equalities_explicit(&mut data, shared, tick)?;
                if !data.flags.get().contains(F::NO_REDUNDANT) {
                    tab.detect_redundant(tick)?;
                }
                hashes.push(hull_hash(&data, tick)?);
                info.push((!tab.empty).then_some(Info::new(data, tab)));
            }

            let mut end = n;
            while end > 0 {
                let mut start = end - 1;
                while start > 0 && hashes[start - 1] == hashes[start] {
                    tick()?;
                    start -= 1;
                }
                coalesce_range(&mut info, &space, start..end, start..end, tick)?;
                coalesce_range(&mut info, &space, start..end, end..n, tick)?;
                end = start;
            }

            for (k, entry) in info.into_iter().enumerate().rev() {
                tick()?;
                if let Some(Info {
                    mut data,
                    tab,
                    simplify,
                    modified,
                    ..
                }) = entry
                {
                    tab.update_basic_map(&mut data, tick)?;
                    simplify::gauss(&mut data, &mut *tick)?;
                    if simplify {
                        simplify::simplify(&mut data, &mut *tick)?;
                    }
                    simplify::finalize(&mut data, &mut *tick)?;
                    if !modified {
                        data.set_flags(F::NO_IMPLICIT | F::NO_REDUNDANT);
                    }
                    result.disjuncts[k] = RelationCore::from_data(space.clone(), data);
                } else {
                    result.disjuncts.swap_remove(k);
                }
            }
        }
        result.invalidate_after_disjunct_change();
        if self.core.is_disjoint() {
            result.mark_disjoint();
        }
        Ok(Self::from_core(crate::cow::new(result)))
    }
}

impl Set {
    /// Coalesce disjuncts that can be represented as one basic set.
    ///
    /// # Errors
    ///
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    #[track_caller]
    pub fn coalesce(self) -> LimitResult<Self> {
        self.into_map().coalesce().map(Map::into_set)
    }
}
