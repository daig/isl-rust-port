use crate::aff::{Aff, tuples_match};
use crate::logic::{AtomKind, Conjunction, Formula, LinearAtom};
use crate::space::normalize_range;
use crate::storage::{CoeffCategory, DenseRows, Int, IntMat, IntVec, realign_values};
use crate::{
    CompatibilityError, CompatibilityKind, Constraint, ConstraintKind, Context, Id, IntoVal,
    LocalSpace, LocalSpaceDim, MapDim, MapSpace, MultiAff, MultiVal, SetDim, SetSpace, Space,
    SpaceDim, SpaceTuple, Val,
};
use core::cell::{Cell, RefCell};
use core::fmt;
use core::ops::RangeBounds;
use rug::Integer;
use std::rc::Rc;

const FLAG_RATIONAL: u8 = 1 << 0;
const FLAG_EXPLICIT_EMPTY: u8 = 1 << 1;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum TruthState {
    Unknown,
    KnownFalse,
    KnownTrue,
}

#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "memo payload producers are excluded algorithms; tests inject states to verify COW invalidation"
    )
)]
#[derive(Clone, Debug)]
enum Memo<T> {
    NotComputed,
    Absent,
    Present(T),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct RelationFacts {
    empty: TruthState,
    finalized: TruthState,
    sorted: TruthState,
    normalized_divisions: TruthState,
    implicit_equalities: TruthState,
    redundancies_removed: TruthState,
    all_equalities: TruthState,
    reduced_coefficients: TruthState,
}

impl RelationFacts {
    fn constructed(local_space: &LocalSpace<'_>) -> Self {
        let has_no_local_divisions = local_space.n_div() == 0;
        Self {
            empty: TruthState::KnownFalse,
            finalized: TruthState::KnownTrue,
            sorted: TruthState::Unknown,
            normalized_divisions: if has_no_local_divisions {
                TruthState::KnownTrue
            } else {
                TruthState::Unknown
            },
            implicit_equalities: if has_no_local_divisions {
                TruthState::KnownTrue
            } else {
                TruthState::Unknown
            },
            redundancies_removed: TruthState::Unknown,
            all_equalities: if has_no_local_divisions {
                TruthState::KnownTrue
            } else {
                TruthState::Unknown
            },
            reduced_coefficients: TruthState::Unknown,
        }
    }
}

#[derive(Clone, Debug)]
struct RelationMemo<'id> {
    feasibility_sample: RefCell<Memo<IntVec<'id>>>,
}

impl RelationMemo<'_> {
    fn not_computed() -> Self {
        Self {
            feasibility_sample: RefCell::new(Memo::NotComputed),
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum RelationChange {
    ConstraintInserted,
    NumericDomainWidened,
    NumericDomainNarrowed,
    CoordinateLayoutChanged,
    ParametersRealigned,
}

#[derive(Clone, Debug)]
struct RelationCore<'id> {
    local_space: LocalSpace<'id>,
    equalities: DenseRows,
    inequalities: DenseRows,
    semantic_flags: u8,
    facts: Cell<RelationFacts>,
    memo: RelationMemo<'id>,
}

impl<'id> RelationCore<'id> {
    fn universe(local_space: LocalSpace<'id>) -> Self {
        let columns = local_space.layout().constraint_width();
        let facts = RelationFacts::constructed(&local_space);
        let mut inequalities = DenseRows::empty(columns);
        for row in local_space.known_division_constraints() {
            inequalities.push(row);
        }
        Self {
            local_space,
            equalities: DenseRows::empty(columns),
            inequalities,
            semantic_flags: 0,
            facts: Cell::new(facts),
            memo: RelationMemo::not_computed(),
        }
    }

    fn empty(local_space: LocalSpace<'id>) -> Self {
        let mut result = Self::universe(LocalSpace::from(local_space.space().clone()));
        result.semantic_flags |= FLAG_EXPLICIT_EMPTY;
        result.equalities = DenseRows::empty(result.local_space.layout().constraint_width());
        let mut contradiction = vec![Int::zero(); result.equalities.columns()];
        contradiction[0] = Int::one();
        result.equalities.push(contradiction);
        result.inequalities = DenseRows::empty(result.equalities.columns());
        let mut facts = result.facts.get();
        facts.empty = TruthState::KnownTrue;
        result.facts.set(facts);
        *result.memo.feasibility_sample.borrow_mut() = Memo::Absent;
        result
    }

    fn plain_is_equal(&self, other: &Self) -> bool {
        self.local_space
            .basic_relation_plain_is_equal(&other.local_space)
            && self.equalities == other.equalities
            && self.inequalities == other.inequalities
            && self.semantic_flags == other.semantic_flags
    }

    fn is_plainly_disjoint(&self, other: &Self) -> bool {
        if self.is_explicit_empty() || other.is_explicit_empty() {
            return true;
        }
        if !self.local_space.plain_is_equal(&other.local_space) {
            return false;
        }
        (0..self.equalities.rows()).any(|left_row| {
            let left = self.equalities.row(left_row);
            (0..other.equalities.rows()).any(|right_row| {
                let right = other.equalities.row(right_row);
                left[1..] == right[1..] && left[0] != right[0]
            })
        })
    }

    fn is_rational(&self) -> bool {
        self.semantic_flags & FLAG_RATIONAL != 0
    }

    fn is_explicit_empty(&self) -> bool {
        self.semantic_flags & FLAG_EXPLICIT_EMPTY != 0
    }

    fn set_rational(&mut self, rational: bool) {
        let was_rational = self.is_rational();
        if was_rational == rational {
            return;
        }
        if rational {
            self.semantic_flags |= FLAG_RATIONAL;
            if self.local_space.n_div() != 0 {
                drop_redundant_relation_divs(self);
            }
            self.invalidate(RelationChange::NumericDomainWidened);
        } else {
            self.semantic_flags &= !FLAG_RATIONAL;
            self.invalidate(RelationChange::NumericDomainNarrowed);
        }
    }

    fn invalidate(&self, change: RelationChange) {
        let mut facts = self.facts.get();
        let mut sample = self.memo.feasibility_sample.borrow_mut();
        match change {
            RelationChange::ConstraintInserted => {
                if facts.empty != TruthState::KnownTrue {
                    facts.empty = TruthState::Unknown;
                }
                facts.sorted = TruthState::Unknown;
                facts.normalized_divisions = TruthState::Unknown;
                facts.implicit_equalities = TruthState::Unknown;
                facts.redundancies_removed = TruthState::Unknown;
                facts.all_equalities = TruthState::Unknown;
                facts.reduced_coefficients = TruthState::Unknown;
                if matches!(*sample, Memo::Present(_)) {
                    *sample = Memo::NotComputed;
                }
            }
            RelationChange::NumericDomainWidened => {
                if !self.is_explicit_empty() && facts.empty == TruthState::KnownTrue {
                    facts.empty = TruthState::Unknown;
                }
                facts.implicit_equalities = TruthState::Unknown;
                facts.redundancies_removed = TruthState::Unknown;
                facts.all_equalities = TruthState::Unknown;
                facts.reduced_coefficients = TruthState::Unknown;
                if matches!(*sample, Memo::Absent) {
                    *sample = Memo::NotComputed;
                }
            }
            RelationChange::NumericDomainNarrowed => {
                if facts.empty == TruthState::KnownFalse {
                    facts.empty = TruthState::Unknown;
                }
                facts.implicit_equalities = TruthState::Unknown;
                facts.redundancies_removed = TruthState::Unknown;
                facts.all_equalities = TruthState::Unknown;
                facts.reduced_coefficients = TruthState::Unknown;
                if matches!(*sample, Memo::Present(_)) {
                    *sample = Memo::NotComputed;
                }
            }
            RelationChange::CoordinateLayoutChanged => {
                facts.sorted = TruthState::Unknown;
                facts.normalized_divisions = TruthState::Unknown;
                facts.implicit_equalities = TruthState::Unknown;
                facts.redundancies_removed = TruthState::Unknown;
                facts.all_equalities = TruthState::Unknown;
                facts.reduced_coefficients = TruthState::Unknown;
                if matches!(*sample, Memo::Present(_)) {
                    *sample = Memo::NotComputed;
                }
            }
            RelationChange::ParametersRealigned => {
                facts.sorted = TruthState::Unknown;
                facts.normalized_divisions = TruthState::Unknown;
                if matches!(*sample, Memo::Present(_)) {
                    *sample = Memo::NotComputed;
                }
            }
        }
        self.facts.set(facts);
    }

    fn add_constraint(&mut self, constraint: Constraint<'id>) {
        let (local_space, kind, coefficients) = constraint.into_parts();
        assert!(
            self.local_space.plain_is_equal(&local_space),
            "constraint has a different local space"
        );
        if self.is_explicit_empty() {
            return;
        }
        match kind {
            ConstraintKind::Equality => self.equalities.push(coefficients),
            ConstraintKind::Inequality => self.inequalities.push(coefficients),
        }
        self.invalidate(RelationChange::ConstraintInserted);
        self.normalize_and_remove_redundancies(true);
        eliminate_unit_local_equalities(self);
        simplify_known_unit_divisions(self);
        drop_redundant_relation_divs(self);
    }

    fn constraints(&self) -> Vec<Constraint<'id>> {
        let mut result = Vec::with_capacity(self.equalities.rows() + self.inequalities.rows());
        for row in 0..self.equalities.rows() {
            result.push(Constraint::equality(
                self.local_space.clone(),
                IntVec::from_ints(self.local_space.ctx(), self.equalities.row(row).to_vec()),
            ));
        }
        for row in 0..self.inequalities.rows() {
            result.push(Constraint::inequality(
                self.local_space.clone(),
                IntVec::from_ints(self.local_space.ctx(), self.inequalities.row(row).to_vec()),
            ));
        }
        result
    }

    fn insert_dims(&mut self, dimension: SpaceDim, position: usize, count: usize) {
        if count == 0 {
            self.local_space.insert_dims_mut(dimension, position, count);
            return;
        }
        let column = relation_column(&self.local_space, dimension, position);
        self.local_space.insert_dims_mut(dimension, position, count);
        self.equalities.insert_columns(column, count);
        self.inequalities.insert_columns(column, count);
        self.invalidate(RelationChange::CoordinateLayoutChanged);
    }

    fn drop_dims(&mut self, dimension: SpaceDim, position: usize, count: usize) {
        if count == 0 {
            self.local_space.drop_dims_mut(dimension, position, count);
            return;
        }
        let column = relation_column(&self.local_space, dimension, position);
        self.local_space.drop_dims_mut(dimension, position, count);
        self.equalities.drop_columns(column, count);
        self.inequalities.drop_columns(column, count);
        self.invalidate(RelationChange::CoordinateLayoutChanged);
    }

    fn drop_local_divs(&mut self, position: usize, count: usize) {
        if count == 0 {
            self.local_space.drop_local_divs_mut(position, count);
            return;
        }
        let column = self
            .local_space
            .layout()
            .range(CoeffCategory::Local, 1)
            .start
            + position;
        self.local_space.drop_local_divs_mut(position, count);
        self.equalities.drop_columns(column, count);
        self.inequalities.drop_columns(column, count);
        self.invalidate(RelationChange::CoordinateLayoutChanged);
    }

    fn move_dims(
        &mut self,
        destination: SpaceDim,
        destination_position: usize,
        source: SpaceDim,
        source_position: usize,
        count: usize,
    ) {
        if relation_move_is_identity(
            self.local_space.space(),
            destination,
            destination_position,
            source,
            source_position,
            count,
        ) {
            return;
        }
        if count == 0 {
            self.local_space.move_dims_mut(
                destination,
                destination_position,
                source,
                source_position,
                count,
            );
            return;
        }
        let source_column = relation_column(&self.local_space, source, source_position);
        let destination_column =
            relation_column(&self.local_space, destination, destination_position);
        self.local_space.move_dims_mut(
            destination,
            destination_position,
            source,
            source_position,
            count,
        );
        self.equalities
            .move_columns(destination_column, source_column, count);
        self.inequalities
            .move_columns(destination_column, source_column, count);
        self.invalidate(RelationChange::CoordinateLayoutChanged);
    }
    fn align_params_to_mut(&mut self, model: &Space<'id>) {
        let source_params = self.local_space.space().n_param();
        let reordering = self.local_space.align_params_to_mut(model);
        self.equalities.realign_columns(
            1,
            source_params,
            reordering.destination_len,
            &reordering.positions,
        );
        self.inequalities.realign_columns(
            1,
            source_params,
            reordering.destination_len,
            &reordering.positions,
        );
        self.invalidate(RelationChange::ParametersRealigned);
    }

    fn reverse_map(&mut self) {
        let n_domain = self
            .local_space
            .space()
            .dim(SpaceDim::In)
            .expect("map domain dimensions");
        let n_range = self
            .local_space
            .space()
            .dim(SpaceDim::Out)
            .expect("map range dimensions");
        let start = 1 + self.local_space.space().n_param();
        self.equalities
            .move_columns(start + n_domain + n_range, start, n_domain);
        self.inequalities
            .move_columns(start + n_domain + n_range, start, n_domain);
        self.local_space = self.local_space.clone().reverse_map();
        self.invalidate(RelationChange::CoordinateLayoutChanged);
    }

    fn normalize_and_remove_redundancies(&mut self, detect_equalities: bool) {
        let columns = self.local_space.layout().constraint_width();
        let (equalities, inequalities, mut empty) = canonicalize_relation_rows(
            &self.equalities,
            &self.inequalities,
            columns,
            detect_equalities,
            self.is_rational(),
        );
        self.equalities = equalities;
        self.inequalities = inequalities;

        if !empty {
            let mut stable = false;
            for _ in 0..=columns {
                let previous_equalities = self.equalities.clone();
                gaussian_eliminate_relation_equalities(self);
                let (equalities, inequalities, became_empty) = canonicalize_relation_rows(
                    &self.equalities,
                    &self.inequalities,
                    columns,
                    detect_equalities,
                    self.is_rational(),
                );
                self.equalities = equalities;
                self.inequalities = inequalities;
                empty = became_empty;
                if empty || self.equalities == previous_equalities {
                    stable = true;
                    break;
                }
            }
            debug_assert!(stable, "relation equality elimination did not converge");
        }

        if empty {
            let division_count = self.local_space.n_div();
            if division_count != 0 {
                self.drop_local_divs(0, division_count);
            }
            let canonical_columns = self.local_space.layout().constraint_width();
            self.equalities = DenseRows::empty(canonical_columns);
            self.inequalities = DenseRows::empty(canonical_columns);
            let mut contradiction = vec![Int::zero(); canonical_columns];
            contradiction[0] = Int::one();
            self.equalities.push(contradiction);
            self.semantic_flags |= FLAG_EXPLICIT_EMPTY;
            let mut facts = self.facts.get();
            facts.empty = TruthState::KnownTrue;
            facts.finalized = TruthState::KnownTrue;
            facts.sorted = TruthState::KnownTrue;
            facts.normalized_divisions = TruthState::KnownTrue;
            facts.implicit_equalities = TruthState::KnownTrue;
            facts.redundancies_removed = TruthState::KnownTrue;
            facts.all_equalities = TruthState::KnownTrue;
            facts.reduced_coefficients = TruthState::KnownTrue;
            self.facts.set(facts);
            *self.memo.feasibility_sample.borrow_mut() = Memo::Absent;
        } else {
            let mut facts = self.facts.get();
            facts.finalized = TruthState::KnownTrue;
            if self.inequalities.rows() == 0 {
                facts.implicit_equalities = TruthState::KnownTrue;
                facts.all_equalities = TruthState::KnownTrue;
            }
            self.facts.set(facts);
            self.memo
                .feasibility_sample
                .borrow_mut()
                .clone_from(&Memo::NotComputed);
        }
    }
    fn canonicalize_semantic_empty(&mut self) -> bool {
        if self.is_explicit_empty() || !relation_is_empty(self) {
            return self.is_explicit_empty();
        }
        let rational = self.is_rational();
        let mut empty = RelationCore::empty(self.local_space.clone());
        empty.set_rational(rational);
        *self = empty;
        true
    }

    fn detect_implicit_equalities(&mut self) {
        self.normalize_and_remove_redundancies(true);
        if self.canonicalize_semantic_empty() || self.is_explicit_empty() {
            return;
        }
        let mut position = 0;
        while position < self.inequalities.rows() {
            if relation_inequality_is_implicit_equality(self, position) {
                let row = self.inequalities.row(position).to_vec();
                self.inequalities.drop_rows(position, 1);
                let (row, impossible) = normalize_relation_row(&row, true, self.is_rational());
                debug_assert!(
                    !impossible,
                    "implicit inequality must form a feasible equality"
                );
                self.equalities.push(row);
            } else {
                position += 1;
            }
        }
        self.normalize_and_remove_redundancies(true);
        self.canonicalize_semantic_empty();
        if !self.is_explicit_empty() {
            let mut facts = self.facts.get();
            facts.implicit_equalities = TruthState::KnownTrue;
            facts.all_equalities = TruthState::KnownTrue;
            self.facts.set(facts);
        }
    }

    fn detect_tableau_implicit_equalities(&mut self) {
        loop {
            let implicit = (0..self.inequalities.rows())
                .rev()
                .find(|position| {
                    relation_inequality_is_tableau_equality(self, *position)
                });
            let Some(position) = implicit else {
                break;
            };
            let row = swap_remove_relation_row(&mut self.inequalities, position);
            let (row, impossible) = normalize_relation_row(&row, true, self.is_rational());
            debug_assert!(
                !impossible,
                "implicit inequality must form a feasible equality"
            );
            self.equalities.push(row);
            self.normalize_and_remove_redundancies(true);
            if self.canonicalize_semantic_empty() || self.is_explicit_empty() {
                return;
            }
        }
        let mut facts = self.facts.get();
        facts.implicit_equalities = TruthState::KnownTrue;
        facts.all_equalities = TruthState::KnownTrue;
        self.facts.set(facts);
    }

    fn remove_semantic_redundancies(&mut self, detect_equalities: bool) {
        self.remove_semantic_redundancies_impl(detect_equalities, true);
    }


    fn remove_semantic_redundancies_impl(
        &mut self,
        detect_equalities: bool,
        sort_constraints: bool,
    ) {
        self.normalize_and_remove_redundancies(detect_equalities);
        self.canonicalize_semantic_empty();
        if self.is_explicit_empty() {
            return;
        }

        if sort_constraints {
            sort_relation_inequalities_like_c(self);
        }
        if detect_equalities {
            self.detect_tableau_implicit_equalities();
            if self.is_explicit_empty() {
                return;
            }
        }

        let mut equality = self.equalities.rows();
        while equality != 0 {
            equality -= 1;
            if relation_row_is_implied_without(self, true, equality, false) {
                swap_remove_relation_row(&mut self.equalities, equality);
            }
        }
        let mut inequality = self.inequalities.rows();
        while inequality != 0 {
            inequality -= 1;
            if relation_row_is_implied_without(self, false, inequality, false) {
                swap_remove_relation_row(&mut self.inequalities, inequality);
            }
        }
        self.normalize_and_remove_redundancies(detect_equalities);
        self.canonicalize_semantic_empty();
        if !self.is_explicit_empty() {
            let mut facts = self.facts.get();
            facts.redundancies_removed = TruthState::KnownTrue;
            if detect_equalities {
                facts.implicit_equalities = TruthState::KnownTrue;
                facts.all_equalities = TruthState::KnownTrue;
            }
            self.facts.set(facts);
        }
    }
}

fn swap_remove_relation_row(rows: &mut DenseRows, position: usize) -> Vec<Int> {
    let last = rows
        .rows()
        .checked_sub(1)
        .expect("cannot remove a row from an empty matrix");
    assert!(position <= last, "relation row position out of bounds");
    let removed = rows.row(position).to_vec();
    if position != last {
        rows.swap_rows_in_place(position, last);
    }
    rows.drop_rows(last, 1);
    removed
}

fn remove_dominated_parallel_inequalities(rows: &mut Vec<Vec<Int>>) {
    let mut consumed = vec![false; rows.len()];
    for left in 0..rows.len() {
        if consumed[left] {
            continue;
        }
        for right in (left + 1)..rows.len() {
            if consumed[right]
                || rows[left][1..] != rows[right][1..]
            {
                continue;
            }
            if rows[left][0].0 <= rows[right][0].0 {
                consumed[right] = true;
            } else {
                consumed[left] = true;
                break;
            }
        }
    }
    *rows = core::mem::take(rows)
        .into_iter()
        .enumerate()
        .filter_map(|(position, row)| (!consumed[position]).then_some(row))
        .collect();
}

fn canonicalize_relation_rows(
    equalities: &DenseRows,
    inequalities: &DenseRows,
    columns: usize,
    detect_equalities: bool,
    rational: bool,
) -> (DenseRows, DenseRows, bool) {
    let mut equality_rows = Vec::new();
    let mut inequality_rows = Vec::new();
    let mut empty = false;

    for row in 0..equalities.rows() {
        let (row, impossible) = normalize_relation_row(equalities.row(row), true, rational);
        if impossible {
            empty = true;
            continue;
        }
        if row[1..].iter().all(Int::is_zero) {
            if !row[0].is_zero() {
                empty = true;
            }
            continue;
        }
        if !equality_rows.contains(&row) {
            equality_rows.push(row);
        }
    }
    for row in 0..inequalities.rows() {
        let (row, impossible) = normalize_relation_row(inequalities.row(row), false, rational);
        debug_assert!(
            !impossible,
            "inequality normalization cannot be contradictory"
        );
        if row[1..].iter().all(Int::is_zero) {
            if row[0].0 < 0 {
                empty = true;
            }
            continue;
        }
        if !inequality_rows.contains(&row) {
            inequality_rows.push(row);
        }
    }

    remove_dominated_parallel_inequalities(&mut inequality_rows);
    for left in 0..inequality_rows.len() {
        for right in (left + 1)..inequality_rows.len() {
            let opposite_normals = inequality_rows[left][1..]
                .iter()
                .zip(&inequality_rows[right][1..])
                .all(|(left, right)| left.0 == -right.0.clone());
            if opposite_normals
                && Integer::from(
                    &inequality_rows[left][0].0
                        + &inequality_rows[right][0].0,
                ) < 0
            {
                empty = true;
            }
        }
    }


    if detect_equalities {
        let mut consumed = vec![false; inequality_rows.len()];
        for left in 0..inequality_rows.len() {
            if consumed[left] {
                continue;
            }
            if let Some(right) = ((left + 1)..inequality_rows.len()).find(|right| {
                !consumed[*right]
                    && inequality_rows[left][1..]
                        .iter()
                        .zip(&inequality_rows[*right][1..])
                        .all(|(left, right)| left.0 == -right.0.clone())
                    && Integer::from(
                        &inequality_rows[left][0].0
                            + &inequality_rows[*right][0].0,
                    ) == 0
            }) {
                consumed[left] = true;
                consumed[right] = true;
                let (equality, impossible) =
                    normalize_relation_row(&inequality_rows[left], true, rational);
                debug_assert!(
                    !impossible,
                    "opposite inequalities form a feasible equality"
                );
                if !equality_rows.contains(&equality) {
                    equality_rows.push(equality);
                }
            }
        }
        inequality_rows = inequality_rows
            .into_iter()
            .enumerate()
            .filter_map(|(position, row)| (!consumed[position]).then_some(row))
            .collect();
    }

    inequality_rows.retain(|inequality| {
        !equality_rows.iter().any(|equality| {
            equality == inequality
                || equality
                    .iter()
                    .zip(inequality.iter())
                    .all(|(left, right)| left.0 == -right.0.clone())
        })
    });

    equality_rows.sort_by(|left, right| compare_equality_rows(left, right));
    let mut normalized_equalities = DenseRows::empty(columns);
    let mut normalized_inequalities = DenseRows::empty(columns);
    if !empty {
        for row in equality_rows {
            normalized_equalities.push(row);
        }
        for row in inequality_rows {
            normalized_inequalities.push(row);
        }
    }
    (normalized_equalities, normalized_inequalities, empty)
}

fn normalize_relation_row(row: &[Int], equality: bool, rational: bool) -> (Vec<Int>, bool) {
    let mut result = row.to_vec();
    let mut divisor = Integer::from(0);
    for value in &result[1..] {
        divisor = integer_gcd(divisor, value.0.clone());
        if divisor == 1 {
            break;
        }
    }
    if divisor > 1 {
        if rational {
            divisor = integer_gcd(divisor, result[0].0.clone());
        } else if equality && Integer::from(&result[0].0 % &divisor) != 0 {
            return (result, true);
        }
        if divisor > 1 {
            if !rational && !equality {
                result[0].0 = relation_floor_div(&result[0].0, &divisor);
                for value in &mut result[1..] {
                    value.0 /= &divisor;
                }
            } else {
                for value in &mut result {
                    value.0 /= &divisor;
                }
            }
        }
    }
    if equality {
        if let Some(last) = result[1..].iter().rfind(|value| !value.is_zero()) {
            if last.0 < 0 {
                for value in &mut result {
                    value.0 = -value.0.clone();
                }
            }
        }
    }
    (result, false)
}

fn eliminate_relation_row_with_equality(target: &mut [Int], equality: &[Int], column: usize) {
    debug_assert_eq!(target.len(), equality.len());
    debug_assert!(!target[column].is_zero());
    debug_assert!(!equality[column].is_zero());
    let target_coefficient = target[column].0.clone();
    let equality_coefficient = equality[column].0.clone();
    let divisor = integer_gcd(
        target_coefficient.clone(),
        equality_coefficient.clone(),
    );
    let mut target_multiplier = Integer::from(&equality_coefficient / &divisor);
    target_multiplier.abs_mut();
    let mut equality_multiplier = Integer::from(&target_coefficient / &divisor);
    if equality_coefficient > 0 {
        equality_multiplier = -equality_multiplier;
    }
    for (target, equality) in target.iter_mut().zip(equality) {
        let mut value = Integer::from(&target_multiplier * &target.0);
        value += Integer::from(&equality_multiplier * &equality.0);
        target.0 = value;
    }
}

fn gaussian_eliminate_relation_equalities(core: &mut RelationCore<'_>) {
    let columns = core.equalities.columns();
    if columns <= 1 || core.equalities.rows() == 0 {
        return;
    }
    let local_start = core
        .local_space
        .layout()
        .range(CoeffCategory::Local, 1)
        .start;
    let rows = core.equalities.rows();
    let mut done = 0;
    let mut last_column = columns - 1;
    while done < rows && last_column != 0 {
        let pivot_row = loop {
            if let Some(row) =
                (done..rows).find(|row| !core.equalities.row(*row)[last_column].is_zero())
            {
                break Some(row);
            }
            last_column -= 1;
            if last_column == 0 {
                break None;
            }
        };
        let Some(pivot_row) = pivot_row else {
            break;
        };
        core.equalities.swap_rows_in_place(done, pivot_row);
        if core.equalities.row(done)[last_column].0 < 0 {
            for coefficient in core.equalities.row_mut(done) {
                coefficient.0 = -coefficient.0.clone();
            }
        }
        let pivot = core.equalities.row(done).to_vec();

        for row in 0..rows {
            if row == done || core.equalities.row(row)[last_column].is_zero() {
                continue;
            }
            eliminate_relation_row_with_equality(
                core.equalities.row_mut(row),
                &pivot,
                last_column,
            );
            let (normalized, _) =
                normalize_relation_row(core.equalities.row(row), true, core.is_rational());
            for (target, value) in core.equalities.row_mut(row).iter_mut().zip(normalized) {
                *target = value;
            }
        }
        for row in 0..core.inequalities.rows() {
            if core.inequalities.row(row)[last_column].is_zero() {
                continue;
            }
            eliminate_relation_row_with_equality(
                core.inequalities.row_mut(row),
                &pivot,
                last_column,
            );
            let (normalized, impossible) =
                normalize_relation_row(core.inequalities.row(row), false, core.is_rational());
            debug_assert!(
                !impossible,
                "inequality normalization cannot be contradictory"
            );
            for (target, value) in core.inequalities.row_mut(row).iter_mut().zip(normalized) {
                *target = value;
            }
        }
        core.local_space
            .eliminate_variable_with_equality_mut(last_column, &pivot);
        if last_column >= local_start {
            core.local_space
                .set_unknown_division_from_equality_mut(last_column - local_start, &pivot);
        }
        done += 1;
    }
}

fn relation_floor_div(value: &Integer, positive_divisor: &Integer) -> Integer {
    debug_assert!(positive_divisor > &0);
    let mut quotient = Integer::from(value / positive_divisor);
    if value < &0 && Integer::from(value % positive_divisor) != 0 {
        quotient -= 1;
    }
    quotient
}

fn relation_ceil_div(value: &Integer, positive_divisor: &Integer) -> Integer {
    -relation_floor_div(&(-value.clone()), positive_divisor)
}

fn compare_equality_rows(left: &[Int], right: &[Int]) -> core::cmp::Ordering {
    let left_last = left[1..].iter().rposition(|value| !value.is_zero());
    let right_last = right[1..].iter().rposition(|value| !value.is_zero());
    right_last
        .cmp(&left_last)
        .then_with(|| compare_relation_rows(left, right))
}

fn compare_relation_rows(left: &[Int], right: &[Int]) -> core::cmp::Ordering {
    left.iter()
        .zip(right)
        .map(|(left, right)| left.0.cmp(&right.0))
        .find(|ordering| !ordering.is_eq())
        .unwrap_or_else(|| left.len().cmp(&right.len()))
}

fn integer_gcd(mut left: Integer, mut right: Integer) -> Integer {
    left.abs_mut();
    right.abs_mut();
    while right != 0 {
        let remainder = Integer::from(&left % &right);
        left = right;
        right = remainder;
    }
    left
}

fn validate_relation_insert(space: &Space<'_>, dimension: SpaceDim, position: usize, count: usize) {
    let size = space
        .dim(dimension)
        .expect("dimension category is invalid for this relation");
    assert!(position <= size, "dimension position out of bounds");
    size.checked_add(count)
        .expect("resulting dimension count overflow");
}

fn relation_insert_is_identity(
    space: &Space<'_>,
    dimension: SpaceDim,
    position: usize,
    count: usize,
) -> bool {
    validate_relation_insert(space, dimension, position, count);
    count == 0 && !space.is_named_or_nested(dimension)
}

fn validate_relation_drop(space: &Space<'_>, dimension: SpaceDim, position: usize, count: usize) {
    let size = space
        .dim(dimension)
        .expect("dimension category is invalid for this relation");
    let end = position
        .checked_add(count)
        .expect("dimension range overflow");
    assert!(end <= size, "dimension range out of bounds");
}

fn relation_drop_is_identity(
    space: &Space<'_>,
    dimension: SpaceDim,
    position: usize,
    count: usize,
) -> bool {
    validate_relation_drop(space, dimension, position, count);
    count == 0 && !space.is_named_or_nested(dimension)
}

fn validate_local_div_drop(local_space: &LocalSpace<'_>, position: usize, count: usize) {
    let end = position
        .checked_add(count)
        .expect("local division range overflow");
    assert!(
        end <= local_space.n_div(),
        "local division range out of bounds"
    );
}

fn relation_move_is_identity(
    space: &Space<'_>,
    destination: SpaceDim,
    destination_position: usize,
    source: SpaceDim,
    source_position: usize,
    count: usize,
) -> bool {
    let source_size = space
        .dim(source)
        .expect("source dimension category is invalid for this relation");
    let destination_size = space
        .dim(destination)
        .expect("destination dimension category is invalid for this relation");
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
        count == 0 || source != destination || destination_position == source_position,
        "moving dimensions within the same category is unsupported"
    );
    if count == 0 {
        return !space.is_named_or_nested(source) && !space.is_named_or_nested(destination);
    }
    destination == source && destination_position == source_position
}

fn set_dimension(dimension: SetDim) -> SpaceDim {
    match dimension {
        SetDim::Param => SpaceDim::Param,
        SetDim::Set => SpaceDim::Set,
    }
}

fn map_dimension(dimension: MapDim) -> SpaceDim {
    match dimension {
        MapDim::Param => SpaceDim::Param,
        MapDim::In => SpaceDim::In,
        MapDim::Out => SpaceDim::Out,
    }
}

fn relation_column(local_space: &LocalSpace<'_>, dimension: SpaceDim, position: usize) -> usize {
    let layout = local_space.layout();
    let category = match dimension {
        SpaceDim::Param => CoeffCategory::Param,
        SpaceDim::In => CoeffCategory::In,
        SpaceDim::Set | SpaceDim::Out => CoeffCategory::Out,
    };
    let range = layout.range(category, 1);
    assert!(position <= range.len(), "dimension position out of bounds");
    range.start + position
}

fn align_basic_set_operands<'id>(
    mut left: BasicSet<'id>,
    mut right: BasicSet<'id>,
) -> Result<(BasicSet<'id>, BasicSet<'id>), CompatibilityError<'id>> {
    let left_diagnostic = left.space().clone();
    let right_diagnostic = right.space().clone();
    if !tuples_match(
        left.space(),
        SpaceTuple::Set,
        right.space(),
        SpaceTuple::Set,
    ) {
        return Err(CompatibilityError::new(
            CompatibilityKind::Space,
            left_diagnostic,
            right_diagnostic,
        ));
    }
    let alignment = crate::space::parameter_alignment_model(left.space(), right.space())?;
    if let Some(model) = alignment {
        crate::cow::make_mut(&mut left.core).align_params_to_mut(&model);
        crate::cow::make_mut(&mut right.core).align_params_to_mut(&model);
    }
    debug_assert_eq!(left.space(), right.space());
    Ok((left, right))
}

fn align_basic_map_operands<'id>(
    mut left: BasicMap<'id>,
    mut right: BasicMap<'id>,
) -> Result<(BasicMap<'id>, BasicMap<'id>), CompatibilityError<'id>> {
    let left_diagnostic = left.space().clone();
    let right_diagnostic = right.space().clone();
    let tuples_match = tuples_match(
        left.space(),
        SpaceTuple::In,
        right.space(),
        SpaceTuple::In,
    ) && tuples_match(
        left.space(),
        SpaceTuple::Out,
        right.space(),
        SpaceTuple::Out,
    );
    if !tuples_match {
        return Err(CompatibilityError::new(
            CompatibilityKind::Space,
            left_diagnostic,
            right_diagnostic,
        ));
    }
    let alignment = crate::space::parameter_alignment_model(left.space(), right.space())?;
    if let Some(model) = alignment {
        crate::cow::make_mut(&mut left.core).align_params_to_mut(&model);
        crate::cow::make_mut(&mut right.core).align_params_to_mut(&model);
    }
    debug_assert_eq!(left.space(), right.space());
    Ok((left, right))
}

fn align_basic_map_endpoints<'id>(
    mut left: BasicMap<'id>,
    mut right: BasicMap<'id>,
    left_tuple: SpaceTuple,
    right_tuple: SpaceTuple,
) -> Result<(BasicMap<'id>, BasicMap<'id>), CompatibilityError<'id>> {
    let left_diagnostic = left.space().clone();
    let right_diagnostic = right.space().clone();
    if !tuples_match(left.space(), left_tuple, right.space(), right_tuple) {
        return Err(CompatibilityError::new(
            CompatibilityKind::Space,
            left_diagnostic,
            right_diagnostic,
        ));
    }
    let alignment = crate::space::parameter_alignment_model(left.space(), right.space())?;
    if let Some(model) = alignment {
        crate::cow::make_mut(&mut left.core).align_params_to_mut(&model);
        crate::cow::make_mut(&mut right.core).align_params_to_mut(&model);
    }
    Ok((left, right))
}

fn align_basic_set_map<'id>(
    mut set: BasicSet<'id>,
    mut map: BasicMap<'id>,
) -> Result<(BasicSet<'id>, BasicMap<'id>), CompatibilityError<'id>> {
    let set_diagnostic = set.space().clone();
    let map_diagnostic = map.space().clone();
    if !tuples_match(set.space(), SpaceTuple::Set, map.space(), SpaceTuple::In) {
        return Err(CompatibilityError::new(
            CompatibilityKind::Space,
            set_diagnostic,
            map_diagnostic,
        ));
    }
    let alignment = crate::space::parameter_alignment_model(set.space(), map.space())?;
    if let Some(model) = alignment {
        crate::cow::make_mut(&mut set.core).align_params_to_mut(&model);
        crate::cow::make_mut(&mut map.core).align_params_to_mut(&model);
    }
    Ok((set, map))
}

fn align_basic_map_set_endpoint<'id>(
    mut map: BasicMap<'id>,
    mut set: BasicSet<'id>,
    tuple: SpaceTuple,
) -> Result<(BasicMap<'id>, BasicSet<'id>), CompatibilityError<'id>> {
    let map_diagnostic = map.space().clone();
    let set_diagnostic = set.space().clone();
    if !tuples_match(map.space(), tuple, set.space(), SpaceTuple::Set) {
        return Err(CompatibilityError::new(
            CompatibilityKind::Space,
            map_diagnostic,
            set_diagnostic,
        ));
    }
    let alignment = crate::space::parameter_alignment_model(map.space(), set.space())?;
    if let Some(model) = alignment {
        crate::cow::make_mut(&mut map.core).align_params_to_mut(&model);
        crate::cow::make_mut(&mut set.core).align_params_to_mut(&model);
    }
    Ok((map, set))
}

fn relation_parameter_is_unused(core: &RelationCore<'_>, parameter: usize) -> bool {
    assert!(
        parameter < core.local_space.space().n_param(),
        "parameter position out of bounds"
    );
    let column = 1 + parameter;
    let used_by_constraints = (0..core.equalities.rows())
        .any(|row| !core.equalities.row(row)[column].is_zero())
        || (0..core.inequalities.rows())
            .any(|row| !core.inequalities.row(row)[column].is_zero());
    let used_by_divisions = (0..core.local_space.n_div())
        .any(|div| core.local_space.known_division_uses_column(div, column));
    !used_by_constraints && !used_by_divisions
}

fn has_unused_relation_params(core: &RelationCore<'_>) -> bool {
    (0..core.local_space.space().n_param())
        .any(|parameter| relation_parameter_is_unused(core, parameter))
}

fn equality_detection_is_identity(core: &RelationCore<'_>) -> bool {
    core.is_explicit_empty() || core.facts.get().all_equalities == TruthState::KnownTrue
}

fn redundancy_removal_is_identity(core: &RelationCore<'_>) -> bool {
    let facts = core.facts.get();
    core.is_explicit_empty()
        || facts.redundancies_removed == TruthState::KnownTrue
        || (core.inequalities.rows() <= 1
            && (core.equalities.rows() == 0
                || facts.all_equalities == TruthState::KnownTrue))
}

fn relation_has_divs_involving(
    core: &RelationCore<'_>,
    dimension: LocalSpaceDim,
    position: usize,
    count: usize,
) -> bool {
    core.local_space
        .divs_involving(dimension, position, count)
        .into_iter()
        .any(core::convert::identity)
}

fn drop_unused_relation_params(core: &mut RelationCore<'_>) {
    for parameter in (0..core.local_space.space().n_param()).rev() {
        if relation_parameter_is_unused(core, parameter) {
            core.drop_dims(SpaceDim::Param, parameter, 1);
        }
    }
}

fn local_space_after_projecting_divs<'id>(
    source: &LocalSpace<'id>,
    position: usize,
    count: usize,
) -> LocalSpace<'id> {
    let end = position
        .checked_add(count)
        .expect("local division range overflow");
    assert!(end <= source.n_div(), "local division range out of bounds");
    let local_start = source.layout().range(CoeffCategory::Local, 1).start;
    let mut result = LocalSpace::from(source.space().clone());
    let mut retained = Vec::<usize>::new();
    let mut known_after = vec![false; source.n_div()];
    for div in 0..source.n_div() {
        if (position..end).contains(&div) {
            continue;
        }
        let Some((denominator, row)) = source.raw_division_row(div) else {
            result = result.add_unknown();
            retained.push(div);
            continue;
        };
        let depends_on_unavailable = (0..source.n_div()).any(|dependency| {
            dependency != div
                && !row[local_start + dependency].is_zero()
                && ((position..end).contains(&dependency) || !known_after[dependency])
        });
        if depends_on_unavailable {
            result = result.add_unknown();
            retained.push(div);
            continue;
        }
        let mut coefficients = row[..local_start].to_vec();
        coefficients.extend(
            retained
                .iter()
                .map(|dependency| row[local_start + dependency].clone()),
        );
        result = result.add_division(
            Val::from_integer(source.ctx(), denominator.0),
            IntVec::from_ints(source.ctx(), coefficients),
        );
        known_after[div] = true;
        retained.push(div);
    }
    result
}

fn relation_cores_after_projecting_local_divs<'id>(
    source: &RelationCore<'id>,
    position: usize,
    count: usize,
) -> Vec<RelationCore<'id>> {
    let local_space = local_space_after_projecting_divs(&source.local_space, position, count);
    let variable = source.local_space.space().total_dim() + position;
    let formula = Formula::from_linear_system(&relation_system(source)).project_range(
        source.local_space.ctx(),
        variable,
        count,
    );
    let ctx = source.local_space.ctx().clone();
    formula
        .into_disjuncts()
        .into_iter()
        .flat_map(|conjunction| expand_nondivisible_atoms(&ctx, conjunction))
        .map(|conjunction| {
            relation_core_from_formula_conjunction_with_local_space(
                local_space.clone(),
                source.is_rational(),
                conjunction,
            )
        })
        .collect()
}

fn compute_relation_divisions<'id>(source: &RelationCore<'id>) -> Vec<RelationCore<'id>> {
    let mut initial = source.clone();
    eliminate_unit_local_equalities(&mut initial);
    drop_redundant_relation_divs(&mut initial);
    let mut cores = vec![initial];
    loop {
        if cores.iter().all(|core| core.local_space.divs_known()) {
            for core in &mut cores {
                drop_redundant_relation_divs(core);
            }
            return cores;
        }
        let mut next = Vec::new();
        for core in cores {
            let unknown = (0..core.local_space.n_div())
                .find(|position| !core.local_space.div_is_known(*position));
            if let Some(position) = unknown {
                next.extend(relation_cores_after_projecting_local_divs(
                    &core, position, 1,
                ));
            } else {
                next.push(core);
            }
        }
        cores = next;
    }
}

fn simplify_projected_relation_divisions(core: &mut RelationCore<'_>) {
    if core.local_space.divs_known() {
        return;
    }
    let mut replacements = compute_relation_divisions(core);
    if let Some(position) = replacements.iter().position(|replacement| {
        !replacement.is_explicit_empty()
            && replacement.equalities.rows() == 0
            && replacement.inequalities.rows() == 0
    }) {
        *core = replacements.swap_remove(position);
        return;
    }
    replacements.retain(|replacement| !replacement.is_explicit_empty());
    let integer = !core.is_rational();
    let mut coverage = Formula::false_formula(core.local_space.space().total_dim(), integer);
    for replacement in &replacements {
        coverage = coverage.or(relation_visible_formula(replacement));
    }
    if !coverage
        .negated(core.local_space.ctx())
        .is_feasible(core.local_space.ctx())
    {
        let rational = core.is_rational();
        let mut universe =
            RelationCore::universe(LocalSpace::from(core.local_space.space().clone()));
        universe.set_rational(rational);
        *core = universe;
        return;
    }
    match replacements.len() {
        0 => *core = RelationCore::empty(LocalSpace::from(core.local_space.space().clone())),
        1 => *core = replacements.pop().expect("single projected replacement"),
        _ => {}
    }
}

fn project_relation_local_divs_in_place(
    core: &mut RelationCore<'_>,
    position: usize,
    count: usize,
) {
    if count == 0 {
        return;
    }
    let local_space = local_space_after_projecting_divs(&core.local_space, position, count);
    let replacements = relation_cores_after_projecting_local_divs(core, position, count);
    match replacements.len() {
        0 => *core = RelationCore::empty(local_space),
        1 => *core = replacements.into_iter().next().expect("single replacement"),
        _ => {
            // A basic relation cannot encode a genuine union.  Retaining the
            // existential locals is exact and preferable to an overapproximation.
        }
    }
}

fn strip_known_division_constraints(core: &mut RelationCore<'_>) {
    let columns = core.local_space.layout().constraint_width();
    let mut inequalities = DenseRows::empty(columns);
    for row in 0..core.inequalities.rows() {
        let coefficients = core.inequalities.row(row);
        let is_definition = (0..core.local_space.n_div())
            .any(|div| core.local_space.row_is_div_constraint(coefficients, div));
        if !is_definition {
            inequalities.push(coefficients.to_vec());
        }
    }
    core.inequalities = inequalities;
}

fn relation_division_bounds(core: &RelationCore<'_>, div: usize) -> Option<(Vec<Int>, Vec<Int>)> {
    let (denominator, numerator) = core.local_space.raw_division_row(div)?;
    let column = core
        .local_space
        .layout()
        .range(CoeffCategory::Local, 1)
        .start
        + div;
    let mut upper = numerator.to_vec();
    upper[column].0 -= &denominator.0;
    let mut lower = numerator
        .iter()
        .map(|coefficient| Int(-coefficient.0.clone()))
        .collect::<Vec<_>>();
    lower[0].0 += &denominator.0;
    lower[0].0 -= 1;
    lower[column].0 += &denominator.0;
    Some((upper, lower))
}

fn substitute_relation_local_with_unit_equality(
    core: &mut RelationCore<'_>,
    local: usize,
    pivot: &[Int],
    dropped_equality: Option<usize>,
) {
    let column = core
        .local_space
        .layout()
        .range(CoeffCategory::Local, 1)
        .start
        + local;
    core.local_space
        .substitute_unit_local_equality_mut(local, pivot);
    let columns = core.equalities.columns();
    let mut equalities = DenseRows::empty(columns);
    for row in 0..core.equalities.rows() {
        if dropped_equality == Some(row) {
            continue;
        }
        let source = core.equalities.row(row);
        equalities.push(if source[column].is_zero() {
            source.to_vec()
        } else {
            eliminate_row_with_equality(source, pivot, column)
        });
    }
    let mut inequalities = DenseRows::empty(columns);
    for row in 0..core.inequalities.rows() {
        let source = core.inequalities.row(row);
        inequalities.push(if source[column].is_zero() {
            source.to_vec()
        } else {
            eliminate_row_with_equality(source, pivot, column)
        });
    }
    core.equalities = equalities;
    core.inequalities = inequalities;
    core.drop_local_divs(local, 1);
}

fn merge_duplicate_relation_divisions(core: &mut RelationCore<'_>) -> bool {
    for right in 1..core.local_space.n_div() {
        let duplicate = (0..right).find(|left| {
            match (
                core.local_space.raw_division_row(*left),
                core.local_space.raw_division_row(right),
            ) {
                (Some((left_denominator, left_row)), Some((right_denominator, right_row))) => {
                    left_denominator == right_denominator && left_row == right_row
                }
                _ => false,
            }
        });
        let Some(left) = duplicate else {
            continue;
        };
        let local_start = core
            .local_space
            .layout()
            .range(CoeffCategory::Local, 1)
            .start;
        let mut pivot = vec![Int::zero(); core.local_space.layout().constraint_width()];
        pivot[local_start + left] = Int::one();
        pivot[local_start + right] = Int(-Integer::from(1));
        substitute_relation_local_with_unit_equality(core, right, &pivot, None);
        return true;
    }
    false
}

fn merge_duplicate_relation_divisions_preferring_later(core: &mut RelationCore<'_>) -> bool {
    for right in 1..core.local_space.n_div() {
        let duplicate = (0..right).find(|left| {
            match (
                core.local_space.raw_division_row(*left),
                core.local_space.raw_division_row(right),
            ) {
                (Some((left_denominator, left_row)), Some((right_denominator, right_row))) => {
                    left_denominator == right_denominator && left_row == right_row
                }
                _ => false,
            }
        });
        let Some(left) = duplicate else {
            continue;
        };
        let local_start = core
            .local_space
            .layout()
            .range(CoeffCategory::Local, 1)
            .start;
        let mut pivot = vec![Int::zero(); core.local_space.layout().constraint_width()];
        pivot[local_start + left] = Int::one();
        pivot[local_start + right] = Int(-Integer::from(1));
        substitute_relation_local_with_unit_equality(core, left, &pivot, None);
        return true;
    }
    false
}

fn rewrite_unit_relation_division_inequalities(core: &mut RelationCore<'_>) -> bool {
    let mut changed = false;
    for div in 0..core.local_space.n_div() {
        let Some((denominator, numerator)) = core.local_space.raw_division_row(div) else {
            continue;
        };
        if denominator.0 == 1 {
            continue;
        }
        let denominator = denominator.clone();
        let numerator = numerator.to_vec();
        let column = core
            .local_space
            .layout()
            .range(CoeffCategory::Local, 1)
            .start
            + div;
        for row in 0..core.inequalities.rows() {
            let coefficients = core.inequalities.row_mut(row);
            let sign = coefficients[column].0.clone();
            if sign != 1 && sign != -1 {
                continue;
            }
            changed = true;
            coefficients[column] = Int::zero();
            for (coefficient, numerator) in coefficients.iter_mut().zip(&numerator) {
                coefficient.0 *= &denominator.0;
                if sign > 0 {
                    coefficient.0 += &numerator.0;
                } else {
                    coefficient.0 -= &numerator.0;
                }
            }
            if sign < 0 {
                coefficients[0].0 += &denominator.0;
                coefficients[0].0 -= 1;
            }
        }
    }
    changed
}

fn local_equality_elimination_is_order_safe(
    core: &RelationCore<'_>,
    local: usize,
    equality: &[Int],
) -> bool {
    let local_start = core
        .local_space
        .layout()
        .range(CoeffCategory::Local, 1)
        .start;
    let Some(last_local) = equality[local_start..]
        .iter()
        .rposition(|coefficient| !coefficient.is_zero())
    else {
        return true;
    };
    if last_local <= local {
        return true;
    }
    (0..=last_local).all(|div| {
        core.local_space
            .raw_division_row(div)
            .is_none_or(|(_, row)| row[local_start + local].is_zero())
    })
}

fn eliminate_relation_division_equalities(core: &mut RelationCore<'_>) -> bool {
    for div in (0..core.local_space.n_div()).rev() {
        let column = core
            .local_space
            .layout()
            .range(CoeffCategory::Local, 1)
            .start
            + div;
        let equality = (0..core.equalities.rows()).find(|row| {
            let coefficients = core.equalities.row(*row);
            let coefficient = &coefficients[column].0;
            (coefficient == &1 || coefficient == &-1)
                && local_equality_elimination_is_order_safe(core, div, coefficients)
        });
        let Some(equality) = equality else {
            continue;
        };
        let pivot = core.equalities.row(equality).to_vec();
        if let Some((upper, lower)) = relation_division_bounds(core, div) {
            core.inequalities.push(upper);
            core.inequalities.push(lower);
        }
        substitute_relation_local_with_unit_equality(core, div, &pivot, Some(equality));
        return true;
    }
    false
}

fn eliminate_integral_relation_divisions(core: &mut RelationCore<'_>) -> bool {
    let integral = (0..core.local_space.n_div()).find(|div| {
        core.local_space
            .raw_division_row(*div)
            .is_some_and(|(denominator, _)| denominator.0 == 1)
    });
    let Some(div) = integral else {
        return false;
    };
    let (_, numerator) = core
        .local_space
        .raw_division_row(div)
        .expect("known integral division");
    let mut pivot = numerator.to_vec();
    let column = core
        .local_space
        .layout()
        .range(CoeffCategory::Local, 1)
        .start
        + div;
    pivot[column].0 -= 1;
    substitute_relation_local_with_unit_equality(core, div, &pivot, None);
    true
}

fn eliminate_unused_relation_division(core: &mut RelationCore<'_>) -> bool {
    let local_start = core
        .local_space
        .layout()
        .range(CoeffCategory::Local, 1)
        .start;
    let candidate = (0..core.local_space.n_div()).rev().find(|div| {
        let column = local_start + *div;
        (0..core.equalities.rows()).all(|row| core.equalities.row(row)[column].is_zero())
            && (0..core.local_space.n_div()).all(|other| {
                other == *div
                    || core
                        .local_space
                        .raw_division_row(other)
                        .is_none_or(|(_, row)| row[column].is_zero())
            })
            && if core.local_space.div_is_known(*div) {
                (0..core.inequalities.rows())
                    .all(|row| core.inequalities.row(row)[column].is_zero())
            } else {
                (0..core.inequalities.rows()).all(|row| {
                    let coefficient = &core.inequalities.row(row)[column].0;
                    coefficient >= &-1 && coefficient <= &1
                })
            }
    });
    let Some(div) = candidate else {
        return false;
    };
    relation_remove_local_divs_raw(core, div, 1);
    true
}

fn simplify_known_unit_divisions(core: &mut RelationCore<'_>) {
    if core.local_space.n_div() == 0 {
        return;
    }
    core.local_space.flatten_unit_nested_divisions_mut();
    strip_known_division_constraints(core);
    core.local_space
        .reduce_relation_div_coefficients(&mut core.equalities, &mut core.inequalities);

    loop {
        let mut progress = merge_duplicate_relation_divisions(core);
        progress |= rewrite_unit_relation_division_inequalities(core);
        progress |= eliminate_relation_division_equalities(core);
        progress |= eliminate_integral_relation_divisions(core);
        progress |= eliminate_unused_relation_division(core);
        if !progress {
            break;
        }
    }

    for row in core.local_space.known_division_constraints() {
        core.inequalities.push(row);
    }
    core.invalidate(RelationChange::CoordinateLayoutChanged);
    core.normalize_and_remove_redundancies(true);
    order_known_division_constraints(core);
    let mut facts = core.facts.get();
    facts.normalized_divisions = TruthState::KnownTrue;
    facts.reduced_coefficients = TruthState::KnownTrue;
    core.facts.set(facts);
}

fn order_known_division_constraints(core: &mut RelationCore<'_>) {
    let columns = core.inequalities.columns();
    let definitions = core.local_space.known_division_constraints();
    let mut ordered = DenseRows::empty(columns);
    for group in 0..3 {
        for row in 0..core.inequalities.rows() {
            let coefficients = core.inequalities.row(row);
            let row_group = match definitions
                .iter()
                .position(|definition| definition == coefficients)
            {
                Some(position) if position % 2 == 1 => 0,
                None => 1,
                Some(_) => 2,
            };
            if row_group == group {
                ordered.push(coefficients.to_vec());
            }
        }
    }
    core.inequalities = ordered;
}

fn order_detected_modulo_constraints(core: &mut RelationCore<'_>) {
    let columns = core.inequalities.columns();
    let bounds = (0..core.local_space.n_div())
        .map(|div| core.local_space.known_division_constraints_at(div))
        .collect::<Vec<_>>();
    let mut remaining = Vec::new();
    for row in 0..core.inequalities.rows() {
        let coefficients = core.inequalities.row(row);
        let is_bound = bounds.iter().any(|bound| {
            bound
                .as_ref()
                .is_some_and(|[lower, upper]| coefficients == lower || coefficients == upper)
        });
        if !is_bound {
            remaining.push(coefficients.to_vec());
        }
    }

    let mut ordered = DenseRows::empty(columns);
    if let Some(Some([lower, upper])) = bounds.first() {
        ordered.push(lower.clone());
        ordered.push(upper.clone());
    }
    for bound in bounds
        .iter()
        .skip(1)
        .take(bounds.len().saturating_sub(2))
        .flatten()
    {
        let [lower, upper] = bound;
        ordered.push(upper.clone());
        ordered.push(lower.clone());
    }

    let mut emitted = vec![false; remaining.len()];
    for left in 0..remaining.len() {
        if emitted[left] {
            continue;
        }
        let pair = (left + 1..remaining.len()).find(|right| {
            !emitted[*right]
                && remaining[left][1..]
                    .iter()
                    .zip(&remaining[*right][1..])
                    .all(|(left, right)| left.0 == -right.0.clone())
        });
        let Some(right) = pair else {
            emitted[left] = true;
            ordered.push(remaining[left].clone());
            continue;
        };
        emitted[left] = true;
        emitted[right] = true;
        if remaining[left][0].0 <= remaining[right][0].0 {
            ordered.push(remaining[left].clone());
            ordered.push(remaining[right].clone());
        } else {
            ordered.push(remaining[right].clone());
            ordered.push(remaining[left].clone());
        }
    }

    if bounds.len() > 1 {
        if let Some([lower, upper]) = bounds.last().and_then(Option::as_ref) {
            ordered.push(lower.clone());
            ordered.push(upper.clone());
        }
    }
    core.inequalities = ordered;
}

fn drop_redundant_relation_divs(core: &mut RelationCore<'_>) {
    loop {
        let mut removed = false;
        for div in (0..core.local_space.n_div()).rev() {
            let column = core
                .local_space
                .layout()
                .range(CoeffCategory::Local, 1)
                .start
                + div;
            let used_by_equality =
                (0..core.equalities.rows()).any(|row| !core.equalities.row(row)[column].is_zero());
            let used_by_division = (0..core.local_space.n_div()).any(|other| {
                other != div
                    && core
                        .local_space
                        .raw_division_row(other)
                        .is_some_and(|(_, row)| !row[column].is_zero())
            });
            if used_by_equality || used_by_division {
                continue;
            }

            if core.local_space.div_is_known(div) {
                let used_outside_definition = (0..core.inequalities.rows()).any(|row| {
                    let coefficients = core.inequalities.row(row);
                    !coefficients[column].is_zero()
                        && !core.local_space.row_is_div_constraint(coefficients, div)
                });
                if used_outside_definition {
                    continue;
                }
                let mut row = 0;
                while row < core.inequalities.rows() {
                    if core
                        .local_space
                        .row_is_div_constraint(core.inequalities.row(row), div)
                    {
                        core.inequalities.drop_rows(row, 1);
                    } else {
                        row += 1;
                    }
                }
            } else if (0..core.inequalities.rows())
                .any(|row| !core.inequalities.row(row)[column].is_zero())
            {
                continue;
            }

            core.drop_local_divs(div, 1);
            removed = true;
            break;
        }
        if !removed {
            break;
        }
    }
}

fn remove_unknown_relation_divs(core: &mut RelationCore<'_>) {
    let mut removed = false;
    let mut position = core.local_space.n_div();
    while position > 0 {
        position -= 1;
        if core.local_space.div_is_known(position) {
            continue;
        }
        relation_remove_local_divs_raw(core, position, 1);
        removed = true;
        position = core.local_space.n_div();
    }
    if removed {
        simplify_known_unit_divisions(core);
        order_known_division_constraints(core);
    }
}

fn insert_bounds_on_relation_div(core: &mut RelationCore<'_>, div: usize) {
    let Some((denominator, definition)) = core.local_space.raw_division_row(div) else {
        return;
    };
    let denominator = denominator.0.clone();
    let definition = definition.to_vec();
    debug_assert!(denominator > 0);

    let column = core
        .local_space
        .layout()
        .range(CoeffCategory::Local, 1)
        .start
        + div;
    let mut need_lower = false;
    let mut need_upper = false;
    for row in 0..core.inequalities.rows() {
        match core.inequalities.row(row)[column].0.cmp0() {
            core::cmp::Ordering::Less => need_lower = true,
            core::cmp::Ordering::Greater => need_upper = true,
            core::cmp::Ordering::Equal => {}
        }
    }
    if !need_lower && !need_upper {
        return;
    }

    let row_count = core.inequalities.rows();
    let mut derived = Vec::new();
    for row in 0..row_count {
        let source = core.inequalities.row(row);
        if !source[column].is_zero() {
            continue;
        }
        let lower = need_lower
            && source[1..]
                .iter()
                .zip(&definition[1..])
                .all(|(left, right)| Integer::from(&left.0 - &right.0) % &denominator == 0);
        let upper = need_upper
            && source[1..]
                .iter()
                .zip(&definition[1..])
                .all(|(left, right)| Integer::from(&left.0 + &right.0) % &denominator == 0);
        if lower {
            let mut bound = source
                .iter()
                .zip(&definition)
                .map(|(left, right)| {
                    Int(relation_ceil_div(
                        &Integer::from(&left.0 - &right.0),
                        &denominator,
                    ))
                })
                .collect::<Vec<_>>();
            bound[column] = Int::one();
            derived.push(bound);
        }
        if upper {
            let mut bound = source
                .iter()
                .zip(&definition)
                .map(|(left, right)| {
                    Int(relation_floor_div(
                        &Integer::from(&left.0 + &right.0),
                        &denominator,
                    ))
                })
                .collect::<Vec<_>>();
            bound[column] = Int(-Integer::from(1));
            derived.push(bound);
        }
    }
    for bound in derived {
        core.inequalities.push(bound);
    }
}

struct DetectedModulo {
    lower_f: usize,
    lower_g: usize,
    modulus: Integer,
}

fn compare_c_constraint_rows(left: &[Int], right: &[Int]) -> core::cmp::Ordering {
    debug_assert_eq!(left.len(), right.len());
    let left_last = left[1..]
        .iter()
        .rposition(|coefficient| !coefficient.is_zero());
    let right_last = right[1..]
        .iter()
        .rposition(|coefficient| !coefficient.is_zero());
    let ordering = left_last.cmp(&right_last);
    if ordering != core::cmp::Ordering::Equal {
        return ordering;
    }

    let column = left_last.map_or(0, |position| 1 + position);
    let ordering = left[column].0.cmp_abs(&right[column].0);
    if ordering != core::cmp::Ordering::Equal {
        return ordering;
    }
    let ordering = left[column].0.cmp(&right[column].0);
    if ordering != core::cmp::Ordering::Equal {
        return ordering.reverse();
    }
    left[1..]
        .iter()
        .zip(&right[1..])
        .find_map(|(left, right)| {
            let ordering = left.0.cmp(&right.0);
            (ordering != core::cmp::Ordering::Equal).then_some(ordering)
        })
        .unwrap_or(core::cmp::Ordering::Equal)
}
fn sort_relation_inequalities_like_c(core: &mut RelationCore<'_>) {
    core.inequalities.sort_rows_by(compare_c_constraint_rows);
    let mut facts = core.facts.get();
    facts.sorted = TruthState::KnownTrue;
    core.facts.set(facts);
}

fn sorted_relation_inequalities(core: &RelationCore<'_>) -> Vec<usize> {
    let mut rows = (0..core.inequalities.rows()).collect::<Vec<_>>();
    rows.sort_by(|left, right| {
        compare_c_constraint_rows(core.inequalities.row(*left), core.inequalities.row(*right))
    });
    rows
}

fn find_earlier_relation_constraint_in_pair(
    core: &RelationCore<'_>,
    ordered: &[usize],
    position: usize,
    target_variable: usize,
    variable_count: usize,
    bound: &Integer,
) -> Option<(usize, usize)> {
    debug_assert!(position < ordered.len());
    debug_assert!(target_variable < variable_count);
    let source = core.inequalities.row(ordered[position]);
    let last = ((target_variable + 1)..variable_count)
        .rev()
        .find(|variable| !source[1 + variable].is_zero())
        .unwrap_or(target_variable);
    for earlier_position in (0..position).rev() {
        let earlier = core.inequalities.row(ordered[earlier_position]);
        if source[1 + last].0.cmp_abs(&earlier[1 + last].0) != core::cmp::Ordering::Equal {
            return None;
        }
        if !(0..=last).all(|variable| source[1 + variable].0 == -earlier[1 + variable].0.clone()) {
            continue;
        }
        let mut constant_sum = Integer::from(&source[0].0 + &earlier[0].0);
        constant_sum.abs_mut();
        return (constant_sum < *bound).then_some((earlier_position, ordered[earlier_position]));
    }
    None
}

fn detect_relation_modulo(core: &RelationCore<'_>, target_column: usize) -> Option<DetectedModulo> {
    let ordered = sorted_relation_inequalities(core);
    if ordered.len() < 4 {
        return None;
    }
    let target_variable = target_column.checked_sub(1)?;
    let variable_count = core.inequalities.columns().checked_sub(1)?;
    let local = core.local_space.layout().range(CoeffCategory::Local, 1);
    let visible_variable_count = local.start.checked_sub(1)?;
    let mut first_pair = None;
    for ordered_position in (1..ordered.len()).rev() {
        let row = ordered[ordered_position];
        let coefficients = core.inequalities.row(row);
        let mut local_gcd = Integer::from(0);
        for coefficient in &coefficients[local.clone()] {
            local_gcd = integer_gcd(local_gcd, coefficient.0.clone());
        }
        if local_gcd == 0 {
            return None;
        }
        let mut target_scale = coefficients[target_column].0.clone();
        target_scale.abs_mut();
        if target_scale == 0 {
            continue;
        }
        let Some((pair_position, pair)) = find_earlier_relation_constraint_in_pair(
            core,
            &ordered,
            ordered_position,
            target_variable,
            variable_count,
            &target_scale,
        ) else {
            continue;
        };
        if Integer::from(&local_gcd % &target_scale) != 0 {
            continue;
        }
        let mut modulus = Integer::from(&local_gcd / &target_scale);
        modulus.abs_mut();
        let lower_f = if coefficients[target_column].0 > 0 {
            row
        } else {
            pair
        };
        first_pair = Some((pair_position, lower_f, target_scale, modulus));
        break;
    }
    let (first_pair_position, lower_f, target_scale, modulus) = first_pair?;

    for ordered_position in (1..first_pair_position).rev() {
        let row = ordered[ordered_position];
        let coefficients = core.inequalities.row(row);
        if coefficients[local.clone()]
            .iter()
            .any(|coefficient| !coefficient.is_zero())
        {
            continue;
        }
        let target = &coefficients[target_column].0;
        if target != &1 && target != &-1 {
            continue;
        }
        let Some((_, pair)) = find_earlier_relation_constraint_in_pair(
            core,
            &ordered,
            ordered_position,
            target_variable,
            visible_variable_count,
            &target_scale,
        ) else {
            continue;
        };
        let lower_g = if coefficients[target_column].0 > 0 {
            row
        } else {
            pair
        };
        return Some(DetectedModulo {
            lower_f,
            lower_g,
            modulus,
        });
    }
    None
}

fn lower_bound_aff_from_relation_row<'id>(
    core: &RelationCore<'id>,
    row: usize,
    target_column: usize,
    local_space: LocalSpace<'id>,
) -> Aff<'id> {
    let source = core.inequalities.row(row);
    let denominator = source[target_column].0.clone();
    debug_assert!(denominator > 0);
    let width = local_space.layout().constraint_width();
    let mut coefficients = source[..width]
        .iter()
        .map(|coefficient| Int(-coefficient.0.clone()))
        .collect::<Vec<_>>();
    coefficients[target_column] = Int::zero();
    Aff::from_coefficients(
        local_space.clone(),
        Val::from_integer(local_space.ctx(), denominator),
        IntVec::from_ints(local_space.ctx(), coefficients),
    )
}
fn substitute_relation_rows(rows: &mut DenseRows, column: usize, affine: &[Int]) {
    assert_eq!(rows.columns(), affine.len(), "affine row width mismatch");
    for row in 0..rows.rows() {
        let target = rows.row_mut(row);
        let multiplier = core::mem::replace(&mut target[column], Int::zero());
        if multiplier.is_zero() {
            continue;
        }
        for (target, source) in target.iter_mut().zip(affine) {
            target.0 += &multiplier.0 * &source.0;
        }
    }
}

fn concatenate_preimage_local_spaces<'id>(
    source: &LocalSpace<'id>,
    replacement: &LocalSpace<'id>,
) -> LocalSpace<'id> {
    assert_eq!(
        source.space(),
        replacement.space(),
        "preimage local spaces must have the same visible space"
    );
    let non_local = 1 + source.space().total_dim();
    let replacement_count = replacement.n_div();
    let ctx = source.ctx().clone();
    let mut result = LocalSpace::from(source.space().clone());

    for position in 0..replacement_count {
        let Some((denominator, definition)) = replacement.raw_division_row(position) else {
            result = result.add_unknown();
            continue;
        };
        let coefficients = definition[..non_local + position].to_vec();
        result = result.add_division(
            Val::from_integer(&ctx, denominator.0.clone()),
            IntVec::from_ints(&ctx, coefficients),
        );
    }
    for position in 0..source.n_div() {
        let Some((denominator, definition)) = source.raw_division_row(position) else {
            result = result.add_unknown();
            continue;
        };
        let mut coefficients = definition[..non_local].to_vec();
        coefficients.extend((0..replacement_count).map(|_| Int::zero()));
        coefficients.extend(definition[non_local..non_local + position].iter().cloned());
        result = result.add_division(
            Val::from_integer(&ctx, denominator.0.clone()),
            IntVec::from_ints(&ctx, coefficients),
        );
    }
    result
}

fn substitute_detected_relation_modulo(
    core: &mut RelationCore<'_>,
    dimension: LocalSpaceDim,
    position: usize,
) -> bool {
    let space_dimension = match dimension {
        LocalSpaceDim::Set if core.local_space.is_set() => SpaceDim::Set,
        LocalSpaceDim::In if core.local_space.space().is_map() => SpaceDim::In,
        LocalSpaceDim::Out if core.local_space.space().is_map() => SpaceDim::Out,
        _ => return false,
    };
    let target_column = relation_column(&core.local_space, space_dimension, position);
    sort_relation_inequalities_like_c(core);
    let Some(detected) = detect_relation_modulo(core, target_column) else {
        return false;
    };

    let original_space = core.local_space.space().clone();
    let affine_space = if original_space.is_map() {
        original_space.clone().wrap()
    } else {
        original_space.clone()
    };
    let plain_local = LocalSpace::from(affine_space);
    let f = lower_bound_aff_from_relation_row(
        core,
        detected.lower_f,
        target_column,
        plain_local.clone(),
    );
    let g = lower_bound_aff_from_relation_row(core, detected.lower_g, target_column, plain_local);
    let replacement = f
        .neg()
        .floor()
        .neg()
        .sub(g.clone())
        .unwrap_or_else(|_| unreachable!("derived affine spaces are compatible"))
        .mod_floor(Val::from_integer(core.local_space.ctx(), detected.modulus))
        .add(g)
        .unwrap_or_else(|_| unreachable!("derived affine spaces are compatible"));
    let Some((mut replacement_local, denominator, replacement_coefficients)) =
        replacement.into_finite_parts()
    else {
        return false;
    };
    if denominator.0 != 1 {
        return false;
    }
    if original_space.is_map() {
        replacement_local.replace_visible_space_mut(original_space);
    }
    if replacement_local
        .divs_involving(dimension, position, 1)
        .into_iter()
        .any(|involves| involves)
    {
        return false;
    }

    let equality_target =
        relation_column(&replacement_local, space_dimension, position);
    if !replacement_coefficients[equality_target].is_zero() {
        return false;
    }
    let mut equality_core = RelationCore::universe(replacement_local.clone());
    let mut equality = replacement_coefficients
        .iter()
        .map(|coefficient| Int(-coefficient.0.clone()))
        .collect::<Vec<_>>();
    equality[equality_target].0 += 1;
    equality_core.equalities.push(equality);
    equality_core.invalidate(RelationChange::ConstraintInserted);
    equality_core
        .local_space
        .flatten_relation_division_dependencies();
    equality_core.local_space.reduce_relation_div_coefficients(
        &mut equality_core.equalities,
        &mut equality_core.inequalities,
    );
    equality_core.normalize_and_remove_redundancies(true);
    simplify_known_unit_divisions(&mut equality_core);

    let source_involving = core.local_space.divs_involving(dimension, position, 1);
    let all_source_involving = source_involving.iter().all(|involves| *involves);
    let source_count = core.local_space.n_div();
    let replacement_count = replacement_local.n_div();
    let merged = concatenate_preimage_local_spaces(&core.local_space, &replacement_local);
    let source_expansion = (replacement_count..replacement_count + source_count).collect::<Vec<_>>();
    expand_relation_local_divisions(core, merged.clone(), source_count, &source_expansion);
    for div in 0..replacement_count {
        if let Some(bounds) = core.local_space.known_division_constraints_at(div) {
            for bound in bounds {
                core.inequalities.push(bound);
            }
        }
    }

    let non_local = replacement_coefficients.len() - replacement_count;
    let mut coefficients = vec![Int::zero(); non_local + merged.n_div()];
    coefficients[..non_local + replacement_count]
        .clone_from_slice(&replacement_coefficients);
    let target_column = relation_column(&core.local_space, space_dimension, position);
    substitute_relation_rows(&mut core.equalities, target_column, &coefficients);
    substitute_relation_rows(&mut core.inequalities, target_column, &coefficients);
    core.local_space
        .substitute_visible_affine_mut(dimension, position, &coefficients);
    core.invalidate(RelationChange::CoordinateLayoutChanged);
    core.local_space
        .flatten_relation_division_dependencies();
    core.local_space
        .reduce_relation_div_coefficients(&mut core.equalities, &mut core.inequalities);
    core.normalize_and_remove_redundancies(true);
    simplify_known_unit_divisions(core);
    drop_redundant_relation_divs(core);

    let preimage_count = core.local_space.n_div();
    let equality_count = equality_core.local_space.n_div();
    let combined =
        concatenate_preimage_local_spaces(&equality_core.local_space, &core.local_space);
    let preimage_expansion = (0..preimage_count).collect::<Vec<_>>();
    expand_relation_local_divisions(
        core,
        combined.clone(),
        preimage_count,
        &preimage_expansion,
    );
    let equality_expansion =
        (preimage_count..preimage_count + equality_count).collect::<Vec<_>>();
    expand_relation_local_divisions(
        &mut equality_core,
        combined,
        equality_count,
        &equality_expansion,
    );
    append_rows(&mut core.equalities, &equality_core.equalities);
    append_rows(&mut core.inequalities, &equality_core.inequalities);
    while merge_duplicate_relation_divisions_preferring_later(core) {}
    core.normalize_and_remove_redundancies(true);
    if all_source_involving {
        remove_exactly_redundant_known_divisions(core);
    }
    order_detected_modulo_constraints(core);
    true
}

fn remove_marked_relation_divs(core: &mut RelationCore<'_>, marked: &[bool]) {
    let mut removed = false;
    for div in (0..marked.len()).rev() {
        if marked[div] {
            insert_bounds_on_relation_div(core, div);
            relation_remove_local_divs_raw(core, div, 1);
            removed = true;
        }
    }
    if removed {
        simplify_known_unit_divisions(core);
        order_known_division_constraints(core);
    }
}
fn relation_with_visible_constraints_on_local_space<'id>(
    visible: &RelationCore<'id>,
    local_space: LocalSpace<'id>,
) -> RelationCore<'id> {
    debug_assert_eq!(visible.local_space.n_div(), 0);
    debug_assert_eq!(visible.local_space.space(), local_space.space());
    let rational = visible.is_rational();
    if visible.is_explicit_empty() {
        let mut empty = RelationCore::empty(local_space);
        empty.set_rational(rational);
        return empty;
    }

    let width = local_space.layout().constraint_width();
    let mut result = RelationCore::universe(local_space.clone());
    result.set_rational(rational);
    for row in 0..visible.equalities.rows() {
        let mut coefficients = visible.equalities.row(row).to_vec();
        coefficients.resize(width, Int::zero());
        result.equalities.push(coefficients);
    }
    for row in 0..visible.inequalities.rows() {
        let mut coefficients = visible.inequalities.row(row).to_vec();
        coefficients.resize(width, Int::zero());
        result.inequalities.push(coefficients);
    }
    for coefficients in local_space.known_division_constraints() {
        result.inequalities.push(coefficients);
    }
    result.normalize_and_remove_redundancies(true);
    result
}

fn full_relation_systems_are_equal<'id>(
    left: &RelationCore<'id>,
    right: &RelationCore<'id>,
) -> bool {
    debug_assert!(left.local_space.plain_is_equal(&right.local_space));
    debug_assert_eq!(left.is_rational(), right.is_rational());
    let ctx = left.local_space.ctx();
    let left = Formula::from_linear_system(&relation_system(left));
    let right = Formula::from_linear_system(&relation_system(right));
    if left
        .clone()
        .and(ctx, right.clone().negated(ctx))
        .is_feasible(ctx)
    {
        return false;
    }
    !right.and(ctx, left.negated(ctx)).is_feasible(ctx)
}

fn remove_exactly_redundant_known_divisions(core: &mut RelationCore<'_>) {
    let count = core.local_space.n_div();
    if count == 0 || !core.local_space.divs_known() {
        return;
    }
    let source = core.clone();
    let mut candidate = core.clone();
    remove_marked_relation_divs(&mut candidate, &vec![true; count]);
    if candidate.local_space.n_div() != 0 {
        return;
    }
    let lifted =
        relation_with_visible_constraints_on_local_space(&candidate, source.local_space.clone());
    if full_relation_systems_are_equal(&source, &lifted) {
        *core = candidate;
    }
}

fn remove_relation_divs_involving(
    core: &mut RelationCore<'_>,
    dimension: LocalSpaceDim,
    position: usize,
    count: usize,
) {
    let marked = core.local_space.divs_involving(dimension, position, count);
    let any_marked = marked.iter().any(|marked| *marked);
    let single_visible = count == 1
        && matches!(
            dimension,
            LocalSpaceDim::Set | LocalSpaceDim::In | LocalSpaceDim::Out
        )
        && any_marked;
    if single_visible {
        sort_relation_inequalities_like_c(core);
        if substitute_detected_relation_modulo(core, dimension, position) {
            return;
        }
    }
    remove_marked_relation_divs(core, &marked);
    if any_marked {
        sort_relation_inequalities_like_c(core);
    }
}

fn merge_relation_local_divisions<'id>(
    left: &mut RelationCore<'id>,
    right: &mut RelationCore<'id>,
) {
    if left.local_space.divs_known() && left.local_space.plain_is_equal(&right.local_space) {
        return;
    }
    let left_count = left.local_space.n_div();
    let right_count = right.local_space.n_div();
    let (merged, left_expansion, right_expansion) =
        left.local_space.merge_for_aff(&right.local_space);
    expand_relation_local_divisions(left, merged.clone(), left_count, &left_expansion);
    expand_relation_local_divisions(right, merged, right_count, &right_expansion);
}

fn expand_relation_local_divisions<'id>(
    core: &mut RelationCore<'id>,
    local_space: LocalSpace<'id>,
    source_count: usize,
    expansion: &[usize],
) {
    core.equalities = expand_relation_rows(
        &core.equalities,
        source_count,
        local_space.n_div(),
        expansion,
    );
    core.inequalities = expand_relation_rows(
        &core.inequalities,
        source_count,
        local_space.n_div(),
        expansion,
    );
    core.local_space = local_space;
}

fn expand_relation_rows(
    rows: &DenseRows,
    source_count: usize,
    destination_count: usize,
    expansion: &[usize],
) -> DenseRows {
    let non_local = rows.columns() - source_count;
    let mut result = DenseRows::empty(non_local + destination_count);
    for row in 0..rows.rows() {
        let source = rows.row(row);
        let mut expanded = vec![Int::zero(); non_local + destination_count];
        expanded[..non_local].clone_from_slice(&source[..non_local]);
        for (source_position, destination_position) in expansion.iter().copied().enumerate() {
            expanded[non_local + destination_position] =
                source[non_local + source_position].clone();
        }
        result.push(expanded);
    }
    result
}

fn eliminate_row_with_equality(row: &[Int], pivot: &[Int], column: usize) -> Vec<Int> {
    let mut pivot_coefficient = pivot[column].0.clone();
    let mut pivot_sign = Integer::from(1);
    if pivot_coefficient < 0 {
        pivot_coefficient = -pivot_coefficient;
        pivot_sign = Integer::from(-1);
    }
    let row_coefficient = row[column].0.clone();
    row.iter()
        .zip(pivot)
        .map(|(value, pivot_value)| {
            Int::from_integer(
                Integer::from(&value.0 * &pivot_coefficient)
                    - Integer::from(Integer::from(&pivot_value.0 * &pivot_sign) * &row_coefficient),
            )
        })
        .collect()
}

fn eliminate_relation_column(
    ctx: &Context<'_>,
    equalities: &mut DenseRows,
    inequalities: &mut DenseRows,
    column: usize,
) -> bool {
    if let Some(pivot_position) =
        (0..equalities.rows()).find(|row| !equalities.row(*row)[column].is_zero())
    {
        let pivot = equalities.row(pivot_position).to_vec();
        let columns = equalities.columns();
        let mut next_equalities = DenseRows::empty(columns);
        for row in 0..equalities.rows() {
            if row == pivot_position {
                continue;
            }
            let source = equalities.row(row);
            next_equalities.push(if source[column].is_zero() {
                source.to_vec()
            } else {
                eliminate_row_with_equality(source, &pivot, column)
            });
        }
        let mut next_inequalities = DenseRows::empty(columns);
        for row in 0..inequalities.rows() {
            let source = inequalities.row(row);
            next_inequalities.push(if source[column].is_zero() {
                source.to_vec()
            } else {
                eliminate_row_with_equality(source, &pivot, column)
            });
        }
        *equalities = next_equalities;
        *inequalities = next_inequalities;
        return false;
    }

    let columns = inequalities.columns();
    let mut positive = Vec::new();
    let mut negative = Vec::new();
    let mut result = DenseRows::empty(columns);
    for row in 0..inequalities.rows() {
        let source = inequalities.row(row);
        match source[column].0.cmp0() {
            core::cmp::Ordering::Greater => positive.push(source.to_vec()),
            core::cmp::Ordering::Less => negative.push(source.to_vec()),
            core::cmp::Ordering::Equal => result.push(source.to_vec()),
        }
    }
    for lower in &positive {
        for upper in &negative {
            // One charge per generated Fourier-Motzkin inequality pair.
            ctx.charge_work();
            let lower_factor = -upper[column].0.clone();
            let upper_factor = lower[column].0.clone();
            result.push(
                lower
                    .iter()
                    .zip(upper)
                    .map(|(left, right)| {
                        Int::from_integer(
                            Integer::from(&left.0 * &lower_factor)
                                + Integer::from(&right.0 * &upper_factor),
                        )
                    })
                    .collect(),
            );
        }
    }
    let combined_bounds = !positive.is_empty() && !negative.is_empty();
    *inequalities = result;
    combined_bounds
}

fn eliminate_relation_columns(core: &mut RelationCore<'_>, column: usize, count: usize) -> bool {
    let ctx = core.local_space.ctx().clone();
    let mut combined_bounds = false;
    for current in (column..column + count).rev() {
        ctx.checkpoint();
        combined_bounds |=
            eliminate_relation_column(&ctx, &mut core.equalities, &mut core.inequalities, current);
    }
    combined_bounds
}

fn transfer_rows_to_new_locals(
    rows: &mut DenseRows,
    source: usize,
    local: usize,
    count: usize,
    remove: bool,
) {
    rows.insert_columns(local, count);
    for row in 0..rows.rows() {
        let values = rows.row_mut(row);
        for offset in 0..count {
            values[local + offset] = core::mem::replace(&mut values[source + offset], Int::zero());
        }
    }
    if remove {
        rows.drop_columns(source, count);
    }
}

fn relation_project_dims(
    core: &mut RelationCore<'_>,
    dimension: SpaceDim,
    position: usize,
    count: usize,
    remove: bool,
) {
    let size = core
        .local_space
        .space()
        .dim(dimension)
        .expect("dimension category is invalid for this relation");
    let end = position
        .checked_add(count)
        .expect("dimension range overflow");
    assert!(end <= size, "dimension range out of bounds");
    if count == 0 {
        if remove {
            core.drop_dims(dimension, position, count);
        }
        return;
    }
    let source = relation_column(&core.local_space, dimension, position);
    let unused = (0..core.equalities.rows()).all(|row| {
        core.equalities.row(row)[source..source + count]
            .iter()
            .all(Int::is_zero)
    }) && (0..core.inequalities.rows()).all(|row| {
        core.inequalities.row(row)[source..source + count]
            .iter()
            .all(Int::is_zero)
    }) && !core
        .local_space
        .divs_involving(
            match dimension {
                SpaceDim::Param => LocalSpaceDim::Param,
                SpaceDim::Set => LocalSpaceDim::Set,
                SpaceDim::In => LocalSpaceDim::In,
                SpaceDim::Out => LocalSpaceDim::Out,
            },
            position,
            count,
        )
        .into_iter()
        .any(core::convert::identity);
    if unused {
        if remove {
            core.drop_dims(dimension, position, count);
        }
        return;
    }
    if core.is_rational() {
        core.local_space
            .forget_divisions_involving_space_dims(dimension, position, count);
        let combined_bounds = eliminate_relation_columns(core, source, count);
        if remove {
            core.drop_dims(dimension, position, count);
        }
        if combined_bounds {
            core.remove_semantic_redundancies(true);
        } else {
            core.normalize_and_remove_redundancies(true);
        }
        return;
    }

    core.local_space.ctx().checkpoint();
    let local = core
        .local_space
        .layout()
        .range(CoeffCategory::Local, 1)
        .start;
    core.local_space
        .existentialize_space_dims_mut(dimension, position, count, remove);
    transfer_rows_to_new_locals(&mut core.equalities, source, local, count, remove);
    transfer_rows_to_new_locals(&mut core.inequalities, source, local, count, remove);
    core.invalidate(RelationChange::CoordinateLayoutChanged);
    let remaining = eliminate_unit_local_equalities_in_range(core, 0, count);
    project_relation_local_divs_in_place(core, 0, remaining);
    drop_redundant_relation_divs(core);
    simplify_projected_relation_divisions(core);
}

fn relation_remove_local_divs_raw(core: &mut RelationCore<'_>, position: usize, count: usize) {
    let end = position
        .checked_add(count)
        .expect("local division range overflow");
    assert!(
        end <= core.local_space.n_div(),
        "local division range out of bounds"
    );
    if count == 0 {
        return;
    }
    let column = core
        .local_space
        .layout()
        .range(CoeffCategory::Local, 1)
        .start
        + position;
    core.local_space
        .forget_divisions_involving_local_divs(position, count);
    let combined_bounds = eliminate_relation_columns(core, column, count);
    core.drop_local_divs(position, count);
    if combined_bounds {
        core.remove_semantic_redundancies(true);
    } else {
        core.normalize_and_remove_redundancies(true);
    }
}

fn relation_remove_local_divs(core: &mut RelationCore<'_>, position: usize, count: usize) {
    if count == 0 {
        return;
    }
    relation_remove_local_divs_raw(core, position, count);
    simplify_known_unit_divisions(core);
}

fn append_rows(destination: &mut DenseRows, source: &DenseRows) {
    assert_eq!(
        destination.columns(),
        source.columns(),
        "row width mismatch"
    );
    for row in 0..source.rows() {
        destination.push(source.row(row).to_vec());
    }
}

fn intersect_relation_cores<'id>(
    mut left: RelationCore<'id>,
    mut right: RelationCore<'id>,
) -> RelationCore<'id> {
    merge_relation_local_divisions(&mut left, &mut right);
    if left.is_explicit_empty() || right.is_explicit_empty() {
        return RelationCore::empty(left.local_space);
    }
    append_rows(&mut left.equalities, &right.equalities);
    append_rows(&mut left.inequalities, &right.inequalities);
    left.set_rational(left.is_rational() && right.is_rational());
    left.normalize_and_remove_redundancies(true);
    left
}

fn mapped_system_row(row: &[Integer], mapping: &[usize], variables: usize) -> Vec<Int> {
    assert_eq!(
        row.len(),
        mapping.len() + 1,
        "system mapping width mismatch"
    );
    let mut result = vec![Int::zero(); variables + 1];
    result[0] = Int::from_integer(row[0].clone());
    for (source, destination) in mapping.iter().copied().enumerate() {
        result[1 + destination].0 += &row[1 + source];
    }
    result
}

fn eliminate_unit_local_equalities_in_range(
    core: &mut RelationCore<'_>,
    position: usize,
    mut count: usize,
) -> usize {
    assert!(
        position
            .checked_add(count)
            .is_some_and(|end| end <= core.local_space.n_div()),
        "local division range out of bounds"
    );
    loop {
        let local_start = core
            .local_space
            .layout()
            .range(CoeffCategory::Local, 1)
            .start;
        let pivot = (position..position + count)
            .filter(|local| !core.local_space.div_is_known(*local))
            .find_map(|local| {
                let column = local_start + local;
                (0..core.equalities.rows())
                    .find(|row| {
                        let coefficient = &core.equalities.row(*row)[column].0;
                        coefficient == &1 || coefficient == &-1
                    })
                    .map(|row| (local, column, row))
            });
        let Some((local, column, pivot_position)) = pivot else {
            return count;
        };
        let pivot = core.equalities.row(pivot_position).to_vec();
        core.local_space
            .substitute_unit_local_equality_mut(local, &pivot);
        let columns = core.equalities.columns();
        let mut equalities = DenseRows::empty(columns);
        for row in 0..core.equalities.rows() {
            if row == pivot_position {
                continue;
            }
            let source = core.equalities.row(row);
            equalities.push(if source[column].is_zero() {
                source.to_vec()
            } else {
                eliminate_row_with_equality(source, &pivot, column)
            });
        }
        let mut inequalities = DenseRows::empty(columns);
        for row in 0..core.inequalities.rows() {
            let source = core.inequalities.row(row);
            inequalities.push(if source[column].is_zero() {
                source.to_vec()
            } else {
                eliminate_row_with_equality(source, &pivot, column)
            });
        }
        core.equalities = equalities;
        core.inequalities = inequalities;
        core.drop_local_divs(local, 1);
        count -= 1;
    }
}

fn eliminate_unit_local_equalities(core: &mut RelationCore<'_>) {
    let count = core.local_space.n_div();
    let _ = eliminate_unit_local_equalities_in_range(core, 0, count);
}

fn relation_from_mapped_systems<'id>(
    target_space: Space<'id>,
    local_count: usize,
    systems: impl IntoIterator<Item = (crate::solver::LinearSystem, Vec<usize>)>,
    extra_equalities: impl IntoIterator<Item = Vec<Int>>,
) -> RelationCore<'id> {
    let mut local_space = LocalSpace::from(target_space);
    local_space.insert_local_divs_mut(0, local_count);
    let columns = local_space.layout().constraint_width();
    let variables = columns - 1;
    let mut result = RelationCore::universe(local_space);
    let mut all_rational = true;
    for (system, mapping) in systems {
        assert_eq!(
            system.variables,
            mapping.len(),
            "system mapping arity mismatch"
        );
        all_rational &= !system.integer;
        for row in &system.equalities {
            result
                .equalities
                .push(mapped_system_row(row, &mapping, variables));
        }
        for row in &system.inequalities {
            result
                .inequalities
                .push(mapped_system_row(row, &mapping, variables));
        }
    }
    for equality in extra_equalities {
        assert_eq!(equality.len(), columns, "extra equality width mismatch");
        result.equalities.push(equality);
    }
    result.set_rational(all_rational);
    eliminate_unit_local_equalities(&mut result);
    result.normalize_and_remove_redundancies(true);
    result
}

fn same_visible_mapping(
    core: &RelationCore<'_>,
    target_visible: usize,
    local_offset: usize,
) -> Vec<usize> {
    let source_visible = core.local_space.layout().variable_width() - core.local_space.n_div();
    assert_eq!(
        source_visible, target_visible,
        "visible relation arity mismatch"
    );
    let mut mapping = (0..target_visible).collect::<Vec<_>>();
    mapping.extend(
        (0..core.local_space.n_div()).map(|position| target_visible + local_offset + position),
    );
    mapping
}

fn intersect_parameter_relation<'id>(
    main: RelationCore<'id>,
    params: RelationCore<'id>,
) -> RelationCore<'id> {
    let target_space = main.local_space.space().clone();
    let target_visible = target_space.total_dim();
    let main_locals = main.local_space.n_div();
    let param_locals = params.local_space.n_div();
    let mut main_mapping = (0..target_visible).collect::<Vec<_>>();
    main_mapping.extend((0..main_locals).map(|position| target_visible + position));
    let mut param_mapping = (0..target_space.n_param()).collect::<Vec<_>>();
    param_mapping.extend((0..param_locals).map(|position| target_visible + main_locals + position));
    relation_from_mapped_systems(
        target_space,
        main_locals + param_locals,
        [
            (relation_system(&main), main_mapping),
            (relation_system(&params), param_mapping),
        ],
        core::iter::empty(),
    )
}
fn parameter_context_relation<'id>(
    target: &RelationCore<'id>,
    params: RelationCore<'id>,
) -> RelationCore<'id> {
    intersect_parameter_relation(RelationCore::universe(target.local_space.clone()), params)
}

fn lift_basic_set_core<'id>(core: &RelationCore<'id>) -> RelationCore<'id> {
    let n_div = core.local_space.n_div();
    let set_space =
        SetSpace::try_from_space(core.local_space.space().clone()).expect("basic set space");
    let n_set = set_space
        .as_space()
        .dim(SpaceDim::Set)
        .expect("set dimensions");
    let target_space = set_space.insert_set_dims(n_set, n_div).into_space();
    let mapping = (0..core.local_space.layout().variable_width()).collect::<Vec<_>>();
    relation_from_mapped_systems(
        target_space,
        0,
        [(relation_system(core), mapping)],
        core::iter::empty(),
    )
}

fn apply_basic_set_core<'id>(
    set: &RelationCore<'id>,
    relation: &RelationCore<'id>,
) -> RelationCore<'id> {
    let n_param = set.local_space.space().n_param();
    let n_input = set
        .local_space
        .space()
        .dim(SpaceDim::Set)
        .expect("set dimensions");
    let n_output = relation
        .local_space
        .space()
        .dim(SpaceDim::Out)
        .expect("map range dimensions");
    let set_locals = set.local_space.n_div();
    let map_locals = relation.local_space.n_div();
    let target_space = MapSpace::try_from_space(relation.local_space.space().clone())
        .expect("map space")
        .range()
        .into_space();
    let target_visible = n_param + n_output;
    let hidden_input = target_visible;
    let mut set_mapping = (0..n_param).collect::<Vec<_>>();
    set_mapping.extend((0..n_input).map(|position| hidden_input + position));
    set_mapping.extend((0..set_locals).map(|position| hidden_input + n_input + position));
    let mut map_mapping = (0..n_param).collect::<Vec<_>>();
    map_mapping.extend((0..n_input).map(|position| hidden_input + position));
    map_mapping.extend((0..n_output).map(|position| n_param + position));
    map_mapping
        .extend((0..map_locals).map(|position| hidden_input + n_input + set_locals + position));
    relation_from_mapped_systems(
        target_space,
        n_input + set_locals + map_locals,
        [
            (relation_system(set), set_mapping),
            (relation_system(relation), map_mapping),
        ],
        core::iter::empty(),
    )
}

fn apply_basic_map_range_core<'id>(
    source: &RelationCore<'id>,
    transform: &RelationCore<'id>,
) -> RelationCore<'id> {
    let n_param = source.local_space.space().n_param();
    let n_domain = source
        .local_space
        .space()
        .dim(SpaceDim::In)
        .expect("map domain dimensions");
    let n_middle = source
        .local_space
        .space()
        .dim(SpaceDim::Out)
        .expect("map range dimensions");
    let n_range = transform
        .local_space
        .space()
        .dim(SpaceDim::Out)
        .expect("transform range dimensions");
    let source_locals = source.local_space.n_div();
    let transform_locals = transform.local_space.n_div();
    let source_space =
        MapSpace::try_from_space(source.local_space.space().clone()).expect("map space");
    let transform_space =
        MapSpace::try_from_space(transform.local_space.space().clone()).expect("map space");
    let target_space =
        MapSpace::from_domain_and_range(source_space.domain(), transform_space.range())
            .into_space();
    let target_visible = n_param + n_domain + n_range;
    let hidden_middle = target_visible;
    let mut source_mapping = (0..n_param + n_domain).collect::<Vec<_>>();
    source_mapping.extend((0..n_middle).map(|position| hidden_middle + position));
    source_mapping.extend((0..source_locals).map(|position| hidden_middle + n_middle + position));
    let mut transform_mapping = (0..n_param).collect::<Vec<_>>();
    transform_mapping.extend((0..n_middle).map(|position| hidden_middle + position));
    transform_mapping.extend((0..n_range).map(|position| n_param + n_domain + position));
    transform_mapping.extend(
        (0..transform_locals).map(|position| hidden_middle + n_middle + source_locals + position),
    );
    relation_from_mapped_systems(
        target_space,
        n_middle + source_locals + transform_locals,
        [
            (relation_system(source), source_mapping),
            (relation_system(transform), transform_mapping),
        ],
        core::iter::empty(),
    )
}

fn apply_basic_map_domain_core<'id>(
    source: &RelationCore<'id>,
    transform: &RelationCore<'id>,
) -> RelationCore<'id> {
    let n_param = source.local_space.space().n_param();
    let n_middle = source
        .local_space
        .space()
        .dim(SpaceDim::In)
        .expect("map domain dimensions");
    let n_domain = transform
        .local_space
        .space()
        .dim(SpaceDim::Out)
        .expect("transform range dimensions");
    let n_range = source
        .local_space
        .space()
        .dim(SpaceDim::Out)
        .expect("map range dimensions");
    let source_locals = source.local_space.n_div();
    let transform_locals = transform.local_space.n_div();
    let source_space =
        MapSpace::try_from_space(source.local_space.space().clone()).expect("map space");
    let transform_space =
        MapSpace::try_from_space(transform.local_space.space().clone()).expect("map space");
    let target_space =
        MapSpace::from_domain_and_range(transform_space.range(), source_space.range()).into_space();
    let target_visible = n_param + n_domain + n_range;
    let hidden_middle = target_visible;
    let mut source_mapping = (0..n_param).collect::<Vec<_>>();
    source_mapping.extend((0..n_middle).map(|position| hidden_middle + position));
    source_mapping.extend((0..n_range).map(|position| n_param + n_domain + position));
    source_mapping.extend((0..source_locals).map(|position| hidden_middle + n_middle + position));
    let mut transform_mapping = (0..n_param).collect::<Vec<_>>();
    transform_mapping.extend((0..n_middle).map(|position| hidden_middle + position));
    transform_mapping.extend((0..n_domain).map(|position| n_param + position));
    transform_mapping.extend(
        (0..transform_locals).map(|position| hidden_middle + n_middle + source_locals + position),
    );
    relation_from_mapped_systems(
        target_space,
        n_middle + source_locals + transform_locals,
        [
            (relation_system(source), source_mapping),
            (relation_system(transform), transform_mapping),
        ],
        core::iter::empty(),
    )
}

fn sum_basic_map_cores<'id>(
    left: &RelationCore<'id>,
    right: &RelationCore<'id>,
) -> RelationCore<'id> {
    let n_param = left.local_space.space().n_param();
    let n_input = left
        .local_space
        .space()
        .dim(SpaceDim::In)
        .expect("map domain dimensions");
    let n_output = left
        .local_space
        .space()
        .dim(SpaceDim::Out)
        .expect("map range dimensions");
    let left_locals = left.local_space.n_div();
    let right_locals = right.local_space.n_div();
    let target_space = left.local_space.space().clone();
    let target_visible = n_param + n_input + n_output;
    let left_output = target_visible;
    let right_output = left_output + n_output;
    let left_local = right_output + n_output;
    let right_local = left_local + left_locals;
    let mut left_mapping = (0..n_param + n_input).collect::<Vec<_>>();
    left_mapping.extend((0..n_output).map(|position| left_output + position));
    left_mapping.extend((0..left_locals).map(|position| left_local + position));
    let mut right_mapping = (0..n_param + n_input).collect::<Vec<_>>();
    right_mapping.extend((0..n_output).map(|position| right_output + position));
    right_mapping.extend((0..right_locals).map(|position| right_local + position));
    let columns = 1 + target_visible + 2 * n_output + left_locals + right_locals;
    let equalities = (0..n_output).map(|position| {
        let mut row = vec![Int::zero(); columns];
        row[1 + n_param + n_input + position] = Int::one();
        row[1 + left_output + position] = Int::from_i64(-1);
        row[1 + right_output + position] = Int::from_i64(-1);
        row
    });
    relation_from_mapped_systems(
        target_space,
        2 * n_output + left_locals + right_locals,
        [
            (relation_system(left), left_mapping),
            (relation_system(right), right_mapping),
        ],
        equalities,
    )
}

#[derive(Clone, Copy)]
enum MapEndpoint {
    Domain,
    Range,
}

#[derive(Clone, Copy)]
enum MapFactor {
    DomainDomain,
    DomainRange,
    RangeDomain,
    RangeRange,
}

fn intersect_map_endpoint_core<'id>(
    map: &RelationCore<'id>,
    set: &RelationCore<'id>,
    endpoint: MapEndpoint,
) -> RelationCore<'id> {
    let n_param = map.local_space.space().n_param();
    let n_input = map
        .local_space
        .space()
        .dim(SpaceDim::In)
        .expect("map domain dimensions");
    let n_output = map
        .local_space
        .space()
        .dim(SpaceDim::Out)
        .expect("map range dimensions");
    let map_locals = map.local_space.n_div();
    let set_locals = set.local_space.n_div();
    let target_space = map.local_space.space().clone();
    let target_visible = n_param + n_input + n_output;
    let map_mapping = same_visible_mapping(map, target_visible, 0);
    let endpoint_start = match endpoint {
        MapEndpoint::Domain => n_param,
        MapEndpoint::Range => n_param + n_input,
    };
    let endpoint_count = match endpoint {
        MapEndpoint::Domain => n_input,
        MapEndpoint::Range => n_output,
    };
    let mut set_mapping = (0..n_param).collect::<Vec<_>>();
    set_mapping.extend((0..endpoint_count).map(|position| endpoint_start + position));
    set_mapping.extend((0..set_locals).map(|position| target_visible + map_locals + position));
    relation_from_mapped_systems(
        target_space,
        map_locals + set_locals,
        [
            (relation_system(map), map_mapping),
            (relation_system(set), set_mapping),
        ],
        core::iter::empty(),
    )
}
fn map_endpoint_context_core<'id>(
    map: &RelationCore<'id>,
    set: &RelationCore<'id>,
    endpoint: MapEndpoint,
) -> RelationCore<'id> {
    intersect_map_endpoint_core(
        &RelationCore::universe(map.local_space.clone()),
        set,
        endpoint,
    )
}

fn deltas_basic_map_core<'id>(map: &RelationCore<'id>) -> RelationCore<'id> {
    let n_param = map.local_space.space().n_param();
    let n = map
        .local_space
        .space()
        .dim(SpaceDim::In)
        .expect("map domain dimensions");
    let n_local = map.local_space.n_div();

    let target_space = MapSpace::try_from_space(map.local_space.space().clone())
        .expect("map space")
        .domain()
        .into_space();
    let target_visible = n_param + n;
    let hidden_domain = target_visible;
    let hidden_range = hidden_domain + n;
    let hidden_local = hidden_range + n;
    let mut mapping = (0..n_param).collect::<Vec<_>>();
    mapping.extend((0..n).map(|position| hidden_domain + position));
    mapping.extend((0..n).map(|position| hidden_range + position));
    mapping.extend((0..n_local).map(|position| hidden_local + position));
    let columns = 1 + target_visible + 2 * n + n_local;
    let equalities = (0..n).map(|position| {
        let mut row = vec![Int::zero(); columns];
        row[1 + n_param + position] = Int::one();
        row[1 + hidden_domain + position] = Int::one();
        row[1 + hidden_range + position] = Int::from_i64(-1);
        row
    });
    relation_from_mapped_systems(
        target_space,
        2 * n + n_local,
        [(relation_system(map), mapping)],
        equalities,
    )
}

fn deltas_map_basic_map_core<'id>(map: &RelationCore<'id>) -> RelationCore<'id> {
    let n_param = map.local_space.space().n_param();
    let n = map
        .local_space
        .space()
        .dim(SpaceDim::In)
        .expect("map domain dimensions");
    let n_local = map.local_space.n_div();
    let map_space = MapSpace::try_from_space(map.local_space.space().clone()).expect("map space");
    let delta_space = map_space.clone().domain();
    let wrapped_domain = map_space.wrap();
    let target_space = MapSpace::from_domain_and_range(wrapped_domain, delta_space).into_space();
    let target_visible = n_param + 2 * n + n;
    let mut mapping = (0..n_param + 2 * n).collect::<Vec<_>>();
    mapping.extend((0..n_local).map(|position| target_visible + position));
    let columns = 1 + target_visible + n_local;
    let equalities = (0..n).map(|position| {
        let mut row = vec![Int::zero(); columns];
        row[1 + n_param + position] = Int::one();
        row[1 + n_param + n + position] = Int::from_i64(-1);
        row[1 + n_param + 2 * n + position] = Int::one();
        row
    });
    relation_from_mapped_systems(
        target_space,
        n_local,
        [(relation_system(map), mapping)],
        equalities,
    )
}

fn multi_aff_graph<'id>(function: &MultiAff<'id>) -> BasicMap<'id> {
    let n_param = function.space().n_param();
    let n_domain = function
        .space()
        .dim(SpaceDim::In)
        .expect("multi-affine domain");
    let n_range = function
        .space()
        .dim(SpaceDim::Out)
        .expect("multi-affine range");
    let target_visible = n_param + n_domain + n_range;
    let mut systems = Vec::with_capacity(n_range);
    let mut local_count = 0;
    for (position, affine) in function.iter().enumerate() {
        let Ok(graph) = affine.clone().try_into_basic_map() else {
            let space =
                MapSpace::try_from_space(function.space().clone()).expect("multi-affine map space");
            return BasicMap::empty(space);
        };
        let graph_locals = graph.local_space().n_div();
        let mut mapping = (0..n_param + n_domain).collect::<Vec<_>>();
        mapping.push(n_param + n_domain + position);
        mapping.extend((0..graph_locals).map(|local| target_visible + local_count + local));
        systems.push((relation_system(&graph.core), mapping));
        local_count += graph_locals;
    }
    BasicMap::from_core(crate::cow::new(relation_from_mapped_systems(
        function.space().clone(),
        local_count,
        systems,
        core::iter::empty(),
    )))
}

fn relation_system(core: &RelationCore<'_>) -> crate::solver::LinearSystem {
    let variables = core.local_space.layout().constraint_width() - 1;
    let mut inequalities = Vec::with_capacity(core.inequalities.rows());
    for row in 0..core.inequalities.rows() {
        inequalities.push(
            core.inequalities
                .row(row)
                .iter()
                .map(|value| value.0.clone())
                .collect(),
        );
    }
    let mut equalities = Vec::with_capacity(core.equalities.rows());
    for row in 0..core.equalities.rows() {
        equalities.push(
            core.equalities
                .row(row)
                .iter()
                .map(|value| value.0.clone())
                .collect(),
        );
    }
    crate::solver::LinearSystem {
        variables,
        inequalities,
        equalities,
        integer: !core.is_rational(),
    }
}
fn inequality_violation_formula(
    variables: usize,
    integer: bool,
    expression: Vec<Integer>,
) -> Formula {
    let mut row = expression
        .into_iter()
        .map(|coefficient| -coefficient)
        .collect::<Vec<_>>();
    let kind = if integer {
        row[0] -= 1;
        AtomKind::NonStrict
    } else {
        AtomKind::Strict
    };
    Formula::from_disjuncts(
        variables,
        integer,
        vec![Conjunction {
            variables,
            atoms: vec![LinearAtom { kind, row }],
        }],
    )
}

fn relation_inequality_is_implicit_equality(core: &RelationCore<'_>, position: usize) -> bool {
    let system = relation_system(core);
    let expression = core.inequalities.row(position);
    let expression = expression
        .iter()
        .map(|coefficient| coefficient.0.clone())
        .collect::<Vec<_>>();
    let nonzero = expression_nonzero_formula(system.variables, system.integer, expression);
    !Formula::from_linear_system(&system)
        .and(core.local_space.ctx(), nonzero)
        .is_feasible(core.local_space.ctx())
}

fn relation_inequality_is_tableau_equality(
    core: &RelationCore<'_>,
    position: usize,
) -> bool {
    let mut system = relation_system(core);
    system.integer = false;
    let mut row = core
        .inequalities
        .row(position)
        .iter()
        .map(|coefficient| coefficient.0.clone())
        .collect::<Vec<_>>();
    let kind = if core.is_rational() {
        AtomKind::Strict
    } else {
        row[0] -= 1;
        AtomKind::NonStrict
    };
    let positive = Formula::from_disjuncts(
        system.variables,
        false,
        vec![Conjunction {
            variables: system.variables,
            atoms: vec![LinearAtom { kind, row }],
        }],
    );
    !Formula::from_linear_system(&system)
        .and(core.local_space.ctx(), positive)
        .is_feasible(core.local_space.ctx())
}

fn relation_row_is_implied_without(
    core: &RelationCore<'_>,
    equality: bool,
    position: usize,
    integer: bool,
) -> bool {
    let mut system = relation_system(core);
    system.integer = integer;
    let expression = if equality {
        system.equalities.remove(position)
    } else {
        system.inequalities.remove(position)
    };
    let violation = if equality {
        expression_nonzero_formula(system.variables, integer, expression)
    } else {
        inequality_violation_formula(system.variables, integer, expression)
    };
    !Formula::from_linear_system(&system)
        .and(core.local_space.ctx(), violation)
        .is_feasible(core.local_space.ctx())
}
fn relation_row_is_implied_with_context(
    value: &RelationCore<'_>,
    context: &RelationCore<'_>,
    equality: bool,
    position: usize,
) -> bool {
    let integer = !value.is_rational() || !context.is_rational();
    let mut value_system = relation_system(value);
    value_system.integer = integer;
    let expression = if equality {
        value_system.equalities.remove(position)
    } else {
        value_system.inequalities.remove(position)
    };
    let mut context_system = relation_system(context);
    context_system.integer = integer;
    let base = Formula::from_linear_system(&value_system).and(
        value.local_space.ctx(),
        Formula::from_linear_system(&context_system),
    );
    let violation = if equality {
        expression_nonzero_formula(value_system.variables, integer, expression)
    } else {
        inequality_violation_formula(value_system.variables, integer, expression)
    };
    !base
        .and(value.local_space.ctx(), violation)
        .is_feasible(value.local_space.ctx())
}

fn relation_row_is_implied_by_context(
    value: &RelationCore<'_>,
    context: &RelationCore<'_>,
    equality: bool,
    position: usize,
) -> bool {
    let integer = !value.is_rational() || !context.is_rational();
    let expression = if equality {
        value.equalities.row(position)
    } else {
        value.inequalities.row(position)
    }
    .iter()
    .map(|coefficient| coefficient.0.clone())
    .collect::<Vec<_>>();
    let mut context_system = relation_system(context);
    context_system.integer = integer;
    let violation = if equality {
        expression_nonzero_formula(context_system.variables, integer, expression)
    } else {
        inequality_violation_formula(context_system.variables, integer, expression)
    };
    !Formula::from_linear_system(&context_system)
        .and(value.local_space.ctx(), violation)
        .is_feasible(value.local_space.ctx())
}

fn relation_inequality_is_equality_with_context(
    value: &RelationCore<'_>,
    context: &RelationCore<'_>,
    position: usize,
) -> bool {
    let integer = !value.is_rational() || !context.is_rational();
    let mut value_system = relation_system(value);
    value_system.integer = integer;
    let expression = value_system.inequalities[position].clone();
    let mut context_system = relation_system(context);
    context_system.integer = integer;
    let base = Formula::from_linear_system(&value_system).and(
        value.local_space.ctx(),
        Formula::from_linear_system(&context_system),
    );
    !base
        .and(
            value.local_space.ctx(),
            expression_nonzero_formula(value_system.variables, integer, expression),
        )
        .is_feasible(value.local_space.ctx())
}

fn affine_lattice_has_integer_point(core: &RelationCore<'_>) -> bool {
    let variables = core.local_space.layout().constraint_width() - 1;
    let equalities = (0..core.equalities.rows())
        .map(|row| {
            core.equalities
                .row(row)
                .iter()
                .map(|coefficient| coefficient.0.clone())
                .collect::<Vec<_>>()
        })
        .collect();
    crate::solver::LinearSystem {
        variables,
        inequalities: Vec::new(),
        equalities,
        integer: true,
    }
    .feasible_sample(core.local_space.ctx())
    .is_some()
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum GistAffineLattice {
    Ready,
    RationallyEmpty,
    IntegrallyEmpty,
}

fn tighten_gist_inequalities_to_affine_lattice(
    value: &mut RelationCore<'_>,
    affine_value: &RelationCore<'_>,
    context: &RelationCore<'_>,
) -> GistAffineLattice {
    let variables = value.local_space.layout().constraint_width() - 1;
    let mut equalities = Vec::with_capacity(
        affine_value.equalities.rows() + context.equalities.rows(),
    );
    for rows in [&affine_value.equalities, &context.equalities] {
        for row in 0..rows.rows() {
            equalities.push(
                rows.row(row)
                    .iter()
                    .map(|coefficient| coefficient.0.clone())
                    .collect::<Vec<_>>(),
            );
        }
    }
    if equalities.is_empty() {
        return GistAffineLattice::Ready;
    }
    let system = crate::solver::LinearSystem {
        variables,
        inequalities: Vec::new(),
        equalities: equalities.clone(),
        integer: true,
    };
    let mut rational_system = system.clone();
    rational_system.integer = false;
    if rational_system
        .feasible_sample(value.local_space.ctx())
        .is_none()
    {
        return GistAffineLattice::RationallyEmpty;
    }
    let Some(sample) = system.feasible_sample(value.local_space.ctx()) else {
        return GistAffineLattice::IntegrallyEmpty;
    };
    let sample = sample
        .iter()
        .map(|coordinate| {
            crate::solver::rational_integer(coordinate)
                .expect("integer affine sample must have integral coordinates")
        })
        .collect::<Vec<_>>();

    let kernel = if equalities.is_empty() {
        IntMat::identity(value.local_space.ctx(), variables)
    } else {
        let mut matrix = IntMat::zero(
            value.local_space.ctx(),
            equalities.len(),
            variables,
        );
        for (row, equality) in equalities.iter().enumerate() {
            for (column, coefficient) in equality[1..].iter().enumerate() {
                matrix = matrix.set_element(
                    row,
                    column,
                    Val::from_integer(value.local_space.ctx(), coefficient.clone()),
                );
            }
        }
        matrix.right_kernel()
    };

    for row in 0..value.inequalities.rows() {
        let source = value.inequalities.row(row);
        let mut offset = source[0].0.clone();
        for (coefficient, coordinate) in source[1..].iter().zip(&sample) {
            offset += Integer::from(&coefficient.0 * coordinate);
        }
        let mut stride = Integer::from(0);
        for basis in 0..kernel.cols() {
            let mut step = Integer::from(0);
            for (variable, coefficient) in source[1..].iter().enumerate() {
                let basis_value = kernel
                    .element(variable, basis)
                    .into_storage_integer();
                step += Integer::from(&coefficient.0 * basis_value);
            }
            stride = integer_gcd(stride, step);
            if stride == 1 {
                break;
            }
        }
        if stride <= 1 {
            continue;
        }
        let mut remainder = Integer::from(&offset % &stride);
        if remainder < 0 {
            remainder += &stride;
        }
        value.inequalities.row_mut(row)[0].0 -= remainder;
    }
    GistAffineLattice::Ready
}

fn projected_gist_context_equalities(
    value: &RelationCore<'_>,
    context: &RelationCore<'_>,
) -> DenseRows {
    let columns = value.local_space.layout().constraint_width();
    let variables = columns - 1;
    let mut involved = vec![false; variables];
    for rows in [&value.equalities, &value.inequalities] {
        for row in 0..rows.rows() {
            for (variable, coefficient) in rows.row(row)[1..].iter().enumerate() {
                involved[variable] |= !coefficient.is_zero();
            }
        }
    }

    let mut equalities = context.equalities.clone();
    let mut inequalities = DenseRows::empty(columns);
    let ctx = value.local_space.ctx().clone();
    for (variable, involved) in involved.into_iter().enumerate() {
        if !involved {
            eliminate_relation_column(
                &ctx,
                &mut equalities,
                &mut inequalities,
                1 + variable,
            );
        }
    }
    let (equalities, _, _) = canonicalize_relation_rows(
        &equalities,
        &inequalities,
        columns,
        false,
        context.is_rational(),
    );
    equalities
}


fn gist_relation_core<'id>(
    mut value: RelationCore<'id>,
    mut context: RelationCore<'id>,
) -> RelationCore<'id> {
    merge_relation_local_divisions(&mut value, &mut context);
    if !value.is_explicit_empty()
        && value.equalities.rows() == 0
        && value.inequalities.rows() == 0
    {
        return value;
    }
    if context.is_explicit_empty() {
        return RelationCore::universe(value.local_space);
    }

    value.remove_semantic_redundancies(true);
    context.remove_semantic_redundancies(true);
    if relation_is_empty(&context) {
        return RelationCore::universe(value.local_space);
    }
    if value.canonicalize_semantic_empty() {
        return value;
    }

    let mut affine_value = value.clone();
    affine_value.detect_implicit_equalities();
    let mut affine_context = context.clone();
    affine_context.detect_implicit_equalities();
    let projected_equalities =
        projected_gist_context_equalities(&affine_value, &affine_context);
    let mut semantic_intersection =
        intersect_relation_cores(affine_value.clone(), affine_context.clone());
    let intersection_empty =
        semantic_intersection.canonicalize_semantic_empty();
    let value_lattice_has_integer_point =
        affine_lattice_has_integer_point(&affine_value);

    value = affine_value.clone();
    context = affine_context;
    sort_relation_inequalities_like_c(&mut value);
    let lattice = tighten_gist_inequalities_to_affine_lattice(
        &mut value,
        &affine_value,
        &context,
    );
    match lattice {
        GistAffineLattice::RationallyEmpty => {
            debug_assert!(intersection_empty);
            return semantic_intersection;
        }
        GistAffineLattice::IntegrallyEmpty
            if !value_lattice_has_integer_point
                || (intersection_empty && projected_equalities.rows() != 0) =>
        {
            return RelationCore::empty(value.local_space);
        }
        GistAffineLattice::Ready | GistAffineLattice::IntegrallyEmpty => {}
    }

    let reduce_using_equalities = projected_equalities.rows() != 0;
    let mut result = if reduce_using_equalities {
        let mut reduction_context =
            RelationCore::universe(context.local_space.clone());
        reduction_context.set_rational(context.is_rational());
        reduction_context.equalities = projected_equalities;
        reduction_context.normalize_and_remove_redundancies(true);
        let mut result = intersect_relation_cores(value, reduction_context);
        result.normalize_and_remove_redundancies(true);
        result
    } else {
        value
    };

    let mut equality = result.equalities.rows();
    while equality != 0 {
        equality -= 1;
        if relation_row_is_implied_by_context(&result, &context, true, equality) {
            swap_remove_relation_row(&mut result.equalities, equality);
        }
    }
    let mut converted_inequality = false;
    let mut inequality = result.inequalities.rows();
    while inequality != 0 {
        inequality -= 1;
        if relation_inequality_is_equality_with_context(
            &result,
            &context,
            inequality,
        ) {
            let row =
                swap_remove_relation_row(&mut result.inequalities, inequality);
            let rational = result.is_rational();
            let (row, impossible) =
                normalize_relation_row(&row, true, rational);
            if impossible {
                let rational = result.is_rational();
                result = RelationCore::empty(result.local_space);
                result.set_rational(rational);
                break;
            }
            result.equalities.push(row);
            converted_inequality = true;
        } else if relation_row_is_implied_with_context(
            &result,
            &context,
            false,
            inequality,
        ) {
            swap_remove_relation_row(&mut result.inequalities, inequality);
        }
    }
    if reduce_using_equalities || converted_inequality {
        result.normalize_and_remove_redundancies(true);
    }
    result
}

fn relation_visible_formula(core: &RelationCore<'_>) -> Formula {
    let variables = core.local_space.layout().constraint_width() - 1;
    let local_count = core.local_space.n_div();
    let visible = variables - local_count;
    let formula = Formula::from_linear_system(&relation_system(core));
    if local_count == 0 {
        formula
    } else {
        formula.project_range(core.local_space.ctx(), visible, local_count)
    }
}
fn expand_nondivisible_atoms(ctx: &Context<'_>, conjunction: Conjunction) -> Vec<Conjunction> {
    let mut branches = vec![Conjunction {
        variables: conjunction.variables,
        atoms: Vec::new(),
    }];
    for atom in conjunction.atoms {
        let AtomKind::NotDivisible(modulus) = atom.kind else {
            for branch in &mut branches {
                branch.atoms.push(atom.clone());
            }
            continue;
        };
        let mut expanded = Vec::new();
        let mut residue = Integer::from(1);
        while residue < modulus {
            for branch in &branches {
                // One charge per residue branch used to materialize a congruence complement.
                ctx.charge_work();
                let mut branch = branch.clone();
                let mut row = atom.row.clone();
                row[0] -= &residue;
                branch.atoms.push(LinearAtom {
                    kind: AtomKind::Divisible(modulus.clone()),
                    row,
                });
                expanded.push(branch);
            }
            residue += 1;
        }
        branches = expanded;
        if branches.is_empty() {
            break;
        }
    }
    branches
}

fn relation_core_from_formula_conjunction_with_local_space<'id>(
    mut local_space: LocalSpace<'id>,
    rational: bool,
    conjunction: Conjunction,
) -> RelationCore<'id> {
    let base_variables = local_space.layout().variable_width();
    assert_eq!(
        conjunction.variables, base_variables,
        "formula and relation variable widths differ"
    );
    let ctx = local_space.ctx().clone();
    for atom in &conjunction.atoms {
        let AtomKind::Divisible(modulus) = &atom.kind else {
            continue;
        };
        let mut numerator = atom
            .row
            .iter()
            .cloned()
            .map(Int::from_integer)
            .collect::<Vec<_>>();
        numerator.resize(
            1 + local_space.space().total_dim() + local_space.n_div(),
            Int::zero(),
        );
        local_space = local_space.add_division(
            Val::from_integer(&ctx, modulus.clone()),
            IntVec::from_ints(&ctx, numerator),
        );
    }

    let mut core = RelationCore::universe(local_space);
    let columns = core.local_space.layout().constraint_width();
    let mut division = 0;
    for atom in conjunction.atoms {
        match atom.kind {
            AtomKind::NonStrict => {
                let mut row = atom
                    .row
                    .into_iter()
                    .map(Int::from_integer)
                    .collect::<Vec<_>>();
                row.resize(columns, Int::zero());
                core.inequalities.push(row);
            }
            AtomKind::Divisible(modulus) => {
                let mut row = atom
                    .row
                    .into_iter()
                    .map(Int::from_integer)
                    .collect::<Vec<_>>();
                row.resize(columns, Int::zero());
                row[1 + base_variables + division].0 -= modulus;
                core.equalities.push(row);
                division += 1;
            }
            AtomKind::Strict => {
                panic!("a strict rational formula cannot be represented by a basic relation")
            }
            AtomKind::NotDivisible(_) => {
                unreachable!("non-divisibility must be expanded before relation construction")
            }
        }
    }
    core.set_rational(rational);
    core.normalize_and_remove_redundancies(true);
    core
}

fn relation_core_from_formula_conjunction<'id>(
    space: Space<'id>,
    rational: bool,
    conjunction: Conjunction,
) -> RelationCore<'id> {
    relation_core_from_formula_conjunction_with_local_space(
        LocalSpace::from(space),
        rational,
        conjunction,
    )
}

fn relation_cores_from_formula<'id>(
    space: Space<'id>,
    rational: bool,
    formula: Formula,
) -> Vec<RelationCore<'id>> {
    assert_eq!(
        formula.variables(),
        space.total_dim(),
        "formula arity mismatch"
    );
    assert_eq!(
        formula.is_integer(),
        !rational,
        "formula numeric domain mismatch"
    );
    let ctx = space.ctx().clone();
    formula
        .into_disjuncts()
        .into_iter()
        .flat_map(|conjunction| expand_nondivisible_atoms(&ctx, conjunction))
        .map(|conjunction| {
            relation_core_from_formula_conjunction(space.clone(), rational, conjunction)
        })
        .collect()
}

fn relation_is_empty(core: &RelationCore<'_>) -> bool {
    core.local_space.ctx().checkpoint();
    if core.is_explicit_empty() {
        return true;
    }
    if core.equalities.rows() == 0 && core.inequalities.rows() == 0 {
        return false;
    }
    !Formula::from_linear_system(&relation_system(core)).is_feasible(core.local_space.ctx())
}

fn rational_relation_integral_singleton(core: &RelationCore<'_>) -> Option<Vec<Integer>> {
    let ctx = core.local_space.ctx();
    let system = relation_system(core);
    let visible = core.local_space.space().total_dim();
    let mut coordinates = Vec::with_capacity(visible);
    for variable in 0..visible {
        let (
            crate::solver::CoordinateBound::Finite(minimum),
            crate::solver::CoordinateBound::Finite(maximum),
        ) = (
            system.coordinate_bound(ctx, variable, true),
            system.coordinate_bound(ctx, variable, false),
        )
        else {
            return None;
        };
        if minimum != maximum {
            return None;
        }
        coordinates.push(crate::solver::rational_integer(&minimum)?);
    }
    Some(coordinates)
}

fn integer_point_formula(coordinates: &[Integer]) -> Formula {
    let mut point = crate::solver::LinearSystem {
        variables: coordinates.len(),
        inequalities: Vec::new(),
        equalities: Vec::with_capacity(coordinates.len()),
        integer: true,
    };
    for (variable, value) in coordinates.iter().enumerate() {
        let mut equality = vec![Integer::from(0); coordinates.len() + 1];
        equality[0] = -value.clone();
        equality[1 + variable] = Integer::from(1);
        point.equalities.push(equality);
    }
    Formula::from_linear_system(&point)
}

fn rational_relation_is_subset_of_integer(
    left: &RelationCore<'_>,
    right: &RelationCore<'_>,
) -> bool {
    let Some(coordinates) = rational_relation_integral_singleton(left) else {
        return false;
    };
    relation_visible_formula(right)
        .and(left.local_space.ctx(), integer_point_formula(&coordinates))
        .is_feasible(left.local_space.ctx())
}

fn relation_subset(left: &RelationCore<'_>, right: &RelationCore<'_>) -> bool {
    if relation_is_empty(left) {
        return true;
    }
    if right.is_explicit_empty() {
        return false;
    }
    if left.is_rational() && !right.is_rational() {
        return rational_relation_is_subset_of_integer(left, right);
    }
    if right.equalities.rows() == 0 && right.inequalities.rows() == 0 {
        return true;
    }

    let ctx = left.local_space.ctx();
    let left = relation_visible_formula(left);
    let mut right = relation_visible_formula(right);
    if left.is_integer() && !right.is_integer() {
        right = right.into_integer_domain();
    }
    !left.and(ctx, right.negated(ctx)).is_feasible(ctx)
}

fn relation_disjoint(left: &RelationCore<'_>, right: &RelationCore<'_>) -> bool {
    if left.is_explicit_empty() || right.is_explicit_empty() {
        return true;
    }
    let ctx = left.local_space.ctx();
    let mut left = relation_visible_formula(left);
    let mut right = relation_visible_formula(right);
    if left.is_integer() || right.is_integer() {
        left = left.into_integer_domain();
        right = right.into_integer_domain();
    }
    !left.and(ctx, right).is_feasible(ctx)
}

/// A conjunction of affine constraints over a set space.
#[derive(Clone)]
pub struct BasicSet<'id> {
    core: Rc<RelationCore<'id>>,
}

impl<'id> BasicSet<'id> {
    #[must_use]
    pub fn universe(space: SetSpace<'id>) -> Self {
        Self::from_local_space(LocalSpace::from(space.into_space()))
    }

    #[must_use]
    pub fn empty(space: SetSpace<'id>) -> Self {
        let local_space = LocalSpace::from(space.into_space());
        Self {
            core: crate::cow::new(RelationCore::empty(local_space)),
        }
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `local_space` is not set-shaped.
    pub fn from_local_space(local_space: LocalSpace<'id>) -> Self {
        assert!(local_space.is_set(), "basic set requires a set local space");
        Self {
            core: crate::cow::new(RelationCore::universe(local_space)),
        }
    }

    #[must_use]
    #[track_caller]
    pub fn from_constraints(
        local_space: LocalSpace<'id>,
        constraints: Vec<Constraint<'id>>,
    ) -> Self {
        let mut result = Self::from_local_space(local_space);
        for constraint in constraints {
            result = result.add_constraint(constraint);
        }
        result
    }

    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        self.core.local_space.ctx()
    }

    #[must_use]
    pub fn space(&self) -> &Space<'id> {
        self.core.local_space.space()
    }

    #[must_use]
    pub fn local_space(&self) -> &LocalSpace<'id> {
        &self.core.local_space
    }
    /// Returns the affine argument of a local integer division.
    ///
    /// This is the set-shaped `isl_basic_set_get_div` operation. Unlike
    /// [`LocalSpace::div`], C requires every local division on a basic set to
    /// have an explicit representation before extracting any one of them.
    ///
    /// # Panics
    ///
    /// Panics if any local division is unknown or `position` is out of bounds.
    #[must_use]
    #[track_caller]
    pub fn local_div(&self, position: usize) -> Aff<'id> {
        assert!(
            self.local_space().divs_known(),
            "some local division expressions are unknown"
        );
        self.local_space().div(position)
    }

    #[must_use]
    pub fn n_equality(&self) -> usize {
        self.core.equalities.rows()
    }

    #[must_use]
    pub fn n_inequality(&self) -> usize {
        self.core.inequalities.rows()
    }

    #[must_use]
    pub fn constraints(&self) -> Vec<Constraint<'id>> {
        self.core.constraints()
    }

    #[must_use]
    pub fn is_rational(&self) -> bool {
        self.core.is_rational()
    }

    #[must_use]
    pub fn plain_is_empty(&self) -> bool {
        self.core.is_explicit_empty()
    }

    #[must_use]
    pub fn plain_is_universe(&self) -> bool {
        !self.plain_is_empty() && self.n_equality() == 0 && self.n_inequality() == 0
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        relation_is_empty(&self.core)
    }

    #[must_use]
    pub fn is_universe(&self) -> bool {
        let space = SetSpace::try_from_space(self.space().clone()).expect("set space");
        BasicSet::universe(space)
            .is_subset(self)
            .unwrap_or_else(|_| unreachable!("identical spaces are compatible"))
    }

    pub fn is_subset(&self, other: &Self) -> Result<bool, CompatibilityError<'id>> {
        let (left, right) = align_basic_set_operands(self.clone(), other.clone())?;
        Ok(relation_subset(&left.core, &right.core))
    }

    pub fn is_equal(&self, other: &Self) -> Result<bool, CompatibilityError<'id>> {
        let (left, right) = align_basic_set_operands(self.clone(), other.clone())?;
        if !relation_subset(&left.core, &right.core) {
            return Ok(false);
        }
        Ok(relation_subset(&right.core, &left.core))
    }

    pub fn is_disjoint(&self, other: &Self) -> Result<bool, CompatibilityError<'id>> {
        let (left, right) = align_basic_set_operands(self.clone(), other.clone())?;
        Ok(relation_disjoint(&left.core, &right.core))
    }

    #[must_use]
    #[track_caller]
    pub fn add_constraint(mut self, constraint: Constraint<'id>) -> Self {
        assert!(
            self.local_space()
                .plain_is_equal(constraint.local_space()),
            "constraint has a different local space"
        );
        if self.core.is_explicit_empty() {
            return self;
        }
        crate::cow::make_mut(&mut self.core).add_constraint(constraint);
        self
    }

    #[must_use]
    pub fn set_rational(mut self, rational: bool) -> Self {
        if self.is_rational() == rational {
            return self;
        }
        crate::cow::make_mut(&mut self.core).set_rational(rational);
        self
    }

    #[must_use]
    #[track_caller]
    pub fn add_params(self, count: usize) -> Self {
        let position = self.space().n_param();
        self.insert_params(position, count)
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the value is not set-shaped or the resulting dimension count overflows.
    pub fn add_set_dims(self, count: usize) -> Self {
        let position = self
            .space()
            .dim(SpaceDim::Set)
            .expect("basic set must have a set tuple");
        self.insert_set_dims(position, count)
    }

    #[must_use]
    pub fn insert_params(mut self, position: usize, count: usize) -> Self {
        if relation_insert_is_identity(self.space(), SpaceDim::Param, position, count) {
            return self;
        }
        crate::cow::make_mut(&mut self.core).insert_dims(SpaceDim::Param, position, count);
        self
    }

    #[must_use]
    pub fn insert_set_dims(mut self, position: usize, count: usize) -> Self {
        if relation_insert_is_identity(self.space(), SpaceDim::Set, position, count) {
            return self;
        }
        crate::cow::make_mut(&mut self.core).insert_dims(SpaceDim::Set, position, count);
        self
    }

    #[must_use]
    #[track_caller]
    pub fn remove_params(mut self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.space().n_param(), range);
        if relation_drop_is_identity(self.space(), SpaceDim::Param, position, count) {
            return self;
        }
        relation_project_dims(
            crate::cow::make_mut(&mut self.core),
            SpaceDim::Param,
            position,
            count,
            true,
        );
        self
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the value is not set-shaped or `range` is out of bounds.
    pub fn remove_set_dims(mut self, range: impl RangeBounds<usize>) -> Self {
        let size = self
            .space()
            .dim(SpaceDim::Set)
            .expect("basic set must have a set tuple");
        let (position, count) = normalize_range(size, range);
        if relation_drop_is_identity(self.space(), SpaceDim::Set, position, count) {
            return self;
        }
        relation_project_dims(
            crate::cow::make_mut(&mut self.core),
            SpaceDim::Set,
            position,
            count,
            true,
        );
        self
    }

    #[must_use]
    #[track_caller]
    pub fn remove_local_divs(mut self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.local_space().n_div(), range);
        validate_local_div_drop(self.local_space(), position, count);
        if count == 0 {
            return self;
        }
        relation_remove_local_divs(crate::cow::make_mut(&mut self.core), position, count);
        self
    }

    #[must_use]
    #[track_caller]
    pub fn move_dims(
        mut self,
        destination: (SetDim, usize),
        source: (SetDim, usize),
        count: usize,
    ) -> Self {
        let destination_dimension = set_dimension(destination.0);
        let source_dimension = set_dimension(source.0);
        if relation_move_is_identity(
            self.space(),
            destination_dimension,
            destination.1,
            source_dimension,
            source.1,
            count,
        ) {
            return self;
        }
        crate::cow::make_mut(&mut self.core).move_dims(
            destination_dimension,
            destination.1,
            source_dimension,
            source.1,
            count,
        );
        self
    }

    pub fn align_params(mut self, model: &Space<'id>) -> Result<Self, CompatibilityError<'id>> {
        let Some(alignment) = crate::space::parameter_alignment_model(self.space(), model)? else {
            return Ok(self);
        };
        crate::cow::make_mut(&mut self.core).align_params_to_mut(&alignment);
        Ok(self)
    }

    #[must_use]
    pub fn detect_equalities(mut self) -> Self {
        if equality_detection_is_identity(&self.core) {
            return self;
        }
        crate::cow::make_mut(&mut self.core).detect_implicit_equalities();
        self
    }

    #[must_use]
    pub fn remove_redundancies(mut self) -> Self {
        if redundancy_removal_is_identity(&self.core) {
            return self;
        }
        crate::cow::make_mut(&mut self.core).remove_semantic_redundancies(true);
        self
    }

    #[must_use]
    pub fn drop_unused_params(mut self) -> Self {
        assert!(
            self.space().has_named_params(),
            "drop_unused_params requires named parameters"
        );
        if !has_unused_relation_params(&self.core) {
            return self;
        }
        drop_unused_relation_params(crate::cow::make_mut(&mut self.core));
        self
    }

    #[must_use]
    pub fn remove_divs(self) -> Self {
        let count = self.local_space().n_div();
        self.remove_local_divs(0..count)
    }

    #[must_use]
    pub fn remove_unknown_divs(mut self) -> Self {
        if self.local_space().divs_known() {
            return self;
        }
        remove_unknown_relation_divs(crate::cow::make_mut(&mut self.core));
        self
    }

    #[must_use]
    pub fn remove_local_divs_involving_params(self, range: impl RangeBounds<usize>) -> Self {
        self.remove_local_divs_involving(LocalSpaceDim::Param, range)
    }

    #[must_use]
    pub fn remove_local_divs_involving_set(self, range: impl RangeBounds<usize>) -> Self {
        self.remove_local_divs_involving(LocalSpaceDim::Set, range)
    }

    #[must_use]
    pub fn remove_local_divs_involving_local_divs(self, range: impl RangeBounds<usize>) -> Self {
        self.remove_local_divs_involving(LocalSpaceDim::Div, range)
    }

    fn remove_local_divs_involving(
        mut self,
        dimension: LocalSpaceDim,
        range: impl RangeBounds<usize>,
    ) -> Self {
        let (position, count) = normalize_range(self.local_space().dim(dimension), range);
        if !self
            .local_space()
            .divs_involving(dimension, position, count)
            .into_iter()
            .any(core::convert::identity)
        {
            return self;
        }
        remove_relation_divs_involving(
            crate::cow::make_mut(&mut self.core),
            dimension,
            position,
            count,
        );
        self
    }

    #[must_use]
    #[track_caller]
    pub fn eliminate_params(mut self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.space().n_param(), range);
        validate_relation_drop(self.space(), SpaceDim::Param, position, count);
        if count == 0 {
            return self;
        }
        relation_project_dims(
            crate::cow::make_mut(&mut self.core),
            SpaceDim::Param,
            position,
            count,
            false,
        );
        self
    }

    #[must_use]
    #[track_caller]
    pub fn eliminate_set(mut self, range: impl RangeBounds<usize>) -> Self {
        let size = self
            .space()
            .dim(SpaceDim::Set)
            .expect("basic set must have a set tuple");
        let (position, count) = normalize_range(size, range);
        validate_relation_drop(self.space(), SpaceDim::Set, position, count);
        if count == 0 {
            return self;
        }
        relation_project_dims(
            crate::cow::make_mut(&mut self.core),
            SpaceDim::Set,
            position,
            count,
            false,
        );
        self
    }

    #[must_use]
    #[track_caller]
    pub fn project_out_params(mut self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.space().n_param(), range);
        if relation_drop_is_identity(self.space(), SpaceDim::Param, position, count) {
            return self;
        }
        relation_project_dims(
            crate::cow::make_mut(&mut self.core),
            SpaceDim::Param,
            position,
            count,
            true,
        );
        self
    }

    #[must_use]
    #[track_caller]
    pub fn project_out_set(mut self, range: impl RangeBounds<usize>) -> Self {
        let size = self
            .space()
            .dim(SpaceDim::Set)
            .expect("basic set must have a set tuple");
        let (position, count) = normalize_range(size, range);
        if relation_drop_is_identity(self.space(), SpaceDim::Set, position, count) {
            return self;
        }
        relation_project_dims(
            crate::cow::make_mut(&mut self.core),
            SpaceDim::Set,
            position,
            count,
            true,
        );
        self
    }

    pub fn intersect(self, other: Self) -> Result<Self, CompatibilityError<'id>> {
        let (left, right) = align_basic_set_operands(self, other)?;
        let left = Rc::try_unwrap(left.core).unwrap_or_else(|shared| (*shared).clone());
        let right = Rc::try_unwrap(right.core).unwrap_or_else(|shared| (*shared).clone());
        Ok(Self::from_core(crate::cow::new(intersect_relation_cores(
            left, right,
        ))))
    }

    pub fn intersect_params(mut self, mut params: Self) -> Result<Self, CompatibilityError<'id>> {
        let left_diagnostic = self.space().clone();
        let right_diagnostic = params.space().clone();
        if let Some(model) = crate::space::parameter_alignment_model(self.space(), params.space())?
        {
            crate::cow::make_mut(&mut self.core).align_params_to_mut(&model);
            crate::cow::make_mut(&mut params.core).align_params_to_mut(&model);
        }
        if params.space().dim(SpaceDim::Set) != Some(0) {
            return Err(CompatibilityError::new(
                CompatibilityKind::Space,
                left_diagnostic,
                right_diagnostic,
            ));
        }
        let main = Rc::try_unwrap(self.core).unwrap_or_else(|shared| (*shared).clone());
        let params = Rc::try_unwrap(params.core).unwrap_or_else(|shared| (*shared).clone());
        Ok(Self::from_core(crate::cow::new(
            intersect_parameter_relation(main, params),
        )))
    }

    pub fn intersect_all(
        values: impl IntoIterator<Item = Self>,
    ) -> Result<Option<Self>, CompatibilityError<'id>> {
        let mut values = values.into_iter();
        let Some(mut result) = values.next() else {
            return Ok(None);
        };
        for value in values {
            result = result.intersect(value)?;
        }
        Ok(Some(result))
    }

    pub fn gist(self, context: Self) -> Result<Self, CompatibilityError<'id>> {
        let (value, context) = align_basic_set_operands(self, context)?;
        Ok(Self::from_core(crate::cow::new(gist_relation_core(
            Rc::unwrap_or_clone(value.core),
            Rc::unwrap_or_clone(context.core),
        ))))
    }

    #[must_use]
    pub fn parameter_domain(mut self) -> Self {
        let count = self.space().dim(SpaceDim::Set).expect("basic set space");
        relation_project_dims(
            crate::cow::make_mut(&mut self.core),
            SpaceDim::Set,
            0,
            count,
            true,
        );
        self
    }

    #[must_use]
    pub fn lift(self) -> Self {
        let core = lift_basic_set_core(&self.core);
        Self::from_core(crate::cow::new(core))
    }

    pub fn apply(self, relation: BasicMap<'id>) -> Result<Self, CompatibilityError<'id>> {
        let (set, relation) = align_basic_set_map(self, relation)?;
        Ok(Self::from_core(crate::cow::new(apply_basic_set_core(
            &set.core,
            &relation.core,
        ))))
    }

    pub fn preimage(
        mut self,
        mut function: MultiAff<'id>,
    ) -> Result<Self, CompatibilityError<'id>> {
        let set_diagnostic = self.space().clone();
        let function_diagnostic = function.space().clone();
        if let Some(model) =
            crate::space::parameter_alignment_model(self.space(), function.space())?
        {
            crate::cow::make_mut(&mut self.core).align_params_to_mut(&model);
            function.align_params_to_mut(&model);
        }
        if !tuples_match(
            self.space(),
            SpaceTuple::Set,
            function.space(),
            SpaceTuple::Out,
        ) {
            return Err(CompatibilityError::new(
                CompatibilityKind::Space,
                set_diagnostic,
                function_diagnostic,
            ));
        }
        multi_aff_graph(&function)
            .intersect_range(self)
            .map(BasicMap::domain)
    }

    pub fn compute_divs(self) -> Set<'id> {
        if self.local_space().divs_known() {
            return Set::from_basic_set(self);
        }
        let space = self.space().clone();
        union_set_from_cores(space, compute_relation_divisions(&self.core))
    }

    pub fn union(self, other: Self) -> Result<Set<'id>, CompatibilityError<'id>> {
        let (left, right) = align_basic_set_operands(self, other)?;
        Ok(Set::from_basic_set(left).add_basic_set(right))
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.core, &other.core) || self.core.plain_is_equal(&other.core)
    }

    fn from_core(core: Rc<RelationCore<'id>>) -> Self {
        Self { core }
    }
}

impl fmt::Debug for BasicSet<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BasicSet")
            .field("local_space", &self.core.local_space)
            .field("equalities", &self.core.equalities)
            .field("inequalities", &self.core.inequalities)
            .field("flags", &self.core.semantic_flags)
            .field("facts", &self.core.facts)
            .finish()
    }
}

/// A conjunction of affine constraints over a map space.
#[derive(Clone)]
pub struct BasicMap<'id> {
    core: Rc<RelationCore<'id>>,
}

impl<'id> BasicMap<'id> {
    #[must_use]
    pub fn universe(space: MapSpace<'id>) -> Self {
        Self::from_local_space(LocalSpace::from(space.into_space()))
    }

    #[must_use]
    pub fn empty(space: MapSpace<'id>) -> Self {
        let local_space = LocalSpace::from(space.into_space());
        Self {
            core: crate::cow::new(RelationCore::empty(local_space)),
        }
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `local_space` is not map-shaped.
    pub fn from_local_space(local_space: LocalSpace<'id>) -> Self {
        assert!(
            local_space.space().is_map(),
            "basic map requires a map local space"
        );
        Self {
            core: crate::cow::new(RelationCore::universe(local_space)),
        }
    }

    #[must_use]
    #[track_caller]
    pub fn from_constraints(
        local_space: LocalSpace<'id>,
        constraints: Vec<Constraint<'id>>,
    ) -> Self {
        let mut result = Self::from_local_space(local_space);
        for constraint in constraints {
            result = result.add_constraint(constraint);
        }
        result
    }

    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        self.core.local_space.ctx()
    }

    #[must_use]
    pub fn space(&self) -> &Space<'id> {
        self.core.local_space.space()
    }

    #[must_use]
    pub fn local_space(&self) -> &LocalSpace<'id> {
        &self.core.local_space
    }

    #[must_use]
    pub fn n_equality(&self) -> usize {
        self.core.equalities.rows()
    }

    #[must_use]
    pub fn n_inequality(&self) -> usize {
        self.core.inequalities.rows()
    }

    #[must_use]
    pub fn constraints(&self) -> Vec<Constraint<'id>> {
        self.core.constraints()
    }

    #[must_use]
    pub fn is_rational(&self) -> bool {
        self.core.is_rational()
    }

    #[must_use]
    pub fn plain_is_empty(&self) -> bool {
        self.core.is_explicit_empty()
    }

    #[must_use]
    pub fn plain_is_universe(&self) -> bool {
        !self.plain_is_empty() && self.n_equality() == 0 && self.n_inequality() == 0
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        relation_is_empty(&self.core)
    }

    #[must_use]
    pub fn is_universe(&self) -> bool {
        let space = MapSpace::try_from_space(self.space().clone()).expect("map space");
        BasicMap::universe(space)
            .is_subset(self)
            .unwrap_or_else(|_| unreachable!("identical spaces are compatible"))
    }

    pub fn is_subset(&self, other: &Self) -> Result<bool, CompatibilityError<'id>> {
        let (left, right) = align_basic_map_operands(self.clone(), other.clone())?;
        Ok(relation_subset(&left.core, &right.core))
    }

    pub fn is_equal(&self, other: &Self) -> Result<bool, CompatibilityError<'id>> {
        let (left, right) = align_basic_map_operands(self.clone(), other.clone())?;
        if !relation_subset(&left.core, &right.core) {
            return Ok(false);
        }
        Ok(relation_subset(&right.core, &left.core))
    }

    pub fn is_strict_subset(&self, other: &Self) -> Result<bool, CompatibilityError<'id>> {
        Ok(self.is_subset(other)? && !self.is_equal(other)?)
    }

    pub fn is_disjoint(&self, other: &Self) -> Result<bool, CompatibilityError<'id>> {
        let (left, right) = align_basic_map_operands(self.clone(), other.clone())?;
        Ok(relation_disjoint(&left.core, &right.core))
    }

    #[must_use]
    pub fn is_single_valued(&self) -> bool {
        map_cores_are_single_valued(core::slice::from_ref(&self.core))
    }

    #[must_use]
    #[track_caller]
    pub fn add_constraint(mut self, constraint: Constraint<'id>) -> Self {
        assert!(
            self.local_space()
                .plain_is_equal(constraint.local_space()),
            "constraint has a different local space"
        );
        if self.core.is_explicit_empty() {
            return self;
        }
        crate::cow::make_mut(&mut self.core).add_constraint(constraint);
        self
    }

    #[must_use]
    pub fn set_rational(mut self, rational: bool) -> Self {
        if self.is_rational() == rational {
            return self;
        }
        crate::cow::make_mut(&mut self.core).set_rational(rational);
        self
    }

    #[must_use]
    #[track_caller]
    pub fn add_params(self, count: usize) -> Self {
        let position = self.space().n_param();
        self.insert_params(position, count)
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the value is not map-shaped or the resulting domain dimension count overflows.
    pub fn add_domain_dims(self, count: usize) -> Self {
        let position = self
            .space()
            .dim(SpaceDim::In)
            .expect("basic map must have a domain tuple");
        self.insert_domain_dims(position, count)
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the value is not map-shaped or the resulting range dimension count overflows.
    pub fn add_range_dims(self, count: usize) -> Self {
        let position = self
            .space()
            .dim(SpaceDim::Out)
            .expect("basic map must have a range tuple");
        self.insert_range_dims(position, count)
    }

    #[must_use]
    pub fn insert_params(mut self, position: usize, count: usize) -> Self {
        if relation_insert_is_identity(self.space(), SpaceDim::Param, position, count) {
            return self;
        }
        crate::cow::make_mut(&mut self.core).insert_dims(SpaceDim::Param, position, count);
        self
    }

    #[must_use]
    pub fn insert_domain_dims(mut self, position: usize, count: usize) -> Self {
        if relation_insert_is_identity(self.space(), SpaceDim::In, position, count) {
            return self;
        }
        crate::cow::make_mut(&mut self.core).insert_dims(SpaceDim::In, position, count);
        self
    }

    #[must_use]
    pub fn insert_range_dims(mut self, position: usize, count: usize) -> Self {
        if relation_insert_is_identity(self.space(), SpaceDim::Out, position, count) {
            return self;
        }
        crate::cow::make_mut(&mut self.core).insert_dims(SpaceDim::Out, position, count);
        self
    }

    #[must_use]
    #[track_caller]
    pub fn remove_params(mut self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.space().n_param(), range);
        if relation_drop_is_identity(self.space(), SpaceDim::Param, position, count) {
            return self;
        }
        relation_project_dims(
            crate::cow::make_mut(&mut self.core),
            SpaceDim::Param,
            position,
            count,
            true,
        );
        self
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the value is not map-shaped or `range` is outside its domain tuple.
    pub fn remove_domain_dims(mut self, range: impl RangeBounds<usize>) -> Self {
        let size = self
            .space()
            .dim(SpaceDim::In)
            .expect("basic map must have a domain tuple");
        let (position, count) = normalize_range(size, range);
        if relation_drop_is_identity(self.space(), SpaceDim::In, position, count) {
            return self;
        }
        relation_project_dims(
            crate::cow::make_mut(&mut self.core),
            SpaceDim::In,
            position,
            count,
            true,
        );
        self
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the value is not map-shaped or `range` is outside its range tuple.
    pub fn remove_range_dims(mut self, range: impl RangeBounds<usize>) -> Self {
        let size = self
            .space()
            .dim(SpaceDim::Out)
            .expect("basic map must have a range tuple");
        let (position, count) = normalize_range(size, range);
        if relation_drop_is_identity(self.space(), SpaceDim::Out, position, count) {
            return self;
        }
        relation_project_dims(
            crate::cow::make_mut(&mut self.core),
            SpaceDim::Out,
            position,
            count,
            true,
        );
        self
    }

    #[must_use]
    #[track_caller]
    pub fn remove_local_divs(mut self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.local_space().n_div(), range);
        validate_local_div_drop(self.local_space(), position, count);
        if count == 0 {
            return self;
        }
        relation_remove_local_divs(crate::cow::make_mut(&mut self.core), position, count);
        self
    }

    #[must_use]
    #[track_caller]
    pub fn move_dims(
        mut self,
        destination: (MapDim, usize),
        source: (MapDim, usize),
        count: usize,
    ) -> Self {
        let destination_dimension = map_dimension(destination.0);
        let source_dimension = map_dimension(source.0);
        if relation_move_is_identity(
            self.space(),
            destination_dimension,
            destination.1,
            source_dimension,
            source.1,
            count,
        ) {
            return self;
        }
        crate::cow::make_mut(&mut self.core).move_dims(
            destination_dimension,
            destination.1,
            source_dimension,
            source.1,
            count,
        );
        self
    }

    pub fn align_params(mut self, model: &Space<'id>) -> Result<Self, CompatibilityError<'id>> {
        let Some(alignment) = crate::space::parameter_alignment_model(self.space(), model)? else {
            return Ok(self);
        };
        crate::cow::make_mut(&mut self.core).align_params_to_mut(&alignment);
        Ok(self)
    }

    #[must_use]
    pub fn detect_equalities(mut self) -> Self {
        if equality_detection_is_identity(&self.core) {
            return self;
        }
        crate::cow::make_mut(&mut self.core).detect_implicit_equalities();
        self
    }

    #[must_use]
    pub fn remove_redundancies(mut self) -> Self {
        if redundancy_removal_is_identity(&self.core) {
            return self;
        }
        crate::cow::make_mut(&mut self.core).remove_semantic_redundancies(true);
        self
    }

    #[must_use]
    pub fn drop_unused_params(mut self) -> Self {
        assert!(
            self.space().has_named_params(),
            "drop_unused_params requires named parameters"
        );
        if !has_unused_relation_params(&self.core) {
            return self;
        }
        drop_unused_relation_params(crate::cow::make_mut(&mut self.core));
        self
    }

    #[must_use]
    pub fn remove_divs(self) -> Self {
        let count = self.local_space().n_div();
        self.remove_local_divs(0..count)
    }

    #[must_use]
    pub fn remove_local_divs_involving_params(self, range: impl RangeBounds<usize>) -> Self {
        self.remove_local_divs_involving(LocalSpaceDim::Param, range)
    }

    #[must_use]
    pub fn remove_local_divs_involving_domain(self, range: impl RangeBounds<usize>) -> Self {
        self.remove_local_divs_involving(LocalSpaceDim::In, range)
    }

    #[must_use]
    pub fn remove_local_divs_involving_range(self, range: impl RangeBounds<usize>) -> Self {
        self.remove_local_divs_involving(LocalSpaceDim::Out, range)
    }

    #[must_use]
    pub fn remove_local_divs_involving_local_divs(self, range: impl RangeBounds<usize>) -> Self {
        self.remove_local_divs_involving(LocalSpaceDim::Div, range)
    }

    fn remove_local_divs_involving(
        mut self,
        dimension: LocalSpaceDim,
        range: impl RangeBounds<usize>,
    ) -> Self {
        let (position, count) = normalize_range(self.local_space().dim(dimension), range);
        if !self
            .local_space()
            .divs_involving(dimension, position, count)
            .into_iter()
            .any(core::convert::identity)
        {
            return self;
        }
        remove_relation_divs_involving(
            crate::cow::make_mut(&mut self.core),
            dimension,
            position,
            count,
        );
        self
    }

    #[must_use]
    #[track_caller]
    pub fn eliminate_params(mut self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.space().n_param(), range);
        validate_relation_drop(self.space(), SpaceDim::Param, position, count);
        if count == 0 {
            return self;
        }
        relation_project_dims(
            crate::cow::make_mut(&mut self.core),
            SpaceDim::Param,
            position,
            count,
            false,
        );
        self
    }

    #[must_use]
    #[track_caller]
    pub fn eliminate_domain(mut self, range: impl RangeBounds<usize>) -> Self {
        let size = self.space().dim(SpaceDim::In).expect("basic map domain");
        let (position, count) = normalize_range(size, range);
        validate_relation_drop(self.space(), SpaceDim::In, position, count);
        if count == 0 {
            return self;
        }
        relation_project_dims(
            crate::cow::make_mut(&mut self.core),
            SpaceDim::In,
            position,
            count,
            false,
        );
        self
    }

    #[must_use]
    #[track_caller]
    pub fn eliminate_range(mut self, range: impl RangeBounds<usize>) -> Self {
        let size = self.space().dim(SpaceDim::Out).expect("basic map range");
        let (position, count) = normalize_range(size, range);
        validate_relation_drop(self.space(), SpaceDim::Out, position, count);
        if count == 0 {
            return self;
        }
        relation_project_dims(
            crate::cow::make_mut(&mut self.core),
            SpaceDim::Out,
            position,
            count,
            false,
        );
        self
    }

    #[must_use]
    #[track_caller]
    pub fn project_out_params(mut self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.space().n_param(), range);
        if relation_drop_is_identity(self.space(), SpaceDim::Param, position, count) {
            return self;
        }
        relation_project_dims(
            crate::cow::make_mut(&mut self.core),
            SpaceDim::Param,
            position,
            count,
            true,
        );
        self
    }

    #[must_use]
    #[track_caller]
    pub fn project_out_domain(mut self, range: impl RangeBounds<usize>) -> Self {
        let size = self.space().dim(SpaceDim::In).expect("basic map domain");
        let (position, count) = normalize_range(size, range);
        if relation_drop_is_identity(self.space(), SpaceDim::In, position, count) {
            return self;
        }
        relation_project_dims(
            crate::cow::make_mut(&mut self.core),
            SpaceDim::In,
            position,
            count,
            true,
        );
        self
    }

    #[must_use]
    #[track_caller]
    pub fn project_out_range(mut self, range: impl RangeBounds<usize>) -> Self {
        let size = self.space().dim(SpaceDim::Out).expect("basic map range");
        let (position, count) = normalize_range(size, range);
        if relation_drop_is_identity(self.space(), SpaceDim::Out, position, count) {
            return self;
        }
        relation_project_dims(
            crate::cow::make_mut(&mut self.core),
            SpaceDim::Out,
            position,
            count,
            true,
        );
        self
    }

    pub fn intersect(self, other: Self) -> Result<Self, CompatibilityError<'id>> {
        let (left, right) = align_basic_map_operands(self, other)?;
        let left = Rc::try_unwrap(left.core).unwrap_or_else(|shared| (*shared).clone());
        let right = Rc::try_unwrap(right.core).unwrap_or_else(|shared| (*shared).clone());
        Ok(Self::from_core(crate::cow::new(intersect_relation_cores(
            left, right,
        ))))
    }

    pub fn intersect_domain(self, domain: BasicSet<'id>) -> Result<Self, CompatibilityError<'id>> {
        let (map, set) = align_basic_map_set_endpoint(self, domain, SpaceTuple::In)?;
        Ok(Self::from_core(crate::cow::new(
            intersect_map_endpoint_core(&map.core, &set.core, MapEndpoint::Domain),
        )))
    }

    pub fn intersect_range(self, range: BasicSet<'id>) -> Result<Self, CompatibilityError<'id>> {
        let (map, set) = align_basic_map_set_endpoint(self, range, SpaceTuple::Out)?;
        Ok(Self::from_core(crate::cow::new(
            intersect_map_endpoint_core(&map.core, &set.core, MapEndpoint::Range),
        )))
    }

    pub fn intersect_params(
        mut self,
        mut params: BasicSet<'id>,
    ) -> Result<Self, CompatibilityError<'id>> {
        let left_diagnostic = self.space().clone();
        let right_diagnostic = params.space().clone();
        if let Some(model) = crate::space::parameter_alignment_model(self.space(), params.space())?
        {
            crate::cow::make_mut(&mut self.core).align_params_to_mut(&model);
            crate::cow::make_mut(&mut params.core).align_params_to_mut(&model);
        }
        if params.space().dim(SpaceDim::Set) != Some(0) {
            return Err(CompatibilityError::new(
                CompatibilityKind::Space,
                left_diagnostic,
                right_diagnostic,
            ));
        }
        let map = Rc::try_unwrap(self.core).unwrap_or_else(|shared| (*shared).clone());
        let params = Rc::try_unwrap(params.core).unwrap_or_else(|shared| (*shared).clone());
        Ok(Self::from_core(crate::cow::new(
            intersect_parameter_relation(map, params),
        )))
    }

    pub fn intersect_all(
        values: impl IntoIterator<Item = Self>,
    ) -> Result<Option<Self>, CompatibilityError<'id>> {
        let mut values = values.into_iter();
        let Some(mut result) = values.next() else {
            return Ok(None);
        };
        for value in values {
            result = result.intersect(value)?;
        }
        Ok(Some(result))
    }

    pub fn gist(self, context: Self) -> Result<Self, CompatibilityError<'id>> {
        let (value, context) = align_basic_map_operands(self, context)?;
        Ok(Self::from_core(crate::cow::new(gist_relation_core(
            Rc::unwrap_or_clone(value.core),
            Rc::unwrap_or_clone(context.core),
        ))))
    }

    pub fn gist_domain(self, context: BasicSet<'id>) -> Result<Self, CompatibilityError<'id>> {
        let (value, context) = align_basic_map_set_endpoint(self, context, SpaceTuple::In)?;
        let context = map_endpoint_context_core(&value.core, &context.core, MapEndpoint::Domain);
        Ok(Self::from_core(crate::cow::new(gist_relation_core(
            Rc::unwrap_or_clone(value.core),
            context,
        ))))
    }

    pub fn sum(self, other: Self) -> Result<Self, CompatibilityError<'id>> {
        let (left, right) = align_basic_map_operands(self, other)?;
        Ok(Self::from_core(crate::cow::new(sum_basic_map_cores(
            &left.core,
            &right.core,
        ))))
    }

    pub fn apply_range(self, transform: Self) -> Result<Self, CompatibilityError<'id>> {
        let (source, transform) =
            align_basic_map_endpoints(self, transform, SpaceTuple::Out, SpaceTuple::In)?;
        Ok(Self::from_core(crate::cow::new(
            apply_basic_map_range_core(&source.core, &transform.core),
        )))
    }

    pub fn apply_domain(self, transform: Self) -> Result<Self, CompatibilityError<'id>> {
        let (source, transform) =
            align_basic_map_endpoints(self, transform, SpaceTuple::In, SpaceTuple::In)?;
        Ok(Self::from_core(crate::cow::new(
            apply_basic_map_domain_core(&source.core, &transform.core),
        )))
    }

    pub fn deltas(self) -> Result<BasicSet<'id>, CompatibilityError<'id>> {
        if !self
            .space()
            .tuple_is_equal(SpaceTuple::In, self.space(), SpaceTuple::Out)
        {
            return Err(CompatibilityError::new(
                CompatibilityKind::Space,
                self.space().clone(),
                self.space().clone(),
            ));
        }
        Ok(BasicSet::from_core(crate::cow::new(deltas_basic_map_core(
            &self.core,
        ))))
    }

    pub fn deltas_map(self) -> Result<Self, CompatibilityError<'id>> {
        if !self
            .space()
            .tuple_is_equal(SpaceTuple::In, self.space(), SpaceTuple::Out)
        {
            return Err(CompatibilityError::new(
                CompatibilityKind::Space,
                self.space().clone(),
                self.space().clone(),
            ));
        }
        Ok(Self::from_core(crate::cow::new(deltas_map_basic_map_core(
            &self.core,
        ))))
    }

    pub fn preimage_domain(
        mut self,
        mut function: MultiAff<'id>,
    ) -> Result<Self, CompatibilityError<'id>> {
        let map_diagnostic = self.space().clone();
        let function_diagnostic = function.space().clone();
        if let Some(model) =
            crate::space::parameter_alignment_model(self.space(), function.space())?
        {
            crate::cow::make_mut(&mut self.core).align_params_to_mut(&model);
            function.align_params_to_mut(&model);
        }
        if !tuples_match(
            self.space(),
            SpaceTuple::In,
            function.space(),
            SpaceTuple::Out,
        ) {
            return Err(CompatibilityError::new(
                CompatibilityKind::Space,
                map_diagnostic,
                function_diagnostic,
            ));
        }
        multi_aff_graph(&function).apply_range(self)
    }

    pub fn preimage_range(
        mut self,
        mut function: MultiAff<'id>,
    ) -> Result<Self, CompatibilityError<'id>> {
        let map_diagnostic = self.space().clone();
        let function_diagnostic = function.space().clone();
        if let Some(model) =
            crate::space::parameter_alignment_model(self.space(), function.space())?
        {
            crate::cow::make_mut(&mut self.core).align_params_to_mut(&model);
            function.align_params_to_mut(&model);
        }
        if !tuples_match(
            self.space(),
            SpaceTuple::Out,
            function.space(),
            SpaceTuple::Out,
        ) {
            return Err(CompatibilityError::new(
                CompatibilityKind::Space,
                map_diagnostic,
                function_diagnostic,
            ));
        }
        self.apply_range(multi_aff_graph(&function).reverse())
    }

    #[must_use]
    pub fn parameter_domain(self) -> BasicSet<'id> {
        self.domain().parameter_domain()
    }

    #[must_use]
    pub fn compute_divs(self) -> Map<'id> {
        if self.local_space().divs_known() {
            return Map::from_basic_map(self);
        }
        let space = self.space().clone();
        union_map_from_cores(space, compute_relation_divisions(&self.core))
    }

    pub fn union(self, other: Self) -> Result<Map<'id>, CompatibilityError<'id>> {
        let (left, right) = align_basic_map_operands(self, other)?;
        Ok(Map::from_basic_map(left).add_basic_map(right))
    }

    #[must_use]
    pub fn domain(mut self) -> BasicSet<'id> {
        let count = self
            .space()
            .dim(SpaceDim::Out)
            .expect("map range dimensions");
        let core = crate::cow::make_mut(&mut self.core);
        relation_project_dims(core, SpaceDim::Out, 0, count, true);
        core.local_space = core.local_space.clone().domain();
        BasicSet::from_core(self.core)
    }

    #[must_use]
    pub fn range(mut self) -> BasicSet<'id> {
        let count = self
            .space()
            .dim(SpaceDim::In)
            .expect("map domain dimensions");
        let core = crate::cow::make_mut(&mut self.core);
        relation_project_dims(core, SpaceDim::In, 0, count, true);
        core.local_space = core.local_space.clone().range();
        BasicSet::from_core(self.core)
    }

    #[must_use]
    pub fn reverse(mut self) -> Self {
        crate::cow::make_mut(&mut self.core).reverse_map();
        self
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.core, &other.core) || self.core.plain_is_equal(&other.core)
    }

    fn from_core(core: Rc<RelationCore<'id>>) -> Self {
        Self { core }
    }
}

impl fmt::Debug for BasicMap<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("BasicMap")
            .field("local_space", &self.core.local_space)
            .field("equalities", &self.core.equalities)
            .field("inequalities", &self.core.inequalities)
            .field("flags", &self.core.semantic_flags)
            .field("facts", &self.core.facts)
            .finish()
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct UnionFacts {
    disjoint: TruthState,
    normalized: TruthState,
}

#[derive(Clone, Debug)]
struct UnionMemo<'id> {
    simple_hulls: RefCell<[Memo<Rc<RelationCore<'id>>>; 2]>,
}

impl UnionMemo<'_> {
    fn not_computed() -> Self {
        Self {
            simple_hulls: RefCell::new([Memo::NotComputed, Memo::NotComputed]),
        }
    }

    fn invalidate(&self) {
        *self.simple_hulls.borrow_mut() = [Memo::NotComputed, Memo::NotComputed];
    }
}

fn compare_relation_cores<'id>(
    left: &RelationCore<'id>,
    right: &RelationCore<'id>,
) -> core::cmp::Ordering {
    use core::cmp::Ordering;

    match (left.is_rational(), right.is_rational()) {
        (true, false) => return Ordering::Less,
        (false, true) => return Ordering::Greater,
        _ => {}
    }
    match (left.is_explicit_empty(), right.is_explicit_empty()) {
        (true, false) => return Ordering::Greater,
        (false, true) => return Ordering::Less,
        _ => {}
    }
    for ordering in [
        left.equalities.rows().cmp(&right.equalities.rows()),
        left.inequalities.rows().cmp(&right.inequalities.rows()),
        left.local_space.n_div().cmp(&right.local_space.n_div()),
    ] {
        if !ordering.is_eq() {
            return ordering;
        }
    }
    for row in 0..left.equalities.rows() {
        let ordering = compare_relation_rows(left.equalities.row(row), right.equalities.row(row));
        if !ordering.is_eq() {
            return ordering;
        }
    }
    for row in 0..left.inequalities.rows() {
        let ordering =
            compare_relation_rows(left.inequalities.row(row), right.inequalities.row(row));
        if !ordering.is_eq() {
            return ordering;
        }
    }
    for div in 0..left.local_space.n_div() {
        let ordering = left
            .local_space
            .compare_division_row(div, &right.local_space, div);
        if !ordering.is_eq() {
            return ordering;
        }
    }
    Ordering::Equal
}

#[derive(Clone, Debug)]
struct UnionCore<'id> {
    space: Space<'id>,
    disjuncts: Vec<Rc<RelationCore<'id>>>,
    facts: Cell<UnionFacts>,
    memo: UnionMemo<'id>,
}

impl<'id> UnionCore<'id> {
    fn empty(space: Space<'id>) -> Self {
        Self {
            space,
            disjuncts: Vec::new(),
            facts: Cell::new(UnionFacts {
                disjoint: TruthState::KnownTrue,
                normalized: TruthState::KnownTrue,
            }),
            memo: UnionMemo::not_computed(),
        }
    }

    fn singleton(space: Space<'id>, disjunct: Rc<RelationCore<'id>>) -> Self {
        Self {
            space,
            disjuncts: vec![disjunct],
            facts: Cell::new(UnionFacts {
                disjoint: TruthState::KnownTrue,
                normalized: TruthState::Unknown,
            }),
            memo: UnionMemo::not_computed(),
        }
    }

    fn sort_disjuncts(&mut self) {
        self.disjuncts
            .sort_unstable_by(|left, right| compare_relation_cores(left, right));
    }

    fn is_disjoint(&self) -> bool {
        self.facts.get().disjoint == TruthState::KnownTrue
    }

    fn mark_disjoint(&self) {
        let mut facts = self.facts.get();
        facts.disjoint = TruthState::KnownTrue;
        self.facts.set(facts);
    }

    fn invalidate_after_disjunct_change(&self) {
        let mut facts = self.facts.get();
        facts.disjoint = if self.disjuncts.len() <= 1 {
            TruthState::KnownTrue
        } else {
            TruthState::Unknown
        };
        facts.normalized = TruthState::Unknown;
        self.facts.set(facts);
        self.memo.invalidate();
    }

    fn invalidate_after_parameter_alignment(&self) {
        let mut facts = self.facts.get();
        facts.normalized = TruthState::Unknown;
        self.facts.set(facts);
        self.memo.invalidate();
    }

    fn plain_is_equal(&self, other: &Self) -> bool {
        self.space == other.space
            && self.disjuncts.len() == other.disjuncts.len()
            && self
                .disjuncts
                .iter()
                .zip(&other.disjuncts)
                .all(|(left, right)| Rc::ptr_eq(left, right) || left.plain_is_equal(right))
    }
}

fn align_set_operands<'id>(
    mut left: Set<'id>,
    mut right: Set<'id>,
) -> Result<(Set<'id>, Set<'id>), CompatibilityError<'id>> {
    let left_diagnostic = left.space().clone();
    let right_diagnostic = right.space().clone();
    if let Some(model) = crate::space::parameter_alignment_model(left.space(), right.space())? {
        left.align_params_to_mut(&model);
        right.align_params_to_mut(&model);
    }
    if left.space() != right.space() {
        return Err(CompatibilityError::new(
            CompatibilityKind::Space,
            left_diagnostic,
            right_diagnostic,
        ));
    }
    Ok((left, right))
}

fn align_map_operands<'id>(
    mut left: Map<'id>,
    mut right: Map<'id>,
) -> Result<(Map<'id>, Map<'id>), CompatibilityError<'id>> {
    let left_diagnostic = left.space().clone();
    let right_diagnostic = right.space().clone();
    if let Some(model) = crate::space::parameter_alignment_model(left.space(), right.space())? {
        left.align_params_to_mut(&model);
        right.align_params_to_mut(&model);
    }
    if left.space() != right.space() {
        return Err(CompatibilityError::new(
            CompatibilityKind::Space,
            left_diagnostic,
            right_diagnostic,
        ));
    }
    Ok((left, right))
}

fn globalize_relation_cores<'id>(cores: &mut [RelationCore<'id>]) {
    let Some(first) = cores.first() else {
        return;
    };
    let mut global = first.local_space.clone();
    for core in &cores[1..] {
        global = global.intersect(core.local_space.clone());
    }
    for core in cores {
        if core.local_space.is_equal(&global) {
            continue;
        }
        let source_count = core.local_space.n_div();
        let (merged, expansion, _) = core.local_space.merge_for_aff(&global);
        debug_assert!(merged.is_equal(&global));
        expand_relation_local_divisions(core, merged, source_count, &expansion);
    }
}

fn union_has_rational(union: &UnionCore<'_>) -> bool {
    union
        .disjuncts
        .iter()
        .any(|disjunct| disjunct.is_rational())
}

fn union_visible_formula(union: &UnionCore<'_>, integer: bool) -> Formula {
    let mut formula = Formula::false_formula(union.space.total_dim(), integer);
    for disjunct in &union.disjuncts {
        let mut disjunct = relation_visible_formula(disjunct);
        if integer && !disjunct.is_integer() {
            disjunct = disjunct.into_integer_domain();
        } else if !integer && disjunct.is_integer() {
            continue;
        }
        formula = formula.or(disjunct);
    }
    formula
}

fn union_subset<'id>(left: &UnionCore<'id>, right: &UnionCore<'id>) -> bool {
    if left.disjuncts.is_empty() {
        return true;
    }
    if right.disjuncts.is_empty() {
        return left.disjuncts.iter().all(|core| relation_is_empty(core));
    }

    let ctx = left.space.ctx();
    let integer_right = union_visible_formula(right, true);
    let rational_right = union_visible_formula(right, false);
    for left_disjunct in &left.disjuncts {
        if relation_is_empty(left_disjunct) {
            continue;
        }
        let left_formula = relation_visible_formula(left_disjunct);
        if left_formula.is_integer() {
            if left_formula
                .and(ctx, integer_right.clone().negated(ctx))
                .is_feasible(ctx)
            {
                return false;
            }
            continue;
        }
        if !left_formula
            .clone()
            .and(ctx, rational_right.clone().negated(ctx))
            .is_feasible(ctx)
        {
            continue;
        }
        let Some(coordinates) = rational_relation_integral_singleton(left_disjunct) else {
            return false;
        };
        if !integer_right
            .clone()
            .and(ctx, integer_point_formula(&coordinates))
            .is_feasible(ctx)
        {
            return false;
        }
    }
    true
}

fn union_disjoint<'id>(left: &UnionCore<'id>, right: &UnionCore<'id>) -> bool {
    for left_disjunct in &left.disjuncts {
        for right_disjunct in &right.disjuncts {
            if !relation_disjoint(left_disjunct, right_disjunct) {
                return false;
            }
        }
    }
    true
}

fn expression_nonzero_formula(
    variables: usize,
    integer: bool,
    expression: Vec<Integer>,
) -> Formula {
    assert_eq!(
        expression.len(),
        variables + 1,
        "nonzero expression width mismatch"
    );
    let mut positive = expression.clone();
    let mut negative = expression
        .into_iter()
        .map(|coefficient| -coefficient)
        .collect::<Vec<_>>();
    let kind = if integer {
        positive[0] -= 1;
        negative[0] -= 1;
        AtomKind::NonStrict
    } else {
        AtomKind::Strict
    };
    Formula::from_disjuncts(
        variables,
        integer,
        vec![
            Conjunction {
                variables,
                atoms: vec![LinearAtom {
                    kind: kind.clone(),
                    row: positive,
                }],
            },
            Conjunction {
                variables,
                atoms: vec![LinearAtom {
                    kind,
                    row: negative,
                }],
            },
        ],
    )
}

fn map_cores_visible_formula(cores: &[Rc<RelationCore<'_>>], integer: bool) -> Formula {
    let variables = cores
        .first()
        .map_or(0, |core| core.local_space.space().total_dim());
    let mut formula = Formula::false_formula(variables, integer);
    for core in cores {
        let disjunct = relation_visible_formula(core);
        if integer && !disjunct.is_integer() {
            continue;
        }
        if !integer && disjunct.is_integer() {
            continue;
        }
        if integer {
            debug_assert!(disjunct.is_integer());
        } else {
            debug_assert!(!disjunct.is_integer());
        }
        formula = formula.or(disjunct);
    }
    formula
}

fn map_cores_are_single_valued_in_domain(cores: &[Rc<RelationCore<'_>>], integer: bool) -> bool {
    let Some(first) = cores.iter().find(|core| core.is_rational() != integer) else {
        return true;
    };
    let space = first.local_space.space();
    let n_param = space.n_param();
    let n_input = space.dim(SpaceDim::In).expect("map input dimensions");
    let n_output = space.dim(SpaceDim::Out).expect("map output dimensions");
    if n_output == 0 {
        return true;
    }
    let formula = map_cores_visible_formula(cores, integer);
    let source_variables = n_param + n_input + n_output;
    let destination_variables = n_param + n_input + 2 * n_output;
    let mut left_mapping = (0..n_param + n_input).collect::<Vec<_>>();
    left_mapping.extend((0..n_output).map(|position| n_param + n_input + position));
    let mut right_mapping = (0..n_param + n_input).collect::<Vec<_>>();
    right_mapping.extend((0..n_output).map(|position| n_param + n_input + n_output + position));
    debug_assert_eq!(formula.variables(), source_variables);
    let pair = formula
        .clone()
        .remap(destination_variables, &left_mapping)
        .and(
            space.ctx(),
            formula.remap(destination_variables, &right_mapping),
        );
    let mut differs = Formula::false_formula(destination_variables, integer);
    for output in 0..n_output {
        let mut expression = vec![Integer::from(0); destination_variables + 1];
        expression[1 + n_param + n_input + output] = Integer::from(1);
        expression[1 + n_param + n_input + n_output + output] = Integer::from(-1);
        differs = differs.or(expression_nonzero_formula(
            destination_variables,
            integer,
            expression,
        ));
    }
    !pair.and(space.ctx(), differs).is_feasible(space.ctx())
}

fn map_cores_have_mixed_domain_conflict(cores: &[Rc<RelationCore<'_>>]) -> bool {
    let Some(integer) = cores.iter().find(|core| !core.is_rational()) else {
        return false;
    };
    let Some(rational) = cores.iter().find(|core| core.is_rational()) else {
        return false;
    };
    debug_assert_eq!(integer.local_space.space(), rational.local_space.space());

    let space = integer.local_space.space();
    let n_common = space.n_param() + space.dim(SpaceDim::In).expect("map input dimensions");
    let n_output = space.dim(SpaceDim::Out).expect("map output dimensions");
    if n_output == 0 {
        return false;
    }

    let source_variables = n_common + n_output;
    let destination_variables = n_common + 2 * n_output;
    let integer_formula = map_cores_visible_formula(cores, true);
    let rational_mapping = (0..n_common)
        .chain((0..n_output).map(|position| n_common + n_output + position))
        .collect::<Vec<_>>();
    let rational_formula =
        map_cores_visible_formula(cores, false).remap(destination_variables, &rational_mapping);
    debug_assert_eq!(integer_formula.variables(), source_variables);

    let mut differs = Formula::false_formula(destination_variables, false);
    for output in 0..n_output {
        let mut expression = vec![Integer::from(0); destination_variables + 1];
        expression[1 + n_common + output] = Integer::from(1);
        expression[1 + n_common + n_output + output] = Integer::from(-1);
        differs = differs.or(expression_nonzero_formula(
            destination_variables,
            false,
            expression,
        ));
    }

    let rational_conflict = rational_formula
        .and(space.ctx(), differs)
        .project_range(space.ctx(), n_common + n_output, n_output)
        .into_integer_domain();
    integer_formula
        .and(space.ctx(), rational_conflict)
        .is_feasible(space.ctx())
}

fn map_cores_are_single_valued(cores: &[Rc<RelationCore<'_>>]) -> bool {
    map_cores_are_single_valued_in_domain(cores, true)
        && map_cores_are_single_valued_in_domain(cores, false)
        && !map_cores_have_mixed_domain_conflict(cores)
}

fn map_core_is_plainly_single_valued(core: &RelationCore<'_>) -> bool {
    if core.is_explicit_empty() {
        return true;
    }
    let n_output = core
        .local_space
        .space()
        .dim(SpaceDim::Out)
        .expect("map output dimensions");
    let output = core.local_space.layout().range(CoeffCategory::Out, 1);
    let local = core.local_space.layout().range(CoeffCategory::Local, 1);
    let (local_start, local_end) = (local.start, local.end);
    (0..n_output).all(|target| {
        (0..core.equalities.rows()).any(|row| {
            let row = core.equalities.row(row);
            !row[output.start + target].is_zero()
                && (0..n_output).all(|other| other == target || row[output.start + other].is_zero())
                && row[local_start..local_end].iter().all(Int::is_zero)
        })
    })
}

fn map_core_is_identity(core: &RelationCore<'_>) -> bool {
    let n_param = core.local_space.space().n_param();
    let n_input = core
        .local_space
        .space()
        .dim(SpaceDim::In)
        .expect("map input dimensions");
    let n_output = core
        .local_space
        .space()
        .dim(SpaceDim::Out)
        .expect("map output dimensions");
    if n_input != n_output {
        return false;
    }
    let variables = n_param + n_input + n_output;
    let integer = !core.is_rational();
    let mut differs = Formula::false_formula(variables, integer);
    for position in 0..n_input {
        let mut expression = vec![Integer::from(0); variables + 1];
        expression[1 + n_param + position] = Integer::from(1);
        expression[1 + n_param + n_input + position] = Integer::from(-1);
        differs = differs.or(expression_nonzero_formula(variables, integer, expression));
    }
    let formula = relation_visible_formula(core);
    !formula
        .and(core.local_space.ctx(), differs)
        .is_feasible(core.local_space.ctx())
}

fn union_set_from_cores<'id>(
    space: Space<'id>,
    cores: impl IntoIterator<Item = RelationCore<'id>>,
) -> Set<'id> {
    let set_space = SetSpace::try_from_space(space).expect("set space");
    cores.into_iter().fold(Set::empty(set_space), |set, core| {
        set.add_basic_set(BasicSet::from_core(crate::cow::new(core)))
    })
}

fn gist_union_cores<'id>(
    value: &UnionCore<'id>,
    context: &UnionCore<'id>,
) -> Vec<RelationCore<'id>> {
    let value_is_universe = value.disjuncts.iter().any(|core| {
        !core.is_explicit_empty() && core.equalities.rows() == 0 && core.inequalities.rows() == 0
    });
    let context_is_universe = context.disjuncts.iter().any(|core| {
        !core.is_explicit_empty() && core.equalities.rows() == 0 && core.inequalities.rows() == 0
    });
    if value_is_universe || context_is_universe {
        return value
            .disjuncts
            .iter()
            .map(|core| (**core).clone())
            .collect();
    }
    if union_subset(context, value) {
        let mut universe = RelationCore::universe(LocalSpace::from(value.space.clone()));
        universe.set_rational(
            value
                .disjuncts
                .iter()
                .chain(&context.disjuncts)
                .all(|core| core.is_rational()),
        );
        return vec![universe];
    }
    let [context] = context.disjuncts.as_slice() else {
        return value
            .disjuncts
            .iter()
            .map(|core| (**core).clone())
            .collect();
    };
    value
        .disjuncts
        .iter()
        .map(|core| gist_relation_core((**core).clone(), (**context).clone()))
        .filter(|core| !relation_is_empty(core))
        .collect()
}
fn negated_linear_atom(atom: &LinearAtom, _integer: bool) -> LinearAtom {
    match &atom.kind {
        AtomKind::NonStrict => {
            let mut row = atom
                .row
                .iter()
                .map(|coefficient| -coefficient.clone())
                .collect::<Vec<_>>();
            row[0] -= 1;
            LinearAtom {
                kind: AtomKind::NonStrict,
                row,
            }
        }
        AtomKind::Strict => LinearAtom {
            kind: AtomKind::NonStrict,
            row: atom
                .row
                .iter()
                .map(|coefficient| -coefficient.clone())
                .collect(),
        },
        AtomKind::Divisible(modulus) => LinearAtom {
            kind: AtomKind::NotDivisible(modulus.clone()),
            row: atom.row.clone(),
        },
        AtomKind::NotDivisible(modulus) => LinearAtom {
            kind: AtomKind::Divisible(modulus.clone()),
            row: atom.row.clone(),
        },
    }
}

fn subtract_conjunction(
    branch: &Conjunction,
    excluded: &Conjunction,
    integer: bool,
) -> Vec<Conjunction> {
    let mut prefix = branch.atoms.clone();
    let mut result = Vec::with_capacity(excluded.atoms.len());
    for atom in &excluded.atoms {
        let mut atoms = prefix.clone();
        atoms.push(negated_linear_atom(atom, integer));
        result.push(Conjunction {
            variables: branch.variables,
            atoms,
        });
        prefix.push(atom.clone());
    }
    result
}

fn disjoint_formula(ctx: &Context<'_>, formula: Formula) -> Formula {
    let variables = formula.variables();
    let integer = formula.is_integer();
    let mut result = Vec::<Conjunction>::new();
    for candidate in formula.into_disjuncts() {
        let covered = result.clone();
        let mut branches = vec![candidate];
        for previous in &covered {
            branches = branches
                .iter()
                .flat_map(|branch| subtract_conjunction(branch, previous, integer))
                .collect();
            if branches.is_empty() {
                break;
            }
        }
        for branch in branches {
            let branch = Formula::from_disjuncts(variables, integer, vec![branch]);
            if branch.clone().is_feasible(ctx) {
                result.extend(branch.into_disjuncts());
            }
        }
    }
    Formula::from_disjuncts(variables, integer, result)
}

fn make_disjoint_union_cores<'id>(union: &UnionCore<'id>) -> Vec<RelationCore<'id>> {
    let mut result = Vec::new();
    let mut seen = [false; 2];
    for core in &union.disjuncts {
        let rational = core.is_rational();
        let index = usize::from(rational);
        if seen[index] {
            continue;
        }
        seen[index] = true;
        let integer = !rational;
        let formula = disjoint_formula(union.space.ctx(), union_visible_formula(union, integer));
        result.extend(relation_cores_from_formula(
            union.space.clone(),
            rational,
            formula,
        ));
    }
    result
}

fn coalesce_union_cores<'id>(union: &UnionCore<'id>) -> Vec<RelationCore<'id>> {
    let mut cores = union
        .disjuncts
        .iter()
        .map(|core| (**core).clone())
        .collect::<Vec<_>>();
    for core in &mut cores {
        core.remove_semantic_redundancies(true);
    }
    let mut position = cores.len();
    while position > 0 {
        position -= 1;
        let rational = cores[position].is_rational();
        let integer = !rational;
        let candidate = relation_visible_formula(&cores[position]);
        let mut others = Formula::false_formula(union.space.total_dim(), integer);
        for (other_position, other) in cores.iter().enumerate() {
            if other_position == position || other.is_rational() != rational {
                continue;
            }
            others = others.or(relation_visible_formula(other));
        }
        if !candidate
            .and(union.space.ctx(), others.negated(union.space.ctx()))
            .is_feasible(union.space.ctx())
        {
            cores.remove(position);
        }
    }
    cores
}

fn union_map_from_cores<'id>(
    space: Space<'id>,
    cores: impl IntoIterator<Item = RelationCore<'id>>,
) -> Map<'id> {
    let map_space = MapSpace::try_from_space(space).expect("map space");
    cores.into_iter().fold(Map::empty(map_space), |map, core| {
        map.add_basic_map(BasicMap::from_core(crate::cow::new(core)))
    })
}

fn complement_relation_core<'id>(core: &RelationCore<'id>) -> Vec<RelationCore<'id>> {
    if relation_is_empty(core) {
        return vec![RelationCore::universe(core.local_space.clone())];
    }
    let mut result =
        Vec::with_capacity(core.equalities.rows().saturating_mul(2) + core.inequalities.rows());
    for row in 0..core.equalities.rows() {
        let source = core.equalities.row(row);
        for negative in [false, true] {
            let mut coefficients = source.to_vec();
            if negative {
                for coefficient in &mut coefficients {
                    coefficient.0 = -coefficient.0.clone();
                }
            }
            coefficients[0].0 -= 1;
            let mut alternative = RelationCore::universe(core.local_space.clone());
            alternative.inequalities.push(coefficients);
            alternative.set_rational(core.is_rational());
            alternative.normalize_and_remove_redundancies(false);
            result.push(alternative);
        }
    }
    for row in 0..core.inequalities.rows() {
        let mut coefficients = core.inequalities.row(row).to_vec();
        for coefficient in &mut coefficients {
            coefficient.0 = -coefficient.0.clone();
        }
        coefficients[0].0 -= 1;
        let mut alternative = RelationCore::universe(core.local_space.clone());
        alternative.inequalities.push(coefficients);
        alternative.set_rational(core.is_rational());
        alternative.normalize_and_remove_redundancies(false);
        result.push(alternative);
    }
    result
}

fn complement_union_cores<'id>(union: &UnionCore<'id>) -> Vec<RelationCore<'id>> {
    if !union_has_rational(union) {
        let formula = union_visible_formula(union, true).negated(union.space.ctx());
        return relation_cores_from_formula(union.space.clone(), false, formula);
    }

    let mut result = vec![RelationCore::universe(LocalSpace::from(
        union.space.clone(),
    ))];
    for disjunct in &union.disjuncts {
        let alternatives = complement_relation_core(disjunct);
        if alternatives.is_empty() {
            return Vec::new();
        }
        result = result
            .into_iter()
            .flat_map(|left| {
                alternatives
                    .iter()
                    .cloned()
                    .map(move |right| intersect_relation_cores(left.clone(), right))
            })
            .filter(|core| !relation_is_empty(core))
            .collect();
        if result.is_empty() {
            break;
        }
    }
    result
}

fn intersect_embedded_relation_cores<'id>(
    main: &RelationCore<'id>,
    factor: &RelationCore<'id>,
    target_space: Space<'id>,
    mut factor_mapping: Vec<usize>,
) -> RelationCore<'id> {
    let target_visible = target_space.total_dim();
    let main_locals = main.local_space.n_div();
    let factor_locals = factor.local_space.n_div();
    assert_eq!(
        factor_mapping.len(),
        factor.local_space.layout().variable_width() - factor_locals,
        "factor coordinate mapping width mismatch"
    );
    factor_mapping
        .extend((0..factor_locals).map(|position| target_visible + main_locals + position));
    relation_from_mapped_systems(
        target_space,
        main_locals + factor_locals,
        [
            (
                relation_system(main),
                same_visible_mapping(main, target_visible, 0),
            ),
            (relation_system(factor), factor_mapping),
        ],
        core::iter::empty(),
    )
}

fn sum_basic_set_cores<'id>(
    left: &RelationCore<'id>,
    right: &RelationCore<'id>,
) -> RelationCore<'id> {
    let target_space = left.local_space.space().clone();
    let n_param = target_space.n_param();
    let n_set = target_space.dim(SpaceDim::Set).expect("set space");
    let target_visible = target_space.total_dim();
    let left_locals = left.local_space.n_div();
    let right_locals = right.local_space.n_div();
    let mut left_mapping = (0..n_param).collect::<Vec<_>>();
    left_mapping.extend((0..n_set).map(|position| target_visible + position));
    left_mapping.extend((0..left_locals).map(|position| target_visible + 2 * n_set + position));
    let mut right_mapping = (0..n_param).collect::<Vec<_>>();
    right_mapping.extend((0..n_set).map(|position| target_visible + n_set + position));
    right_mapping.extend(
        (0..right_locals).map(|position| target_visible + 2 * n_set + left_locals + position),
    );
    let variables = target_visible + 2 * n_set + left_locals + right_locals;
    let equalities = (0..n_set).map(|position| {
        let mut row = vec![Int::zero(); variables + 1];
        row[1 + n_param + position] = Int::one();
        row[1 + target_visible + position] = Int::from_i64(-1);
        row[1 + target_visible + n_set + position] = Int::from_i64(-1);
        row
    });
    relation_from_mapped_systems(
        target_space,
        2 * n_set + left_locals + right_locals,
        [
            (relation_system(left), left_mapping),
            (relation_system(right), right_mapping),
        ],
        equalities,
    )
}

#[derive(Clone, Copy)]
enum LexOrder {
    Ge,
    Gt,
    Le,
    Lt,
}

fn lex_basic_set_cores<'id>(
    left: &RelationCore<'id>,
    right: &RelationCore<'id>,
    order: LexOrder,
) -> Vec<RelationCore<'id>> {
    let left_space = SetSpace::try_from_space(left.local_space.space().clone()).expect("set space");
    let right_space =
        SetSpace::try_from_space(right.local_space.space().clone()).expect("set space");
    let target_space = MapSpace::from_domain_and_range(left_space, right_space).into_space();
    let n_param = target_space.n_param();
    let n = target_space.dim(SpaceDim::In).expect("map domain");
    assert_eq!(
        target_space.dim(SpaceDim::Out),
        Some(n),
        "lexicographic operands must have equal arity"
    );
    let target_visible = target_space.total_dim();
    let left_locals = left.local_space.n_div();
    let right_locals = right.local_space.n_div();
    let mut left_mapping = (0..n_param).collect::<Vec<_>>();
    left_mapping.extend((0..n).map(|position| n_param + position));
    left_mapping.extend((0..left_locals).map(|position| target_visible + position));
    let mut right_mapping = (0..n_param).collect::<Vec<_>>();
    right_mapping.extend((0..n).map(|position| n_param + n + position));
    right_mapping.extend((0..right_locals).map(|position| target_visible + left_locals + position));
    let strict = matches!(order, LexOrder::Gt | LexOrder::Lt);
    let reversed = matches!(order, LexOrder::Le | LexOrder::Lt);
    let term_count = n + usize::from(!strict && n == 0);
    let mut result = Vec::with_capacity(term_count);
    for pivot in 0..term_count {
        let mut system = relation_from_mapped_systems(
            target_space.clone(),
            left_locals + right_locals,
            [
                (relation_system(left), left_mapping.clone()),
                (relation_system(right), right_mapping.clone()),
            ],
            (0..pivot.min(n)).map(|position| {
                let mut row = vec![Int::zero(); target_visible + left_locals + right_locals + 1];
                row[1 + n_param + position] = Int::one();
                row[1 + n_param + n + position] = Int::from_i64(-1);
                row
            }),
        );
        if pivot < n {
            let mut row = vec![Int::zero(); target_visible + left_locals + right_locals + 1];
            row[0] = Int::from_i64(if strict || pivot + 1 < n { -1 } else { 0 });
            let sign = if reversed { -1 } else { 1 };
            row[1 + n_param + pivot] = Int::from_i64(sign);
            row[1 + n_param + n + pivot] = Int::from_i64(-sign);
            system.inequalities.push(row);
            system.normalize_and_remove_redundancies(false);
        }
        result.push(system);
    }
    result
}

/// A finite ordered union of basic sets.
#[derive(Clone)]
pub struct Set<'id> {
    core: Rc<UnionCore<'id>>,
}

impl<'id> Set<'id> {
    #[must_use]
    pub fn empty(space: SetSpace<'id>) -> Self {
        Self {
            core: crate::cow::new(UnionCore::empty(space.into_space())),
        }
    }

    #[must_use]
    pub fn universe(space: SetSpace<'id>) -> Self {
        Self::from_basic_set(BasicSet::universe(space))
    }

    #[must_use]
    pub fn from_basic_set(basic: BasicSet<'id>) -> Self {
        if basic.plain_is_empty() {
            let space = SetSpace::try_from_space(basic.space().clone()).expect("checked set space");
            return Self::empty(space);
        }
        let space = basic.space().clone();
        let core = basic.core;
        Self {
            core: crate::cow::new(UnionCore::singleton(space, core)),
        }
    }

    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        self.core.space.ctx()
    }

    #[must_use]
    pub fn space(&self) -> &Space<'id> {
        &self.core.space
    }

    #[must_use]
    pub fn plain_is_empty(&self) -> bool {
        self.core.disjuncts.is_empty()
    }

    #[must_use]
    pub fn n_basic_set(&self) -> usize {
        self.core.disjuncts.len()
    }

    #[must_use]
    pub fn disjuncts_are_known_disjoint(&self) -> bool {
        self.core.is_disjoint()
    }

    #[must_use]
    pub fn plain_is_universe(&self) -> bool {
        self.core.disjuncts.iter().any(|core| {
            !core.is_explicit_empty()
                && core.equalities.rows() == 0
                && core.inequalities.rows() == 0
        })
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.core
            .disjuncts
            .iter()
            .all(|core| relation_is_empty(core))
    }

    #[must_use]
    pub fn is_universe(&self) -> bool {
        let space = SetSpace::try_from_space(self.space().clone()).expect("set space");
        Set::universe(space)
            .is_subset(self)
            .unwrap_or_else(|_| unreachable!("identical spaces are compatible"))
    }

    pub fn is_subset(&self, other: &Self) -> Result<bool, CompatibilityError<'id>> {
        let (left, right) = align_set_operands(self.clone(), other.clone())?;
        Ok(union_subset(&left.core, &right.core))
    }

    pub fn is_strict_subset(&self, other: &Self) -> Result<bool, CompatibilityError<'id>> {
        Ok(self.is_subset(other)? && !self.is_equal(other)?)
    }

    pub fn is_equal(&self, other: &Self) -> Result<bool, CompatibilityError<'id>> {
        let (left, right) = align_set_operands(self.clone(), other.clone())?;
        Ok(union_subset(&left.core, &right.core) && union_subset(&right.core, &left.core))
    }

    pub fn is_disjoint(&self, other: &Self) -> Result<bool, CompatibilityError<'id>> {
        let (left, right) = align_set_operands(self.clone(), other.clone())?;
        Ok(union_disjoint(&left.core, &right.core))
    }

    pub fn align_params(mut self, model: &Space<'id>) -> Result<Self, CompatibilityError<'id>> {
        let Some(alignment) = crate::space::parameter_alignment_model(self.space(), model)? else {
            return Ok(self);
        };
        self.align_params_to_mut(&alignment);
        Ok(self)
    }

    pub fn union(self, other: Self) -> Result<Self, CompatibilityError<'id>> {
        let (mut left, right) = align_set_operands(self, other)?;
        if left.plain_is_equal(&right) {
            return Ok(left);
        }
        left.append_same_space_mut(right);
        Ok(left)
    }

    #[track_caller]
    pub fn union_disjoint(self, other: Self) -> Result<Self, CompatibilityError<'id>> {
        let (mut left, right) = align_set_operands(self, other)?;
        assert!(
            union_disjoint(&left.core, &right.core),
            "union_disjoint requires disjoint inputs"
        );
        let internally_disjoint =
            left.disjuncts_are_known_disjoint() && right.disjuncts_are_known_disjoint();
        left.append_same_space_mut(right);
        if internally_disjoint {
            left = left.mark_disjoint();
        }
        Ok(left)
    }

    #[must_use]
    pub fn union_all(
        values: impl IntoIterator<Item = Self>,
    ) -> Result<Option<Self>, CompatibilityError<'id>> {
        let mut values = values.into_iter();
        let Some(first) = values.next() else {
            return Ok(None);
        };
        values
            .try_fold(first, |result, value| result.union(value))
            .map(Some)
    }

    pub fn intersect(self, other: Self) -> Result<Self, CompatibilityError<'id>> {
        let (left, right) = align_set_operands(self, other)?;
        let space = left.space().clone();
        let cores = left.core.disjuncts.iter().flat_map(|left_core| {
            right.core.disjuncts.iter().map(move |right_core| {
                intersect_relation_cores((**left_core).clone(), (**right_core).clone())
            })
        });
        Ok(union_set_from_cores(space, cores))
    }

    pub fn intersect_params(mut self, mut params: Self) -> Result<Self, CompatibilityError<'id>> {
        let set_diagnostic = self.space().clone();
        let params_diagnostic = params.space().clone();
        if let Some(model) = crate::space::parameter_alignment_model(self.space(), params.space())?
        {
            self.align_params_to_mut(&model);
            params.align_params_to_mut(&model);
        }
        if params.space().dim(SpaceDim::Set) != Some(0) {
            return Err(CompatibilityError::new(
                CompatibilityKind::Space,
                set_diagnostic,
                params_diagnostic,
            ));
        }
        let space = self.space().clone();
        let cores = self.core.disjuncts.iter().flat_map(|set_core| {
            params.core.disjuncts.iter().map(move |params_core| {
                intersect_parameter_relation((**set_core).clone(), (**params_core).clone())
            })
        });
        Ok(union_set_from_cores(space, cores))
    }
    fn intersect_factor(
        mut self,
        mut factor: Self,
        range_factor: bool,
    ) -> Result<Self, CompatibilityError<'id>> {
        let set_diagnostic = self.space().clone();
        let factor_diagnostic = factor.space().clone();
        if let Some(model) = crate::space::parameter_alignment_model(self.space(), factor.space())?
        {
            self.align_params_to_mut(&model);
            factor.align_params_to_mut(&model);
        }
        let Some(nested) = self.space().nested(SpaceTuple::Set) else {
            return Err(CompatibilityError::new(
                CompatibilityKind::Space,
                set_diagnostic,
                factor_diagnostic,
            ));
        };
        let nested_tuple = if range_factor {
            SpaceTuple::Out
        } else {
            SpaceTuple::In
        };
        if !tuples_match(nested, nested_tuple, factor.space(), SpaceTuple::Set) {
            return Err(CompatibilityError::new(
                CompatibilityKind::Space,
                set_diagnostic,
                factor_diagnostic,
            ));
        }
        let n_param = self.space().n_param();
        let offset = if range_factor {
            nested.dim(SpaceDim::In).expect("wrapped domain")
        } else {
            0
        };
        let factor_dims = factor.space().dim(SpaceDim::Set).expect("factor set space");
        let mut mapping = (0..n_param).collect::<Vec<_>>();
        mapping.extend((0..factor_dims).map(|position| n_param + offset + position));
        let space = self.space().clone();
        let cores = self
            .core
            .disjuncts
            .iter()
            .flat_map(|main_core| {
                let mapping = mapping.clone();
                let space = space.clone();
                factor.core.disjuncts.iter().map(move |factor_core| {
                    intersect_embedded_relation_cores(
                        main_core,
                        factor_core,
                        space.clone(),
                        mapping.clone(),
                    )
                })
            })
            .collect::<Vec<_>>();
        Ok(union_set_from_cores(space, cores))
    }

    pub fn intersect_factor_domain(self, factor: Self) -> Result<Self, CompatibilityError<'id>> {
        self.intersect_factor(factor, false)
    }

    pub fn intersect_factor_range(self, factor: Self) -> Result<Self, CompatibilityError<'id>> {
        self.intersect_factor(factor, true)
    }

    pub fn subtract(self, other: Self) -> Result<Self, CompatibilityError<'id>> {
        let (left, right) = align_set_operands(self, other)?;
        left.intersect(right.complement())
    }

    pub fn sum(self, other: Self) -> Result<Self, CompatibilityError<'id>> {
        let (left, right) = align_set_operands(self, other)?;
        let space = left.space().clone();
        let cores = left.core.disjuncts.iter().flat_map(|left_core| {
            right
                .core
                .disjuncts
                .iter()
                .map(move |right_core| sum_basic_set_cores(left_core, right_core))
        });
        Ok(union_set_from_cores(space, cores))
    }

    pub fn add_constraint(
        self,
        constraint: Constraint<'id>,
    ) -> Result<Self, CompatibilityError<'id>> {
        let context = Set::from_basic_set(BasicSet::from_constraints(
            constraint.local_space().clone(),
            vec![constraint],
        ));
        self.intersect(context)
    }

    pub fn gist(self, context: Self) -> Result<Self, CompatibilityError<'id>> {
        let (value, context) = align_set_operands(self, context)?;
        let space = value.space().clone();
        Ok(union_set_from_cores(
            space,
            gist_union_cores(&value.core, &context.core),
        ))
    }

    pub fn gist_params(mut self, mut context: Self) -> Result<Self, CompatibilityError<'id>> {
        let set_diagnostic = self.space().clone();
        let context_diagnostic = context.space().clone();
        if let Some(model) = crate::space::parameter_alignment_model(self.space(), context.space())?
        {
            self.align_params_to_mut(&model);
            context.align_params_to_mut(&model);
        }
        if context.space().dim(SpaceDim::Set) != Some(0) {
            return Err(CompatibilityError::new(
                CompatibilityKind::Space,
                set_diagnostic,
                context_diagnostic,
            ));
        }
        let target = RelationCore::universe(LocalSpace::from(self.space().clone()));
        let contexts = context
            .core
            .disjuncts
            .iter()
            .map(|core| parameter_context_relation(&target, (**core).clone()))
            .collect::<Vec<_>>();
        let context = union_set_from_cores(self.space().clone(), contexts);
        self.gist(context)
    }

    #[must_use]
    pub fn complement(self) -> Self {
        let space = self.space().clone();
        union_set_from_cores(space, complement_union_cores(&self.core))
    }

    #[must_use]
    pub fn coalesce(self) -> Self {
        if self.core.disjuncts.len() <= 1 {
            return self;
        }
        let space = self.space().clone();
        union_set_from_cores(space, coalesce_union_cores(&self.core))
    }

    #[must_use]
    pub fn make_disjoint(self) -> Self {
        if self.disjuncts_are_known_disjoint() {
            return self;
        }
        let space = self.space().clone();
        union_set_from_cores(space, make_disjoint_union_cores(&self.core)).mark_disjoint()
    }

    pub fn basic_sets(&self) -> impl ExactSizeIterator<Item = BasicSet<'id>> + '_ {
        self.core.disjuncts.iter().cloned().map(|core| {
            crate::cow::record_iterator_item();
            BasicSet::from_core(core)
        })
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `basic` has a different space.
    pub fn add_basic_set(mut self, basic: BasicSet<'id>) -> Self {
        assert_eq!(
            self.space(),
            basic.space(),
            "basic set has a different space"
        );
        if basic.plain_is_empty() {
            return self;
        }
        let core = crate::cow::make_mut(&mut self.core);
        core.disjuncts.push(basic.core);
        core.sort_disjuncts();
        core.invalidate_after_disjunct_change();
        self
    }

    #[must_use]
    #[track_caller]
    pub fn add_params(self, count: usize) -> Self {
        let position = self.space().n_param();
        self.insert_params(position, count)
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the value is not set-shaped or the resulting dimension count overflows.
    pub fn add_set_dims(self, count: usize) -> Self {
        let position = self
            .space()
            .dim(SpaceDim::Set)
            .expect("set must have a set tuple");
        self.insert_set_dims(position, count)
    }

    #[must_use]
    #[track_caller]
    pub fn insert_params(self, position: usize, count: usize) -> Self {
        if relation_insert_is_identity(self.space(), SpaceDim::Param, position, count) {
            return self;
        }
        self.surgery(
            |space| space.insert_dims_mut(SpaceDim::Param, position, count),
            |core| core.insert_dims(SpaceDim::Param, position, count),
        )
    }

    #[must_use]
    #[track_caller]
    pub fn insert_set_dims(self, position: usize, count: usize) -> Self {
        if relation_insert_is_identity(self.space(), SpaceDim::Set, position, count) {
            return self;
        }
        self.surgery(
            |space| space.insert_dims_mut(SpaceDim::Set, position, count),
            |core| core.insert_dims(SpaceDim::Set, position, count),
        )
    }

    #[must_use]
    #[track_caller]
    pub fn remove_params(self, range: impl RangeBounds<usize>) -> Self {
        self.project_out_params(range)
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the value is not set-shaped or `range` is out of bounds.
    pub fn remove_set_dims(self, range: impl RangeBounds<usize>) -> Self {
        self.project_out_set(range)
    }

    #[must_use]
    #[track_caller]
    pub fn move_dims(
        self,
        destination: (SetDim, usize),
        source: (SetDim, usize),
        count: usize,
    ) -> Self {
        let destination_dimension = set_dimension(destination.0);
        let source_dimension = set_dimension(source.0);
        if relation_move_is_identity(
            self.space(),
            destination_dimension,
            destination.1,
            source_dimension,
            source.1,
            count,
        ) {
            return self;
        }
        self.surgery(
            |space| {
                space.move_dims_mut(
                    destination_dimension,
                    destination.1,
                    source_dimension,
                    source.1,
                    count,
                );
            },
            |core| {
                core.move_dims(
                    destination_dimension,
                    destination.1,
                    source_dimension,
                    source.1,
                    count,
                );
            },
        )
    }

    #[must_use]
    pub fn detect_equalities(mut self) -> Self {
        if self
            .core
            .disjuncts
            .iter()
            .all(|core| equality_detection_is_identity(core))
        {
            return self;
        }
        let core = crate::cow::make_mut(&mut self.core);
        for disjunct in &mut core.disjuncts {
            if !equality_detection_is_identity(disjunct) {
                crate::cow::make_mut(disjunct).detect_implicit_equalities();
            }
        }
        core.memo.invalidate();
        self
    }

    #[must_use]
    pub fn remove_redundancies(mut self) -> Self {
        if self
            .core
            .disjuncts
            .iter()
            .all(|core| redundancy_removal_is_identity(core))
        {
            return self;
        }
        let core = crate::cow::make_mut(&mut self.core);
        for disjunct in &mut core.disjuncts {
            if !redundancy_removal_is_identity(disjunct) {
                crate::cow::make_mut(disjunct).remove_semantic_redundancies(true);
            }
        }
        core.memo.invalidate();
        self
    }

    #[must_use]
    pub fn drop_unused_params(mut self) -> Self {
        assert!(
            self.space().has_named_params(),
            "drop_unused_params requires named parameters"
        );
        for parameter in (0..self.space().n_param()).rev() {
            let unused = self
                .core
                .disjuncts
                .iter()
                .all(|core| relation_parameter_is_unused(core, parameter));
            if unused {
                self = self.project_out_params(parameter..parameter + 1);
            }
        }
        self
    }

    #[must_use]
    pub fn remove_divs(mut self) -> Self {
        if self
            .core
            .disjuncts
            .iter()
            .all(|core| core.local_space.n_div() == 0)
        {
            return self;
        }
        let core = crate::cow::make_mut(&mut self.core);
        for disjunct in &mut core.disjuncts {
            let count = disjunct.local_space.n_div();
            if count != 0 {
                relation_remove_local_divs(crate::cow::make_mut(disjunct), 0, count);
            }
        }
        core.memo.invalidate();
        self
    }

    #[must_use]
    pub fn remove_unknown_divs(mut self) -> Self {
        if self
            .core
            .disjuncts
            .iter()
            .all(|core| core.local_space.divs_known())
        {
            return self;
        }
        let core = crate::cow::make_mut(&mut self.core);
        for disjunct in &mut core.disjuncts {
            if !disjunct.local_space.divs_known() {
                remove_unknown_relation_divs(crate::cow::make_mut(disjunct));
            }
        }
        core.memo.invalidate();
        self
    }

    #[must_use]
    pub fn compute_divs(self) -> Self {
        if self
            .core
            .disjuncts
            .iter()
            .all(|core| core.local_space.divs_known())
        {
            return self;
        }
        let space = self.space().clone();
        let cores = self
            .core
            .disjuncts
            .iter()
            .flat_map(|core| compute_relation_divisions(core))
            .collect::<Vec<_>>();
        union_set_from_cores(space, cores)
    }

    #[must_use]
    pub fn eliminate_params(mut self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.space().n_param(), range);
        validate_relation_drop(self.space(), SpaceDim::Param, position, count);
        if count == 0 {
            return self;
        }
        let core = crate::cow::make_mut(&mut self.core);
        for disjunct in &mut core.disjuncts {
            relation_project_dims(
                crate::cow::make_mut(disjunct),
                SpaceDim::Param,
                position,
                count,
                false,
            );
        }
        core.memo.invalidate();
        self
    }

    #[must_use]
    pub fn eliminate_set(mut self, range: impl RangeBounds<usize>) -> Self {
        let size = self.space().dim(SpaceDim::Set).expect("set space");
        let (position, count) = normalize_range(size, range);
        validate_relation_drop(self.space(), SpaceDim::Set, position, count);
        if count == 0 {
            return self;
        }
        let core = crate::cow::make_mut(&mut self.core);
        for disjunct in &mut core.disjuncts {
            relation_project_dims(
                crate::cow::make_mut(disjunct),
                SpaceDim::Set,
                position,
                count,
                false,
            );
        }
        core.memo.invalidate();
        self
    }

    #[must_use]
    pub fn project_out_params(self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.space().n_param(), range);
        if relation_drop_is_identity(self.space(), SpaceDim::Param, position, count) {
            return self;
        }
        self.surgery(
            |space| space.drop_dims_mut(SpaceDim::Param, position, count),
            |core| {
                relation_project_dims(core, SpaceDim::Param, position, count, true);
            },
        )
    }

    #[must_use]
    pub fn project_out_set(self, range: impl RangeBounds<usize>) -> Self {
        let size = self.space().dim(SpaceDim::Set).expect("set space");
        let (position, count) = normalize_range(size, range);
        if relation_drop_is_identity(self.space(), SpaceDim::Set, position, count) {
            return self;
        }
        self.surgery(
            |space| space.drop_dims_mut(SpaceDim::Set, position, count),
            |core| {
                relation_project_dims(core, SpaceDim::Set, position, count, true);
            },
        )
    }

    #[must_use]
    pub fn project_out_named_param(self, id: &Id<'id>) -> Self {
        let Some(position) = self.space().find_dim_by_id(SpaceDim::Param, id) else {
            return self;
        };
        self.project_out_params(position..position + 1)
    }

    #[must_use]
    pub fn project_out_named_params(mut self, ids: impl IntoIterator<Item = Id<'id>>) -> Self {
        for id in ids {
            self = self.project_out_named_param(&id);
        }
        self
    }

    #[must_use]
    pub fn remove_local_divs_involving_params(mut self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.space().n_param(), range);
        if !self.core.disjuncts.iter().any(|core| {
            relation_has_divs_involving(core, LocalSpaceDim::Param, position, count)
        }) {
            return self;
        }
        let core = crate::cow::make_mut(&mut self.core);
        for disjunct in &mut core.disjuncts {
            if relation_has_divs_involving(disjunct, LocalSpaceDim::Param, position, count) {
                remove_relation_divs_involving(
                    crate::cow::make_mut(disjunct),
                    LocalSpaceDim::Param,
                    position,
                    count,
                );
            }
        }
        core.memo.invalidate();
        self
    }

    #[must_use]
    pub fn remove_local_divs_involving_set(mut self, range: impl RangeBounds<usize>) -> Self {
        let size = self.space().dim(SpaceDim::Set).expect("set space");
        let (position, count) = normalize_range(size, range);
        if !self
            .core
            .disjuncts
            .iter()
            .any(|core| relation_has_divs_involving(core, LocalSpaceDim::Set, position, count))
        {
            return self;
        }
        let core = crate::cow::make_mut(&mut self.core);
        for disjunct in &mut core.disjuncts {
            if relation_has_divs_involving(disjunct, LocalSpaceDim::Set, position, count) {
                remove_relation_divs_involving(
                    crate::cow::make_mut(disjunct),
                    LocalSpaceDim::Set,
                    position,
                    count,
                );
            }
        }
        core.memo.invalidate();
        self
    }

    #[must_use]
    pub fn split_dims(mut self, dimension: SetDim, range: impl RangeBounds<usize>) -> Self {
        let dimension = set_dimension(dimension);
        let size = self.space().dim(dimension).expect("set dimension category");
        let (position, count) = normalize_range(size, range);
        for offset in 0..count {
            let local_space = LocalSpace::from(self.space().clone());
            let column = relation_column(&local_space, dimension, position + offset);
            let mut nonnegative = vec![Int::zero(); local_space.layout().constraint_width()];
            nonnegative[column] = Int::one();
            let mut negative = vec![Int::zero(); local_space.layout().constraint_width()];
            negative[0] = Int::from_i64(-1);
            negative[column] = Int::from_i64(-1);
            let halves = Set::from_basic_set(BasicSet::from_constraints(
                local_space.clone(),
                vec![Constraint::inequality(
                    local_space.clone(),
                    IntVec::from_ints(self.ctx(), nonnegative),
                )],
            ))
            .union(Set::from_basic_set(BasicSet::from_constraints(
                local_space.clone(),
                vec![Constraint::inequality(
                    local_space,
                    IntVec::from_ints(self.ctx(), negative),
                )],
            )))
            .unwrap_or_else(|_| unreachable!("identical spaces are compatible"));
            self = self
                .intersect(halves)
                .unwrap_or_else(|_| unreachable!("identical spaces are compatible"));
        }
        self
    }

    #[must_use]
    pub fn lift(self) -> Self {
        if self.plain_is_empty() {
            return self;
        }
        let mut cores = self
            .core
            .disjuncts
            .iter()
            .map(|core| (**core).clone())
            .collect::<Vec<_>>();
        globalize_relation_cores(&mut cores);
        let lifted = cores
            .into_iter()
            .map(|core| lift_basic_set_core(&core))
            .collect::<Vec<_>>();
        let space = lifted
            .first()
            .expect("nonempty union")
            .local_space
            .space()
            .clone();
        union_set_from_cores(space, lifted)
    }

    #[must_use]
    pub fn parameter_domain(self) -> Self {
        let space = self.space().clone().params();
        let set_space = SetSpace::set_from_params(space).into_space();
        let cores = self
            .core
            .disjuncts
            .iter()
            .map(|core| {
                let mut core = (**core).clone();
                let count = core
                    .local_space
                    .space()
                    .dim(SpaceDim::Set)
                    .expect("set space");
                relation_project_dims(&mut core, SpaceDim::Set, 0, count, true);
                core
            })
            .collect::<Vec<_>>();
        union_set_from_cores(set_space, cores)
    }

    pub fn apply(mut self, mut relation: Map<'id>) -> Result<Self, CompatibilityError<'id>> {
        let set_diagnostic = self.space().clone();
        let relation_diagnostic = relation.space().clone();
        if let Some(model) =
            crate::space::parameter_alignment_model(self.space(), relation.space())?
        {
            self.align_params_to_mut(&model);
            relation.align_params_to_mut(&model);
        }
        if !tuples_match(
            self.space(),
            SpaceTuple::Set,
            relation.space(),
            SpaceTuple::In,
        ) {
            return Err(CompatibilityError::new(
                CompatibilityKind::Space,
                set_diagnostic,
                relation_diagnostic,
            ));
        }
        let target_space = MapSpace::try_from_space(relation.space().clone())
            .expect("map space")
            .range()
            .into_space();
        let cores = self.core.disjuncts.iter().flat_map(|set_core| {
            relation
                .core
                .disjuncts
                .iter()
                .map(move |map_core| apply_basic_set_core(set_core, map_core))
        });
        Ok(union_set_from_cores(target_space, cores))
    }

    pub fn preimage(
        mut self,
        mut function: MultiAff<'id>,
    ) -> Result<Self, CompatibilityError<'id>> {
        let set_diagnostic = self.space().clone();
        let function_diagnostic = function.space().clone();
        if let Some(model) =
            crate::space::parameter_alignment_model(self.space(), function.space())?
        {
            self.align_params_to_mut(&model);
            function.align_params_to_mut(&model);
        }
        if !tuples_match(
            self.space(),
            SpaceTuple::Set,
            function.space(),
            SpaceTuple::Out,
        ) {
            return Err(CompatibilityError::new(
                CompatibilityKind::Space,
                set_diagnostic,
                function_diagnostic,
            ));
        }
        let target_space = MapSpace::try_from_space(function.space().clone())
            .expect("multi-affine map space")
            .domain()
            .into_space();
        let mut cores = Vec::with_capacity(self.core.disjuncts.len());
        for core in &self.core.disjuncts {
            let value = BasicSet::from_core(core.clone())
                .preimage(function.clone())
                .unwrap_or_else(|_| unreachable!("validated preimage spaces"));
            cores.push((*value.core).clone());
        }
        Ok(union_set_from_cores(target_space, cores))
    }

    fn lex_set(self, other: Self, order: LexOrder) -> Result<Map<'id>, CompatibilityError<'id>> {
        let (left, right) = align_set_operands(self, other)?;
        let target_space = MapSpace::from_domain_and_range(
            SetSpace::try_from_space(left.space().clone()).expect("set space"),
            SetSpace::try_from_space(right.space().clone()).expect("set space"),
        )
        .into_space();
        let cores = left.core.disjuncts.iter().flat_map(|left_core| {
            right
                .core
                .disjuncts
                .iter()
                .flat_map(move |right_core| lex_basic_set_cores(left_core, right_core, order))
        });
        Ok(union_map_from_cores(target_space, cores))
    }

    pub fn lex_ge_set(self, other: Self) -> Result<Map<'id>, CompatibilityError<'id>> {
        self.lex_set(other, LexOrder::Ge)
    }

    pub fn lex_gt_set(self, other: Self) -> Result<Map<'id>, CompatibilityError<'id>> {
        self.lex_set(other, LexOrder::Gt)
    }

    pub fn lex_le_set(self, other: Self) -> Result<Map<'id>, CompatibilityError<'id>> {
        self.lex_set(other, LexOrder::Le)
    }

    pub fn lex_lt_set(self, other: Self) -> Result<Map<'id>, CompatibilityError<'id>> {
        self.lex_set(other, LexOrder::Lt)
    }

    fn surgery(
        mut self,
        update_space: impl FnOnce(&mut Space<'id>),
        update_relation: impl Fn(&mut RelationCore<'id>),
    ) -> Self {
        let core = crate::cow::make_mut(&mut self.core);
        update_space(&mut core.space);
        for disjunct in &mut core.disjuncts {
            update_relation(crate::cow::make_mut(disjunct));
        }
        core.memo.invalidate();
        self
    }

    pub(crate) fn insert_dims_mut(&mut self, dimension: SpaceDim, position: usize, count: usize) {
        let core = crate::cow::make_mut(&mut self.core);
        core.space.insert_dims_mut(dimension, position, count);
        for disjunct in &mut core.disjuncts {
            crate::cow::make_mut(disjunct).insert_dims(dimension, position, count);
        }
        core.memo.invalidate();
    }

    pub(crate) fn drop_dims_mut(&mut self, dimension: SpaceDim, position: usize, count: usize) {
        let core = crate::cow::make_mut(&mut self.core);
        core.space.drop_dims_mut(dimension, position, count);
        for disjunct in &mut core.disjuncts {
            crate::cow::make_mut(disjunct).drop_dims(dimension, position, count);
        }
        core.memo.invalidate();
    }

    pub(crate) fn move_dims_mut(
        &mut self,
        destination: SpaceDim,
        destination_position: usize,
        source: SpaceDim,
        source_position: usize,
        count: usize,
    ) {
        let core = crate::cow::make_mut(&mut self.core);
        core.space.move_dims_mut(
            destination,
            destination_position,
            source,
            source_position,
            count,
        );
        for disjunct in &mut core.disjuncts {
            crate::cow::make_mut(disjunct).move_dims(
                destination,
                destination_position,
                source,
                source_position,
                count,
            );
        }
        core.memo.invalidate();
    }

    #[must_use]
    pub(crate) fn mark_disjoint(mut self) -> Self {
        if self.core.is_disjoint() {
            return self;
        }
        crate::cow::make_mut(&mut self.core).mark_disjoint();
        self
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.core, &other.core) || self.core.plain_is_equal(&other.core)
    }

    pub fn plain_is_disjoint(&self, other: &Self) -> bool {
        if self.space() != other.space() {
            return false;
        }
        self.core.disjuncts.iter().all(|left| {
            other
                .core
                .disjuncts
                .iter()
                .all(|right| left.is_plainly_disjoint(right))
        })
    }

    pub(crate) fn append_same_space_mut(&mut self, other: Self) {
        assert_eq!(self.space(), other.space(), "set spaces do not match");
        if self.plain_is_empty() || other.plain_is_universe() {
            *self = other;
            return;
        }
        if other.plain_is_empty() || self.plain_is_universe() {
            return;
        }
        let other_core = Rc::try_unwrap(other.core).unwrap_or_else(|shared| (*shared).clone());
        let core = crate::cow::make_mut(&mut self.core);
        core.disjuncts.extend(other_core.disjuncts);
        core.sort_disjuncts();
        core.invalidate_after_disjunct_change();
    }

    pub(crate) fn append_same_space(mut self, other: Self) -> Self {
        self.append_same_space_mut(other);
        self
    }

    pub(crate) fn align_params_to(mut self, model: &Space<'id>) -> Self {
        self.align_params_to_mut(model);
        self
    }

    pub(crate) fn align_params_to_mut(&mut self, model: &Space<'id>) {
        if crate::aff::parameters_match(self.space(), model) {
            return;
        }
        let core = crate::cow::make_mut(&mut self.core);
        core.space.align_params_to_mut(model);
        for disjunct in &mut core.disjuncts {
            crate::cow::make_mut(disjunct).align_params_to_mut(model);
        }
        core.invalidate_after_parameter_alignment();
    }
}

impl fmt::Debug for Set<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Set")
            .field("space", &self.core.space)
            .field("disjuncts", &self.core.disjuncts)
            .field("disjoint", &self.core.is_disjoint())
            .finish_non_exhaustive()
    }
}

/// A finite ordered union of basic maps.
#[derive(Clone)]
pub struct Map<'id> {
    core: Rc<UnionCore<'id>>,
}

impl<'id> Map<'id> {
    #[must_use]
    pub fn empty(space: MapSpace<'id>) -> Self {
        Self {
            core: crate::cow::new(UnionCore::empty(space.into_space())),
        }
    }

    #[must_use]
    pub fn universe(space: MapSpace<'id>) -> Self {
        Self::from_basic_map(BasicMap::universe(space))
    }

    #[must_use]
    pub fn from_basic_map(basic: BasicMap<'id>) -> Self {
        if basic.plain_is_empty() {
            let space = MapSpace::try_from_space(basic.space().clone()).expect("checked map space");
            return Self::empty(space);
        }
        let space = basic.space().clone();
        let core = basic.core;
        Self {
            core: crate::cow::new(UnionCore::singleton(space, core)),
        }
    }

    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        self.core.space.ctx()
    }

    #[must_use]
    pub fn space(&self) -> &Space<'id> {
        &self.core.space
    }

    #[must_use]
    pub fn plain_is_empty(&self) -> bool {
        self.core.disjuncts.is_empty()
    }

    #[must_use]
    pub fn n_basic_map(&self) -> usize {
        self.core.disjuncts.len()
    }

    #[must_use]
    pub fn disjuncts_are_known_disjoint(&self) -> bool {
        self.core.is_disjoint()
    }

    #[must_use]
    pub fn plain_is_universe(&self) -> bool {
        self.core.disjuncts.iter().any(|core| {
            !core.is_explicit_empty()
                && core.equalities.rows() == 0
                && core.inequalities.rows() == 0
        })
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.core
            .disjuncts
            .iter()
            .all(|core| relation_is_empty(core))
    }

    #[must_use]
    pub fn is_universe(&self) -> bool {
        let space = MapSpace::try_from_space(self.space().clone()).expect("map space");
        Map::universe(space)
            .is_subset(self)
            .unwrap_or_else(|_| unreachable!("identical spaces are compatible"))
    }

    pub fn is_subset(&self, other: &Self) -> Result<bool, CompatibilityError<'id>> {
        let (left, right) = align_map_operands(self.clone(), other.clone())?;
        Ok(union_subset(&left.core, &right.core))
    }

    pub fn is_strict_subset(&self, other: &Self) -> Result<bool, CompatibilityError<'id>> {
        Ok(self.is_subset(other)? && !self.is_equal(other)?)
    }

    pub fn is_equal(&self, other: &Self) -> Result<bool, CompatibilityError<'id>> {
        let (left, right) = align_map_operands(self.clone(), other.clone())?;
        Ok(union_subset(&left.core, &right.core) && union_subset(&right.core, &left.core))
    }

    pub fn is_disjoint(&self, other: &Self) -> Result<bool, CompatibilityError<'id>> {
        let (left, right) = align_map_operands(self.clone(), other.clone())?;
        Ok(union_disjoint(&left.core, &right.core))
    }

    #[must_use]
    pub fn plain_is_single_valued(&self) -> bool {
        match self.core.disjuncts.as_slice() {
            [] => true,
            [core] => map_core_is_plainly_single_valued(core),
            _ => false,
        }
    }

    #[must_use]
    pub fn plain_is_injective(&self) -> bool {
        self.clone().reverse().plain_is_single_valued()
    }

    #[must_use]
    pub fn is_single_valued(&self) -> bool {
        map_cores_are_single_valued(&self.core.disjuncts)
    }

    #[must_use]
    pub fn is_injective(&self) -> bool {
        self.clone().reverse().is_single_valued()
    }

    #[must_use]
    pub fn is_bijective(&self) -> bool {
        self.is_single_valued() && self.is_injective()
    }

    #[must_use]
    pub fn is_identity(&self) -> bool {
        self.space()
            .tuple_is_equal(SpaceTuple::In, self.space(), SpaceTuple::Out)
            && self
                .core
                .disjuncts
                .iter()
                .all(|core| map_core_is_identity(core))
    }

    #[must_use]
    pub fn reverse(self) -> Self {
        self.surgery(
            |space| {
                *space = space.clone().reverse();
            },
            RelationCore::reverse_map,
        )
    }

    pub fn align_params(mut self, model: &Space<'id>) -> Result<Self, CompatibilityError<'id>> {
        let Some(alignment) = crate::space::parameter_alignment_model(self.space(), model)? else {
            return Ok(self);
        };
        self.align_params_to_mut(&alignment);
        Ok(self)
    }

    pub fn union(self, other: Self) -> Result<Self, CompatibilityError<'id>> {
        let (mut left, right) = align_map_operands(self, other)?;
        if left.plain_is_equal(&right) {
            return Ok(left);
        }
        left.append_same_space_mut(right);
        Ok(left)
    }

    #[track_caller]
    pub fn union_disjoint(self, other: Self) -> Result<Self, CompatibilityError<'id>> {
        let (mut left, right) = align_map_operands(self, other)?;
        assert!(
            union_disjoint(&left.core, &right.core),
            "union_disjoint requires disjoint inputs"
        );
        let internally_disjoint =
            left.disjuncts_are_known_disjoint() && right.disjuncts_are_known_disjoint();
        left.append_same_space_mut(right);
        if internally_disjoint {
            left = left.mark_disjoint();
        }
        Ok(left)
    }

    pub fn intersect(self, other: Self) -> Result<Self, CompatibilityError<'id>> {
        let (left, right) = align_map_operands(self, other)?;
        let space = left.space().clone();
        let cores = left.core.disjuncts.iter().flat_map(|left_core| {
            right.core.disjuncts.iter().map(move |right_core| {
                intersect_relation_cores((**left_core).clone(), (**right_core).clone())
            })
        });
        Ok(union_map_from_cores(space, cores))
    }

    fn intersect_endpoint(
        mut self,
        mut endpoint: Set<'id>,
        target: MapEndpoint,
    ) -> Result<Self, CompatibilityError<'id>> {
        let map_diagnostic = self.space().clone();
        let endpoint_diagnostic = endpoint.space().clone();
        if let Some(model) =
            crate::space::parameter_alignment_model(self.space(), endpoint.space())?
        {
            self.align_params_to_mut(&model);
            endpoint.align_params_to_mut(&model);
        }
        let tuple = match target {
            MapEndpoint::Domain => SpaceTuple::In,
            MapEndpoint::Range => SpaceTuple::Out,
        };
        if !tuples_match(self.space(), tuple, endpoint.space(), SpaceTuple::Set) {
            return Err(CompatibilityError::new(
                CompatibilityKind::Space,
                map_diagnostic,
                endpoint_diagnostic,
            ));
        }
        let space = self.space().clone();
        let cores = self.core.disjuncts.iter().flat_map(|map_core| {
            endpoint
                .core
                .disjuncts
                .iter()
                .map(move |set_core| intersect_map_endpoint_core(map_core, set_core, target))
        });
        Ok(union_map_from_cores(space, cores))
    }

    pub fn intersect_domain(self, domain: Set<'id>) -> Result<Self, CompatibilityError<'id>> {
        self.intersect_endpoint(domain, MapEndpoint::Domain)
    }

    pub fn intersect_range(self, range: Set<'id>) -> Result<Self, CompatibilityError<'id>> {
        self.intersect_endpoint(range, MapEndpoint::Range)
    }

    pub fn intersect_params(
        mut self,
        mut params: Set<'id>,
    ) -> Result<Self, CompatibilityError<'id>> {
        let map_diagnostic = self.space().clone();
        let params_diagnostic = params.space().clone();
        if let Some(model) = crate::space::parameter_alignment_model(self.space(), params.space())?
        {
            self.align_params_to_mut(&model);
            params.align_params_to_mut(&model);
        }
        if params.space().dim(SpaceDim::Set) != Some(0) {
            return Err(CompatibilityError::new(
                CompatibilityKind::Space,
                map_diagnostic,
                params_diagnostic,
            ));
        }
        let space = self.space().clone();
        let cores = self.core.disjuncts.iter().flat_map(|map_core| {
            params.core.disjuncts.iter().map(move |params_core| {
                intersect_parameter_relation((**map_core).clone(), (**params_core).clone())
            })
        });
        Ok(union_map_from_cores(space, cores))
    }

    fn intersect_factor_map(
        mut self,
        mut factor: Self,
        kind: MapFactor,
    ) -> Result<Self, CompatibilityError<'id>> {
        let map_diagnostic = self.space().clone();
        let factor_diagnostic = factor.space().clone();
        if let Some(model) = crate::space::parameter_alignment_model(self.space(), factor.space())?
        {
            self.align_params_to_mut(&model);
            factor.align_params_to_mut(&model);
        }
        let parent = match kind {
            MapFactor::DomainDomain | MapFactor::DomainRange => SpaceTuple::In,
            MapFactor::RangeDomain | MapFactor::RangeRange => SpaceTuple::Out,
        };
        let Some(nested) = self.space().nested(parent) else {
            return Err(CompatibilityError::new(
                CompatibilityKind::Space,
                map_diagnostic,
                factor_diagnostic,
            ));
        };
        let nested_factor = match kind {
            MapFactor::DomainDomain | MapFactor::RangeDomain => SpaceTuple::In,
            MapFactor::DomainRange | MapFactor::RangeRange => SpaceTuple::Out,
        };
        let factor_nested_tuple = match kind {
            MapFactor::DomainDomain | MapFactor::DomainRange => SpaceTuple::In,
            MapFactor::RangeDomain | MapFactor::RangeRange => SpaceTuple::Out,
        };
        let outer_tuple = match kind {
            MapFactor::DomainDomain | MapFactor::DomainRange => SpaceTuple::Out,
            MapFactor::RangeDomain | MapFactor::RangeRange => SpaceTuple::In,
        };
        let factor_outer_tuple = match kind {
            MapFactor::DomainDomain | MapFactor::DomainRange => SpaceTuple::Out,
            MapFactor::RangeDomain | MapFactor::RangeRange => SpaceTuple::In,
        };
        if !tuples_match(nested, nested_factor, factor.space(), factor_nested_tuple)
            || !tuples_match(
                self.space(),
                outer_tuple,
                factor.space(),
                factor_outer_tuple,
            )
        {
            return Err(CompatibilityError::new(
                CompatibilityKind::Space,
                map_diagnostic,
                factor_diagnostic,
            ));
        }
        let n_param = self.space().n_param();
        let n_input = self.space().dim(SpaceDim::In).expect("map domain");
        let input_offset = match kind {
            MapFactor::DomainRange => nested.dim(SpaceDim::In).expect("wrapped domain"),
            _ => 0,
        };
        let output_offset = match kind {
            MapFactor::RangeRange => nested.dim(SpaceDim::In).expect("wrapped range"),
            _ => 0,
        };
        let factor_input = factor.space().dim(SpaceDim::In).expect("factor domain");
        let factor_output = factor.space().dim(SpaceDim::Out).expect("factor range");
        let mut mapping = (0..n_param).collect::<Vec<_>>();
        mapping.extend((0..factor_input).map(|position| n_param + input_offset + position));
        mapping.extend(
            (0..factor_output).map(|position| n_param + n_input + output_offset + position),
        );
        let space = self.space().clone();
        let cores = self
            .core
            .disjuncts
            .iter()
            .flat_map(|main_core| {
                let mapping = mapping.clone();
                let space = space.clone();
                factor.core.disjuncts.iter().map(move |factor_core| {
                    intersect_embedded_relation_cores(
                        main_core,
                        factor_core,
                        space.clone(),
                        mapping.clone(),
                    )
                })
            })
            .collect::<Vec<_>>();
        Ok(union_map_from_cores(space, cores))
    }

    pub fn intersect_domain_factor_domain(
        self,
        factor: Self,
    ) -> Result<Self, CompatibilityError<'id>> {
        self.intersect_factor_map(factor, MapFactor::DomainDomain)
    }

    pub fn intersect_domain_factor_range(
        self,
        factor: Self,
    ) -> Result<Self, CompatibilityError<'id>> {
        self.intersect_factor_map(factor, MapFactor::DomainRange)
    }

    pub fn intersect_range_factor_domain(
        self,
        factor: Self,
    ) -> Result<Self, CompatibilityError<'id>> {
        self.intersect_factor_map(factor, MapFactor::RangeDomain)
    }

    pub fn intersect_range_factor_range(
        self,
        factor: Self,
    ) -> Result<Self, CompatibilityError<'id>> {
        self.intersect_factor_map(factor, MapFactor::RangeRange)
    }

    fn intersect_wrapped_domain(
        mut self,
        mut domain: Set<'id>,
        endpoint: MapEndpoint,
    ) -> Result<Self, CompatibilityError<'id>> {
        let map_diagnostic = self.space().clone();
        let domain_diagnostic = domain.space().clone();
        if let Some(model) = crate::space::parameter_alignment_model(self.space(), domain.space())?
        {
            self.align_params_to_mut(&model);
            domain.align_params_to_mut(&model);
        }
        let parent = match endpoint {
            MapEndpoint::Domain => SpaceTuple::In,
            MapEndpoint::Range => SpaceTuple::Out,
        };
        let Some(nested) = self.space().nested(parent) else {
            return Err(CompatibilityError::new(
                CompatibilityKind::Space,
                map_diagnostic,
                domain_diagnostic,
            ));
        };
        if !tuples_match(nested, SpaceTuple::In, domain.space(), SpaceTuple::Set) {
            return Err(CompatibilityError::new(
                CompatibilityKind::Space,
                map_diagnostic,
                domain_diagnostic,
            ));
        }
        let n_param = self.space().n_param();
        let n_input = self.space().dim(SpaceDim::In).expect("map domain");
        let offset = match endpoint {
            MapEndpoint::Domain => n_param,
            MapEndpoint::Range => n_param + n_input,
        };
        let n_domain = domain.space().dim(SpaceDim::Set).expect("set space");
        let mut mapping = (0..n_param).collect::<Vec<_>>();
        mapping.extend((0..n_domain).map(|position| offset + position));
        let space = self.space().clone();
        let cores = self
            .core
            .disjuncts
            .iter()
            .flat_map(|main_core| {
                let mapping = mapping.clone();
                let space = space.clone();
                domain.core.disjuncts.iter().map(move |domain_core| {
                    intersect_embedded_relation_cores(
                        main_core,
                        domain_core,
                        space.clone(),
                        mapping.clone(),
                    )
                })
            })
            .collect::<Vec<_>>();
        Ok(union_map_from_cores(space, cores))
    }

    pub fn intersect_domain_wrapped_domain(
        self,
        domain: Set<'id>,
    ) -> Result<Self, CompatibilityError<'id>> {
        self.intersect_wrapped_domain(domain, MapEndpoint::Domain)
    }

    pub fn intersect_range_wrapped_domain(
        self,
        domain: Set<'id>,
    ) -> Result<Self, CompatibilityError<'id>> {
        self.intersect_wrapped_domain(domain, MapEndpoint::Range)
    }

    pub fn subtract(self, other: Self) -> Result<Self, CompatibilityError<'id>> {
        let (left, right) = align_map_operands(self, other)?;
        left.intersect(right.complement())
    }

    pub fn subtract_domain(self, domain: Set<'id>) -> Result<Self, CompatibilityError<'id>> {
        self.intersect_domain(domain.complement())
    }

    pub fn subtract_range(self, range: Set<'id>) -> Result<Self, CompatibilityError<'id>> {
        self.intersect_range(range.complement())
    }

    pub fn sum(self, other: Self) -> Result<Self, CompatibilityError<'id>> {
        let (left, right) = align_map_operands(self, other)?;
        let space = left.space().clone();
        let cores = left.core.disjuncts.iter().flat_map(|left_core| {
            right
                .core
                .disjuncts
                .iter()
                .map(move |right_core| sum_basic_map_cores(left_core, right_core))
        });
        Ok(union_map_from_cores(space, cores))
    }

    pub fn add_constraint(
        self,
        constraint: Constraint<'id>,
    ) -> Result<Self, CompatibilityError<'id>> {
        let context = Map::from_basic_map(BasicMap::from_constraints(
            constraint.local_space().clone(),
            vec![constraint],
        ));
        self.intersect(context)
    }

    pub fn gist(self, context: Self) -> Result<Self, CompatibilityError<'id>> {
        let (value, context) = align_map_operands(self, context)?;
        let space = value.space().clone();
        Ok(union_map_from_cores(
            space,
            gist_union_cores(&value.core, &context.core),
        ))
    }

    pub fn gist_domain(mut self, mut context: Set<'id>) -> Result<Self, CompatibilityError<'id>> {
        let map_diagnostic = self.space().clone();
        let context_diagnostic = context.space().clone();
        if let Some(model) = crate::space::parameter_alignment_model(self.space(), context.space())?
        {
            self.align_params_to_mut(&model);
            context.align_params_to_mut(&model);
        }
        if !tuples_match(
            self.space(),
            SpaceTuple::In,
            context.space(),
            SpaceTuple::Set,
        ) {
            return Err(CompatibilityError::new(
                CompatibilityKind::Space,
                map_diagnostic,
                context_diagnostic,
            ));
        }
        let template = RelationCore::universe(LocalSpace::from(self.space().clone()));
        let contexts = context
            .core
            .disjuncts
            .iter()
            .map(|core| map_endpoint_context_core(&template, core, MapEndpoint::Domain))
            .collect::<Vec<_>>();
        let context = union_map_from_cores(self.space().clone(), contexts);
        self.gist(context)
    }

    pub fn gist_range(mut self, mut context: Set<'id>) -> Result<Self, CompatibilityError<'id>> {
        let map_diagnostic = self.space().clone();
        let context_diagnostic = context.space().clone();
        if let Some(model) = crate::space::parameter_alignment_model(self.space(), context.space())?
        {
            self.align_params_to_mut(&model);
            context.align_params_to_mut(&model);
        }
        if !tuples_match(
            self.space(),
            SpaceTuple::Out,
            context.space(),
            SpaceTuple::Set,
        ) {
            return Err(CompatibilityError::new(
                CompatibilityKind::Space,
                map_diagnostic,
                context_diagnostic,
            ));
        }
        let template = RelationCore::universe(LocalSpace::from(self.space().clone()));
        let contexts = context
            .core
            .disjuncts
            .iter()
            .map(|core| map_endpoint_context_core(&template, core, MapEndpoint::Range))
            .collect::<Vec<_>>();
        let context = union_map_from_cores(self.space().clone(), contexts);
        self.gist(context)
    }

    pub fn gist_params(mut self, mut context: Set<'id>) -> Result<Self, CompatibilityError<'id>> {
        let map_diagnostic = self.space().clone();
        let context_diagnostic = context.space().clone();
        if let Some(model) = crate::space::parameter_alignment_model(self.space(), context.space())?
        {
            self.align_params_to_mut(&model);
            context.align_params_to_mut(&model);
        }
        if context.space().dim(SpaceDim::Set) != Some(0) {
            return Err(CompatibilityError::new(
                CompatibilityKind::Space,
                map_diagnostic,
                context_diagnostic,
            ));
        }
        let template = RelationCore::universe(LocalSpace::from(self.space().clone()));
        let contexts = context
            .core
            .disjuncts
            .iter()
            .map(|core| parameter_context_relation(&template, (**core).clone()))
            .collect::<Vec<_>>();
        let context = union_map_from_cores(self.space().clone(), contexts);
        self.gist(context)
    }

    #[must_use]
    pub fn complement(self) -> Self {
        let space = self.space().clone();
        union_map_from_cores(space, complement_union_cores(&self.core))
    }

    #[must_use]
    pub fn coalesce(self) -> Self {
        if self.core.disjuncts.len() <= 1 {
            return self;
        }
        let space = self.space().clone();
        union_map_from_cores(space, coalesce_union_cores(&self.core))
    }

    #[must_use]
    pub fn make_disjoint(self) -> Self {
        if self.disjuncts_are_known_disjoint() {
            return self;
        }
        let space = self.space().clone();
        union_map_from_cores(space, make_disjoint_union_cores(&self.core)).mark_disjoint()
    }

    #[must_use]
    pub fn basic_maps(&self) -> impl ExactSizeIterator<Item = BasicMap<'id>> + '_ {
        self.core.disjuncts.iter().cloned().map(|core| {
            crate::cow::record_iterator_item();
            BasicMap::from_core(core)
        })
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `basic` has a different space.
    pub fn add_basic_map(mut self, basic: BasicMap<'id>) -> Self {
        assert_eq!(
            self.space(),
            basic.space(),
            "basic map has a different space"
        );
        if basic.plain_is_empty() {
            return self;
        }
        let core = crate::cow::make_mut(&mut self.core);
        core.disjuncts.push(basic.core);
        core.sort_disjuncts();
        core.invalidate_after_disjunct_change();
        self
    }

    #[must_use]
    #[track_caller]
    pub fn add_params(self, count: usize) -> Self {
        let position = self.space().n_param();
        self.insert_params(position, count)
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the value is not map-shaped or the resulting domain dimension count overflows.
    pub fn add_domain_dims(self, count: usize) -> Self {
        let position = self
            .space()
            .dim(SpaceDim::In)
            .expect("map must have a domain tuple");
        self.insert_domain_dims(position, count)
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the value is not map-shaped or the resulting range dimension count overflows.
    pub fn add_range_dims(self, count: usize) -> Self {
        let position = self
            .space()
            .dim(SpaceDim::Out)
            .expect("map must have a range tuple");
        self.insert_range_dims(position, count)
    }

    #[must_use]
    #[track_caller]
    pub fn insert_params(self, position: usize, count: usize) -> Self {
        if relation_insert_is_identity(self.space(), SpaceDim::Param, position, count) {
            return self;
        }
        self.surgery(
            |space| space.insert_dims_mut(SpaceDim::Param, position, count),
            |core| core.insert_dims(SpaceDim::Param, position, count),
        )
    }

    #[must_use]
    #[track_caller]
    pub fn insert_domain_dims(self, position: usize, count: usize) -> Self {
        if relation_insert_is_identity(self.space(), SpaceDim::In, position, count) {
            return self;
        }
        self.surgery(
            |space| space.insert_dims_mut(SpaceDim::In, position, count),
            |core| core.insert_dims(SpaceDim::In, position, count),
        )
    }

    #[must_use]
    #[track_caller]
    pub fn insert_range_dims(self, position: usize, count: usize) -> Self {
        if relation_insert_is_identity(self.space(), SpaceDim::Out, position, count) {
            return self;
        }
        self.surgery(
            |space| space.insert_dims_mut(SpaceDim::Out, position, count),
            |core| core.insert_dims(SpaceDim::Out, position, count),
        )
    }

    #[must_use]
    #[track_caller]
    pub fn remove_params(self, range: impl RangeBounds<usize>) -> Self {
        self.project_out_params(range)
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the value is not map-shaped or `range` is outside its domain tuple.
    pub fn remove_domain_dims(self, range: impl RangeBounds<usize>) -> Self {
        self.project_out_domain(range)
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if the value is not map-shaped or `range` is outside its range tuple.
    pub fn remove_range_dims(self, range: impl RangeBounds<usize>) -> Self {
        self.project_out_range(range)
    }

    #[must_use]
    #[track_caller]
    pub fn move_dims(
        self,
        destination: (MapDim, usize),
        source: (MapDim, usize),
        count: usize,
    ) -> Self {
        let destination_dimension = map_dimension(destination.0);
        let source_dimension = map_dimension(source.0);
        if relation_move_is_identity(
            self.space(),
            destination_dimension,
            destination.1,
            source_dimension,
            source.1,
            count,
        ) {
            return self;
        }
        self.surgery(
            |space| {
                space.move_dims_mut(
                    destination_dimension,
                    destination.1,
                    source_dimension,
                    source.1,
                    count,
                );
            },
            |core| {
                core.move_dims(
                    destination_dimension,
                    destination.1,
                    source_dimension,
                    source.1,
                    count,
                );
            },
        )
    }
    #[must_use]
    pub fn detect_equalities(mut self) -> Self {
        if self
            .core
            .disjuncts
            .iter()
            .all(|core| equality_detection_is_identity(core))
        {
            return self;
        }
        let core = crate::cow::make_mut(&mut self.core);
        for disjunct in &mut core.disjuncts {
            if !equality_detection_is_identity(disjunct) {
                crate::cow::make_mut(disjunct).detect_implicit_equalities();
            }
        }
        core.memo.invalidate();
        self
    }

    #[must_use]
    pub fn remove_redundancies(mut self) -> Self {
        if self
            .core
            .disjuncts
            .iter()
            .all(|core| redundancy_removal_is_identity(core))
        {
            return self;
        }
        let core = crate::cow::make_mut(&mut self.core);
        for disjunct in &mut core.disjuncts {
            if !redundancy_removal_is_identity(disjunct) {
                crate::cow::make_mut(disjunct).remove_semantic_redundancies(true);
            }
        }
        core.memo.invalidate();
        self
    }

    #[must_use]
    pub fn drop_unused_params(mut self) -> Self {
        assert!(
            self.space().has_named_params(),
            "drop_unused_params requires named parameters"
        );
        for parameter in (0..self.space().n_param()).rev() {
            let unused = self
                .core
                .disjuncts
                .iter()
                .all(|core| relation_parameter_is_unused(core, parameter));
            if unused {
                self = self.project_out_params(parameter..parameter + 1);
            }
        }
        self
    }

    #[must_use]
    pub fn remove_divs(mut self) -> Self {
        if self
            .core
            .disjuncts
            .iter()
            .all(|core| core.local_space.n_div() == 0)
        {
            return self;
        }
        let core = crate::cow::make_mut(&mut self.core);
        for disjunct in &mut core.disjuncts {
            let count = disjunct.local_space.n_div();
            if count != 0 {
                relation_remove_local_divs(crate::cow::make_mut(disjunct), 0, count);
            }
        }
        core.memo.invalidate();
        self
    }

    #[must_use]
    pub fn remove_unknown_divs(mut self) -> Self {
        if self
            .core
            .disjuncts
            .iter()
            .all(|core| core.local_space.divs_known())
        {
            return self;
        }
        let core = crate::cow::make_mut(&mut self.core);
        for disjunct in &mut core.disjuncts {
            if !disjunct.local_space.divs_known() {
                remove_unknown_relation_divs(crate::cow::make_mut(disjunct));
            }
        }
        core.memo.invalidate();
        self
    }

    #[must_use]
    pub fn compute_divs(self) -> Self {
        if self
            .core
            .disjuncts
            .iter()
            .all(|core| core.local_space.divs_known())
        {
            return self;
        }
        let space = self.space().clone();
        let cores = self
            .core
            .disjuncts
            .iter()
            .flat_map(|core| compute_relation_divisions(core))
            .collect::<Vec<_>>();
        union_map_from_cores(space, cores)
    }

    #[must_use]
    pub fn eliminate_params(mut self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.space().n_param(), range);
        validate_relation_drop(self.space(), SpaceDim::Param, position, count);
        if count == 0 {
            return self;
        }
        let core = crate::cow::make_mut(&mut self.core);
        for disjunct in &mut core.disjuncts {
            relation_project_dims(
                crate::cow::make_mut(disjunct),
                SpaceDim::Param,
                position,
                count,
                false,
            );
        }
        core.memo.invalidate();
        self
    }

    #[must_use]
    pub fn eliminate_domain(mut self, range: impl RangeBounds<usize>) -> Self {
        let size = self.space().dim(SpaceDim::In).expect("map domain");
        let (position, count) = normalize_range(size, range);
        validate_relation_drop(self.space(), SpaceDim::In, position, count);
        if count == 0 {
            return self;
        }
        let core = crate::cow::make_mut(&mut self.core);
        for disjunct in &mut core.disjuncts {
            relation_project_dims(
                crate::cow::make_mut(disjunct),
                SpaceDim::In,
                position,
                count,
                false,
            );
        }
        core.memo.invalidate();
        self
    }

    #[must_use]
    pub fn eliminate_range(mut self, range: impl RangeBounds<usize>) -> Self {
        let size = self.space().dim(SpaceDim::Out).expect("map range");
        let (position, count) = normalize_range(size, range);
        validate_relation_drop(self.space(), SpaceDim::Out, position, count);
        if count == 0 {
            return self;
        }
        let core = crate::cow::make_mut(&mut self.core);
        for disjunct in &mut core.disjuncts {
            relation_project_dims(
                crate::cow::make_mut(disjunct),
                SpaceDim::Out,
                position,
                count,
                false,
            );
        }
        core.memo.invalidate();
        self
    }

    #[must_use]
    pub fn project_out_params(self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.space().n_param(), range);
        if relation_drop_is_identity(self.space(), SpaceDim::Param, position, count) {
            return self;
        }
        self.surgery(
            |space| space.drop_dims_mut(SpaceDim::Param, position, count),
            |core| {
                relation_project_dims(core, SpaceDim::Param, position, count, true);
            },
        )
    }

    #[must_use]
    pub fn project_out_domain(self, range: impl RangeBounds<usize>) -> Self {
        let size = self.space().dim(SpaceDim::In).expect("map domain");
        let (position, count) = normalize_range(size, range);
        if relation_drop_is_identity(self.space(), SpaceDim::In, position, count) {
            return self;
        }
        self.surgery(
            |space| space.drop_dims_mut(SpaceDim::In, position, count),
            |core| {
                relation_project_dims(core, SpaceDim::In, position, count, true);
            },
        )
    }

    #[must_use]
    pub fn project_out_range(self, range: impl RangeBounds<usize>) -> Self {
        let size = self.space().dim(SpaceDim::Out).expect("map range");
        let (position, count) = normalize_range(size, range);
        if relation_drop_is_identity(self.space(), SpaceDim::Out, position, count) {
            return self;
        }
        self.surgery(
            |space| space.drop_dims_mut(SpaceDim::Out, position, count),
            |core| {
                relation_project_dims(core, SpaceDim::Out, position, count, true);
            },
        )
    }

    #[must_use]
    pub fn project_out_named_param(self, id: &Id<'id>) -> Self {
        let Some(position) = self.space().find_dim_by_id(SpaceDim::Param, id) else {
            return self;
        };
        self.project_out_params(position..position + 1)
    }

    #[must_use]
    pub fn project_out_named_params(mut self, ids: impl IntoIterator<Item = Id<'id>>) -> Self {
        for id in ids {
            self = self.project_out_named_param(&id);
        }
        self
    }

    fn remove_divs_involving(
        mut self,
        dimension: LocalSpaceDim,
        position: usize,
        count: usize,
    ) -> Self {
        if !self
            .core
            .disjuncts
            .iter()
            .any(|core| relation_has_divs_involving(core, dimension, position, count))
        {
            return self;
        }
        let core = crate::cow::make_mut(&mut self.core);
        for disjunct in &mut core.disjuncts {
            if relation_has_divs_involving(disjunct, dimension, position, count) {
                remove_relation_divs_involving(
                    crate::cow::make_mut(disjunct),
                    dimension,
                    position,
                    count,
                );
            }
        }
        core.memo.invalidate();
        self
    }

    #[must_use]
    pub fn remove_local_divs_involving_params(self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.space().n_param(), range);
        self.remove_divs_involving(LocalSpaceDim::Param, position, count)
    }

    #[must_use]
    pub fn remove_local_divs_involving_domain(self, range: impl RangeBounds<usize>) -> Self {
        let size = self.space().dim(SpaceDim::In).expect("map domain");
        let (position, count) = normalize_range(size, range);
        self.remove_divs_involving(LocalSpaceDim::In, position, count)
    }

    #[must_use]
    pub fn remove_local_divs_involving_range(self, range: impl RangeBounds<usize>) -> Self {
        let size = self.space().dim(SpaceDim::Out).expect("map range");
        let (position, count) = normalize_range(size, range);
        self.remove_divs_involving(LocalSpaceDim::Out, position, count)
    }

    pub fn apply_range(mut self, mut transform: Self) -> Result<Self, CompatibilityError<'id>> {
        let source_diagnostic = self.space().clone();
        let transform_diagnostic = transform.space().clone();
        if let Some(model) =
            crate::space::parameter_alignment_model(self.space(), transform.space())?
        {
            self.align_params_to_mut(&model);
            transform.align_params_to_mut(&model);
        }
        if !tuples_match(
            self.space(),
            SpaceTuple::Out,
            transform.space(),
            SpaceTuple::In,
        ) {
            return Err(CompatibilityError::new(
                CompatibilityKind::Space,
                source_diagnostic,
                transform_diagnostic,
            ));
        }
        let target_space = MapSpace::from_domain_and_range(
            MapSpace::try_from_space(self.space().clone())
                .expect("map space")
                .domain(),
            MapSpace::try_from_space(transform.space().clone())
                .expect("map space")
                .range(),
        )
        .into_space();
        let cores = self.core.disjuncts.iter().flat_map(|source| {
            transform
                .core
                .disjuncts
                .iter()
                .map(move |next| apply_basic_map_range_core(source, next))
        });
        Ok(union_map_from_cores(target_space, cores))
    }

    pub fn apply_domain(mut self, mut transform: Self) -> Result<Self, CompatibilityError<'id>> {
        let source_diagnostic = self.space().clone();
        let transform_diagnostic = transform.space().clone();
        if let Some(model) =
            crate::space::parameter_alignment_model(self.space(), transform.space())?
        {
            self.align_params_to_mut(&model);
            transform.align_params_to_mut(&model);
        }
        if !tuples_match(
            self.space(),
            SpaceTuple::In,
            transform.space(),
            SpaceTuple::In,
        ) {
            return Err(CompatibilityError::new(
                CompatibilityKind::Space,
                source_diagnostic,
                transform_diagnostic,
            ));
        }
        let target_space = MapSpace::from_domain_and_range(
            MapSpace::try_from_space(transform.space().clone())
                .expect("map space")
                .range(),
            MapSpace::try_from_space(self.space().clone())
                .expect("map space")
                .range(),
        )
        .into_space();
        let cores = self.core.disjuncts.iter().flat_map(|source| {
            transform
                .core
                .disjuncts
                .iter()
                .map(move |next| apply_basic_map_domain_core(source, next))
        });
        Ok(union_map_from_cores(target_space, cores))
    }

    pub fn preimage_domain(
        mut self,
        mut function: MultiAff<'id>,
    ) -> Result<Self, CompatibilityError<'id>> {
        let map_diagnostic = self.space().clone();
        let function_diagnostic = function.space().clone();
        if let Some(model) =
            crate::space::parameter_alignment_model(self.space(), function.space())?
        {
            self.align_params_to_mut(&model);
            function.align_params_to_mut(&model);
        }
        if !tuples_match(
            self.space(),
            SpaceTuple::In,
            function.space(),
            SpaceTuple::Out,
        ) {
            return Err(CompatibilityError::new(
                CompatibilityKind::Space,
                map_diagnostic,
                function_diagnostic,
            ));
        }
        let target_space = MapSpace::from_domain_and_range(
            MapSpace::try_from_space(function.space().clone())
                .expect("multi-affine map space")
                .domain(),
            MapSpace::try_from_space(self.space().clone())
                .expect("map space")
                .range(),
        )
        .into_space();
        let mut cores = Vec::with_capacity(self.core.disjuncts.len());
        for core in &self.core.disjuncts {
            let value = BasicMap::from_core(core.clone())
                .preimage_domain(function.clone())
                .unwrap_or_else(|_| unreachable!("validated preimage spaces"));
            cores.push((*value.core).clone());
        }
        Ok(union_map_from_cores(target_space, cores))
    }

    pub fn preimage_range(
        mut self,
        mut function: MultiAff<'id>,
    ) -> Result<Self, CompatibilityError<'id>> {
        let map_diagnostic = self.space().clone();
        let function_diagnostic = function.space().clone();
        if let Some(model) =
            crate::space::parameter_alignment_model(self.space(), function.space())?
        {
            self.align_params_to_mut(&model);
            function.align_params_to_mut(&model);
        }
        if !tuples_match(
            self.space(),
            SpaceTuple::Out,
            function.space(),
            SpaceTuple::Out,
        ) {
            return Err(CompatibilityError::new(
                CompatibilityKind::Space,
                map_diagnostic,
                function_diagnostic,
            ));
        }
        let target_space = MapSpace::from_domain_and_range(
            MapSpace::try_from_space(self.space().clone())
                .expect("map space")
                .domain(),
            MapSpace::try_from_space(function.space().clone())
                .expect("multi-affine map space")
                .domain(),
        )
        .into_space();
        let mut cores = Vec::with_capacity(self.core.disjuncts.len());
        for core in &self.core.disjuncts {
            let value = BasicMap::from_core(core.clone())
                .preimage_range(function.clone())
                .unwrap_or_else(|_| unreachable!("validated preimage spaces"));
            cores.push((*value.core).clone());
        }
        Ok(union_map_from_cores(target_space, cores))
    }

    pub fn deltas(self) -> Result<Set<'id>, CompatibilityError<'id>> {
        if !self
            .space()
            .tuple_is_equal(SpaceTuple::In, self.space(), SpaceTuple::Out)
        {
            return Err(CompatibilityError::new(
                CompatibilityKind::Space,
                self.space().clone(),
                self.space().clone(),
            ));
        }
        let target_space = MapSpace::try_from_space(self.space().clone())
            .expect("map space")
            .range()
            .into_space();
        let cores = self
            .core
            .disjuncts
            .iter()
            .map(|core| deltas_basic_map_core(core));
        Ok(union_set_from_cores(target_space, cores))
    }

    pub fn deltas_map(self) -> Result<Self, CompatibilityError<'id>> {
        if !self
            .space()
            .tuple_is_equal(SpaceTuple::In, self.space(), SpaceTuple::Out)
        {
            return Err(CompatibilityError::new(
                CompatibilityKind::Space,
                self.space().clone(),
                self.space().clone(),
            ));
        }
        let endpoint = MapSpace::try_from_space(self.space().clone())
            .expect("map space")
            .domain();
        let target_space = MapSpace::from_domain_and_range(endpoint.clone(), endpoint).into_space();
        let cores = self
            .core
            .disjuncts
            .iter()
            .map(|core| deltas_map_basic_map_core(core));
        Ok(union_map_from_cores(target_space, cores))
    }

    #[must_use]
    pub fn domain(self) -> Set<'id> {
        let target_space = MapSpace::try_from_space(self.space().clone())
            .expect("map space")
            .domain()
            .into_space();
        let cores = self.core.disjuncts.iter().map(|core| {
            let mut core = (**core).clone();
            let count = core
                .local_space
                .space()
                .dim(SpaceDim::Out)
                .expect("map range");
            relation_project_dims(&mut core, SpaceDim::Out, 0, count, true);
            core.local_space = core.local_space.domain();
            core
        });
        union_set_from_cores(target_space, cores)
    }

    #[must_use]
    pub fn range(self) -> Set<'id> {
        let target_space = MapSpace::try_from_space(self.space().clone())
            .expect("map space")
            .range()
            .into_space();
        let cores = self.core.disjuncts.iter().map(|core| {
            let mut core = (**core).clone();
            let count = core
                .local_space
                .space()
                .dim(SpaceDim::In)
                .expect("map domain");
            relation_project_dims(&mut core, SpaceDim::In, 0, count, true);
            core.local_space = core.local_space.range();
            core
        });
        union_set_from_cores(target_space, cores)
    }

    #[must_use]
    pub fn parameter_domain(self) -> Set<'id> {
        self.domain().parameter_domain()
    }

    fn surgery(
        mut self,
        update_space: impl FnOnce(&mut Space<'id>),
        update_relation: impl Fn(&mut RelationCore<'id>),
    ) -> Self {
        let core = crate::cow::make_mut(&mut self.core);
        update_space(&mut core.space);
        for disjunct in &mut core.disjuncts {
            update_relation(crate::cow::make_mut(disjunct));
        }
        core.memo.invalidate();
        self
    }

    #[must_use]
    pub(crate) fn mark_disjoint(mut self) -> Self {
        if self.core.is_disjoint() {
            return self;
        }
        crate::cow::make_mut(&mut self.core).mark_disjoint();
        self
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.core, &other.core) || self.core.plain_is_equal(&other.core)
    }

    pub(crate) fn append_same_space_mut(&mut self, other: Self) {
        assert_eq!(self.space(), other.space(), "map spaces do not match");
        if self.plain_is_empty() || other.plain_is_universe() {
            *self = other;
            return;
        }
        if other.plain_is_empty() || self.plain_is_universe() {
            return;
        }
        let other_core = Rc::try_unwrap(other.core).unwrap_or_else(|shared| (*shared).clone());
        let core = crate::cow::make_mut(&mut self.core);
        core.disjuncts.extend(other_core.disjuncts);
        core.sort_disjuncts();
        core.invalidate_after_disjunct_change();
    }

    pub(crate) fn align_params_to(mut self, model: &Space<'id>) -> Self {
        self.align_params_to_mut(model);
        self
    }

    pub(crate) fn align_params_to_mut(&mut self, model: &Space<'id>) {
        if crate::aff::parameters_match(self.space(), model) {
            return;
        }
        let core = crate::cow::make_mut(&mut self.core);
        core.space.align_params_to_mut(model);
        for disjunct in &mut core.disjuncts {
            crate::cow::make_mut(disjunct).align_params_to_mut(model);
        }
        core.invalidate_after_parameter_alignment();
    }
}

impl fmt::Debug for Map<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Map")
            .field("space", &self.core.space)
            .field("disjuncts", &self.core.disjuncts)
            .field("disjoint", &self.core.is_disjoint())
            .finish_non_exhaustive()
    }
}

#[derive(Clone, Debug)]
enum PointRepr {
    Void,
    Coordinates {
        denominator: Int,
        numerators: Vec<Int>,
    },
}

#[derive(Clone, Debug)]
struct PointCore<'id> {
    space: Space<'id>,
    repr: PointRepr,
}

/// A rational point or the distinguished void point in a set space.
#[derive(Clone)]
pub struct Point<'id> {
    core: Rc<PointCore<'id>>,
}

impl<'id> Point<'id> {
    #[must_use]
    pub fn void(space: SetSpace<'id>) -> Self {
        Self {
            core: crate::cow::new(PointCore {
                space: space.into_space(),
                repr: PointRepr::Void,
            }),
        }
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if arities differ, or the denominator is not a finite nonzero integer.
    pub fn new(
        space: SetSpace<'id>,
        denominator: impl IntoVal<'id>,
        numerators: IntVec<'id>,
    ) -> Self {
        let runtime = space.into_space();
        let denominator = denominator.into_val(runtime.ctx());
        let Some((denominator, unit)) = denominator.finite_parts() else {
            panic!("point denominator must be finite");
        };
        assert_eq!(unit, &1, "point denominator must be an integer");
        assert_ne!(denominator, &0, "point denominator must be nonzero");
        let arity = runtime.n_param()
            + runtime
                .tuple_dim(SpaceTuple::Set)
                .expect("checked set space");
        assert_eq!(
            arity,
            numerators.len(),
            "point parameter and coordinate arity mismatch"
        );
        let (denominator, numerators) =
            normalize_point(Int(denominator.clone()), numerators.into_values());
        Self {
            core: crate::cow::new(PointCore {
                space: runtime,
                repr: PointRepr::Coordinates {
                    denominator,
                    numerators,
                },
            }),
        }
    }

    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        self.core.space.ctx()
    }

    #[must_use]
    pub fn space(&self) -> &Space<'id> {
        &self.core.space
    }

    #[must_use]
    pub fn is_void(&self) -> bool {
        matches!(self.core.repr, PointRepr::Void)
    }

    #[must_use]
    pub fn denominator(&self) -> Option<Val<'id>> {
        match &self.core.repr {
            PointRepr::Void => None,
            PointRepr::Coordinates { denominator, .. } => {
                Some(Val::from_integer(self.ctx(), denominator.0.clone()))
            }
        }
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if this is a void point, the dimension category is invalid, or `position` is out of bounds.
    pub fn coordinate(&self, dimension: SetDim, position: usize) -> Val<'id> {
        let offset = match dimension {
            SetDim::Param => {
                assert!(
                    position < self.space().n_param(),
                    "point parameter out of bounds"
                );
                position
            }
            SetDim::Set => {
                let arity = self
                    .space()
                    .tuple_dim(SpaceTuple::Set)
                    .expect("point set space");
                assert!(position < arity, "point coordinate out of bounds");
                self.space().n_param() + position
            }
        };
        match &self.core.repr {
            PointRepr::Void => panic!("void point has no coordinates"),
            PointRepr::Coordinates {
                denominator,
                numerators,
            } => Val::from_integers(
                self.ctx(),
                numerators[offset].0.clone(),
                denominator.0.clone(),
            ),
        }
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if this is a void point.
    pub fn coordinates(&self) -> MultiVal<'id> {
        assert!(!self.is_void(), "void point has no coordinates");
        let space = SetSpace::try_from_space(self.space().clone()).expect("point set space");
        let arity = self
            .space()
            .tuple_dim(SpaceTuple::Set)
            .expect("point set space");
        let values = (0..arity)
            .map(|position| self.coordinate(SetDim::Set, position))
            .collect();
        MultiVal::new(space, values)
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if this is a void point, the dimension category is invalid, or `position` is out of bounds.
    pub fn set_coordinate(
        mut self,
        dimension: SetDim,
        position: usize,
        value: impl IntoVal<'id>,
    ) -> Self {
        let offset = match dimension {
            SetDim::Param => {
                assert!(
                    position < self.space().n_param(),
                    "point parameter out of bounds"
                );
                position
            }
            SetDim::Set => {
                let arity = self
                    .space()
                    .tuple_dim(SpaceTuple::Set)
                    .expect("point set space");
                assert!(position < arity, "point coordinate out of bounds");
                self.space().n_param() + position
            }
        };
        let value = value.into_val(self.ctx());
        let Some((value_numerator, value_denominator)) = value.finite_parts() else {
            panic!("point coordinate must be finite");
        };
        let core = crate::cow::make_mut(&mut self.core);
        let PointRepr::Coordinates {
            denominator,
            numerators,
        } = &mut core.repr
        else {
            panic!("void point has no coordinates");
        };
        let old_denominator = denominator.0.clone();
        for numerator in numerators.iter_mut() {
            numerator.0 *= value_denominator;
        }
        numerators[offset] = Int(value_numerator * old_denominator);
        let (normalized_denominator, normalized_numerators) = normalize_point(
            Int(denominator.0.clone() * value_denominator),
            core::mem::take(numerators),
        );
        *denominator = normalized_denominator;
        *numerators = normalized_numerators;
        self
    }

    #[must_use]
    pub fn insert_params(mut self, position: usize, count: usize) -> Self {
        let core = crate::cow::make_mut(&mut self.core);
        core.space.insert_dims_mut(SpaceDim::Param, position, count);
        if let PointRepr::Coordinates { numerators, .. } = &mut core.repr {
            numerators
                .splice(
                    position..position,
                    std::iter::repeat_with(Int::zero).take(count),
                )
                .for_each(drop);
        }
        self
    }

    #[must_use]
    pub fn insert_set_dims(mut self, position: usize, count: usize) -> Self {
        let core = crate::cow::make_mut(&mut self.core);
        let parameter_count = core.space.n_param();
        core.space.insert_dims_mut(SpaceDim::Set, position, count);
        if let PointRepr::Coordinates { numerators, .. } = &mut core.repr {
            let coordinate_position = parameter_count + position;
            numerators
                .splice(
                    coordinate_position..coordinate_position,
                    std::iter::repeat_with(Int::zero).take(count),
                )
                .for_each(drop);
        }
        self
    }

    #[must_use]
    /// # Panics
    ///
    /// Panics if the parameter range overflows or is out of bounds.
    pub fn drop_params(mut self, position: usize, count: usize) -> Self {
        let core = crate::cow::make_mut(&mut self.core);
        core.space.drop_dims_mut(SpaceDim::Param, position, count);
        if let PointRepr::Coordinates { numerators, .. } = &mut core.repr {
            let end = position
                .checked_add(count)
                .expect("point parameter range overflow");
            numerators.drain(position..end).for_each(drop);
        }
        self
    }

    #[must_use]
    /// # Panics
    ///
    /// Panics if the set-dimension range overflows or is out of bounds.
    pub fn drop_set_dims(mut self, position: usize, count: usize) -> Self {
        let core = crate::cow::make_mut(&mut self.core);
        let parameter_count = core.space.n_param();
        core.space.drop_dims_mut(SpaceDim::Set, position, count);
        if let PointRepr::Coordinates { numerators, .. } = &mut core.repr {
            let coordinate_position = parameter_count + position;
            let end = coordinate_position
                .checked_add(count)
                .expect("point coordinate range overflow");
            numerators.drain(coordinate_position..end).for_each(drop);
        }
        self
    }

    #[must_use]
    pub fn align_params(mut self, model: &Space<'id>) -> Self {
        let core = crate::cow::make_mut(&mut self.core);
        let source_parameters = core.space.n_param();
        let reordering = core.space.align_params_to_mut(model);
        if let PointRepr::Coordinates { numerators, .. } = &mut core.repr {
            realign_values(
                numerators,
                0,
                source_parameters,
                reordering.destination_len,
                &reordering.positions,
            );
        }
        self
    }

    #[must_use]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        if Rc::ptr_eq(&self.core, &other.core) {
            return true;
        }
        if self.space() != other.space() {
            return false;
        }
        match (&self.core.repr, &other.core.repr) {
            (PointRepr::Void, PointRepr::Void) => true,
            (
                PointRepr::Coordinates {
                    denominator: left_denominator,
                    numerators: left_numerators,
                },
                PointRepr::Coordinates {
                    denominator: right_denominator,
                    numerators: right_numerators,
                },
            ) => left_denominator == right_denominator && left_numerators == right_numerators,
            _ => false,
        }
    }
}

fn normalize_point(mut denominator: Int, mut numerators: Vec<Int>) -> (Int, Vec<Int>) {
    if denominator.0 < 0 {
        denominator.0 = -denominator.0;
        for numerator in &mut numerators {
            numerator.0 = -numerator.0.clone();
        }
    }
    let mut divisor = denominator.0.clone();
    divisor.abs_mut();
    for numerator in &numerators {
        divisor = gcd(divisor, numerator.0.clone());
    }
    if divisor > 1 {
        denominator.0 /= &divisor;
        for numerator in &mut numerators {
            numerator.0 /= &divisor;
        }
    }
    (denominator, numerators)
}

fn gcd(mut left: Integer, mut right: Integer) -> Integer {
    left.abs_mut();
    right.abs_mut();
    while right != 0 {
        let remainder = left % &right;
        left = right;
        right = remainder;
    }
    left
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cow::{
        iterator_items, outer_allocations, reset_iterator_items, reset_outer_allocations,
    };
    use crate::storage::{int_clones, reset_int_clones};

    fn one_dimensional_set_space<'id>(ctx: &Context<'id>) -> SetSpace<'id> {
        SetSpace::try_from_space(ctx.set_space(0, 1)).expect("set space")
    }
    #[test]
    fn basic_set_local_div_returns_the_exact_affine_argument() {
        Context::with(|ctx| {
            let local = LocalSpace::from(ctx.set_space(1, 2))
                .add_division(3_i64, ctx.int_vec([1, 1, 1, 0]));
            let retained = local.clone();
            let set = BasicSet::from_local_space(local);

            let div = set.local_div(0);
            assert_eq!(div.denominator().to_i64(), Some(3));
            let coefficients = div.coefficients().expect("finite division");
            assert_eq!(
                (0..coefficients.len())
                    .map(|position| coefficients.element(position).to_i64())
                    .collect::<Vec<_>>(),
                [Some(1), Some(1), Some(1), Some(0), Some(0)]
            );
            assert_eq!(div.local_space().n_div(), 1);
            assert!(set.local_space().is_equal(&retained));
        });
    }

    #[test]
    #[should_panic(expected = "some local division expressions are unknown")]
    fn basic_set_local_div_rejects_an_unknown_sibling() {
        Context::with(|ctx| {
            let local = LocalSpace::from(ctx.set_space(0, 1))
                .add_division(2_i64, ctx.int_vec([1, 3]))
                .add_unknown();
            let set = BasicSet::from_local_space(local);
            let _ = set.local_div(0);
        });
    }

    #[test]
    fn relation_memos_invalidate_without_touching_sibling_clones() {
        Context::with(|ctx| {
            let space = one_dimensional_set_space(&ctx);
            let basic = BasicSet::universe(space.clone());
            *basic.core.memo.feasibility_sample.borrow_mut() = Memo::Present(ctx.int_vec([1, 0]));
            let sibling = basic.clone();
            let shared_core = Rc::as_ptr(&basic.core);
            let constraint = Constraint::inequality(
                LocalSpace::from(space.as_space().clone()),
                ctx.int_vec([0, 1]),
            );

            let changed = basic.add_constraint(constraint);
            assert_ne!(shared_core, Rc::as_ptr(&changed.core));
            assert!(matches!(
                *changed.core.memo.feasibility_sample.borrow(),
                Memo::NotComputed
            ));
            assert!(matches!(
                *sibling.core.memo.feasibility_sample.borrow(),
                Memo::Present(_)
            ));

            let unique = BasicSet::universe(space.clone());
            let unique_core = Rc::as_ptr(&unique.core);
            let constraint = Constraint::inequality(
                LocalSpace::from(space.as_space().clone()),
                ctx.int_vec([1, 0]),
            );
            let unique = unique.add_constraint(constraint);
            assert_eq!(unique_core, Rc::as_ptr(&unique.core));

            let empty = BasicSet::empty(space);
            let constraint = Constraint::equality(empty.local_space().clone(), ctx.int_vec([0, 0]));
            let empty = empty.add_constraint(constraint);
            assert!(matches!(
                *empty.core.memo.feasibility_sample.borrow(),
                Memo::Absent
            ));
            assert_eq!(empty.core.facts.get().empty, TruthState::KnownTrue);
        });
    }

    #[test]
    fn finite_union_memos_and_fact_states_follow_cow_mutation() {
        Context::with(|ctx| {
            let space = one_dimensional_set_space(&ctx);
            let basic = BasicSet::universe(space.clone());
            let relation = Set::from_basic_set(basic.clone());
            relation.core.memo.simple_hulls.borrow_mut()[0] = Memo::Present(Rc::clone(&basic.core));
            let sibling = relation.clone();
            let shared_core = Rc::as_ptr(&relation.core);

            let changed = relation.add_basic_set(basic.clone());
            assert_ne!(shared_core, Rc::as_ptr(&changed.core));
            assert!(!changed.disjuncts_are_known_disjoint());
            assert!(matches!(
                changed.core.memo.simple_hulls.borrow()[0],
                Memo::NotComputed
            ));
            assert!(matches!(
                sibling.core.memo.simple_hulls.borrow()[0],
                Memo::Present(_)
            ));
            assert!(
                changed
                    .clone()
                    .mark_disjoint()
                    .disjuncts_are_known_disjoint()
            );

            let unique = Set::empty(space);
            let unique_core = Rc::as_ptr(&unique.core);
            let unique = unique.add_basic_set(basic);
            assert_eq!(unique_core, Rc::as_ptr(&unique.core));
            assert!(unique.disjuncts_are_known_disjoint());

            let map_space = MapSpace::try_from_space(ctx.map_space(0, 1, 1)).expect("map space");
            let basic_map = BasicMap::universe(map_space);
            let map = Map::from_basic_map(basic_map.clone()).add_basic_map(basic_map);
            assert!(!map.disjuncts_are_known_disjoint());
            assert!(map.mark_disjoint().disjuncts_are_known_disjoint());
        });
    }

    #[test]
    fn numeric_domain_changes_preserve_only_sound_empty_facts_and_samples() {
        Context::with(|ctx| {
            let local = LocalSpace::from(ctx.set_space(0, 1));

            let mut widened = RelationCore::universe(local.clone());
            let mut facts = widened.facts.get();
            facts.empty = TruthState::KnownTrue;
            widened.facts.set(facts);
            *widened.memo.feasibility_sample.borrow_mut() = Memo::Absent;
            widened.set_rational(true);
            assert_eq!(widened.facts.get().empty, TruthState::Unknown);
            assert!(matches!(
                *widened.memo.feasibility_sample.borrow(),
                Memo::NotComputed
            ));

            let mut explicit_empty = RelationCore::empty(local.clone());
            explicit_empty.set_rational(true);
            assert_eq!(explicit_empty.facts.get().empty, TruthState::KnownTrue);
            assert!(matches!(
                *explicit_empty.memo.feasibility_sample.borrow(),
                Memo::NotComputed
            ));

            let mut known_nonempty = RelationCore::universe(local.clone());
            *known_nonempty.memo.feasibility_sample.borrow_mut() =
                Memo::Present(ctx.int_vec([1, 0]));
            known_nonempty.set_rational(true);
            assert_eq!(known_nonempty.facts.get().empty, TruthState::KnownFalse);
            assert!(matches!(
                *known_nonempty.memo.feasibility_sample.borrow(),
                Memo::Present(_)
            ));

            known_nonempty.set_rational(false);
            assert_eq!(known_nonempty.facts.get().empty, TruthState::Unknown);
            assert!(matches!(
                *known_nonempty.memo.feasibility_sample.borrow(),
                Memo::NotComputed
            ));

            let mut known_empty = RelationCore::universe(local);
            let mut facts = known_empty.facts.get();
            facts.empty = TruthState::KnownTrue;
            known_empty.facts.set(facts);
            known_empty.semantic_flags |= FLAG_RATIONAL;
            *known_empty.memo.feasibility_sample.borrow_mut() = Memo::Present(ctx.int_vec([1, 0]));
            known_empty.set_rational(false);
            assert_eq!(known_empty.facts.get().empty, TruthState::KnownTrue);
            assert!(matches!(
                *known_empty.memo.feasibility_sample.borrow(),
                Memo::NotComputed
            ));
        });
    }

    #[test]
    fn equality_detection_rechecks_equalities_after_numeric_domain_narrowing() {
        Context::with(|ctx| {
            let space = SetSpace::try_from_space(ctx.set_space(0, 1)).unwrap();
            let local = LocalSpace::from(space.as_space().clone());
            let fractional = BasicSet::universe(space)
                .set_rational(true)
                .add_constraint(Constraint::equality(local, ctx.int_vec([-1, 2])))
                .set_rational(false);

            assert!(!fractional.plain_is_empty());
            assert!(fractional.is_empty());
            let preserved = fractional.clone();
            reset_outer_allocations();
            let detected = fractional.detect_equalities();
            assert_eq!(outer_allocations(), 1);
            assert!(detected.plain_is_empty());
            assert!(!preserved.plain_is_empty());
        });
    }

    #[test]
    fn parameter_alignment_invalidates_union_caches_and_point_rows_normalize() {
        Context::with(|ctx| {
            let source = ctx
                .set_space(2, 1)
                .set_dim_name(SpaceDim::Param, 0, "a")
                .set_dim_name(SpaceDim::Param, 1, "b");
            let local_space = LocalSpace::from(source);
            let basic = BasicSet::from_constraints(
                local_space.clone(),
                vec![Constraint::equality(
                    local_space,
                    ctx.int_vec([10, 20, 30, 40]),
                )],
            );
            let relation = Set::from_basic_set(basic.clone());
            relation.core.facts.set(UnionFacts {
                disjoint: TruthState::KnownTrue,
                normalized: TruthState::KnownTrue,
            });
            relation.core.memo.simple_hulls.borrow_mut()[0] = Memo::Present(Rc::clone(&basic.core));
            let model = ctx
                .params_space(3)
                .set_dim_name(SpaceDim::Param, 0, "b")
                .set_dim_name(SpaceDim::Param, 1, "a")
                .set_dim_name(SpaceDim::Param, 2, "c");
            let aligned = relation.align_params_to(&model);
            assert_eq!(aligned.core.facts.get().normalized, TruthState::Unknown);
            assert!(matches!(
                aligned.core.memo.simple_hulls.borrow()[0],
                Memo::NotComputed
            ));
            let coefficients = aligned
                .basic_sets()
                .next()
                .expect("aligned basic set")
                .constraints()
                .into_iter()
                .next()
                .expect("aligned equality")
                .coefficients();
            assert_eq!(
                (0..coefficients.len())
                    .map(|position| coefficients.element(position).to_i64())
                    .collect::<Vec<_>>(),
                [Some(1), Some(3), Some(2), Some(0), Some(4)]
            );

            let (denominator, numerators) = normalize_point(
                Int::from_i64(-6),
                [3, 9].into_iter().map(Int::from_i64).collect(),
            );
            assert_eq!(denominator.0, 2);
            assert_eq!(numerators[0].0, -1);
            assert_eq!(numerators[1].0, -3);
            let (denominator, numerators) = normalize_point(
                Int::from_i64(12),
                [18, 5].into_iter().map(Int::from_i64).collect(),
            );
            assert_eq!(denominator.0, 12);
            assert_eq!(numerators[0].0, 18);
            assert_eq!(numerators[1].0, 5);

            let point = Point::new(
                SetSpace::try_from_space(ctx.set_space(2, 3)).expect("point space"),
                1_i64,
                ctx.int_vec([10, 20, 30, 40, 50]),
            );
            let inserted = point.clone().insert_set_dims(1, 2);
            assert_eq!(inserted.coordinate(SetDim::Set, 0).to_i64(), Some(30));
            assert_eq!(inserted.coordinate(SetDim::Set, 1).to_i64(), Some(0));
            assert_eq!(inserted.coordinate(SetDim::Set, 2).to_i64(), Some(0));
            assert_eq!(inserted.coordinate(SetDim::Set, 3).to_i64(), Some(40));
            let dropped = point.drop_set_dims(1, 1);
            assert_eq!(dropped.coordinate(SetDim::Set, 0).to_i64(), Some(30));
            assert_eq!(dropped.coordinate(SetDim::Set, 1).to_i64(), Some(50));
        });
    }
    #[test]
    fn owned_relation_iterators_construct_only_yielded_handles() {
        Context::with(|ctx| {
            let set_space = one_dimensional_set_space(&ctx);
            let basic_set = BasicSet::universe(set_space);
            let set = Set::from_basic_set(basic_set.clone())
                .add_basic_set(basic_set.clone())
                .add_basic_set(basic_set);

            reset_iterator_items();
            let mut basic_sets = set.basic_sets();
            assert_eq!(iterator_items(), 0);
            assert_eq!(basic_sets.len(), 3);
            let first = basic_sets.next().expect("first basic set");
            assert_eq!(iterator_items(), 1);
            assert!(first.plain_is_universe());
            assert_eq!(basic_sets.count(), 2);
            assert_eq!(iterator_items(), 3);
            drop(set);
            assert!(first.plain_is_universe());

            let map_space = MapSpace::try_from_space(ctx.map_space(0, 1, 1)).expect("map space");
            let basic_map = BasicMap::universe(map_space);
            let map = Map::from_basic_map(basic_map.clone())
                .add_basic_map(basic_map.clone())
                .add_basic_map(basic_map);

            reset_iterator_items();
            let mut basic_maps = map.basic_maps();
            assert_eq!(iterator_items(), 0);
            assert_eq!(basic_maps.len(), 3);
            let first_map = basic_maps.next().expect("first basic map");
            assert!(first_map.plain_is_universe());
            assert_eq!(iterator_items(), 1);
            assert_eq!(basic_maps.count(), 2);
            assert_eq!(iterator_items(), 3);
            drop(map);
            assert!(first_map.plain_is_universe());
        });
    }

    #[test]
    fn basic_map_domain_and_range_reuse_unique_outer_cores() {
        Context::with(|ctx| {
            let space = MapSpace::try_from_space(ctx.map_space(0, 1, 1)).unwrap();

            let map = BasicMap::universe(space.clone());
            let original = Rc::as_ptr(&map.core);
            let domain = map.domain();
            assert_eq!(Rc::as_ptr(&domain.core), original);
            assert!(domain.plain_is_universe());

            let map = BasicMap::universe(space.clone());
            let original = Rc::as_ptr(&map.core);
            let range = map.range();
            assert_eq!(Rc::as_ptr(&range.core), original);
            assert!(range.plain_is_universe());

            let map = BasicMap::universe(space);
            let witness = map.clone();
            let original = Rc::as_ptr(&map.core);
            let domain = map.domain();
            assert_ne!(Rc::as_ptr(&domain.core), original);
            assert_eq!(Rc::as_ptr(&witness.core), original);
            assert!(domain.plain_is_universe());
            assert!(witness.plain_is_universe());
        });
    }

    #[test]
    fn union_fast_paths_preserve_cow_cores_and_never_overstate_disjointness() {
        Context::with(|ctx| {
            let set_space = one_dimensional_set_space(&ctx);
            let basic_set = BasicSet::universe(set_space.clone());

            let singleton_set = Set::from_basic_set(basic_set.clone());
            let empty_set = Set::empty(set_space);
            let disjoint_empty_set = empty_set.clone();

            reset_outer_allocations();
            let from_empty = empty_set.union(singleton_set.clone()).unwrap();
            assert!(Rc::ptr_eq(&from_empty.core, &singleton_set.core));
            let duplicate = singleton_set.clone().union(singleton_set.clone()).unwrap();
            assert!(Rc::ptr_eq(&duplicate.core, &singleton_set.core));
            assert_eq!(outer_allocations(), 0);

            reset_outer_allocations();
            let with_empty = singleton_set
                .clone()
                .union_disjoint(disjoint_empty_set)
                .unwrap();
            assert!(Rc::ptr_eq(&with_empty.core, &singleton_set.core));
            assert_eq!(outer_allocations(), 0);

            let overlapping_set = Set::from_basic_set(basic_set.clone())
                .add_basic_set(basic_set);
            assert!(!overlapping_set.disjuncts_are_known_disjoint());
            let preserved_set = overlapping_set.clone();
            let with_empty = overlapping_set
                .union_disjoint(Set::empty(
                    SetSpace::try_from_space(preserved_set.space().clone()).unwrap(),
                ))
                .unwrap();
            assert!(Rc::ptr_eq(&with_empty.core, &preserved_set.core));
            assert!(!with_empty.disjuncts_are_known_disjoint());
            assert!(with_empty.make_disjoint().disjuncts_are_known_disjoint());

            let map_space = MapSpace::try_from_space(ctx.map_space(0, 1, 1)).unwrap();
            let basic_map = BasicMap::universe(map_space.clone());
            let singleton_map = Map::from_basic_map(basic_map.clone());
            let empty_map = Map::empty(map_space);
            let disjoint_empty_map = empty_map.clone();

            reset_outer_allocations();
            let from_empty = empty_map.union(singleton_map.clone()).unwrap();
            assert!(Rc::ptr_eq(&from_empty.core, &singleton_map.core));
            let duplicate = singleton_map.clone().union(singleton_map.clone()).unwrap();
            assert!(Rc::ptr_eq(&duplicate.core, &singleton_map.core));
            assert_eq!(outer_allocations(), 0);

            reset_outer_allocations();
            let with_empty = singleton_map
                .clone()
                .union_disjoint(disjoint_empty_map)
                .unwrap();
            assert!(Rc::ptr_eq(&with_empty.core, &singleton_map.core));
            assert_eq!(outer_allocations(), 0);

            let overlapping_map =
                Map::from_basic_map(basic_map.clone()).add_basic_map(basic_map);
            assert!(!overlapping_map.disjuncts_are_known_disjoint());
            let preserved_map = overlapping_map.clone();
            let with_empty = overlapping_map
                .union_disjoint(Map::empty(
                    MapSpace::try_from_space(preserved_map.space().clone()).unwrap(),
                ))
                .unwrap();
            assert!(Rc::ptr_eq(&with_empty.core, &preserved_map.core));
            assert!(!with_empty.disjuncts_are_known_disjoint());
            assert!(with_empty.make_disjoint().disjuncts_are_known_disjoint());
        });
    }

    #[test]
    fn unique_relation_column_surgery_does_not_clone_integer_payloads() {
        Context::with(|ctx| {
            let runtime = ctx
                .set_space(2, 2)
                .set_dim_name(SpaceDim::Param, 0, "a")
                .set_dim_name(SpaceDim::Param, 1, "b");
            let local = LocalSpace::from(runtime);
            let constraint = Constraint::equality(local.clone(), ctx.int_vec([1, 2, 3, 4, 5]));
            let basic = BasicSet::from_constraints(local, vec![constraint]);

            reset_int_clones();
            let basic = basic
                .insert_params(2, 1)
                .remove_params(2..3)
                .insert_set_dims(1, 1)
                .remove_set_dims(1..2)
                .move_dims((SetDim::Param, 2), (SetDim::Set, 0), 1)
                .move_dims((SetDim::Set, 0), (SetDim::Param, 2), 1);
            assert_eq!(int_clones(), 0);
            assert_eq!(basic.space().n_param(), 2);
            assert_eq!(basic.space().tuple_dim(SpaceTuple::Set), Some(2));

            let constraints = basic.constraints();
            assert_eq!(constraints.len(), 1);
            assert_eq!(constraints[0].coefficients().len(), 5);
        });
    }
    #[test]
    fn exact_relation_dimension_moves_preserve_tuple_metadata() {
        Context::with(|ctx| {
            let space = ctx
                .map_space(1, 2, 2)
                .set_tuple_name(SpaceTuple::In, "Domain")
                .set_dim_name(SpaceDim::In, 0, "i")
                .set_dim_name(SpaceDim::In, 1, "j");
            let basic =
                BasicMap::universe(MapSpace::try_from_space(space).expect("map-shaped test space"));
            let basic = basic.move_dims((MapDim::In, 0), (MapDim::In, 0), 1);
            assert_eq!(basic.space().tuple_name(SpaceTuple::In), Some("Domain"));
            assert_eq!(basic.space().dim_name(SpaceDim::In, 0), Some("i"));
            assert_eq!(basic.space().dim_name(SpaceDim::In, 1), Some("j"));

            let map = Map::from_basic_map(basic).move_dims((MapDim::In, 0), (MapDim::In, 0), 1);
            assert_eq!(map.space().tuple_name(SpaceTuple::In), Some("Domain"));
            assert_eq!(map.space().dim_name(SpaceDim::In, 0), Some("i"));
            assert_eq!(map.space().dim_name(SpaceDim::In, 1), Some("j"));
        });
    }
    #[test]
    fn constraint_insertion_and_equality_detection_keep_nonparallel_redundancies() {
        Context::with(|ctx| {
            let local = LocalSpace::from(ctx.set_space(0, 2));
            let set = BasicSet::universe(
                SetSpace::try_from_space(local.space().clone()).expect("set space"),
            )
            .add_constraint(Constraint::inequality(
                local.clone(),
                ctx.int_vec([0, 1, 0]),
            ))
            .add_constraint(Constraint::inequality(
                local.clone(),
                ctx.int_vec([0, 0, 1]),
            ))
            .add_constraint(Constraint::inequality(local, ctx.int_vec([0, 1, 1])));

            assert_eq!(set.constraints().len(), 3);
            let detected = set.detect_equalities();
            assert_eq!(detected.constraints().len(), 3);
            assert!(
                detected
                    .constraints()
                    .iter()
                    .all(|constraint| !constraint.is_equality())
            );
        });
    }

    #[test]
    fn basic_plain_equality_ignores_unknown_division_numerators() {
        Context::with(|ctx| {
            let mut left =
                LocalSpace::from(ctx.set_space(1, 1)).add_division(2_i64, ctx.int_vec([0, 1, 1]));
            let mut right =
                LocalSpace::from(ctx.set_space(1, 1)).add_division(2_i64, ctx.int_vec([0, 2, 1]));
            left.forget_divisions_involving_space_dims(SpaceDim::Set, 0, 1);
            right.forget_divisions_involving_space_dims(SpaceDim::Set, 0, 1);

            assert!(!left.plain_is_equal(&right));
            let left = BasicSet::from_local_space(left);
            let right = BasicSet::from_local_space(right);
            assert!(left.plain_is_equal(&right));
        });
    }
    #[test]
    fn basic_union_aligns_nested_tuple_parameters_before_combining() {
        Context::with(|ctx| {
            let a = ctx.id("a");
            let b = ctx.id("b");
            let left_nested = ctx
                .map_space(2, 1, 1)
                .set_dim_id(SpaceDim::Param, 0, a.clone())
                .set_dim_id(SpaceDim::Param, 1, b.clone());
            let right_nested = ctx
                .map_space(2, 1, 1)
                .set_dim_id(SpaceDim::Param, 0, b.clone())
                .set_dim_id(SpaceDim::Param, 1, a.clone());
            let left_space = ctx
                .set_space(2, 2)
                .set_dim_id(SpaceDim::Param, 0, a.clone())
                .set_dim_id(SpaceDim::Param, 1, b.clone())
                .set_nested(SpaceTuple::Set, left_nested);
            let right_space = ctx
                .set_space(2, 2)
                .set_dim_id(SpaceDim::Param, 0, b.clone())
                .set_dim_id(SpaceDim::Param, 1, a.clone())
                .set_nested(SpaceTuple::Set, right_nested);

            let union = BasicSet::universe(
                SetSpace::try_from_space(left_space).expect("left set space"),
            )
            .union(BasicSet::universe(
                SetSpace::try_from_space(right_space).expect("right set space"),
            ))
            .expect("parameter alignment makes the wrapped tuples compatible");

            assert_eq!(union.space().dim_id(SpaceDim::Param, 0), Some(&b));
            assert_eq!(union.space().dim_id(SpaceDim::Param, 1), Some(&a));
            let nested = union
                .space()
                .nested(SpaceTuple::Set)
                .expect("wrapped result tuple");
            assert_eq!(nested.dim_id(SpaceDim::Param, 0), Some(&b));
            assert_eq!(nested.dim_id(SpaceDim::Param, 1), Some(&a));
        });
    }

    #[test]
    fn incompatible_basic_unions_fail_before_cow_allocation() {
        Context::with(|ctx| {
            let a = ctx.id("a");
            let b = ctx.id("b");
            let left_set_space = ctx
                .set_space(2, 1)
                .set_dim_id(SpaceDim::Param, 0, a.clone())
                .set_dim_id(SpaceDim::Param, 1, b.clone())
                .set_tuple_id(SpaceTuple::Set, ctx.id("left-set"));
            let right_set_space = ctx
                .set_space(2, 1)
                .set_dim_id(SpaceDim::Param, 0, b.clone())
                .set_dim_id(SpaceDim::Param, 1, a.clone())
                .set_tuple_id(SpaceTuple::Set, ctx.id("right-set"));
            let left_set = BasicSet::universe(
                SetSpace::try_from_space(left_set_space).expect("left set space"),
            );
            let right_set = BasicSet::universe(
                SetSpace::try_from_space(right_set_space).expect("right set space"),
            );
            let left_set_witness = left_set.clone();
            let right_set_witness = right_set.clone();

            reset_outer_allocations();
            assert!(left_set.union(right_set).is_err());
            assert_eq!(outer_allocations(), 0);
            assert!(left_set_witness.plain_is_universe());
            assert!(right_set_witness.plain_is_universe());

            let left_map_space = ctx
                .map_space(2, 1, 1)
                .set_dim_id(SpaceDim::Param, 0, a.clone())
                .set_dim_id(SpaceDim::Param, 1, b.clone())
                .set_tuple_id(SpaceTuple::In, ctx.id("left-domain"));
            let right_map_space = ctx
                .map_space(2, 1, 1)
                .set_dim_id(SpaceDim::Param, 0, b)
                .set_dim_id(SpaceDim::Param, 1, a)
                .set_tuple_id(SpaceTuple::In, ctx.id("right-domain"));
            let left_map = BasicMap::universe(
                MapSpace::try_from_space(left_map_space).expect("left map space"),
            );
            let right_map = BasicMap::universe(
                MapSpace::try_from_space(right_map_space).expect("right map space"),
            );
            let left_map_witness = left_map.clone();
            let right_map_witness = right_map.clone();

            reset_outer_allocations();
            assert!(left_map.union(right_map).is_err());
            assert_eq!(outer_allocations(), 0);
            assert!(left_map_witness.plain_is_universe());
            assert!(right_map_witness.plain_is_universe());
        });
    }

    #[test]
    fn semantic_relation_queries_borrow_without_detaching_cow_cores() {
        Context::with(|ctx| {
            let set_space = SetSpace::try_from_space(ctx.set_space(0, 1)).unwrap();
            let set_local = LocalSpace::from(set_space.as_space().clone());
            let basic_set = BasicSet::universe(set_space).add_constraint(
                Constraint::inequality(set_local, ctx.int_vec([0, 1])),
            );
            let map_space = MapSpace::try_from_space(ctx.map_space(0, 1, 1)).unwrap();
            let map_local = LocalSpace::from(map_space.as_space().clone());
            let basic_map = BasicMap::universe(map_space).add_constraint(
                Constraint::inequality(map_local, ctx.int_vec([0, 0, 1])),
            );

            reset_outer_allocations();
            assert!(basic_set.is_subset(&basic_set).unwrap());
            assert!(basic_set.is_equal(&basic_set).unwrap());
            assert!(!basic_set.is_disjoint(&basic_set).unwrap());
            assert!(basic_map.is_subset(&basic_map).unwrap());
            assert!(basic_map.is_equal(&basic_map).unwrap());
            assert!(!basic_map.is_disjoint(&basic_map).unwrap());
            assert_eq!(outer_allocations(), 0);
        });
    }

    #[test]
    fn relation_no_ops_and_precondition_failures_do_not_detach_shared_values() {
        Context::with(|ctx| {
            let basic_set =
                BasicSet::universe(SetSpace::try_from_space(ctx.set_space(0, 1)).unwrap());
            let basic_map =
                BasicMap::universe(MapSpace::try_from_space(ctx.map_space(0, 1, 1)).unwrap());

            reset_outer_allocations();
            macro_rules! same_basic_set {
                ($value:expr) => {{
                    let result = $value;
                    assert!(Rc::ptr_eq(&basic_set.core, &result.core));
                }};
            }
            same_basic_set!(basic_set.clone().set_rational(false));
            same_basic_set!(basic_set.clone().insert_params(0, 0));
            same_basic_set!(basic_set.clone().insert_set_dims(0, 0));
            same_basic_set!(basic_set.clone().remove_params(0..0));
            same_basic_set!(basic_set.clone().remove_set_dims(0..0));
            same_basic_set!(basic_set.clone().remove_local_divs(0..0));
            same_basic_set!(
                basic_set
                    .clone()
                    .move_dims((SetDim::Set, 0), (SetDim::Set, 0), 1)
            );
            same_basic_set!(basic_set.clone().detect_equalities());
            same_basic_set!(basic_set.clone().remove_redundancies());
            same_basic_set!(basic_set.clone().drop_unused_params());
            same_basic_set!(basic_set.clone().remove_divs());
            same_basic_set!(basic_set.clone().remove_unknown_divs());
            same_basic_set!(
                basic_set
                    .clone()
                    .remove_local_divs_involving_params(0..0)
            );
            same_basic_set!(
                basic_set
                    .clone()
                    .remove_local_divs_involving_set(0..0)
            );
            same_basic_set!(basic_set.clone().eliminate_params(0..0));
            same_basic_set!(basic_set.clone().eliminate_set(0..0));
            same_basic_set!(basic_set.clone().project_out_params(0..0));
            same_basic_set!(basic_set.clone().project_out_set(0..0));

            macro_rules! same_basic_map {
                ($value:expr) => {{
                    let result = $value;
                    assert!(Rc::ptr_eq(&basic_map.core, &result.core));
                }};
            }
            same_basic_map!(basic_map.clone().set_rational(false));
            same_basic_map!(basic_map.clone().insert_params(0, 0));
            same_basic_map!(basic_map.clone().insert_domain_dims(0, 0));
            same_basic_map!(basic_map.clone().insert_range_dims(0, 0));
            same_basic_map!(basic_map.clone().remove_params(0..0));
            same_basic_map!(basic_map.clone().remove_domain_dims(0..0));
            same_basic_map!(basic_map.clone().remove_range_dims(0..0));
            same_basic_map!(basic_map.clone().remove_local_divs(0..0));
            same_basic_map!(
                basic_map
                    .clone()
                    .move_dims((MapDim::In, 0), (MapDim::In, 0), 1)
            );
            same_basic_map!(basic_map.clone().detect_equalities());
            same_basic_map!(basic_map.clone().remove_redundancies());
            same_basic_map!(basic_map.clone().drop_unused_params());
            same_basic_map!(basic_map.clone().remove_divs());
            same_basic_map!(
                basic_map
                    .clone()
                    .remove_local_divs_involving_params(0..0)
            );
            same_basic_map!(
                basic_map
                    .clone()
                    .remove_local_divs_involving_domain(0..0)
            );
            same_basic_map!(
                basic_map
                    .clone()
                    .remove_local_divs_involving_range(0..0)
            );
            same_basic_map!(basic_map.clone().eliminate_params(0..0));
            same_basic_map!(basic_map.clone().eliminate_domain(0..0));
            same_basic_map!(basic_map.clone().eliminate_range(0..0));
            same_basic_map!(basic_map.clone().project_out_params(0..0));
            same_basic_map!(basic_map.clone().project_out_domain(0..0));
            same_basic_map!(basic_map.clone().project_out_range(0..0));

            assert_eq!(outer_allocations(), 0);
            let set = Set::from_basic_set(basic_set.clone());
            reset_outer_allocations();
            macro_rules! same_set {
                ($value:expr) => {{
                    let result = $value;
                    assert!(Rc::ptr_eq(&set.core, &result.core));
                }};
            }
            same_set!(set.clone().insert_params(0, 0));
            same_set!(set.clone().insert_set_dims(0, 0));
            same_set!(
                set.clone()
                    .move_dims((SetDim::Set, 0), (SetDim::Set, 0), 1)
            );
            same_set!(set.clone().detect_equalities());
            same_set!(set.clone().remove_redundancies());
            same_set!(set.clone().coalesce());
            same_set!(set.clone().make_disjoint());
            same_set!(set.clone().compute_divs());
            same_set!(set.clone().drop_unused_params());
            same_set!(set.clone().remove_divs());
            same_set!(set.clone().remove_unknown_divs());
            same_set!(set.clone().remove_local_divs_involving_params(0..0));
            same_set!(set.clone().remove_local_divs_involving_set(0..0));
            same_set!(set.clone().eliminate_params(0..0));
            same_set!(set.clone().eliminate_set(0..0));
            same_set!(set.clone().project_out_params(0..0));
            same_set!(set.clone().project_out_set(0..0));

            assert_eq!(outer_allocations(), 0);
            let map = Map::from_basic_map(basic_map.clone());
            reset_outer_allocations();
            macro_rules! same_map {
                ($value:expr) => {{
                    let result = $value;
                    assert!(Rc::ptr_eq(&map.core, &result.core));
                }};
            }
            same_map!(map.clone().insert_params(0, 0));
            same_map!(map.clone().insert_domain_dims(0, 0));
            same_map!(map.clone().insert_range_dims(0, 0));
            same_map!(
                map.clone()
                    .move_dims((MapDim::In, 0), (MapDim::In, 0), 1)
            );
            same_map!(map.clone().detect_equalities());
            same_map!(map.clone().remove_redundancies());
            same_map!(map.clone().coalesce());
            same_map!(map.clone().make_disjoint());
            same_map!(map.clone().compute_divs());
            same_map!(map.clone().drop_unused_params());
            same_map!(map.clone().remove_divs());
            same_map!(map.clone().remove_unknown_divs());
            same_map!(map.clone().remove_local_divs_involving_params(0..0));
            same_map!(map.clone().remove_local_divs_involving_domain(0..0));
            same_map!(map.clone().remove_local_divs_involving_range(0..0));
            same_map!(map.clone().eliminate_params(0..0));
            same_map!(map.clone().eliminate_domain(0..0));
            same_map!(map.clone().eliminate_range(0..0));
            same_map!(map.clone().project_out_params(0..0));
            same_map!(map.clone().project_out_domain(0..0));
            same_map!(map.clone().project_out_range(0..0));
            assert_eq!(outer_allocations(), 0);

            reset_outer_allocations();
            let failure = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let _ = basic_set.clone().insert_set_dims(2, 0);
            }));
            assert!(failure.is_err());
            assert_eq!(outer_allocations(), 0);

            let named = BasicSet::universe(
                SetSpace::try_from_space(
                    ctx.set_space(0, 1)
                        .set_tuple_name(SpaceTuple::Set, "named"),
                )
                .unwrap(),
            );
            let named_witness = named.clone();
            reset_outer_allocations();
            let reset = named.insert_set_dims(0, 0);
            assert!(!Rc::ptr_eq(&named_witness.core, &reset.core));
            assert_eq!(reset.space().tuple_name(SpaceTuple::Set), None);
            assert!(outer_allocations() > 0);
        });
    }
}
