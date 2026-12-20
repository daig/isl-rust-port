/*
 * Copyright 2008-2009 Katholieke Universiteit Leuven
 * Copyright 2013      Ecole Normale Superieure
 * Copyright 2014      INRIA Rocquencourt
 * Copyright 2016      Sven Verdoolaege
 *
 * Use of this software is governed by the MIT license
 *
 * Written by Sven Verdoolaege, K.U.Leuven, Departement
 * Computerwetenschappen, Celestijnenlaan 200A, B-3001 Leuven, Belgium
 * and Ecole Normale Superieure, 45 rue d'Ulm, 75230 Paris, France
 * and Inria Paris - Rocquencourt, Domaine de Voluceau - Rocquencourt,
 * B.P. 105 - 78153 Le Chesnay, France
 */

//! Exact simplex tableau, following the pivot and constraint order in `isl_tab.c`.

use super::{Tick, raw_mat::RawMat, seq, simplify};
use crate::int::Int;
use crate::relation::{BasicMapFlags as F, BasicRelationData};
use crate::{IslError, IslResult};
use core::cmp::Ordering;

#[derive(Clone, Copy, Debug)]
#[allow(clippy::struct_excessive_bools)] // The independent flags mirror isl_tab_var.
pub(crate) struct TabVar {
    pub(crate) index: i32,
    pub(crate) is_row: bool,
    pub(crate) is_nonneg: bool,
    pub(crate) is_zero: bool,
    pub(crate) is_redundant: bool,
    pub(crate) marked: bool,
    pub(crate) frozen: bool,
    pub(crate) negated: bool,
}

impl TabVar {
    fn new(index: usize, is_row: bool) -> Self {
        Self {
            index: signed_index(index),
            is_row,
            is_nonneg: false,
            is_zero: false,
            is_redundant: false,
            marked: false,
            frozen: false,
            negated: false,
        }
    }

    pub(crate) fn pos(self) -> usize {
        usize::try_from(self.index).expect("tableau variable was dropped")
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[allow(dead_code)] // Parametric tableau row signs are supplied by PIP.
pub(crate) enum TabRowSign {
    Unknown,
    Pos,
    Neg,
    Any,
}

enum TabUndo {
    Rational,
    Empty,
    Nonneg(i32),
    Redundant(i32),
    Freeze(i32),
    Zero(i32),
    Allocate(i32),
    Relax(i32),
    Unrestrict(i32),
    BmapIneq,
    #[allow(dead_code)] // Tracked equality allocation is reserved for PIP callers.
    BmapEq,
    BmapDiv(i32),
    SavedBasis(Vec<i32>),
    DropSample,
    SavedSamples(usize),
    IneqToEq(usize),
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct TabSnap(usize);

pub(crate) enum TabLpResult {
    Empty,
    Unbounded,
    Optimal { numerator: Int, denominator: Int },
}

#[allow(clippy::struct_excessive_bools)] // The independent flags mirror isl_tab.
pub(crate) struct Tab {
    pub(crate) var: Vec<TabVar>,
    pub(crate) con: Vec<TabVar>,
    pub(crate) row_var: Vec<i32>,
    pub(crate) col_var: Vec<i32>,
    pub(crate) row_sign: Option<Vec<TabRowSign>>,
    pub(crate) mat: RawMat,
    undo: Vec<TabUndo>,
    pub(crate) n_eq: usize,
    pub(crate) n_dead: usize,
    pub(crate) n_redundant: usize,
    pub(crate) n_param: usize,
    pub(crate) n_div: usize,
    pub(crate) dual: Option<Vec<Int>>,
    pub(crate) bmap: Option<BasicRelationData>,
    pub(crate) n_sample: usize,
    pub(crate) n_outside: usize,
    sample_index: Vec<usize>,
    pub(crate) samples: Option<RawMat>,
    pub(crate) n_zero: usize,
    pub(crate) n_unbounded: usize,
    pub(crate) basis: Option<RawMat>,
    pub(crate) strict_redundant: bool,
    need_undo: bool,
    pub(crate) preserve: bool,
    pub(crate) rational: bool,
    pub(crate) empty: bool,
    in_undo: bool,
    big_m: bool,
    cone: bool,
}

impl Clone for Tab {
    fn clone(&self) -> Self {
        Self {
            var: self.var.clone(),
            con: self.con.clone(),
            row_var: self.row_var.clone(),
            col_var: self.col_var.clone(),
            row_sign: self.row_sign.clone(),
            mat: self.mat.clone(),
            undo: Vec::new(),
            n_eq: self.n_eq,
            n_dead: self.n_dead,
            n_redundant: self.n_redundant,
            n_param: self.n_param,
            n_div: self.n_div,
            dual: None,
            bmap: None,
            n_sample: self.n_sample,
            n_outside: self.n_outside,
            sample_index: self.sample_index.clone(),
            samples: self.samples.clone(),
            n_zero: self.n_zero,
            n_unbounded: self.n_unbounded,
            basis: self.basis.clone(),
            strict_redundant: false,
            need_undo: false,
            preserve: false,
            rational: self.rational,
            empty: self.empty,
            in_undo: false,
            big_m: self.big_m,
            cone: self.cone,
        }
    }
}

fn signed_index(index: usize) -> i32 {
    i32::try_from(index).expect("tableau index overflow")
}

fn unsigned_index(index: i32) -> usize {
    usize::try_from(index).expect("negative tableau index")
}

fn sign(value: &Int) -> i32 {
    value.partial_cmp(&0).expect("integer comparison") as i32
}

fn invariant(message: &str) -> IslError {
    IslError::Internal(message.into())
}

impl Tab {
    pub(crate) fn alloc(rows: usize, vars: usize, big_m: bool) -> Self {
        Self {
            var: (0..vars).map(|i| TabVar::new(i, false)).collect(),
            con: Vec::with_capacity(rows),
            row_var: Vec::with_capacity(rows),
            col_var: (0..vars).map(signed_index).collect(),
            row_sign: None,
            mat: RawMat::zero(rows, 2 + usize::from(big_m) + vars),
            undo: Vec::new(),
            n_eq: 0,
            n_dead: 0,
            n_redundant: 0,
            n_param: 0,
            n_div: 0,
            dual: None,
            bmap: None,
            n_sample: 0,
            n_outside: 0,
            sample_index: Vec::new(),
            samples: None,
            n_zero: 0,
            n_unbounded: 0,
            basis: None,
            strict_redundant: false,
            need_undo: false,
            preserve: false,
            rational: false,
            empty: false,
            in_undo: false,
            big_m,
            cone: false,
        }
    }

    pub(crate) fn off(&self) -> usize {
        2 + usize::from(self.big_m)
    }

    fn width(&self) -> usize {
        self.off() + self.col_var.len()
    }

    pub(crate) fn row(&self, row: usize) -> &[Int] {
        &self.mat.row(row)[..self.width()]
    }

    pub(crate) fn row_mut(&mut self, row: usize) -> &mut [Int] {
        let width = self.width();
        &mut self.mat.row_mut(row)[..width]
    }

    pub(crate) fn variable(&self, id: i32) -> TabVar {
        if id >= 0 {
            self.var[unsigned_index(id)]
        } else {
            self.con[unsigned_index(!id)]
        }
    }

    fn variable_mut(&mut self, id: i32) -> &mut TabVar {
        if id >= 0 {
            &mut self.var[unsigned_index(id)]
        } else {
            &mut self.con[unsigned_index(!id)]
        }
    }

    fn constraint_id(con: usize) -> i32 {
        !signed_index(con)
    }

    pub(crate) fn extend_cons(&mut self, count: usize) {
        let rows = self.row_var.len() + count;
        if rows > self.mat.rows() {
            self.mat
                .resize(rows.max(2 * self.mat.rows()), self.mat.columns());
        }
        self.con.reserve(count);
    }

    pub(crate) fn extend_vars(&mut self, count: usize) {
        let columns = self.width() + count;
        if columns > self.mat.columns() {
            self.mat
                .resize(self.mat.rows(), columns.max(2 * self.mat.columns()));
        }
        self.var.reserve(count);
    }

    fn push(&mut self, undo: TabUndo) {
        if self.need_undo && !self.in_undo {
            self.undo.push(undo);
        }
    }

    pub(crate) fn snap(&mut self) -> TabSnap {
        self.need_undo = true;
        TabSnap(self.undo.len())
    }

    pub(crate) fn rollback(&mut self, snap: TabSnap, tick: &mut Tick<'_>) -> IslResult<()> {
        if snap.0 > self.undo.len() {
            return Err(invariant("invalid tableau snapshot"));
        }
        self.in_undo = true;
        let result = (|| {
            while self.undo.len() > snap.0 {
                let record = self.undo.pop().expect("nonempty undo stack");
                self.perform_undo(record, tick)?;
            }
            Ok(())
        })();
        self.in_undo = false;
        if result.is_err() {
            self.undo.clear();
        }
        result
    }

    fn swap_rows(&mut self, a: usize, b: usize) {
        self.row_var.swap(a, b);
        for i in [a, b] {
            self.variable_mut(self.row_var[i]).index = signed_index(i);
        }
        self.mat.swap_rows(a, b);
        if let Some(signs) = &mut self.row_sign {
            signs.swap(a, b);
        }
    }

    fn swap_cols(&mut self, a: usize, b: usize) {
        self.col_var.swap(a, b);
        for i in [a, b] {
            self.variable_mut(self.col_var[i]).index = signed_index(i);
        }
        let off = self.off();
        self.mat.swap_cols(off + a, off + b);
    }

    fn manifestly_unbounded(&self, id: i32, direction: i32) -> bool {
        let var = self.variable(id);
        !var.is_row
            && (self.n_redundant..self.row_var.len()).all(|i| {
                sign(&self.row(i)[self.off() + var.pos()]) * direction >= 0
                    || !self.variable(self.row_var[i]).is_nonneg
            })
    }

    fn row_cmp(&self, a: usize, b: usize, col: usize) -> i32 {
        let (a, b) = (self.row(a), self.row(b));
        let col = self.off() + col;
        for i in (1..self.off()).rev() {
            let mut diff = &a[i] * &b[col];
            diff.submul(&b[i], &a[col]);
            if !diff.is_zero() {
                return sign(&diff);
            }
        }
        0
    }

    fn pivot_row(&self, skip: Option<usize>, direction: i32, col: usize) -> Option<usize> {
        let mut best = None;
        for i in self.n_redundant..self.row_var.len() {
            if skip == Some(i)
                || !self.variable(self.row_var[i]).is_nonneg
                || sign(&self.row(i)[self.off() + col]) * direction >= 0
            {
                continue;
            }
            if best.is_none_or(|r| {
                let cmp = direction * self.row_cmp(r, i, col);
                cmp < 0 || (cmp == 0 && self.row_var[i] < self.row_var[r])
            }) {
                best = Some(i);
            }
        }
        best
    }

    fn find_pivot(&self, id: i32, skip: Option<usize>, direction: i32) -> Option<(usize, usize)> {
        let row = self.variable(id).pos();
        let coeff = &self.row(row)[self.off()..];
        let col = (self.n_dead..self.col_var.len())
            .filter(|&j| {
                !coeff[j].is_zero()
                    && (sign(&coeff[j]) == direction || !self.variable(self.col_var[j]).is_nonneg)
            })
            .min_by_key(|&j| self.col_var[j])?;
        let row = self
            .pivot_row(skip, direction * sign(&coeff[col]), col)
            .unwrap_or(row);
        Some((row, col))
    }

    pub(crate) fn row_is_redundant(&self, row: usize) -> bool {
        let id = self.row_var[row];
        let coeff = self.row(row);
        (id >= 0 || self.variable(id).is_nonneg)
            && coeff[1] >= 0
            && (!self.strict_redundant || coeff[1] > 0)
            && (!self.big_m || coeff[2] >= 0)
            && (self.n_dead..self.col_var.len()).all(|col| {
                let a = &coeff[self.off() + col];
                let id = self.col_var[col];
                a.is_zero() || (*a > 0 && id < 0 && self.variable(id).is_nonneg)
            })
    }

    pub(crate) fn mark_redundant(&mut self, row: usize) -> bool {
        let id = self.row_var[row];
        self.variable_mut(id).is_redundant = true;
        if self.preserve || self.need_undo || id >= 0 {
            if id >= 0 && !self.variable(id).is_nonneg {
                self.variable_mut(id).is_nonneg = true;
                self.push(TabUndo::Nonneg(id));
            }
            self.swap_rows(row, self.n_redundant);
            self.n_redundant += 1;
            self.push(TabUndo::Redundant(id));
            false
        } else {
            self.swap_rows(row, self.row_var.len() - 1);
            self.row_var.pop();
            if let Some(signs) = &mut self.row_sign {
                signs.pop();
            }
            self.variable_mut(id).index = -1;
            true
        }
    }

    fn update_row_sign(&mut self, row: usize, col: usize, direction: i32) {
        let off = self.off();
        let Some(signs) = &mut self.row_sign else {
            return;
        };
        if signs[row] == TabRowSign::Unknown {
            return;
        }
        debug_assert_eq!(signs[row], TabRowSign::Neg);
        debug_assert_eq!(direction, 1);
        signs[row] = TabRowSign::Pos;
        for (i, s) in signs.iter_mut().enumerate() {
            let coeff = &self.mat.row(i)[off + col];
            let sign_is_preserved = match s {
                TabRowSign::Neg => *coeff < 0,
                TabRowSign::Pos => *coeff > 0,
                _ => false,
            };
            if i != row && !coeff.is_zero() && !sign_is_preserved {
                *s = TabRowSign::Unknown;
            }
        }
    }

    pub(crate) fn pivot(&mut self, row: usize, col: usize, tick: &mut Tick<'_>) -> IslResult<()> {
        tick()?;
        let width = self.width();
        let column = self.off() + col;
        let pivot = self.row_mut(row);
        pivot.swap(0, column);
        let direction = sign(&pivot[0]);
        debug_assert_ne!(direction, 0);
        if direction < 0 {
            pivot[0].neg_assign();
            pivot[column].neg_assign();
        } else {
            seq::neg(&mut pivot[1..column]);
            seq::neg(&mut pivot[column + 1..]);
        }
        seq::normalize(pivot);
        for i in 0..self.row_var.len() {
            if i == row || self.mat.row(i)[column].is_zero() {
                continue;
            }
            let (target, pivot) = self.mat.row_pair_mut(i, row);
            let scale = target[column].clone();
            target[0] *= &pivot[0];
            for j in 1..width {
                if j == column {
                    target[j] *= &pivot[j];
                } else {
                    target[j] *= &pivot[0];
                    target[j].addmul(&scale, &pivot[j]);
                }
            }
            seq::normalize(&mut target[..width]);
        }
        core::mem::swap(&mut self.row_var[row], &mut self.col_var[col]);
        let entering = self.variable_mut(self.row_var[row]);
        entering.index = signed_index(row);
        entering.is_row = true;
        let leaving = self.variable_mut(self.col_var[col]);
        leaving.index = signed_index(col);
        leaving.is_row = false;
        self.update_row_sign(row, col, direction);
        if !self.in_undo {
            let mut i = self.n_redundant;
            while i < self.row_var.len() {
                if !self.row(i)[column].is_zero()
                    && !self.variable(self.row_var[i]).frozen
                    && self.row_is_redundant(i)
                    && self.mark_redundant(i)
                {
                    continue;
                }
                i += 1;
            }
        }
        Ok(())
    }

    fn pivot_to_row(&mut self, id: i32, direction: i32, tick: &mut Tick<'_>) -> IslResult<()> {
        let var = self.variable(id);
        if var.is_row {
            return Ok(());
        }
        let col = var.pos();
        let row = if direction == 0 {
            (self.n_redundant..self.row_var.len())
                .find(|&r| !self.row(r)[self.off() + col].is_zero())
        } else {
            self.pivot_row(None, direction, col)
        };
        self.pivot(
            row.ok_or_else(|| invariant("no row available for tableau pivot"))?,
            col,
            tick,
        )
    }

    fn pivot_to_col(&mut self, id: i32, tick: &mut Tick<'_>) -> IslResult<()> {
        while self.variable(id).is_row {
            let row = self.variable(id).pos();
            if self.row(row)[1] <= 0 {
                let col = (self.n_dead..self.col_var.len())
                    .find(|&j| !self.row(row)[self.off() + j].is_zero())
                    .ok_or_else(|| invariant("no column available for tableau pivot"))?;
                return self.pivot(row, col, tick);
            }
            let (r, c) = self
                .find_pivot(id, None, -1)
                .ok_or_else(|| invariant("cannot reduce tableau variable to zero"))?;
            self.pivot(r, c, tick)?;
        }
        Ok(())
    }

    fn row_sign(&self, row: usize) -> i32 {
        let line = self.row(row);
        if self.big_m && !line[2].is_zero() {
            sign(&line[2])
        } else {
            sign(&line[1])
        }
    }

    fn restore_row(&mut self, id: i32, tick: &mut Tick<'_>) -> IslResult<i32> {
        while self.variable(id).is_row {
            let var = self.variable(id);
            if var.index < 0 {
                return Ok(0);
            }
            let index = var.pos();
            let sgn = self.row_sign(index);
            if sgn >= 0 {
                return Ok(sgn);
            }
            let Some((row, col)) = self.find_pivot(id, Some(index), 1) else {
                return Ok(sgn);
            };
            self.pivot(row, col, tick)?;
        }
        Ok(1)
    }

    fn sign_of_max(&mut self, id: i32, tick: &mut Tick<'_>) -> IslResult<i32> {
        if self.manifestly_unbounded(id, 1) {
            return Ok(1);
        }
        self.pivot_to_row(id, 1, tick)?;
        while self.variable(id).is_row {
            let row = self.variable(id).pos();
            let sgn = sign(&self.row(row)[1]);
            if sgn > 0 {
                return Ok(1);
            }
            let Some((r, c)) = self.find_pivot(id, Some(row), 1) else {
                return Ok(sgn);
            };
            self.pivot(r, c, tick)?;
        }
        Ok(1)
    }

    fn at_least_one(&mut self, id: i32, tick: &mut Tick<'_>) -> IslResult<bool> {
        if self.manifestly_unbounded(id, 1) {
            return Ok(true);
        }
        self.pivot_to_row(id, 1, tick)?;
        loop {
            let row = self.variable(id).pos();
            if self.row(row)[1] >= self.row(row)[0] {
                return Ok(true);
            }
            let Some((r, c)) = self.find_pivot(id, Some(row), 1) else {
                return Ok(false);
            };
            if r == row {
                return Ok(true);
            }
            self.pivot(r, c, tick)?;
        }
    }

    fn minimum_sign(&mut self, id: i32, integral: bool, tick: &mut Tick<'_>) -> IslResult<i32> {
        if self.manifestly_unbounded(id, -1) {
            return Ok(-1);
        }
        let mut last_pivot = None;
        let var = self.variable(id);
        if !var.is_row {
            let col = var.pos();
            let row = self
                .pivot_row(None, -1, col)
                .expect("column has a lower bound");
            last_pivot = Some((row, col, self.col_var[col]));
            self.pivot(row, col, tick)?;
        }
        loop {
            let var = self.variable(id);
            if var.is_redundant {
                return Ok(0);
            }
            let row = var.pos();
            let violates = if integral {
                self.row_sign(row) < 0
                    && ((self.big_m && self.row(row)[2] < 0)
                        || self.row(row)[1].cmp_abs(&self.row(row)[0]) != Ordering::Less)
            } else {
                self.row(row)[1] < 0
            };
            // The C integer loop performs its first downward search even for a row.
            if violates && (last_pivot.is_some() || !integral) {
                if var.is_nonneg {
                    if let Some((r, c, entering)) = last_pivot {
                        let entering = self.variable(entering);
                        if !entering.is_redundant && entering.index == signed_index(r) {
                            self.pivot(r, c, tick)?;
                            if !integral {
                                return Ok(-1);
                            }
                        }
                    }
                    self.restore_row(id, tick)?;
                }
                return Ok(-1);
            }
            let Some((r, c)) = self.find_pivot(id, Some(row), -1) else {
                return Ok(if integral { 0 } else { sign(&self.row(row)[1]) });
            };
            if r == row {
                if integral && var.is_nonneg {
                    self.restore_row(id, tick)?;
                }
                return Ok(-1);
            }
            last_pivot = Some((r, c, self.col_var[c]));
            self.pivot(r, c, tick)?;
        }
    }

    fn con_is_redundant(&mut self, id: i32, tick: &mut Tick<'_>) -> IslResult<bool> {
        if self.rational {
            self.sign_of_min(id, tick).map(|sign| sign >= 0)
        } else {
            self.min_at_most_neg_one(id, tick).map(|violates| !violates)
        }
    }

    pub(crate) fn sign_of_min(&mut self, id: i32, tick: &mut Tick<'_>) -> IslResult<i32> {
        self.minimum_sign(id, false, tick)
    }

    pub(crate) fn kill_col(&mut self, col: usize) -> bool {
        let id = self.col_var[col];
        self.variable_mut(id).is_zero = true;
        if self.need_undo {
            self.push(TabUndo::Zero(id));
            self.swap_cols(col, self.n_dead);
            self.n_dead += 1;
            false
        } else {
            self.swap_cols(col, self.col_var.len() - 1);
            self.col_var.pop();
            self.variable_mut(id).index = -1;
            true
        }
    }

    fn row_is_manifestly_zero(&self, row: usize) -> bool {
        let data = self.row(row);
        !seq::any_non_zero(&data[1..self.off()])
            && !seq::any_non_zero(&data[self.off() + self.n_dead..])
    }

    fn tab_is_manifestly_empty(&self) -> bool {
        self.empty
            || (!self.rational
                && self.var.iter().filter(|v| v.is_row).any(|v| {
                    let row = self.row(v.pos());
                    (!self.big_m || row[2] == row[0])
                        && !seq::any_non_zero(&row[self.off() + self.n_dead..])
                        && !row[1].is_divisible_by(&row[0])
                }))
    }

    fn close_row(&mut self, id: i32, temporary: bool) -> IslResult<()> {
        if !self.variable(id).is_nonneg {
            return Err(invariant("expected a nonnegative tableau variable"));
        }
        self.variable_mut(id).is_zero = true;
        if !temporary {
            self.push(TabUndo::Zero(id));
        }
        let row = self.variable(id).pos();
        let mut col = self.n_dead;
        while col < self.col_var.len() {
            let coeff = &self.row(row)[self.off() + col];
            if *coeff > 0 {
                return Err(invariant("a closed tableau row has a positive coefficient"));
            }
            if coeff.is_zero() || !self.kill_col(col) {
                col += 1;
            }
        }
        if !temporary {
            self.mark_redundant(row);
        }
        if self.tab_is_manifestly_empty() {
            self.mark_empty();
        }
        Ok(())
    }

    pub(crate) fn allocate_con(&mut self, track: bool) -> i32 {
        self.extend_cons(1);
        let id = Self::constraint_id(self.con.len());
        self.con.push(TabVar::new(self.row_var.len(), true));
        self.row_var.push(id);
        if let Some(signs) = &mut self.row_sign {
            signs.push(TabRowSign::Unknown);
        }
        if track {
            self.push(TabUndo::Allocate(id));
        }
        id
    }

    pub(crate) fn add_row(&mut self, line: &[Int]) -> i32 {
        debug_assert_eq!(line.len(), self.var.len() + 1);
        let id = self.allocate_con(true);
        let index = self.variable(id).pos();
        let off = self.off();
        let width = self.width();
        let row = self.row_mut(index);
        row[0] = Int::one();
        row[1] = line[0].clone();
        seq::clr(&mut row[2..]);
        for (i, factor) in line[1..].iter().enumerate() {
            let var = self.var[i];
            if var.is_zero || factor.is_zero() {
                continue;
            }
            if var.is_row {
                let (row, src) = self.mat.row_pair_mut(index, var.pos());
                let denom = row[0].lcm(&src[0]);
                let a = denom.div_exact(&row[0]);
                let b = &denom.div_exact(&src[0]) * factor;
                row[0] = denom;
                seq::combine(&mut row[1..width], &a, &src[1..width], &b);
            } else {
                let row = self.row_mut(index);
                let (denom, numerator) = row.split_at_mut(1);
                numerator[off + var.pos() - 1].addmul(factor, &denom[0]);
            }
            if self.big_m && i >= self.n_param && i < self.var.len() - self.n_div {
                let (denom, numerator) = self.row_mut(index).split_at_mut(1);
                numerator[1].submul(factor, &denom[0]);
            }
        }
        seq::normalize(self.row_mut(index));
        id
    }

    fn drop_row(&mut self, row: usize) {
        debug_assert_eq!(self.row_var[row], Self::constraint_id(self.con.len() - 1));
        self.swap_rows(row, self.row_var.len() - 1);
        self.con.pop();
        self.row_var.pop();
        if let Some(signs) = &mut self.row_sign {
            signs.pop();
        }
    }

    fn add_eq(&mut self, eq: &[Int], tick: &mut Tick<'_>) -> IslResult<()> {
        let id = self.add_row(eq);
        let row = self.variable(id).pos();
        let col = (self.n_dead..self.col_var.len())
            .find(|&c| !self.row(row)[self.off() + c].is_zero())
            .ok_or_else(|| invariant("dependent equality in a gaussed tableau"))?;
        self.pivot(row, col, tick)?;
        self.kill_col(col);
        self.n_eq += 1;
        Ok(())
    }

    fn append_tracked_inequality(&mut self, inequality: Vec<Int>) {
        if let Some(data) = &mut self.bmap {
            data.ineq.push(inequality);
            data.clear_flags(F::FINAL | F::CONSTRAINT_FACTS | F::SORTED | F::REDUCED_COEFFICIENTS);
            self.push(TabUndo::BmapIneq);
        }
    }

    pub(crate) fn add_ineq(&mut self, ineq: &[Int], tick: &mut Tick<'_>) -> IslResult<()> {
        if self.bmap.is_some() {
            self.append_tracked_inequality(ineq.to_vec());
        }
        let mut line;
        let ineq = if self.cone {
            line = ineq.to_vec();
            line[0] = Int::zero();
            &line
        } else {
            ineq
        };
        let id = self.add_row(ineq);
        self.variable_mut(id).is_nonneg = true;
        self.push(TabUndo::Nonneg(id));
        if self.row_is_redundant(self.variable(id).pos()) {
            self.mark_redundant(self.variable(id).pos());
        } else if self.restore_row(id, tick)? < 0 {
            self.mark_empty();
        } else {
            let var = self.variable(id);
            if var.is_row && var.index >= 0 && !var.is_redundant && self.row_is_redundant(var.pos())
            {
                self.mark_redundant(var.pos());
            }
        }
        Ok(())
    }

    pub(crate) fn mark_empty(&mut self) {
        if !self.empty {
            self.push(TabUndo::Empty);
            self.empty = true;
        }
    }

    pub(crate) fn from_basic_map(
        data: &BasicRelationData,
        track: bool,
        tick: &mut Tick<'_>,
    ) -> IslResult<Self> {
        let vars = data.layout().variable_width();
        let mut tab = Self::alloc(vars + data.ineq.rows() + 1, vars, false);
        tab.preserve = track;
        tab.rational = data.flags.get().contains(F::RATIONAL);
        if simplify::plain_is_empty(data) {
            tab.mark_empty();
        } else {
            for i in 0..data.eq.rows() {
                tab.add_eq(data.eq.row(i), tick)?;
            }
            for i in 0..data.ineq.rows() {
                tab.add_ineq(data.ineq.row(i), tick)?;
                if tab.empty {
                    break;
                }
            }
        }
        if track {
            tab.track_bmap(data.clone());
        }
        Ok(tab)
    }

    fn cut_to_hyperplane(&mut self, id: i32, tick: &mut Tick<'_>) -> IslResult<()> {
        let var = self.variable(id);
        if var.is_zero {
            return Ok(());
        }
        if var.is_redundant || !var.is_nonneg {
            return Err(IslError::Invalid(
                "expected a nonredundant nonnegative variable".into(),
            ));
        }
        let temp = self.allocate_con(false);
        let index = self.variable(temp).pos();
        if var.is_row {
            let width = self.width();
            let (target, source) = self.mat.row_pair_mut(index, var.pos());
            target[0] = source[0].clone();
            for (dst, src) in target[1..width].iter_mut().zip(&source[1..width]) {
                *dst = -src;
            }
        } else {
            let col = self.off() + var.pos();
            let row = self.row_mut(index);
            seq::clr(row);
            row[0] = Int::one();
            row[col] = Int::from(-1);
        }
        if self.sign_of_max(temp, tick)? < 0 {
            self.drop_row(self.variable(temp).pos());
            self.mark_empty();
        } else {
            self.variable_mut(temp).is_nonneg = true;
            self.close_row(temp, true)?;
            self.drop_row(self.variable(temp).pos());
        }
        Ok(())
    }

    fn select_marked(&self) -> Option<i32> {
        self.con.iter().enumerate().rev().find_map(|(i, var)| {
            (var.marked
                && var.index >= 0
                && var.pos()
                    >= if var.is_row {
                        self.n_redundant
                    } else {
                        self.n_dead
                    })
            .then_some(Self::constraint_id(i))
        })
    }

    fn may_be_equality(&self, i: usize) -> bool {
        let row = self.row(i);
        if self.rational {
            row[1].is_zero()
        } else {
            row[1] < row[0]
        }
    }

    pub(crate) fn detect_implicit_equalities(&mut self, tick: &mut Tick<'_>) -> IslResult<()> {
        'restart: while !self.empty && self.n_dead < self.col_var.len() {
            for i in self.n_redundant..self.row_var.len() {
                let id = self.row_var[i];
                let may_be_equality = self.may_be_equality(i);
                let var = self.variable_mut(id);
                var.marked = !var.frozen && var.is_nonneg && may_be_equality;
            }
            for i in self.n_dead..self.col_var.len() {
                let var = self.variable_mut(self.col_var[i]);
                var.marked = !var.frozen && var.is_nonneg;
            }
            while let Some(id) = self.select_marked() {
                self.variable_mut(id).marked = false;
                match self.sign_of_max(id, tick)? {
                    0 => self.close_row(id, false)?,
                    1 if !self.rational && !self.at_least_one(id, tick)? => {
                        self.cut_to_hyperplane(id, tick)?;
                        continue 'restart;
                    }
                    1 => {}
                    _ => return Err(invariant("negative maximum of a nonnegative variable")),
                }
                for i in self.n_redundant..self.row_var.len() {
                    if !self.may_be_equality(i) {
                        self.variable_mut(self.row_var[i]).marked = false;
                    }
                }
            }
            break;
        }
        Ok(())
    }

    pub(crate) fn detect_redundant(&mut self, tick: &mut Tick<'_>) -> IslResult<()> {
        if self.empty || self.n_redundant == self.row_var.len() {
            return Ok(());
        }
        for i in self.n_redundant..self.row_var.len() {
            let var = self.variable_mut(self.row_var[i]);
            var.marked = !var.frozen && var.is_nonneg;
        }
        for i in self.n_dead..self.col_var.len() {
            let id = self.col_var[i];
            let bounded = !self.manifestly_unbounded(id, -1);
            let var = self.variable_mut(id);
            var.marked = !var.frozen && var.is_nonneg && bounded;
        }
        while let Some(id) = self.select_marked() {
            self.variable_mut(id).marked = false;
            if self.con_is_redundant(id, tick)? && !self.variable(id).is_redundant {
                self.mark_redundant(self.variable(id).pos());
            }
            for i in self.n_dead..self.col_var.len() {
                let id = self.col_var[i];
                if self.variable(id).marked && self.manifestly_unbounded(id, -1) {
                    self.variable_mut(id).marked = false;
                }
            }
        }
        Ok(())
    }

    fn restore_last_redundant(&mut self, tick: &mut Tick<'_>) -> IslResult<()> {
        self.n_redundant -= 1;
        let id = self.row_var[self.n_redundant];
        self.variable_mut(id).is_redundant = false;
        self.restore_row(id, tick)?;
        Ok(())
    }

    fn restore_redundant(&mut self, tick: &mut Tick<'_>) -> IslResult<()> {
        if self.need_undo {
            return Err(invariant(
                "restoring redundant rows would interfere with undo",
            ));
        }
        while self.n_redundant > 0 {
            let id = self.row_var[self.n_redundant - 1];
            if id >= 0 {
                self.variable_mut(id).is_nonneg = false;
            }
            self.restore_last_redundant(tick)?;
        }
        Ok(())
    }

    pub(crate) fn is_equality(&self, con: usize) -> bool {
        let var = self.con[con];
        var.is_zero
            || (!var.is_redundant
                && if var.is_row {
                    self.row_is_manifestly_zero(var.pos())
                } else {
                    var.index < signed_index(self.n_dead)
                })
    }

    pub(crate) fn is_redundant(&self, con: usize) -> bool {
        let var = self.con[con];
        !var.is_zero && (var.is_redundant || (var.is_row && var.pos() < self.n_redundant))
    }

    pub(crate) fn sample_is_integer(&self) -> bool {
        self.var.iter().filter(|v| v.is_row).all(|var| {
            let row = self.row(var.pos());
            row[1].is_divisible_by(&row[0])
        })
    }

    pub(crate) fn get_sample_value(&self) -> Vec<Int> {
        let denominator = seq::lcm(
            self.var
                .iter()
                .filter(|v| v.is_row)
                .map(|v| &self.row(v.pos())[0]),
        );
        let mut sample = Vec::with_capacity(1 + self.var.len());
        sample.push(denominator);
        for var in &self.var {
            let value = if var.is_row {
                let row = self.row(var.pos());
                &sample[0].div_exact(&row[0]) * &row[1]
            } else {
                Int::zero()
            };
            sample.push(value);
        }
        seq::normalize(&mut sample);
        sample
    }

    pub(crate) fn extract_integer_sample(&self) -> Vec<Int> {
        debug_assert!(self.sample_is_integer());
        self.get_sample_value()
    }

    pub(crate) fn update_basic_map(
        &self,
        data: &mut BasicRelationData,
        tick: &mut Tick<'_>,
    ) -> IslResult<()> {
        if self.empty {
            simplify::set_to_empty(data);
        } else {
            for i in (0..data.ineq.rows()).rev() {
                if self.is_equality(self.n_eq + i) {
                    data.inequality_to_equality(i);
                } else if self.is_redundant(self.n_eq + i) {
                    simplify::drop_inequality(data, i);
                }
            }
        }
        if data.eq.rows() != self.n_eq {
            simplify::gauss(data, &mut *tick)?;
        }
        if !self.rational && data.sample.get_mut().is_none() && self.sample_is_integer() {
            *data.sample.get_mut() = Some(self.extract_integer_sample());
        }
        Ok(())
    }

    pub(crate) fn min(
        &mut self,
        f: &[Int],
        denom: &Int,
        save_dual: bool,
        want_exact_denom: bool,
        tick: &mut Tick<'_>,
    ) -> IslResult<TabLpResult> {
        if self.empty {
            return Ok(TabLpResult::Empty);
        }
        let snap = self.snap();
        let id = self.add_row(f);
        let mut unbounded = false;
        loop {
            let row = self.variable(id).pos();
            let Some((r, c)) = self.find_pivot(id, Some(row), -1) else {
                break;
            };
            if r == row {
                unbounded = true;
                break;
            }
            self.pivot(r, c, tick)?;
        }
        let off = self.off();
        let row = self.row(self.variable(id).pos());
        let denominator = &row[0] * denom;
        if save_dual {
            let mut dual = Vec::with_capacity(1 + self.con.len());
            dual.push(denominator.clone());
            dual.extend(self.con.iter().map(|var| {
                if var.is_row || var.index < 0 {
                    Int::zero()
                } else if var.negated {
                    -&row[off + var.pos()]
                } else {
                    row[off + var.pos()].clone()
                }
            }));
            self.dual = Some(dual);
        }
        let result = if unbounded {
            TabLpResult::Unbounded
        } else {
            let numerator = self.row(self.variable(id).pos())[1].clone();
            if want_exact_denom {
                TabLpResult::Optimal {
                    numerator,
                    denominator,
                }
            } else {
                TabLpResult::Optimal {
                    numerator: numerator.div_ceil(&denominator),
                    denominator: Int::one(),
                }
            }
        };
        self.rollback(snap, tick)?;
        Ok(result)
    }
}

#[allow(dead_code)] // Tableau operations also used by sampling, subtraction and PIP.
impl Tab {
    fn perform_undo(&mut self, undo: TabUndo, tick: &mut Tick<'_>) -> IslResult<()> {
        match undo {
            TabUndo::Rational => self.rational = false,
            TabUndo::Empty => self.empty = false,
            TabUndo::Nonneg(id) => self.variable_mut(id).is_nonneg = false,
            TabUndo::Redundant(id) => {
                if self.row_var[self.n_redundant - 1] != id {
                    return Err(invariant("undo must restore the last redundant row"));
                }
                self.restore_last_redundant(tick)?;
            }
            TabUndo::Freeze(id) => self.variable_mut(id).frozen = false,
            TabUndo::Zero(id) => {
                let var = self.variable_mut(id);
                var.is_zero = false;
                if !var.is_row {
                    self.n_dead -= 1;
                }
            }
            TabUndo::Allocate(id) if id >= 0 => {
                self.drop_col(self.variable(id).pos());
            }
            TabUndo::Allocate(id) => {
                if !self.variable(id).is_row {
                    let direction = if !self.manifestly_unbounded(id, 1) {
                        1
                    } else if !self.manifestly_unbounded(id, -1) {
                        -1
                    } else {
                        0
                    };
                    self.pivot_to_row(id, direction, tick)?;
                }
                self.drop_row(self.variable(id).pos());
            }
            TabUndo::Relax(id) => {
                if !self.variable(id).is_row && !self.manifestly_unbounded(id, 1) {
                    self.pivot_to_row(id, 1, tick)?;
                }
                self.shift(id, &Int::from(-1));
                if self.variable(id).is_row
                    && self.variable(id).is_nonneg
                    && self.restore_row(id, tick)? < 0
                {
                    return Err(invariant("unrelaxed row is infeasible"));
                }
            }
            TabUndo::Unrestrict(id) => {
                self.variable_mut(id).is_nonneg = true;
                if self.variable(id).is_row {
                    self.restore_row(id, tick)?;
                }
            }
            TabUndo::BmapIneq => {
                let rows = &mut self.bmap.as_mut().expect("tracked relation").ineq;
                rows.drop_rows(rows.rows() - 1, 1);
            }
            TabUndo::BmapEq => {
                let rows = &mut self.bmap.as_mut().expect("tracked relation").eq;
                rows.drop_rows(rows.rows() - 1, 1);
            }
            TabUndo::BmapDiv(pos) => self.undo_bmap_div(pos),
            TabUndo::SavedBasis(columns) => self.restore_basis(&columns, tick)?,
            TabUndo::DropSample => self.n_outside -= 1,
            TabUndo::SavedSamples(count) => {
                let samples = self.samples.as_mut().expect("initialized samples");
                for i in (0..self.n_sample).rev() {
                    if self.sample_index[i] < count {
                        continue;
                    }
                    self.n_sample -= 1;
                    self.sample_index.swap(i, self.n_sample);
                    samples.swap_rows(i, self.n_sample);
                }
                self.sample_index.truncate(self.n_sample);
            }
            TabUndo::IneqToEq(ineq) => {
                self.n_eq -= 1;
                let first = self.n_eq + ineq + 1;
                let last = self
                    .bmap
                    .as_ref()
                    .map_or(self.con.len(), |data| data.eq.rows() + data.ineq.rows());
                self.rotate_constraints(0, first, false);
                self.rotate_constraints(first, last - first, false);
                if let Some(data) = &mut self.bmap {
                    let row = data.eq.row(0).to_vec();
                    data.eq.drop_rows(0, 1);
                    data.ineq.push(row);
                    data.ineq.swap_rows(ineq, data.ineq.rows() - 1);
                }
            }
        }
        Ok(())
    }

    fn undo_bmap_div(&mut self, pos: i32) {
        let data = self.bmap.as_mut().expect("tracked relation");
        let local = unsigned_index(pos) + data.div.rows() - self.var.len();
        simplify::drop_div(data, local);
        self.n_div -= 1;
        if let Some(samples) = &mut self.samples {
            let col = 1 + unsigned_index(pos);
            for i in 0..self.n_sample {
                samples.row_mut(i)[col..].rotate_left(1);
            }
            samples.resize(samples.rows(), samples.columns() - 1);
        }
    }

    pub(crate) fn tab_sign_of_max(&mut self, con: usize, tick: &mut Tick<'_>) -> IslResult<i32> {
        let id = Self::constraint_id(con);
        let var = self.variable(id);
        if var.is_redundant || var.is_zero {
            return Err(IslError::Invalid(
                "expected an active tableau constraint".into(),
            ));
        }
        self.sign_of_max(id, tick)
    }

    pub(crate) fn min_at_most_neg_one(&mut self, id: i32, tick: &mut Tick<'_>) -> IslResult<bool> {
        self.minimum_sign(id, true, tick).map(|sign| sign < 0)
    }

    pub(crate) fn clear_undo(&mut self) {
        self.undo.clear();
        self.need_undo = false;
    }

    pub(crate) fn save_basis(&mut self) {
        self.push(TabUndo::SavedBasis(self.col_var.clone()));
    }

    fn restore_basis(&mut self, columns: &[i32], tick: &mut Tick<'_>) -> IslResult<()> {
        let mut extra: Vec<_> = (0..self.col_var.len())
            .filter(|&i| !columns.contains(&self.col_var[i]))
            .collect();
        for &id in columns {
            let var = self.variable(id);
            if !var.is_row {
                continue;
            }
            let row = var.pos();
            let pos = extra
                .iter()
                .position(|&col| !self.row(row)[self.off() + col].is_zero())
                .ok_or_else(|| invariant("saved basis cannot be restored"))?;
            self.pivot(row, extra.swap_remove(pos), tick)?;
        }
        Ok(())
    }

    fn drop_col(&mut self, col: usize) {
        let id = self.col_var[col];
        debug_assert!(id >= 0);
        self.swap_cols(col, self.col_var.len() - 1);
        self.col_var.pop();
        self.var.remove(unsigned_index(id));
        for other in self.row_var.iter_mut().chain(&mut self.col_var) {
            if *other > id {
                *other -= 1;
            }
        }
    }

    pub(crate) fn insert_var(&mut self, pos: usize) {
        self.extend_vars(1);
        let col = self.col_var.len();
        self.var.insert(pos, TabVar::new(col, false));
        let id = signed_index(pos);
        for other in self.row_var.iter_mut().chain(&mut self.col_var) {
            if *other >= id {
                *other += 1;
            }
        }
        self.col_var.push(id);
        let col = self.off() + col;
        for i in 0..self.row_var.len() {
            self.mat.row_mut(i)[col] = Int::zero();
        }
        self.push(TabUndo::Allocate(id));
    }

    pub(crate) fn mark_rational(&mut self) {
        if !self.rational {
            self.push(TabUndo::Rational);
            self.rational = true;
        }
    }

    pub(crate) fn freeze_constraint(&mut self, con: usize) {
        let id = Self::constraint_id(con);
        let var = self.variable_mut(id);
        if !var.frozen && var.index >= 0 {
            var.frozen = true;
            self.push(TabUndo::Freeze(id));
        }
    }

    pub(crate) fn track_bmap(&mut self, mut data: BasicRelationData) {
        if self.empty {
            simplify::set_to_empty(&mut data);
        } else {
            assert_eq!(self.n_eq, data.eq.rows());
            assert_eq!(self.con.len(), data.eq.rows() + data.ineq.rows());
        }
        self.bmap = Some(data);
    }

    pub(crate) fn tab_add_eq(&mut self, eq: &[Int], tick: &mut Tick<'_>) -> IslResult<()> {
        debug_assert!(!self.big_m);
        let mut line = eq.to_vec();
        if self.cone {
            line[0] = Int::zero();
        }
        let snap = self.need_undo.then(|| self.snap());
        let id = self.add_row(&line);
        let row = self.variable(id).pos();
        if self.row_is_manifestly_zero(row) {
            return if let Some(snap) = snap {
                self.rollback(snap, tick)
            } else {
                self.drop_row(row);
                Ok(())
            };
        }
        if self.bmap.is_some() {
            self.append_tracked_inequality(eq.to_vec());
            self.append_tracked_inequality(eq.iter().map(core::ops::Neg::neg).collect());
            let zero = self.allocate_con(true);
            seq::clr(self.row_mut(self.variable(zero).pos()));
            self.row_mut(self.variable(zero).pos())[0] = Int::one();
        }
        if self.row(row)[1] > 0 {
            seq::neg(&mut self.row_mut(row)[1..]);
            self.variable_mut(id).negated = true;
        }
        if self.row(row)[1] < 0 && self.sign_of_max(id, tick)? < 0 {
            self.mark_empty();
            return Ok(());
        }
        self.variable_mut(id).is_nonneg = true;
        self.pivot_to_col(id, tick)?;
        self.variable_mut(id).is_nonneg = false;
        self.kill_col(self.variable(id).pos());
        Ok(())
    }

    pub(crate) fn add_valid_eq(&mut self, eq: &[Int], tick: &mut Tick<'_>) -> IslResult<()> {
        let id = self.add_row(eq);
        let row = self.variable(id).pos();
        if self.row_is_manifestly_zero(row) {
            self.variable_mut(id).is_zero = true;
            self.push(TabUndo::Zero(id));
            self.mark_redundant(row);
            return Ok(());
        }
        if self.row(row)[1] < 0 {
            seq::neg(&mut self.row_mut(row)[1..]);
            self.variable_mut(id).negated = true;
        }
        self.variable_mut(id).is_nonneg = true;
        self.pivot_to_col(id, tick)?;
        self.variable_mut(id).is_nonneg = false;
        self.kill_col(self.variable(id).pos());
        Ok(())
    }

    pub(crate) fn insert_div(
        &mut self,
        pos: usize,
        div: &[Int],
        tick: &mut Tick<'_>,
    ) -> IslResult<()> {
        let data = self
            .bmap
            .as_ref()
            .ok_or_else(|| invariant("division insertion requires a tracked relation"))?;
        let start = self.var.len() - data.div.rows();
        if div.len() != 2 + self.var.len() || !(start..=self.var.len()).contains(&pos) {
            return Err(IslError::Invalid(
                "invalid tableau division position or width".into(),
            ));
        }
        let nonneg = self.big_m
            || (div[1] >= 0
                && div[2..]
                    .iter()
                    .zip(&self.var)
                    .all(|(value, var)| value.is_zero() || (*value > 0 && var.is_nonneg)));
        self.insert_var(pos);
        self.var[pos].is_nonneg = nonneg;
        let data = self.bmap.as_mut().expect("tracked relation");
        let local = pos - start;
        let last = data.alloc_div();
        data.move_columns(1 + pos, start + last + 1, 1);
        for i in (local..last).rev() {
            data.div.swap_rows(i, i + 1);
        }
        let mut line = div.to_vec();
        line.insert(2 + pos, Int::zero());
        data.div.row_mut(local).clone_from_slice(&line);
        self.n_div += 1;
        if let Some(samples) = &mut self.samples {
            let insertion = 1 + pos;
            samples.resize(samples.rows(), samples.columns() + 1);
            for i in 0..self.n_sample {
                samples.row_mut(i)[insertion..].rotate_right(1);
            }
        }
        self.push(TabUndo::BmapDiv(signed_index(pos)));
        let data = self.bmap.as_ref().expect("tracked relation");
        let lower = simplify::div_constraint(data, local, -1);
        let upper = simplify::div_constraint(data, local, 1);
        self.add_ineq(&lower, tick)?;
        self.add_ineq(&upper, tick)
    }

    pub(crate) fn add_div(&mut self, div: &[Int], tick: &mut Tick<'_>) -> IslResult<()> {
        self.insert_div(self.var.len(), div, tick)
    }

    pub(crate) fn from_recession_cone(
        data: &BasicRelationData,
        parametric: bool,
        tick: &mut Tick<'_>,
    ) -> IslResult<Self> {
        let offset = if parametric {
            data.layout().parameters
        } else {
            0
        };
        let mut tab = Self::alloc(
            data.eq.rows() + data.ineq.rows(),
            data.layout().variable_width() - offset,
            false,
        );
        tab.rational = data.flags.get().contains(F::RATIONAL);
        tab.cone = true;
        for i in 0..data.eq.rows() {
            tick()?;
            let mut row = data.eq.row(i)[offset..].to_vec();
            row[0] = Int::zero();
            if offset == 0 {
                tab.add_eq(&row, tick)?;
            } else {
                tab.tab_add_eq(&row, tick)?;
            }
        }
        for i in 0..data.ineq.rows() {
            tick()?;
            let mut row = data.ineq.row(i)[offset..].to_vec();
            row[0] = Int::zero();
            let id = tab.add_row(&row);
            tab.variable_mut(id).is_nonneg = true;
        }
        Ok(tab)
    }

    pub(crate) fn cone_is_bounded(&mut self, tick: &mut Tick<'_>) -> IslResult<bool> {
        if self.empty {
            return Ok(true);
        }
        while self.n_dead < self.col_var.len() {
            let Some(id) = self.row_var[self.n_redundant..]
                .iter()
                .copied()
                .find(|&id| self.variable(id).is_nonneg)
            else {
                return Ok(false);
            };
            if self.sign_of_max(id, tick)? != 0 {
                return Ok(false);
            }
            self.close_row(id, false)?;
        }
        Ok(true)
    }

    pub(crate) fn init_samples(&mut self) {
        self.n_sample = 0;
        self.n_outside = 0;
        self.sample_index.clear();
        self.samples = Some(RawMat::zero(1, 1 + self.var.len()));
    }

    pub(crate) fn add_sample(&mut self, sample: &[Int]) {
        let samples = self
            .samples
            .as_mut()
            .expect("initialize tableau samples first");
        assert_eq!(sample.len(), samples.columns());
        if self.n_sample == samples.rows() {
            samples.resize(samples.rows().max(1) * 2, samples.columns());
        }
        samples.row_mut(self.n_sample).clone_from_slice(sample);
        self.sample_index.push(self.n_sample);
        self.n_sample += 1;
    }

    pub(crate) fn drop_sample(&mut self, pos: usize) {
        self.sample_index.swap(pos, self.n_outside);
        self.samples
            .as_mut()
            .expect("initialized samples")
            .swap_rows(pos, self.n_outside);
        self.n_outside += 1;
        self.push(TabUndo::DropSample);
    }

    pub(crate) fn save_samples(&mut self) {
        self.push(TabUndo::SavedSamples(self.n_sample));
    }

    pub(crate) fn select_facet(&mut self, con: usize, tick: &mut Tick<'_>) -> IslResult<()> {
        self.cut_to_hyperplane(Self::constraint_id(con), tick)
    }

    fn shift(&mut self, id: i32, shift: &Int) {
        let var = self.variable(id);
        if var.is_row {
            let (denom, num) = self.row_mut(var.pos()).split_at_mut(1);
            num[0].addmul(&denom[0], shift);
        } else {
            let col = self.off() + var.pos();
            for i in 0..self.row_var.len() {
                let (constant, coeff) = self.row_mut(i).split_at_mut(col);
                constant[1].submul(&coeff[0], shift);
            }
        }
    }

    pub(crate) fn shift_var(
        &mut self,
        pos: usize,
        shift: &Int,
        tick: &mut Tick<'_>,
    ) -> IslResult<()> {
        let id = signed_index(pos);
        let direction = -sign(shift);
        if direction == 0 {
            return Ok(());
        }
        if !self.variable(id).is_row && !self.manifestly_unbounded(id, direction) {
            self.pivot_to_row(id, direction, tick)?;
        }
        self.shift(id, shift);
        Ok(())
    }

    pub(crate) fn relax(&mut self, con: usize, tick: &mut Tick<'_>) -> IslResult<()> {
        let id = Self::constraint_id(con);
        let var = self.variable(id);
        if var.index < 0 || var.is_zero || var.is_redundant {
            return Err(IslError::Invalid(
                "cannot relax an inactive constraint".into(),
            ));
        }
        for direction in [1, -1] {
            if !self.variable(id).is_row && !self.manifestly_unbounded(id, direction) {
                self.pivot_to_row(id, direction, tick)?;
            }
        }
        self.shift(id, &Int::one());
        if self.variable(id).is_row && self.restore_row(id, tick)? < 0 {
            return Err(invariant("relaxed row is infeasible"));
        }
        self.push(TabUndo::Relax(id));
        Ok(())
    }

    pub(crate) fn unrestrict(&mut self, con: usize) {
        let id = Self::constraint_id(con);
        if self.variable(id).is_nonneg {
            self.variable_mut(id).is_nonneg = false;
            self.push(TabUndo::Unrestrict(id));
        }
    }

    fn update_constraint_index(&mut self, con: usize) {
        let var = self.con[con];
        if var.index >= 0 {
            let indices = if var.is_row {
                &mut self.row_var
            } else {
                &mut self.col_var
            };
            indices[var.pos()] = Self::constraint_id(con);
        }
    }

    pub(crate) fn swap_constraints(&mut self, a: usize, b: usize) {
        self.con.swap(a, b);
        self.update_constraint_index(a);
        self.update_constraint_index(b);
    }

    fn rotate_constraints(&mut self, first: usize, count: usize, right: bool) {
        if count <= 1 {
            return;
        }
        let range = first..first + count;
        if right {
            self.con[range.clone()].rotate_right(1);
        } else {
            self.con[range.clone()].rotate_left(1);
        }
        for i in range {
            self.update_constraint_index(i);
        }
    }

    fn drop_dependent_equalities(&mut self, count: usize) {
        let end = self.n_eq;
        self.n_eq -= count;
        // Zero rows and columns can still have slots in a preserved tableau.
        for i in self.n_eq..end {
            let var = self.con[i];
            if var.index < 0 {
                continue;
            }
            let mut pos = var.pos();
            if var.is_row {
                if pos < self.n_redundant {
                    self.n_redundant -= 1;
                    self.swap_rows(pos, self.n_redundant);
                    pos = self.n_redundant;
                }
                self.swap_rows(pos, self.row_var.len() - 1);
                self.row_var.pop();
                if let Some(signs) = &mut self.row_sign {
                    signs.pop();
                }
            } else {
                debug_assert!(var.is_zero && pos < self.n_dead);
                self.n_dead -= 1;
                self.swap_cols(pos, self.n_dead);
                self.swap_cols(self.n_dead, self.col_var.len() - 1);
                self.col_var.pop();
            }
        }
        self.con.drain(self.n_eq..end);
        for i in self.n_eq..self.con.len() {
            self.update_constraint_index(i);
        }
    }

    pub(crate) fn make_equalities_explicit(
        &mut self,
        data: &mut BasicRelationData,
        need_shared_gauss: bool,
        tick: &mut Tick<'_>,
    ) -> IslResult<()> {
        if self.empty {
            return Ok(());
        }
        let old = self.n_eq;
        for i in (0..data.ineq.rows()).rev() {
            if !self.is_equality(self.n_eq + i) {
                continue;
            }
            data.inequality_to_equality(i);
            if let Some(data) = &mut self.bmap {
                data.inequality_to_equality(i);
            }
            let first = self.n_eq + i + 1;
            self.rotate_constraints(0, first, true);
            self.rotate_constraints(first, data.ineq.rows() - i, true);
            self.n_eq += 1;
            self.push(TabUndo::IneqToEq(i));
        }
        if need_shared_gauss && !self.need_undo && self.n_eq != old {
            let mut swaps = Vec::new();
            let mut dropped = 0;
            simplify::gauss5(
                data,
                None,
                Some(&mut |a, b| {
                    swaps.push((a, b));
                    Ok(())
                }),
                Some(&mut |n| {
                    dropped = n;
                    Ok(())
                }),
                tick,
            )?;
            for (a, b) in swaps {
                self.swap_constraints(a, b);
            }
            if dropped == self.n_eq {
                self.mark_empty();
            } else {
                self.drop_dependent_equalities(dropped);
            }
            if self.bmap.is_some() {
                self.bmap = Some(data.clone());
            }
        }
        Ok(())
    }

    fn rounded_sample(&self, id: i32, direction: i32) -> Int {
        let var = self.variable(id);
        if !var.is_row {
            return Int::zero();
        }
        let row = self.row(var.pos());
        if direction > 0 {
            row[1].div_ceil(&row[0])
        } else {
            row[1].div_floor(&row[0])
        }
    }

    fn var_reaches(
        &mut self,
        id: i32,
        direction: i32,
        target: &Int,
        tick: &mut Tick<'_>,
    ) -> IslResult<bool> {
        if self.manifestly_unbounded(id, direction) {
            return Ok(true);
        }
        self.pivot_to_row(id, direction, tick)?;
        loop {
            let row = self.variable(id).pos();
            let line = self.row(row);
            if (self.big_m && !line[2].is_zero())
                || direction * (line[1].cmp(&(&line[0] * target)) as i32) >= 0
            {
                return Ok(true);
            }
            let Some((r, c)) = self.find_pivot(id, Some(row), direction) else {
                return Ok(false);
            };
            if r == row {
                return Ok(true);
            }
            self.pivot(r, c, tick)?;
        }
    }

    pub(crate) fn is_constant(
        &mut self,
        pos: usize,
        tick: &mut Tick<'_>,
    ) -> IslResult<Option<Int>> {
        if self.rational {
            return Ok(None);
        }
        let var = self.var[pos];
        if var.is_zero {
            return Ok(Some(Int::zero()));
        }
        if var.is_row {
            let row = self.row(var.pos());
            if self.big_m && !row[2].is_zero() {
                return Ok(None);
            }
            if !seq::any_non_zero(&row[self.off() + self.n_dead..]) {
                return Ok(Some(row[1].div_exact(&row[0])));
            }
        }
        let id = signed_index(pos);
        if self.var_reaches(id, -1, &(&self.rounded_sample(id, -1) - &Int::one()), tick)? {
            return Ok(None);
        }
        let value = self.rounded_sample(id, 1);
        if self.var_reaches(id, 1, &(&value + &Int::one()), tick)? {
            return Ok(None);
        }
        if self.rounded_sample(id, -1) != value {
            self.mark_empty();
            return Ok(None);
        }
        let mut eq = vec![Int::zero(); 1 + self.var.len()];
        eq[0] = value.clone();
        eq[1 + pos] = Int::from(-1);
        self.tab_add_eq(&eq, tick)?;
        Ok(Some(value))
    }

    pub(crate) fn detect_constants(&mut self, tick: &mut Tick<'_>) -> IslResult<()> {
        for i in 0..self.var.len() {
            self.is_constant(i, tick)?;
        }
        Ok(())
    }

    fn at_least_zero(&mut self, id: i32, tick: &mut Tick<'_>) -> IslResult<bool> {
        loop {
            let row = self.variable(id).pos();
            if self.row(row)[1] >= 0 {
                return Ok(true);
            }
            let Some((r, c)) = self.find_pivot(id, Some(row), 1) else {
                return Ok(false);
            };
            if r == row {
                return Ok(true);
            }
            self.pivot(r, c, tick)?;
        }
    }

    pub(crate) fn ineq_type(&mut self, ineq: &[Int], tick: &mut Tick<'_>) -> IslResult<IneqType> {
        let snap = self.snap();
        let id = self.add_row(ineq);
        let row = self.variable(id).pos();
        let line = self.row(row);
        let result = if self.row_is_redundant(row) {
            IneqType::Redundant
        } else if line[1] < 0 && (self.rational || line[1].cmp_abs(&line[0]) != Ordering::Less) {
            if self.at_least_zero(id, tick)? {
                IneqType::Cut
            } else {
                self.separation_type(row)
            }
        } else if self.con_is_redundant(id, tick)? {
            IneqType::Redundant
        } else {
            IneqType::Cut
        };
        self.rollback(snap, tick)?;
        Ok(result)
    }

    fn separation_type(&self, row: usize) -> IneqType {
        let line = self.row(row);
        if self.rational || line[0] != 1 {
            return IneqType::Separate;
        }
        let cols = &line[self.off() + self.n_dead..];
        match seq::first_non_zero(cols) {
            None if line[1] == -1 => IneqType::AdjacentEquality,
            Some(i) if cols[i] == line[1] && !seq::any_non_zero(&cols[i + 1..]) => {
                IneqType::AdjacentInequality
            }
            _ => IneqType::Separate,
        }
    }

    pub(crate) fn product(&self, other: &Self) -> Self {
        assert_eq!(
            (self.big_m, self.rational, self.cone),
            (other.big_m, other.rational, other.cone)
        );
        assert!(self.row_sign.is_none() && other.row_sign.is_none());
        assert_eq!(self.n_param + other.n_param + self.n_div + other.n_div, 0);
        let mut product = Self::alloc(self.row_var.len() + other.row_var.len(), 0, self.big_m);
        let off = self.off();
        product.mat.resize(
            product.mat.rows(),
            off + self.col_var.len() + other.col_var.len(),
        );
        product.var.extend_from_slice(&self.var);
        product.var.extend_from_slice(&other.var);
        product.con.extend_from_slice(&self.con);
        product.con.extend_from_slice(&other.con);
        let right_id = |id| {
            if id >= 0 {
                id + signed_index(self.var.len())
            } else {
                id - signed_index(self.con.len())
            }
        };
        product.col_var.extend(&self.col_var[..self.n_dead]);
        product
            .col_var
            .extend(other.col_var[..other.n_dead].iter().copied().map(right_id));
        product.col_var.extend(&self.col_var[self.n_dead..]);
        product
            .col_var
            .extend(other.col_var[other.n_dead..].iter().copied().map(right_id));
        for i in 0..product.col_var.len() {
            product.variable_mut(product.col_var[i]).index = signed_index(i);
        }
        for (tab, start, end, right) in [
            (self, 0, self.n_redundant, false),
            (other, 0, other.n_redundant, true),
            (self, self.n_redundant, self.row_var.len(), false),
            (other, other.n_redundant, other.row_var.len(), true),
        ] {
            for i in start..end {
                let j = product.row_var.len();
                let id = if right {
                    right_id(tab.row_var[i])
                } else {
                    tab.row_var[i]
                };
                product.row_var.push(id);
                product.variable_mut(id).index = signed_index(j);
                let row = product.mat.row_mut(j);
                let src = tab.row(i);
                row[..off].clone_from_slice(&src[..off]);
                let dead = off + if right { self.n_dead } else { 0 };
                row[dead..dead + tab.n_dead].clone_from_slice(&src[off..off + tab.n_dead]);
                let live = off
                    + if right {
                        self.col_var.len() + other.n_dead
                    } else {
                        self.n_dead + other.n_dead
                    };
                row[live..live + tab.col_var.len() - tab.n_dead]
                    .clone_from_slice(&src[off + tab.n_dead..]);
            }
        }
        product.n_dead = self.n_dead + other.n_dead;
        product.n_redundant = self.n_redundant + other.n_redundant;
        product.rational = self.rational;
        product.empty = self.empty || other.empty;
        product.strict_redundant = self.strict_redundant || other.strict_redundant;
        product.cone = self.cone;
        product
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum IneqType {
    Redundant,
    Separate,
    Cut,
    AdjacentEquality,
    AdjacentInequality,
}

pub(crate) fn remove_redundancies(
    data: &mut BasicRelationData,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    simplify::gauss(data, &mut *tick)?;
    if simplify::plain_is_empty(data)
        || data.flags.get().contains(F::NO_REDUNDANT)
        || data.ineq.rows() <= 1
    {
        return Ok(());
    }
    simplify::sort_constraints(data);
    let mut tab = Tab::from_basic_map(data, false, tick)?;
    tab.preserve = true;
    tab.detect_implicit_equalities(tick)?;
    tab.restore_redundant(tick)?;
    tab.preserve = false;
    tab.detect_redundant(tick)?;
    tab.update_basic_map(data, tick)?;
    data.set_flags(F::NO_IMPLICIT | F::NO_REDUNDANT);
    Ok(())
}

pub(crate) fn implicit_equalities(
    data: &mut BasicRelationData,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    simplify::gauss(data, &mut *tick)?;
    if simplify::plain_is_empty(data)
        || data.flags.get().contains(F::NO_IMPLICIT)
        || data.ineq.rows() <= 1
    {
        return Ok(());
    }
    let mut tab = Tab::from_basic_map(data, false, tick)?;
    tab.detect_implicit_equalities(tick)?;
    tab.update_basic_map(data, tick)?;
    simplify::gauss(data, tick)?;
    data.set_flags(F::NO_IMPLICIT);
    Ok(())
}

pub(crate) fn recession_cone(data: &mut BasicRelationData, tick: &mut Tick<'_>) -> IslResult<()> {
    if simplify::plain_is_empty(data) {
        return Ok(());
    }
    if data.div.rows() != 0 {
        return Err(IslError::Invalid(
            "recession cone requires no local divisions".into(),
        ));
    }
    for rows in [&mut data.eq, &mut data.ineq] {
        for i in 0..rows.rows() {
            rows.row_mut(i)[0] = Int::zero();
        }
    }
    data.clear_flags(F::NO_IMPLICIT | F::SORTED | F::NO_REDUNDANT);
    *data.sample.get_mut() = None;
    implicit_equalities(data, tick)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Context;
    use crate::storage::{DenseRows, RowLayout};

    fn ints(values: &[i64]) -> Vec<Int> {
        values.iter().copied().map(Int::from).collect()
    }

    fn interval() -> BasicRelationData {
        let layout = RowLayout::for_set(0, 1, 0);
        let mut data = BasicRelationData::new(layout, DenseRows::empty(3));
        data.ineq.push(ints(&[0, 1]));
        data.ineq.push(ints(&[0, -1]));
        data
    }

    #[test]
    fn every_pivot_checks_quota_and_cancellation_before_mutation() {
        let ctx = Context::new();
        let mut tab = Tab::alloc(2, 2, false);
        tab.add_row(&ints(&[1, 1, 0]));
        tab.add_row(&ints(&[2, 0, 1]));
        let result = ctx.with_max_operations(1, |ctx| {
            let tick = &mut || ctx.check_tick();
            tab.pivot(0, 0, tick)?;
            tab.pivot(1, 1, tick)
        });
        assert_eq!(result, Err(IslError::QuotaExceeded { max_operations: 1 }));
        assert_eq!(tab.col_var, [-1, 1]);
        assert_eq!(tab.row(1), ints(&[1, 2, 0, 1]));
        let token = ctx.cancel_token();
        token.cancel();
        assert_eq!(
            tab.pivot(1, 1, &mut || ctx.check_tick()),
            Err(IslError::Aborted)
        );
        assert_eq!(tab.col_var, [-1, 1]);
    }

    #[test]
    fn rollback_restores_basis_dead_columns_redundant_rows_and_tracking() {
        let original = interval();
        let tick = &mut || Ok(());
        let mut tab = Tab::from_basic_map(&original, true, tick).unwrap();
        let basis = tab.col_var.clone();
        let snap = tab.snap();
        tab.save_basis();
        tab.detect_implicit_equalities(tick).unwrap();
        assert!(tab.n_dead > 0);
        assert!(tab.n_redundant > 0);
        let mut promoted = original.clone();
        tab.make_equalities_explicit(&mut promoted, false, tick)
            .unwrap();
        assert!(promoted.eq.rows() > 0);
        assert_eq!(tab.bmap.as_ref().unwrap().eq, promoted.eq);
        tab.add_ineq(&ints(&[1, 0]), tick).unwrap();
        tab.rollback(snap, tick).unwrap();
        assert!(!tab.in_undo);
        assert_eq!(tab.col_var, basis);
        assert_eq!((tab.n_eq, tab.n_dead, tab.n_redundant), (0, 0, 0));
        let restored = tab.bmap.as_ref().unwrap();
        assert_eq!(restored.eq, original.eq);
        assert_eq!(restored.ineq, original.ineq);
        assert_eq!(restored.div, original.div);
    }

    #[test]
    fn rollback_resets_undo_mode_when_a_pivot_fails() {
        let mut tab = Tab::alloc(1, 1, false);
        tab.add_row(&ints(&[0, 1]));
        let snap = tab.snap();
        tab.save_basis();
        tab.pivot(0, 0, &mut || Ok(())).unwrap();
        let result = tab.rollback(snap, &mut || Err(IslError::Aborted));
        assert_eq!(result, Err(IslError::Aborted));
        assert!(!tab.in_undo);
    }

    #[test]
    fn rational_minimum_keeps_the_optimal_sample_and_dual() {
        let tick = &mut || Ok(());
        let mut tab = Tab::alloc(2, 1, false);
        tab.mark_rational();
        tab.add_ineq(&ints(&[-1, 2]), tick).unwrap();
        tab.add_ineq(&ints(&[3, -2]), tick).unwrap();
        let value = tab
            .min(&ints(&[0, -1]), &Int::one(), true, true, tick)
            .unwrap();
        let TabLpResult::Optimal {
            numerator,
            denominator,
        } = value
        else {
            panic!("expected optimum")
        };
        assert_eq!((numerator, denominator), (Int::from(-3), Int::from(2)));
        assert_eq!(tab.get_sample_value(), ints(&[2, 3]));
        assert_eq!(tab.dual.as_deref(), Some(ints(&[2, 0, 1, 0]).as_slice()));
    }

    #[test]
    fn products_keep_each_tableau_basis_and_sample() {
        let tick = &mut || Ok(());
        let mut left = Tab::alloc(2, 1, false);
        let mut right = Tab::alloc(2, 1, false);
        left.add_ineq(&ints(&[-2, 1]), tick).unwrap();
        right.add_ineq(&ints(&[-3, 2]), tick).unwrap();
        let mut product = left.product(&right);
        assert_eq!(product.get_sample_value(), ints(&[2, 4, 3]));
        let optimum = product
            .min(&ints(&[0, 1, 1]), &Int::one(), false, true, tick)
            .unwrap();
        let TabLpResult::Optimal {
            numerator,
            denominator,
        } = optimum
        else {
            panic!("expected optimum")
        };
        assert_eq!((numerator, denominator), (Int::from(7), Int::from(2)));
    }

    #[test]
    fn tracked_division_and_samples_are_removed_on_rollback() {
        let tick = &mut || Ok(());
        let mut tab = Tab::from_basic_map(&interval(), true, tick).unwrap();
        tab.init_samples();
        tab.add_sample(&ints(&[1, 0]));
        let snap = tab.snap();
        tab.save_samples();
        tab.add_div(&ints(&[2, 0, 1]), tick).unwrap();
        tab.add_sample(&ints(&[1, 0, 0]));
        tab.drop_sample(0);
        tab.rollback(snap, tick).unwrap();
        assert_eq!((tab.n_sample, tab.n_outside), (1, 0));
        assert_eq!(tab.samples.as_ref().unwrap().row(0), ints(&[1, 0]));
        assert_eq!(tab.bmap.as_ref().unwrap().div.rows(), 0);
        assert_eq!(tab.var.len(), 1);
    }

    #[test]
    fn shared_gauss_removes_preserved_dependent_rows() {
        let mut data = interval();
        let tick = &mut || Ok(());
        let mut tab = Tab::from_basic_map(&data, true, tick).unwrap();
        tab.detect_implicit_equalities(tick).unwrap();
        tab.make_equalities_explicit(&mut data, true, tick).unwrap();
        assert_eq!((tab.n_eq, tab.con.len(), tab.row_var.len()), (1, 1, 1));
        assert_eq!(tab.bmap.as_ref().unwrap().eq, data.eq);
        let result = tab
            .min(&ints(&[1, 2]), &Int::one(), false, true, tick)
            .unwrap();
        let TabLpResult::Optimal {
            numerator,
            denominator,
        } = result
        else {
            panic!("expected optimum")
        };
        assert_eq!((numerator, denominator), (Int::one(), Int::one()));
    }

    #[test]
    fn inequality_type_distinguishes_adjacent_inequalities_from_cuts() {
        let mut tab = Tab::alloc(1, 1, false);
        let tick = &mut || Ok(());
        tab.add_ineq(&ints(&[0, 1]), tick).unwrap();
        assert_eq!(
            tab.ineq_type(&ints(&[-1, -1]), tick).unwrap(),
            IneqType::AdjacentInequality
        );
        assert_eq!(tab.ineq_type(&ints(&[-1, 1]), tick).unwrap(), IneqType::Cut);
        assert_eq!(
            tab.ineq_type(&ints(&[1, 1]), tick).unwrap(),
            IneqType::Redundant
        );
    }
}
