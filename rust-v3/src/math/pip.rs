/*
 * Copyright 2008-2009 Katholieke Universiteit Leuven
 * Copyright 2010-2011 INRIA Saclay
 * Copyright 2012-2014 Ecole Normale Superieure
 * Copyright 2014 INRIA Rocquencourt
 * Copyright 2016 INRIA Paris
 * Copyright 2016-2017 Sven Verdoolaege
 * Copyright 2018-2019,2021-2023 Cerebras Systems
 *
 * Use of this software is governed by the MIT license.
 *
 * Based on the isl algorithms by Sven Verdoolaege.
 */

use super::{
    Tick, sample, seq, simplify,
    subtract::{aligned_maps, empty_map, operation, oppose},
    tab::{Tab, TabRowSign},
};
use crate::aff::{expression_domain_space, multi_result_dim};
use crate::int::Int;
use crate::local_space::layout_for_space;
use crate::relation::{BasicMapFlags as F, BasicRelationData, RelationCore, algebra};
use crate::storage::{DenseRows, IntVec, RowLayout};
use crate::{
    Aff, BasicMap, BasicSet, Context, IslError, IslResult, LocalSpace, Map, MapDim, MapSpace,
    MultiAff, PipContext, PwAff, PwMultiAff, Set, SetSpace, Space, SpaceDim, SpaceTuple, Val,
};
use core::cmp::Ordering;

fn is_parameter(tab: &Tab, id: i32) -> bool {
    usize::try_from(id).is_ok_and(|i| i < tab.n_param || i >= tab.var.len() - tab.n_div)
}

/// Return the finite part of a sample row, expressed in context coordinates.
fn parameter_line(tab: &Tab, row: usize, tick: &mut Tick<'_>) -> IslResult<Vec<Int>> {
    let mut line = Vec::with_capacity(1 + tab.n_param + tab.n_div);
    line.push(tab.row(row)[1].clone());
    for i in (0..tab.n_param).chain(tab.var.len() - tab.n_div..tab.var.len()) {
        tick()?;
        let var = tab.var[i];
        line.push(if var.is_row || var.pos() < tab.n_dead {
            Int::zero()
        } else {
            tab.row(row)[tab.off() + var.pos()].clone()
        });
    }
    Ok(line)
}

/// Compare the change in each optimized variable per unit increase in the
/// violated row. Both pivot coefficients are positive.
fn lex_column_cmp(
    tab: &Tab,
    row: usize,
    a: usize,
    b: usize,
    tick: &mut Tick<'_>,
) -> IslResult<Ordering> {
    let off = tab.off();
    for var in &tab.var[tab.n_param..tab.var.len() - tab.n_div] {
        tick()?;
        let pos = var.pos();
        let order = if var.is_row {
            if pos == row {
                continue;
            }
            (&tab.row(pos)[off + a] * &tab.row(row)[off + b])
                .cmp(&(&tab.row(pos)[off + b] * &tab.row(row)[off + a]))
        } else {
            (pos == a).cmp(&(pos == b))
        };
        if order != Ordering::Equal {
            return Ok(order);
        }
    }
    Ok(Ordering::Equal)
}

fn pivot_column(tab: &Tab, row: usize, tick: &mut Tick<'_>) -> IslResult<Option<usize>> {
    let mut best = None;
    for col in tab.n_dead..tab.col_var.len() {
        tick()?;
        if is_parameter(tab, tab.col_var[col]) || tab.row(row)[tab.off() + col] <= 0 {
            continue;
        }
        if let Some(previous) = best
            && lex_column_cmp(tab, row, col, previous, tick)? != Ordering::Less
        {
            continue;
        }
        best = Some(col);
    }
    Ok(best)
}

type Conflict<'a> = dyn FnMut(usize) -> IslResult<()> + 'a;

fn report_conflict(
    tab: &Tab,
    row: usize,
    callback: &mut Conflict<'_>,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    let id = tab.row_var[row];
    if id < 0 {
        callback(usize::try_from(!id).expect("constraint index"))?;
    }
    for col in tab.n_dead..tab.col_var.len() {
        tick()?;
        let id = tab.col_var[col];
        if id < 0 && tab.row(row)[tab.off() + col] < 0 {
            callback(usize::try_from(!id).expect("constraint index"))?;
        }
    }
    Ok(())
}

fn pivot_negative(tab: &mut Tab, row: usize, tick: &mut Tick<'_>) -> IslResult<()> {
    pivot_negative_reporting(tab, row, &mut None, tick)
}

fn pivot_negative_reporting(
    tab: &mut Tab,
    row: usize,
    conflict: &mut Option<&mut Conflict<'_>>,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    tick()?;
    if let Some(col) = pivot_column(tab, row, tick)? {
        set_row_sign(tab, row, TabRowSign::Neg);
        tab.pivot(row, col, tick)?;
    } else {
        if let Some(callback) = conflict {
            report_conflict(tab, row, *callback, tick)?;
        }
        tab.mark_empty();
    }
    Ok(())
}

fn set_row_sign(tab: &mut Tab, row: usize, sign: TabRowSign) {
    if let Some(signs) = &mut tab.row_sign {
        signs[row] = sign;
    }
}

fn obvious_sign(tab: &Tab, row: usize, tick: &mut Tick<'_>) -> IslResult<Option<bool>> {
    let values = tab.row(row);
    if tab.off() == 3 && !values[2].is_zero() {
        return Ok(Some(values[2] >= 0));
    }
    let positive = values[1] >= 0;
    for variable in (0..tab.n_param).chain(tab.var.len() - tab.n_div..tab.var.len()) {
        tick()?;
        let var = tab.var[variable];
        if var.is_row || var.pos() < tab.n_dead {
            continue;
        }
        let value = &values[tab.off() + var.pos()];
        if !value.is_zero() && (!var.is_nonneg || (*value >= 0) != positive) {
            return Ok(None);
        }
    }
    Ok(Some(positive))
}

fn restore_lexmin(tab: &mut Tab, tick: &mut Tick<'_>) -> IslResult<()> {
    restore_lexmin_reporting(tab, &mut None, tick)
}

fn restore_lexmin_reporting(
    tab: &mut Tab,
    conflict: &mut Option<&mut Conflict<'_>>,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    while !tab.empty {
        tick()?;
        let mut violated = None;
        for row in tab.n_redundant..tab.row_var.len() {
            tick()?;
            if tab.variable(tab.row_var[row]).is_nonneg
                && (tab
                    .row_sign
                    .as_ref()
                    .is_some_and(|signs| signs[row] == TabRowSign::Neg)
                    || obvious_sign(tab, row, tick)? == Some(false))
            {
                if violated.is_none() {
                    violated = Some(row);
                }
                if tab.off() == 3 && tab.row(row)[2] < 0 {
                    violated = Some(row);
                    break;
                }
            }
        }
        let Some(row) = violated else { break };
        pivot_negative_reporting(tab, row, conflict, tick)?;
    }
    Ok(())
}

fn add_lexmin_ineq(tab: &mut Tab, line: &[Int], tick: &mut Tick<'_>) -> IslResult<()> {
    add_lexmin_ineq_reporting(tab, line, &mut None, tick)
}

fn add_lexmin_ineq_reporting(
    tab: &mut Tab,
    line: &[Int],
    conflict: &mut Option<&mut Conflict<'_>>,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    tick()?;
    let id = tab.add_row(line);
    tab.con.last_mut().expect("new constraint").is_nonneg = true;
    let row = tab.variable(id).pos();
    if tab.row_is_redundant(row) {
        tab.mark_redundant(row);
    } else {
        restore_lexmin_reporting(tab, conflict, tick)?;
        let var = tab.variable(id);
        if !tab.empty
            && !var.is_redundant
            && var.is_row
            && var.index >= 0
            && tab.row_is_redundant(var.pos())
        {
            tab.mark_redundant(var.pos());
        }
    }
    Ok(())
}

fn add_lexmin_eq(tab: &mut Tab, line: &[Int], tick: &mut Tick<'_>) -> IslResult<()> {
    tick()?;
    let id = tab.add_row(line);
    let row = tab.variable(id).pos();
    for var in tab.var[tab.n_param..tab.var.len() - tab.n_div].iter().rev() {
        tick()?;
        if !var.is_row && var.pos() >= tab.n_dead && !tab.row(row)[tab.off() + var.pos()].is_zero()
        {
            let col = var.pos();
            tab.pivot(row, col, tick)?;
            tab.kill_col(col);
            tab.n_eq += 1;
            return Ok(());
        }
    }
    let mut unit_parameter = None;
    for col in tab.n_dead..tab.col_var.len() {
        tick()?;
        let coefficient = &tab.row(row)[tab.off() + col];
        if coefficient.is_zero() {
            continue;
        }
        if !is_parameter(tab, tab.col_var[col]) {
            unit_parameter = None;
            break;
        }
        if unit_parameter.is_none() && coefficient.abs() == 1 {
            unit_parameter = Some(col);
        }
    }
    if let Some(col) = unit_parameter {
        tab.pivot(row, col, tick)?;
        tab.kill_col(col);
        tab.n_eq += 1;
        return Ok(());
    }
    // The context will test both halves of a parameter equality without a unit pivot.
    tab.con.last_mut().expect("new constraint").is_nonneg = true;
    let negative: Vec<_> = line.iter().map(core::ops::Neg::neg).collect();
    tab.add_row(&negative);
    tab.con.last_mut().expect("new constraint").is_nonneg = true;
    Ok(())
}

fn tab_for_lexmin(
    data: &BasicRelationData,
    parameters: usize,
    divisions: usize,
    big_m: bool,
    maximize: bool,
    tick: &mut Tick<'_>,
) -> IslResult<Tab> {
    tick()?;
    let vars = data.layout().variable_width();
    let mut tab = Tab::alloc(2 * data.eq.rows() + data.ineq.rows(), vars, big_m);
    tab.n_param = parameters;
    tab.n_div = divisions;
    if parameters + divisions != 0 {
        tab.row_sign = Some(Vec::with_capacity(2 * data.eq.rows() + data.ineq.rows()));
    }
    tab.rational = data.flags.get().contains(F::RATIONAL);
    if simplify::plain_is_empty(data) {
        tab.mark_empty();
        return Ok(tab);
    }
    for var in &mut tab.var[parameters..vars - divisions] {
        tick()?;
        var.is_nonneg = true;
        var.frozen = true;
    }
    for (rows, equality) in [(&data.eq, true), (&data.ineq, false)] {
        for i in 0..rows.rows() {
            tick()?;
            let mut line = rows.row(i).to_vec();
            if maximize {
                seq::neg(&mut line[1 + parameters..1 + vars - divisions]);
            }
            if equality {
                add_lexmin_eq(&mut tab, &line, tick)?;
            } else {
                add_lexmin_ineq(&mut tab, &line, tick)?;
            }
            if tab.empty {
                return Ok(tab);
            }
        }
        restore_lexmin(&mut tab, tick)?;
    }
    Ok(tab)
}

#[derive(Clone, Copy)]
struct FractionalRow {
    row: usize,
    integer_parameters: bool,
    integer_variables: bool,
}

fn fractional_rows(tab: &Tab, tick: &mut Tick<'_>) -> IslResult<Vec<FractionalRow>> {
    let mut fractional = Vec::new();
    for var in &tab.var[tab.n_param..tab.var.len() - tab.n_div] {
        tick()?;
        if !var.is_row {
            continue;
        }
        let row = var.pos();
        let divisor = &tab.row(row)[0];
        if *divisor == 1 {
            continue;
        }
        let line = parameter_line(tab, row, tick)?;
        let integer_parameters = line[1..].iter().all(|v| v.is_divisible_by(divisor));
        if integer_parameters && line[0].is_divisible_by(divisor) {
            continue;
        }
        let mut integer_variables = true;
        for col in tab.n_dead..tab.col_var.len() {
            tick()?;
            if !is_parameter(tab, tab.col_var[col])
                && !tab.row(row)[tab.off() + col].is_divisible_by(divisor)
            {
                integer_variables = false;
                break;
            }
        }
        fractional.push(FractionalRow {
            row,
            integer_parameters,
            integer_variables,
        });
    }
    Ok(fractional)
}

fn add_cut(
    tab: &mut Tab,
    row: usize,
    division: Option<usize>,
    tick: &mut Tick<'_>,
) -> IslResult<usize> {
    tick()?;
    let off = tab.off();
    let source = tab.row(row);
    let denom = source[0].clone();
    let mut cut = vec![Int::zero(); off + tab.col_var.len()];
    cut[0] = denom.clone();
    cut[1] = -(-&source[1]).mod_floor(&denom);
    for col in tab.n_dead..tab.col_var.len() {
        tick()?;
        let value = &source[off + col];
        cut[off + col] = if is_parameter(tab, tab.col_var[col]) {
            -(-value).mod_floor(&denom)
        } else {
            value.mod_floor(&denom)
        };
    }
    if let Some(div) = division {
        let var = tab.var[tab.var.len() - tab.n_div + div];
        if var.is_row {
            let value = tab.row(var.pos());
            let scale = value[0].div_exact(&value[0].gcd(&denom));
            let factor = (&denom * &scale).div_exact(&value[0]);
            cut[0] *= &scale;
            seq::combine(&mut cut[1..], &scale, &value[1..], &factor);
        } else {
            cut[off + var.pos()] += &denom;
        }
    }
    let id = tab.allocate_con(true);
    tab.con.last_mut().expect("new constraint").is_nonneg = true;
    let row = tab.variable(id).pos();
    tab.row_mut(row).clone_from_slice(&cut);
    Ok(row)
}

#[derive(Clone, Copy)]
enum CutStrategy {
    One,
    All,
}

fn cut_to_integer_lexmin(
    tab: &mut Tab,
    strategy: CutStrategy,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    cut_to_integer_reporting(tab, strategy, &mut None, tick)
}

fn cut_to_integer_reporting(
    tab: &mut Tab,
    strategy: CutStrategy,
    conflict: &mut Option<&mut Conflict<'_>>,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    while !tab.empty {
        tick()?;
        let rows = fractional_rows(tab, tick)?;
        if rows.is_empty() {
            break;
        }
        for fraction in rows {
            tick()?;
            if fraction.integer_variables {
                tab.mark_empty();
                return Ok(());
            }
            add_cut(tab, fraction.row, None, tick)?;
            if matches!(strategy, CutStrategy::One) {
                break;
            }
        }
        restore_lexmin_reporting(tab, conflict, tick)?;
    }
    Ok(())
}

fn restrict(data: &BasicRelationData, equality: bool, row: Vec<Int>) -> BasicRelationData {
    let mut result = data.clone();
    if equality {
        result.eq.push(row);
    } else {
        result.ineq.push(row);
    }
    result.clear_flags(F::CONSTRAINT_FACTS | F::COORDINATE_FACTS | F::FINAL);
    *result.sample.get_mut() = None;
    result
}

fn underlying_context(
    data: &BasicRelationData,
    tick: &mut Tick<'_>,
) -> IslResult<BasicRelationData> {
    let mut underlying = data.clone();
    let n = underlying.layout().variable_width();
    underlying.div = DenseRows::empty(underlying.eq.columns() + 1);
    underlying.update_layout(RowLayout::for_set(0, n, 0));
    simplify::normalize_constraints(&mut underlying, &mut *tick)?;
    simplify::gauss(&mut underlying, &mut *tick)?;
    Ok(underlying)
}

fn shifted(line: &[Int], tick: &mut Tick<'_>) -> IslResult<Vec<Int>> {
    let mut result = line.to_vec();
    for c in &line[1..] {
        tick()?;
        if *c < 0 {
            result[0] += c;
        }
    }
    Ok(result)
}

#[derive(Clone)]
struct ContextGbr {
    unshifted: Tab,
    shifted: Option<Tab>,
}

impl ContextGbr {
    fn new(
        data: &BasicRelationData,
        underlying: &BasicRelationData,
        tick: &mut Tick<'_>,
    ) -> IslResult<Self> {
        let unshifted = Tab::from_basic_map(underlying, false, tick)?;
        let mut result = Self {
            unshifted,
            shifted: None,
        };
        if data.eq.rows() == 0 && data.div.rows() == 0 && !result.unshifted.empty {
            let mut strengthened = underlying.clone();
            for i in 0..strengthened.ineq.rows() {
                tick()?;
                let line = shifted(strengthened.ineq.row(i), tick)?;
                strengthened.ineq.row_mut(i).clone_from_slice(&line);
            }
            result.shifted = Some(Tab::from_basic_map(&strengthened, false, tick)?);
        }
        Ok(result)
    }

    fn add_ineq(&mut self, row: &[Int], tick: &mut Tick<'_>) -> IslResult<()> {
        if !self.unshifted.empty {
            self.unshifted.add_ineq(row, tick)?;
        }
        if let Some(tab) = &mut self.shifted
            && !tab.empty
        {
            tab.add_ineq(&shifted(row, tick)?, tick)?;
        }
        Ok(())
    }

    fn witness(
        &mut self,
        data: &BasicRelationData,
        ctx: &Context,
        tick: &mut Tick<'_>,
    ) -> IslResult<Vec<Int>> {
        if self.unshifted.empty {
            return Ok(Vec::new());
        }
        if self.unshifted.sample_is_integer() {
            return Ok(self.unshifted.extract_integer_sample());
        }
        if let Some(tab) = &self.shifted
            && !tab.empty
        {
            let mut point = tab.get_sample_value();
            let denominator = core::mem::replace(&mut point[0], Int::one());
            for coordinate in &mut point[1..] {
                tick()?;
                *coordinate = coordinate.div_ceil(&denominator);
            }
            return Ok(point);
        }
        let underlying = underlying_context(data, tick)?;
        sample::basic_set_sample_data(&underlying, false, ctx.gbr(), tick)
    }
}

#[derive(Clone)]
struct ContextLex {
    tab: Tab,
}

impl ContextLex {
    fn new(underlying: &BasicRelationData, tick: &mut Tick<'_>) -> IslResult<Self> {
        use super::tab::TabLpResult;

        let mut relaxation = Tab::from_basic_map(underlying, false, tick)?;
        let mut nonnegative = !relaxation.empty;
        let mut line = vec![Int::zero(); underlying.eq.columns()];
        for i in 1..line.len() {
            tick()?;
            line[i] = Int::one();
            let optimum = relaxation.min(&line, &Int::one(), false, true, tick)?;
            if !matches!(optimum, TabLpResult::Optimal { numerator, .. } if numerator >= 0) {
                nonnegative = false;
                break;
            }
            line[i] = Int::zero();
        }
        Ok(Self {
            tab: tab_for_lexmin(underlying, 0, 0, !nonnegative, false, tick)?,
        })
    }

    fn witness(&self, tick: &mut Tick<'_>) -> IslResult<(bool, Vec<Int>)> {
        tick()?;
        let mut tab = self.tab.clone();
        cut_to_integer_lexmin(&mut tab, CutStrategy::All, tick)?;
        if tab.empty {
            return Ok((false, Vec::new()));
        }
        if tab.off() == 3 {
            for var in &tab.var {
                tick()?;
                if !var.is_row || tab.row(var.pos())[0] != tab.row(var.pos())[2] {
                    return Ok((true, Vec::new()));
                }
            }
        }
        Ok((true, tab.get_sample_value()))
    }
}

#[derive(Clone)]
enum ContextTableau {
    Gbr(Box<ContextGbr>),
    Lex(Box<ContextLex>),
}

#[derive(Clone)]
struct PipDomain {
    data: BasicRelationData,
    tableau: ContextTableau,
    samples: Vec<Vec<Int>>,
    empty: bool,
}

impl PipDomain {
    fn new(data: BasicRelationData, ctx: &Context, tick: &mut Tick<'_>) -> IslResult<Self> {
        tick()?;
        let underlying = underlying_context(&data, tick)?;
        let tableau = match ctx.pip_context() {
            PipContext::Lexmin => {
                ContextTableau::Lex(Box::new(ContextLex::new(&underlying, tick)?))
            }
            PipContext::Gbr => {
                ContextTableau::Gbr(Box::new(ContextGbr::new(&data, &underlying, tick)?))
            }
        };
        let mut result = Self {
            data,
            tableau,
            samples: Vec::new(),
            empty: false,
        };
        result.check_feasible(ctx, tick)?;
        Ok(result)
    }

    fn check_feasible(&mut self, ctx: &Context, tick: &mut Tick<'_>) -> IslResult<()> {
        tick()?;
        if self.empty || !self.samples.is_empty() {
            return Ok(());
        }
        let (feasible, sample) = match &mut self.tableau {
            ContextTableau::Lex(lex) => lex.witness(tick)?,
            ContextTableau::Gbr(gbr) => {
                let point = gbr.witness(&self.data, ctx, tick)?;
                (!point.is_empty(), point)
            }
        };
        self.empty = !feasible;
        if !sample.is_empty() {
            self.samples.push(sample);
        }
        Ok(())
    }

    fn add_ineq(&mut self, row: Vec<Int>, tick: &mut Tick<'_>) -> IslResult<()> {
        tick()?;
        if self.empty {
            return Ok(());
        }
        match &mut self.tableau {
            ContextTableau::Lex(lex) => add_lexmin_ineq(&mut lex.tab, &row, tick)?,
            ContextTableau::Gbr(gbr) => gbr.add_ineq(&row, tick)?,
        }
        let mut valid = Vec::with_capacity(self.samples.len());
        for point in core::mem::take(&mut self.samples) {
            tick()?;
            if seq::inner_product(&point, &row) >= 0 {
                valid.push(point);
            }
        }
        self.samples = valid;
        self.data.ineq.push(row);
        self.data
            .clear_flags(F::CONSTRAINT_FACTS | F::COORDINATE_FACTS | F::FINAL);
        *self.data.sample.get_mut() = None;
        Ok(())
    }

    fn test_ineq(&self, row: Vec<Int>, ctx: &Context, tick: &mut Tick<'_>) -> IslResult<Self> {
        tick()?;
        let mut restricted = self.clone();
        restricted.add_ineq(row, tick)?;
        restricted.check_feasible(ctx, tick)?;
        Ok(restricted)
    }

    fn add_eq(&mut self, row: Vec<Int>, ctx: &Context, tick: &mut Tick<'_>) -> IslResult<()> {
        tick()?;
        match &mut self.tableau {
            ContextTableau::Lex(lex) => {
                let opposite: Vec<_> = row.iter().map(core::ops::Neg::neg).collect();
                add_lexmin_ineq(&mut lex.tab, &row, tick)?;
                if !lex.tab.empty {
                    add_lexmin_ineq(&mut lex.tab, &opposite, tick)?;
                }
            }
            ContextTableau::Gbr(gbr) => {
                gbr.shifted = None;
                if !gbr.unshifted.empty {
                    gbr.unshifted.tab_add_eq(&row, tick)?;
                }
            }
        }
        let mut valid = Vec::with_capacity(self.samples.len());
        for point in core::mem::take(&mut self.samples) {
            tick()?;
            if seq::inner_product(&point, &row).is_zero() {
                valid.push(point);
            }
        }
        self.samples = valid;
        self.data.eq.push(row);
        self.data
            .clear_flags(F::CONSTRAINT_FACTS | F::COORDINATE_FACTS | F::FINAL);
        *self.data.sample.get_mut() = None;
        self.check_feasible(ctx, tick)
    }

    fn insert_div(&mut self, mut definition: Vec<Int>, tick: &mut Tick<'_>) -> IslResult<usize> {
        tick()?;
        let pos = self.data.alloc_div();
        for point in &mut self.samples {
            tick()?;
            let value = seq::inner_product(&definition[1..], point).div_floor(&definition[0]);
            point.push(value);
        }
        definition.push(Int::zero());
        self.data.div.row_mut(pos).clone_from_slice(&definition);
        match &mut self.tableau {
            ContextTableau::Lex(lex) => {
                let last = lex.tab.var.len();
                lex.tab.insert_var(last);
                lex.tab.var[last].is_nonneg = lex.tab.off() == 3
                    || (definition[1] >= 0 && definition[2..].iter().all(|a| *a >= 0));
                lex.tab.var[last].frozen = true;
            }
            ContextTableau::Gbr(gbr) => {
                gbr.shifted = None;
                gbr.unshifted.insert_var(gbr.unshifted.var.len());
            }
        }
        self.add_ineq(simplify::div_constraint(&self.data, pos, -1), tick)?;
        self.add_ineq(simplify::div_constraint(&self.data, pos, 1), tick)?;
        Ok(pos)
    }
}

fn context_div(
    tab: &mut Tab,
    context: &mut PipDomain,
    row: usize,
    for_cut: bool,
    tick: &mut Tick<'_>,
) -> IslResult<usize> {
    let line = parameter_line(tab, row, tick)?;
    let denom = &tab.row(row)[0];
    let mut div = Vec::with_capacity(1 + line.len());
    div.push(denom.clone());
    for value in line {
        tick()?;
        div.push(if for_cut {
            (-value).mod_floor(denom)
        } else {
            value.mod_floor(denom)
        });
    }
    simplify::normalize_div_expression(&mut div);
    for i in 0..context.data.div.rows() {
        tick()?;
        if context.data.div.row(i) == div {
            return Ok(i);
        }
    }
    let pos = context.insert_div(div, tick)?;
    tab.insert_var(tab.var.len());
    tab.n_div += 1;
    Ok(pos)
}

struct AffineSolution {
    domain: BasicRelationData,
    divisions: DenseRows,
    values: Vec<(Int, Vec<Int>)>,
}

fn extract_solution(
    tab: &Tab,
    domain: BasicRelationData,
    outputs: usize,
    maximize: bool,
    tick: &mut Tick<'_>,
) -> IslResult<AffineSolution> {
    let mut values = Vec::with_capacity(outputs);
    for var in &tab.var[tab.n_param..tab.n_param + outputs] {
        tick()?;
        if !var.is_row || tab.row(var.pos())[2] != tab.row(var.pos())[0] {
            return Err(IslError::Invalid("unbounded lexicographic optimum".into()));
        }
        let row = var.pos();
        let mut line = parameter_line(tab, row, tick)?;
        if maximize {
            seq::neg(&mut line);
        }
        values.push((tab.row(row)[0].clone(), line));
    }
    Ok(AffineSolution {
        divisions: domain.div.clone(),
        domain,
        values,
    })
}

fn propagate_equalities(
    tab: &mut Tab,
    domain: &PipDomain,
    ctx: &Context,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    tick()?;
    let Some(witness) = domain.samples.first() else {
        return Ok(());
    };
    let data = underlying_context(&domain.data, tick)?;
    let mut context = Tab::from_basic_map(&data, true, tick)?;
    if context.empty {
        tab.mark_empty();
        return Ok(());
    }
    context.init_samples();
    context.add_sample(witness);
    let mut cone = Tab::from_recession_cone(&data, false, tick)?;
    cone.track_bmap(data.clone());
    cone.detect_implicit_equalities(tick)?;
    super::affine_hull::tab_detect_equalities(&mut context, &cone, ctx.gbr(), tick)?;
    let context = context.bmap.as_ref().expect("tracked context");
    for i in (data.ineq.rows()..context.ineq.rows()).step_by(2) {
        tick()?;
        let line = context.ineq.row(i);
        let mut equation = vec![Int::zero(); 1 + tab.var.len()];
        equation[..=tab.n_param].clone_from_slice(&line[..=tab.n_param]);
        let first_div = equation.len() - tab.n_div;
        equation[first_div..].clone_from_slice(&line[1 + tab.n_param..]);
        let snap = tab.snap();
        let id = tab.add_row(&equation);
        let row = tab.variable(id).pos();
        let mut column = None;
        for var in tab.var[tab.var.len() - tab.n_div..]
            .iter()
            .rev()
            .chain(tab.var[..tab.n_param].iter().rev())
        {
            tick()?;
            if !var.is_row
                && var.pos() >= tab.n_dead
                && !tab.row(row)[tab.off() + var.pos()].is_zero()
            {
                column = Some(var.pos());
                break;
            }
        }
        if let Some(column) = column
            && tab.row(row)[0] == 1
            && tab.row(row)[tab.off() + column].abs() == 1
        {
            tab.pivot(row, column, tick)?;
            tab.kill_col(column);
        } else {
            tab.rollback(snap, tick)?;
        }
    }
    tab.clear_undo();
    Ok(())
}

struct ContextSplit {
    row: usize,
    line: Vec<Int>,
    positive: PipDomain,
    negative: PipDomain,
}

fn best_split(
    mut candidates: Vec<ContextSplit>,
    tab: &Tab,
    tick: &mut Tick<'_>,
) -> IslResult<Option<ContextSplit>> {
    use super::tab::TabLpResult;

    if candidates.len() < 2 {
        return Ok(candidates.pop());
    }
    let mut best = (0, 0);
    for (i, candidate) in candidates.iter().enumerate() {
        tick()?;
        let mut parametric_constant = true;
        for col in tab.n_dead..tab.col_var.len() {
            tick()?;
            if !is_parameter(tab, tab.col_var[col])
                && !tab.row(candidate.row)[tab.off() + col].is_zero()
            {
                parametric_constant = false;
                break;
            }
        }
        if parametric_constant {
            return Ok(Some(candidates.swap_remove(i)));
        }
    }
    for (i, candidate) in candidates.iter().enumerate() {
        tick()?;
        let mut relaxation = match &candidate.positive.tableau {
            ContextTableau::Gbr(gbr) => gbr.unshifted.clone(),
            ContextTableau::Lex(_) => Tab::from_basic_map(
                &underlying_context(&candidate.positive.data, tick)?,
                false,
                tick,
            )?,
        };
        let mut implied = 0;
        for (j, other) in candidates.iter().enumerate() {
            tick()?;
            if j != i {
                let min = relaxation.min(&other.line, &Int::one(), false, true, tick)?;
                if matches!(min, TabLpResult::Optimal { numerator, denominator } if numerator > -&denominator)
                {
                    implied += 1;
                }
            }
        }
        if implied > best.1 {
            best = (i, implied);
        }
    }
    Ok(Some(candidates.swap_remove(best.0)))
}

/// Test the row signs on the context. A required pivot invalidates the
/// scan and returns `None`, while mixed signs produce split candidates.
fn classify_rows(
    tab: &mut Tab,
    domain: &PipDomain,
    ctx: &Context,
    tick: &mut Tick<'_>,
) -> IslResult<Option<Vec<ContextSplit>>> {
    let mut splits = Vec::new();
    for row in tab.n_redundant..tab.row_var.len() {
        tick()?;
        if !tab.variable(tab.row_var[row]).is_nonneg
            || tab
                .row_sign
                .as_ref()
                .is_some_and(|signs| signs[row] == TabRowSign::Pos)
        {
            continue;
        }
        if obvious_sign(tab, row, tick)? == Some(true) {
            set_row_sign(tab, row, TabRowSign::Pos);
            continue;
        }
        let mut line = parameter_line(tab, row, tick)?;
        seq::normalize(&mut line);
        let gcd = seq::gcd(&line[1..]);
        let strict = !line[0].is_divisible_by(&gcd);
        if gcd > 1 {
            line[0] = line[0].div_floor(&gcd);
            seq::scale_down(&mut line[1..], &gcd);
        }
        let negative = domain.test_ineq(oppose(&line), ctx, tick)?;
        if negative.empty {
            set_row_sign(tab, row, TabRowSign::Pos);
            continue;
        }
        let critical = pivot_column(tab, row, tick)?.is_none();
        let positive = domain.test_ineq(line.clone(), ctx, tick)?;
        let only_nonpositive = if critical || strict {
            positive.empty
        } else {
            let mut strict_positive = line.clone();
            strict_positive[0] -= &Int::one();
            domain.test_ineq(strict_positive, ctx, tick)?.empty
        };
        if only_nonpositive {
            pivot_negative(tab, row, tick)?;
            return Ok(None);
        }
        set_row_sign(tab, row, TabRowSign::Any);
        splits.push(ContextSplit {
            row,
            line,
            positive,
            negative,
        });
    }
    Ok(Some(splits))
}

fn enforce_row_integrality(
    tab: &mut Tab,
    domain: &mut PipDomain,
    fraction: FractionalRow,
    ctx: &Context,
    tick: &mut Tick<'_>,
) -> IslResult<bool> {
    let row = fraction.row;
    match (fraction.integer_parameters, fraction.integer_variables) {
        (true, true) => return Ok(false),
        (true, false) => {
            let cut = add_cut(tab, row, None, tick)?;
            pivot_negative(tab, cut, tick)?;
        }
        (false, false) => {
            let old_divs = domain.data.div.rows();
            let div = context_div(tab, domain, row, true, tick)?;
            let cut = add_cut(tab, row, Some(div), tick)?;
            pivot_negative(tab, cut, tick)?;
            if !tab.empty && div == old_divs && matches!(ctx.pip_context(), PipContext::Gbr) {
                propagate_equalities(tab, domain, ctx, tick)?;
            }
        }
        (false, true) => {
            let div = context_div(tab, domain, row, false, tick)?;
            let equality = simplify::div_constraint(&domain.data, div, -1);
            domain.add_eq(equality, ctx, tick)?;
            if domain.empty {
                return Ok(false);
            }
            let var = tab.var[tab.var.len() - tab.n_div + div];
            let division = var.is_row.then(|| tab.row(var.pos()).to_vec());
            let off = tab.off();
            let line = tab.row_mut(row);
            let denom = core::mem::replace(&mut line[0], Int::one());
            for value in &mut line[1..] {
                tick()?;
                *value = value.div_floor(&denom);
            }
            if let Some(division) = division {
                line[0] = division[0].clone();
                seq::combine(&mut line[1..], &division[0], &division[1..], &Int::one());
            } else {
                line[off + var.pos()] += &Int::one();
            }
        }
    }
    Ok(!tab.empty)
}

enum SolutionSearch {
    Solve(Box<(Tab, PipDomain)>),
    Negative {
        state: Box<(Tab, PipDomain)>,
        parent: BasicRelationData,
    },
    Merge {
        parent: BasicRelationData,
        positive: Option<Box<AffineSolution>>,
    },
}

fn find_solutions(
    tab: Tab,
    domain: PipDomain,
    outputs: usize,
    maximize: bool,
    space: &Space,
    tick: &mut Tick<'_>,
) -> IslResult<Vec<AffineSolution>> {
    let ctx = space.ctx();
    let mut solutions = Vec::new();
    let mut partial = None;
    if tab.empty || domain.empty {
        return Ok(solutions);
    }
    let mut pending = vec![SolutionSearch::Solve(Box::new((tab, domain)))];
    while let Some(next) = pending.pop() {
        tick()?;
        let (mut tab, mut domain) = match next {
            SolutionSearch::Solve(state) => *state,
            SolutionSearch::Negative { state, parent } => {
                pending.push(SolutionSearch::Merge {
                    parent,
                    positive: partial.take().map(Box::new),
                });
                *state
            }
            SolutionSearch::Merge { parent, positive } => {
                partial = pop_solutions(
                    positive.map(|solution| *solution),
                    partial.take(),
                    parent,
                    space,
                    &mut solutions,
                    tick,
                )?;
                continue;
            }
        };
        'solve: while !tab.empty {
            tick()?;
            restore_lexmin(&mut tab, tick)?;
            if tab.empty {
                break;
            }
            let Some(splits) = classify_rows(&mut tab, &domain, ctx, tick)? else {
                continue 'solve;
            };
            if let Some(ContextSplit {
                row,
                positive,
                negative,
                ..
            }) = best_split(splits, &tab, tick)?
            {
                tick()?;
                if let Some(signs) = &mut tab.row_sign {
                    for sign in signs {
                        tick()?;
                        if *sign == TabRowSign::Any {
                            *sign = TabRowSign::Unknown;
                        }
                    }
                }
                let mut other_tab = tab.clone();
                set_row_sign(&mut tab, row, TabRowSign::Pos);
                pivot_negative(&mut other_tab, row, tick)?;
                pending.push(SolutionSearch::Negative {
                    state: Box::new((other_tab, negative)),
                    parent: domain.data,
                });
                domain = positive;
                continue;
            }
            if tab.rational {
                partial = Some(extract_solution(
                    &tab,
                    domain.data,
                    outputs,
                    maximize,
                    tick,
                )?);
                break;
            }
            let Some(fraction) = fractional_rows(&tab, tick)?.into_iter().next() else {
                partial = Some(extract_solution(
                    &tab,
                    domain.data,
                    outputs,
                    maximize,
                    tick,
                )?);
                break;
            };
            if !enforce_row_integrality(&mut tab, &mut domain, fraction, ctx, tick)? {
                break;
            }
        }
    }
    solutions.extend(partial);
    Ok(solutions)
}

fn prepare(
    mut data: BasicRelationData,
    parameters: usize,
    outputs: usize,
    domain_space: &Space,
    tick: &mut Tick<'_>,
) -> IslResult<(BasicRelationData, BasicRelationData)> {
    simplify::order_divs(&mut data, &mut *tick)?;
    simplify::add_known_div_constraints(&mut data, &mut *tick)?;
    simplify::gauss(&mut data, &mut *tick)?;
    let prefix = 2 + parameters + outputs;
    let mut known = Vec::with_capacity(data.div.rows());
    let mut local_order = Vec::with_capacity(data.div.rows());
    for i in 0..data.div.rows() {
        tick()?;
        let div = data.div.row(i);
        let independent = !div[0].is_zero()
            && !seq::any_non_zero(&div[2 + parameters..prefix])
            && div[prefix..prefix + i]
                .iter()
                .zip(&known)
                .all(|(value, &is_known)| is_known || value.is_zero());
        known.push(independent);
        local_order.push(i);
    }
    // Keep the dependency order within each group.
    local_order.sort_by_key(|&i| known[i]);
    let mut current: Vec<_> = (0..data.div.rows()).collect();
    for (i, &original) in local_order.iter().enumerate() {
        tick()?;
        let from = current
            .iter()
            .position(|&j| j == original)
            .expect("division permutation");
        simplify::swap_div(&mut data, i, from);
        current.swap(i, from);
    }
    let n_div = known.into_iter().filter(|&k| k).count();
    let start = data.eq.columns() - n_div;
    let mut divs = DenseRows::empty(2 + parameters + n_div);
    for i in data.div.rows() - n_div..data.div.rows() {
        tick()?;
        let row = data.div.row(i);
        divs.push(
            row[..=1 + parameters]
                .iter()
                .chain(&row[start + 1..])
                .cloned()
                .collect(),
        );
    }
    let mut domain = BasicRelationData::new(layout_for_space(domain_space, n_div), divs);
    if data.flags.get().contains(F::RATIONAL) {
        domain.set_flags(F::RATIONAL);
    }
    for (src, dst) in [(&data.eq, &mut domain.eq), (&data.ineq, &mut domain.ineq)] {
        for i in 0..src.rows() {
            tick()?;
            let row = src.row(i);
            if !seq::any_non_zero(&row[1 + parameters..start]) {
                dst.push(
                    row[..=parameters]
                        .iter()
                        .chain(&row[start..])
                        .cloned()
                        .collect(),
                );
            }
        }
    }
    Ok((data, domain))
}

fn domain_set(mut data: BasicRelationData, space: Space, tick: &mut Tick<'_>) -> IslResult<Set> {
    tick()?;
    simplify::simplify(&mut data, &mut *tick)?;
    simplify::finalize(&mut data, &mut *tick)?;
    Ok(Set::from_basic_set(BasicSet::from_core(
        RelationCore::from_data(space, data),
    )))
}

fn solution_value(
    solution: &AffineSolution,
    space: &Space,
    tick: &mut Tick<'_>,
) -> IslResult<MultiAff> {
    let domain_space = expression_domain_space(space);
    let local = LocalSpace::from_parts(domain_space, solution.divisions.clone());
    let ctx = space.ctx();
    let mut values = Vec::with_capacity(solution.values.len());
    for (denom, coeff) in &solution.values {
        tick()?;
        values.push(Aff::from_coefficients(
            local.clone(),
            Val::from_integer(ctx, denom.clone()),
            IntVec::from_ints(ctx, coeff.clone()),
        ));
    }
    Ok(MultiAff::new_in_space(space.clone(), values))
}

fn solution_piece(
    solution: AffineSolution,
    space: &Space,
    tick: &mut Tick<'_>,
) -> IslResult<(Set, MultiAff)> {
    let value = solution_value(&solution, space, tick)?;
    let domain = domain_set(solution.domain, expression_domain_space(space), tick)?;
    Ok((domain, value))
}

fn equal_on_domain(
    a: &MultiAff,
    b: &MultiAff,
    domain: Set,
    tick: &mut Tick<'_>,
) -> IslResult<bool> {
    tick()?;
    let domain = domain.try_compute_divs()?;
    let left =
        PwMultiAff::empty_in_space(a.space().clone(), None).add_piece(domain.clone(), a.clone());
    let right = PwMultiAff::empty_in_space(b.space().clone(), None).add_piece(domain, b.clone());
    left.try_is_equal(&right)
}

fn pop_solutions(
    positive: Option<AffineSolution>,
    negative: Option<AffineSolution>,
    parent: BasicRelationData,
    space: &Space,
    solutions: &mut Vec<AffineSolution>,
    tick: &mut Tick<'_>,
) -> IslResult<Option<AffineSolution>> {
    tick()?;
    let (mut positive, mut negative) = match (positive, negative) {
        (Some(positive), Some(negative)) => (positive, negative),
        (positive, negative) => {
            solutions.extend(negative.or(positive));
            return Ok(None);
        }
    };
    match combine_solutions(&positive, &negative, &parent, space, tick)? {
        Some(true) => {
            negative.domain = parent;
            Ok(Some(negative))
        }
        Some(false) => {
            positive.domain = parent;
            Ok(Some(positive))
        }
        None => {
            solutions.push(negative);
            solutions.push(positive);
            Ok(None)
        }
    }
}

/// If the sibling solutions can cover the parent with one expression,
/// return whether to retain the expression from the negative branch.
fn combine_solutions(
    a: &AffineSolution,
    b: &AffineSolution,
    parent: &BasicRelationData,
    space: &Space,
    tick: &mut Tick<'_>,
) -> IslResult<Option<bool>> {
    tick()?;
    let (a_value, b_value) = (
        solution_value(a, space, tick)?,
        solution_value(b, space, tick)?,
    );
    let domain_space = expression_domain_space(space);
    let a_domain = domain_set(a.domain.clone(), domain_space.clone(), tick)?;
    let b_domain = domain_set(b.domain.clone(), domain_space.clone(), tick)?;
    let chosen = if a_value.plain_is_equal(&b_value)
        || equal_on_domain(&a_value, &b_value, a_domain.clone(), tick)?
    {
        Some(true)
    } else if equal_on_domain(&a_value, &b_value, b_domain.clone(), tick)? {
        Some(false)
    } else {
        None
    };
    if chosen.is_some() {
        let full = domain_set(parent.clone(), domain_space, tick)?;
        if full.try_is_subset(&a_domain.union_disjoint(b_domain))? {
            return Ok(chosen);
        }
    }
    Ok(None)
}

/// Transfer context-only equalities eliminated during tableau construction.
fn transfer_parameter_equalities(
    tab: &mut Tab,
    domain: &mut PipDomain,
    ctx: &Context,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    for (i, variable) in (0..tab.n_param)
        .chain(tab.var.len() - tab.n_div..tab.var.len())
        .enumerate()
    {
        tick()?;
        let var = tab.var[variable];
        if var.is_row {
            let row = var.pos();
            let mut line = parameter_line(tab, row, tick)?;
            line[i + 1] = -&tab.row(row)[0];
            domain.add_eq(line, ctx, tick)?;
            if domain.empty {
                return Ok(());
            }
            if row >= tab.n_redundant {
                tab.mark_redundant(row);
            }
        }
    }
    Ok(())
}

/// Seed the context with the visible part of the projected domain. Known
/// divisions shared between the original map and the context are carried
/// separately in the parameter columns of the main tableau.
fn seed_full_domain(
    basic: &BasicMap,
    domain: &mut BasicRelationData,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    tick()?;
    let projection = if basic.space().is_map() {
        basic.clone().try_domain()?
    } else {
        basic.clone().into_basic_set().try_params()?
    };
    let projection = projection.into_core();
    let data = projection.data();
    if simplify::plain_is_empty(data) {
        simplify::set_to_empty(domain);
        return Ok(());
    }
    let visible = data.eq.columns() - data.div.rows();
    let width = domain.eq.columns();
    for (source, target) in [(&data.eq, &mut domain.eq), (&data.ineq, &mut domain.ineq)] {
        for i in (0..source.rows()).rev() {
            tick()?;
            let line = source.row(i);
            if !seq::any_non_zero(&line[visible..]) {
                let mut row = line[..visible].to_vec();
                row.resize(width, Int::zero());
                target.prepend_row(row);
            }
        }
    }
    Ok(())
}

fn solve_basic(basic: &BasicMap, maximize: bool, tick: &mut Tick<'_>) -> IslResult<PwMultiAff> {
    let core = basic.clone().into_core();
    let space = core.space();
    let domain_space = expression_domain_space(space);
    let layout = core.data().layout();
    let parameters = layout.parameters + layout.inputs;
    let mut data = core.data().clone();
    if parameters != 0 {
        simplify::order_divs(&mut data, &mut *tick)?;
        simplify::add_known_div_constraints(&mut data, &mut *tick)?;
        super::affine_hull::detect_equalities(&mut data, space.ctx().gbr(), tick)?;
        super::tab::remove_redundancies(&mut data, tick)?;
    }
    let (mut data, mut domain) = prepare(data, parameters, layout.outputs, &domain_space, tick)?;
    if space.ctx().pip_symmetry() && parameters != 0 && !simplify::plain_is_empty(&data) {
        let group = parallel_constraints(&data, parameters, layout.outputs, tick)?;
        if !group.is_empty() {
            return solve_symmetric(data, space, &group, maximize, tick);
        }
    }
    let mut result = PwMultiAff::empty_in_space(space.clone(), None);
    if parameters != 0 && layout.outputs != 0 {
        seed_full_domain(basic, &mut domain, tick)?;
        if simplify::plain_is_empty(&domain) {
            return Ok(result);
        }
    }
    introduce_output_divs(&mut data, &mut domain, parameters, layout.outputs, tick)?;
    let mut tab = tab_for_lexmin(&data, parameters, domain.div.rows(), true, maximize, tick)?;
    if tab.empty {
        return Ok(result);
    }
    let mut domain = PipDomain::new(domain, space.ctx(), tick)?;
    if !domain.empty {
        transfer_parameter_equalities(&mut tab, &mut domain, space.ctx(), tick)?;
    }
    if domain.empty {
        return Ok(result);
    }
    detect_nonnegative_parameters(&mut tab, &domain, space.ctx(), tick)?;
    let solutions = find_solutions(tab, domain, layout.outputs, maximize, space, tick)?;
    for solution in solutions {
        tick()?;
        let (domain, value) = solution_piece(solution, space, tick)?;
        result = result.add_piece(domain, value);
    }
    Ok(result)
}

fn lifted_space(space: Space, locals: usize) -> Space {
    let local = space
        .ctx()
        .set_space(space.n_param(), locals)
        .set_tuple_name(SpaceTuple::Set, "local");
    let mut local = local;
    local.replace_param_ids(&space);
    let original = if space.is_params() {
        SetSpace::set_from_params(space)
    } else {
        SetSpace::try_from_space(space).expect("set space")
    };
    MapSpace::from_domain_and_range(
        original,
        SetSpace::try_from_space(local).expect("local space"),
    )
    .wrap()
    .into_space()
    .set_tuple_name(SpaceTuple::Set, "lifted")
}

fn lift_data(space: &Space, mut data: BasicRelationData) -> (Space, BasicRelationData) {
    let space = lifted_space(space.clone(), data.div.rows());
    data.div = DenseRows::empty(data.eq.columns() + 1);
    data.update_layout(layout_for_space(&space, 0));
    data.clear_flags(F::COORDINATE_FACTS);
    (space, data)
}

fn parameter_compute_divs(
    space: &Space,
    mut data: BasicRelationData,
    tick: &mut Tick<'_>,
) -> IslResult<Set> {
    use super::morph::Morph;

    tick()?;
    simplify::gauss(&mut data, &mut *tick)?;
    let checked = SetSpace::try_from_space(space.clone()).expect("parameter set");
    if simplify::plain_is_empty(&data) {
        return Ok(Set::empty(checked));
    }
    if data.eq.rows() == 0 {
        let rel = BasicMap::from_core(RelationCore::from_data(space.clone(), data));
        return Ok(solve_basic(&rel, false, tick)?.domain());
    }
    let first = 1 + space.n_param();
    let has_parameter_eq = !seq::any_non_zero(&data.eq.row(data.eq.rows() - 1)[first..]);
    if has_parameter_eq {
        let original_space = space.clone();
        let (lifted, lifted_data) = lift_data(space, data);
        let core = RelationCore::from_data(lifted, lifted_data);
        let morph = Morph::variable_compression(&core, SpaceDim::Param, tick)?;
        let compressed = BasicSet::from_core(morph.apply_basic_set(core, tick)?);
        let count = compressed.space().dim(SpaceDim::Set).expect("lifted set");
        let projected = compressed.try_project_out(crate::SetDim::Set, 0, count)?;
        let projected_core = projected.into_core();
        let result =
            parameter_compute_divs(projected_core.space(), projected_core.data().clone(), tick)?;
        let result = reset_parameter_result(result, projected_core.space());
        // The inverse morphism also restores the parameter equalities.
        let mut extended = Set::empty(
            SetSpace::try_from_space(morph.ran.space().clone()).expect("morphism range is a set"),
        );
        for part in result.basic_sets() {
            tick()?;
            let expanded = part.add_set_dims(count);
            let mut core = expanded.into_core();
            RelationCore::replace_space(&mut core, extended.space().clone());
            extended = extended.add_basic_set(BasicSet::from_core(core));
        }
        let restored = Set::from_core(morph.inverse().apply_set(extended.into_core(), tick)?);
        let projected = restored.try_project_out(crate::SetDim::Set, 0, count)?;
        return Ok(reset_parameter_result(projected, &original_space));
    }
    let core = RelationCore::from_data(space.clone(), data);
    let morph = Morph::parameter_compression(&core, tick)?;
    let compressed = morph.apply_basic_set(core, tick)?;
    let (lifted, data) = lift_data(compressed.space(), compressed.data().clone());
    let lifted = RelationCore::from_data(lifted, data);
    let morph2 = Morph::variable_compression(&lifted, SpaceDim::Set, tick)?;
    let compressed = BasicSet::from_core(morph2.apply_basic_set(lifted, tick)?);
    let count = compressed.space().dim(SpaceDim::Set).expect("lifted set");
    let projected = compressed.try_project_out(crate::SetDim::Set, 0, count)?;
    let core = projected.into_core();
    let rel = BasicMap::from_core(core);
    let result = solve_basic(&rel, false, tick)?.domain();
    let result = reset_parameter_result(result, space);
    Ok(Set::from_core(
        morph.inverse().apply_set(result.into_core(), tick)?,
    ))
}

fn reset_parameter_result(mut result: Set, space: &Space) -> Set {
    result.reset_equal_dim_space(space.clone());
    result
}

fn compute_basic_divs(basic: BasicMap, tick: &mut Tick<'_>) -> IslResult<Map> {
    tick()?;
    if basic.divs_known() {
        return Ok(Map::from_basic_map(basic));
    }
    let core = basic.into_core();
    let space = core.space();
    let mut data = core.data().clone();
    simplify::add_known_div_constraints(&mut data, &mut *tick)?;
    simplify::drop_redundant_divs(&mut data, &mut *tick)?;
    simplify::finalize(&mut data, &mut *tick)?;
    if (0..data.div.rows()).all(|i| !data.div.row(i)[0].is_zero()) {
        return Ok(Map::from_basic_map(BasicMap::from_core(
            RelationCore::from_data(space.clone(), data),
        )));
    }
    simplify::sort_divs(&mut data, &mut *tick)?;
    // Divisions depending on unknown divisions have no usable definition here.
    let mut known = 0;
    for i in 0..data.div.rows() {
        tick()?;
        if simplify::div_is_known(&data, i) {
            simplify::swap_div(&mut data, known, i);
            known += 1;
        }
    }
    let parameters = space.total_dim() + known;
    let parameter_space = space.ctx().set_space(parameters, 0);
    let mut definitions = data.div.clone();
    definitions.drop_rows(known, definitions.rows() - known);
    definitions.drop_columns(2 + parameters, definitions.columns() - 2 - parameters);
    data.div.drop_rows(0, known);
    for i in 0..data.div.rows() {
        tick()?;
        // The inequalities already carry any definition involving unknowns.
        data.div.row_mut(i).fill(Int::zero());
    }
    data.update_layout(layout_for_space(&parameter_space, data.div.rows()));
    let result = parameter_compute_divs(&parameter_space, data, tick)?;
    let mut map = empty_map(space.clone());
    for part in result.basic_sets() {
        tick()?;
        let core = part.into_core();
        let mut data = core.data().clone();
        let old_count = data.div.rows();
        data.div.insert_rows(0, known);
        for i in 0..known {
            tick()?;
            data.div.row_mut(i)[..2 + parameters].clone_from_slice(definitions.row(i));
        }
        data.update_layout(layout_for_space(space, known + old_count));
        if known != 0 {
            simplify::simplify(&mut data, &mut *tick)?;
        }
        simplify::finalize(&mut data, &mut *tick)?;
        map = map.add_basic_map(BasicMap::from_core(RelationCore::from_data(
            space.clone(),
            data,
        )));
    }
    Ok(map.mark_disjoint())
}

impl BasicMap {
    /// Whether every local division has an explicit definition.
    #[must_use]
    pub fn divs_known(&self) -> bool {
        self.local_space().divs_known()
    }

    operation!(compute_divs, try_compute_divs, Map);

    /// Compute explicit representations of the existential local variables.
    ///
    /// # Errors
    ///
    /// Returns an error if the operation fails or is interrupted.
    pub fn try_compute_divs(self) -> IslResult<Map> {
        let ctx = self.ctx().clone();
        compute_basic_divs(self, &mut || ctx.check_tick())
    }
}

impl BasicSet {
    /// Whether every local division has an explicit definition.
    #[must_use]
    pub fn divs_known(&self) -> bool {
        self.local_space().divs_known()
    }

    operation!(compute_divs, try_compute_divs, Set);
    operation!(lift, try_lift, Self);

    /// Compute explicit representations of the existential local variables.
    ///
    /// # Errors
    ///
    /// Returns an error if the operation fails or is interrupted.
    pub fn try_compute_divs(self) -> IslResult<Set> {
        Ok(self.into_basic_map().try_compute_divs()?.into_set())
    }

    /// Move local variables into the visible local tuple of the lifted set.
    ///
    /// # Errors
    ///
    /// Returns an error if the operation fails or is interrupted.
    pub fn try_lift(self) -> IslResult<Self> {
        let ctx = self.ctx().clone();
        let tick = &mut || ctx.check_tick();
        tick()?;
        let core = self.into_core();
        let (space, mut data) = lift_data(core.space(), core.data().clone());
        simplify::finalize(&mut data, tick)?;
        Ok(Self::from_core(RelationCore::from_data(space, data)))
    }
}

impl Map {
    /// Whether every local division in every disjunct has an explicit definition.
    #[must_use]
    pub fn divs_known(&self) -> bool {
        self.basic_maps().all(|part| part.divs_known())
    }

    operation!(compute_divs, try_compute_divs, Self);
    operation!(align_divs, try_align_divs, Self);

    /// Compute explicit representations of the existential local variables.
    ///
    /// # Errors
    ///
    /// Returns an error if the operation fails or is interrupted.
    pub fn try_compute_divs(self) -> IslResult<Self> {
        let ctx = self.ctx().clone();
        let tick = &mut || ctx.check_tick();
        tick()?;
        if self.divs_known() {
            return Ok(self);
        }
        let mut result = empty_map(self.space().clone());
        for part in self.basic_maps() {
            tick()?;
            result.append_same_space_mut(compute_basic_divs(part, tick)?);
        }
        Ok(if self.is_disjoint() {
            result.mark_disjoint()
        } else {
            result
        })
    }

    /// Compute and align all local division definitions across disjuncts.
    ///
    /// # Errors
    ///
    /// Returns an error if the operation fails or is interrupted.
    pub fn try_align_divs(self) -> IslResult<Self> {
        self.try_compute_divs()?.try_align_known_divs()
    }
}

impl Set {
    /// Whether every local division in every disjunct has an explicit definition.
    #[must_use]
    pub fn divs_known(&self) -> bool {
        self.basic_sets().all(|part| part.divs_known())
    }

    operation!(compute_divs, try_compute_divs, Self);
    operation!(align_divs, try_align_divs, Self);
    operation!(lift, try_lift, Self);

    /// Compute explicit representations of the existential local variables.
    ///
    /// # Errors
    ///
    /// Returns an error if the operation fails or is interrupted.
    pub fn try_compute_divs(self) -> IslResult<Self> {
        Ok(self.into_map().try_compute_divs()?.into_set())
    }

    /// Compute and align all local division definitions across disjuncts.
    ///
    /// # Errors
    ///
    /// Returns an error if the operation fails or is interrupted.
    pub fn try_align_divs(self) -> IslResult<Self> {
        self.try_compute_divs()?.try_align_known_divs()
    }

    /// Lift the common local tuple into the visible coordinates.
    ///
    /// # Errors
    ///
    /// Returns an error if the operation fails or is interrupted.
    pub fn try_lift(self) -> IslResult<Self> {
        let aligned = self.try_align_divs()?;
        let count = aligned
            .basic_sets()
            .next()
            .map_or(0, |part| part.local_space().n_div());
        let space = lifted_space(aligned.space().clone(), count);
        let mut result = Set::empty(
            space
                .try_into_set()
                .map_err(|_| IslError::Internal("invalid lifted space".into()))?,
        );
        for part in aligned.basic_sets() {
            aligned.ctx().check_tick()?;
            result = result.add_basic_set(part.try_lift()?);
        }
        Ok(if aligned.is_disjoint() {
            result.into_map().mark_disjoint().into_set()
        } else {
            result
        })
    }
}

fn compare_affines(
    a: &Aff,
    b: &Aff,
    maximize: bool,
    tick: &mut Tick<'_>,
) -> IslResult<(BasicSet, BasicSet)> {
    use crate::local_space::merge_divisions;

    tick()?;
    let (div, a_map, b_map) =
        merge_divisions(a.local_space().divisions(), b.local_space().divisions());
    let space = a.local_space().space();
    let layout = layout_for_space(space, div.rows());
    let mut data = BasicRelationData::new(layout, div);
    let (a_denom, a_row) = a.finite_parts().expect("PIP returned finite solution");
    let (b_denom, b_row) = b.finite_parts().expect("PIP returned finite solution");
    let prefix = 1 + space.total_dim();
    let mut row = vec![Int::zero(); layout.constraint_width()];
    for (dst, (a, b)) in row[..prefix].iter_mut().zip(a_row.iter().zip(b_row)) {
        tick()?;
        *dst = &(a * b_denom) - &(b * a_denom);
    }
    for (&i, a) in a_map.iter().zip(&a_row[prefix..]) {
        tick()?;
        row[prefix + i].addmul(a, b_denom);
    }
    for (&i, b) in b_map.iter().zip(&b_row[prefix..]) {
        tick()?;
        row[prefix + i].submul(b, a_denom);
    }
    if !maximize {
        seq::neg(&mut row);
    }
    for i in 0..data.div.rows() {
        tick()?;
        simplify::add_div_constraints(&mut data, i);
    }
    let mut equal = restrict(&data, true, row.clone());
    row[0] -= &Int::one();
    let mut better = restrict(&data, false, row);
    for part in [&mut equal, &mut better] {
        simplify::simplify(part, &mut *tick)?;
        simplify::finalize(part, &mut *tick)?;
    }
    Ok((
        BasicSet::from_core(RelationCore::from_data(space.clone(), equal)),
        BasicSet::from_core(RelationCore::from_data(space.clone(), better)),
    ))
}

fn better_on_overlap(
    mut common: Set,
    a: &MultiAff,
    b: &MultiAff,
    maximize: bool,
    tick: &mut Tick<'_>,
) -> IslResult<Set> {
    let mut result = Set::empty(SetSpace::try_from_space(common.space().clone()).expect("domain"));
    for (a, b) in a.iter().zip(b.iter()) {
        tick()?;
        if common.plain_is_empty() {
            break;
        }
        let (equal, better) = compare_affines(a, b, maximize, tick)?;
        let part = common.clone().try_intersect(Set::from_basic_set(better))?;
        result = result.union_disjoint(part);
        common = common.try_intersect(Set::from_basic_set(equal))?;
    }
    Ok(result)
}

fn merge_lex(
    left: PwMultiAff,
    right: PwMultiAff,
    maximize: bool,
    tick: &mut Tick<'_>,
) -> IslResult<PwMultiAff> {
    if left.is_empty() {
        return Ok(right);
    }
    if right.is_empty() {
        return Ok(left);
    }
    let mut result = PwMultiAff::empty_in_space(left.space().clone(), None);
    let mut right_parts: Vec<_> = right.pieces().collect();
    for (mut left_domain, left_value) in left.pieces() {
        tick()?;
        for (right_domain, right_value) in &mut right_parts {
            tick()?;
            let overlap = left_domain.clone().try_intersect(right_domain.clone())?;
            if overlap.try_is_empty()? {
                continue;
            }
            let better =
                better_on_overlap(overlap.clone(), right_value, &left_value, maximize, tick)?;
            left_domain = left_domain.try_subtract(better.clone())?;
            let keep_left = overlap.try_subtract(better)?;
            *right_domain = right_domain.clone().try_subtract(keep_left)?;
        }
        result = result.add_piece(left_domain, left_value);
    }
    for (domain, value) in right_parts {
        tick()?;
        result = result.add_piece(domain, value);
    }
    Ok(result)
}

fn restrict_to_domain(map: &Map, domain: &Set, tick: &mut Tick<'_>) -> IslResult<Map> {
    let side = map.space().is_map().then_some(SpaceTuple::In);
    let mut result = empty_map(map.space().clone());
    for a in map.basic_maps() {
        tick()?;
        let a = a.into_core();
        for d in domain.basic_sets() {
            tick()?;
            let core = algebra::intersect(a.clone(), d.into_core(), side, tick)?;
            result = result.add_basic_map(BasicMap::from_core(core));
        }
    }
    Ok(result)
}

fn lexopt(
    mut map: Map,
    domain: Option<Set>,
    maximize: bool,
) -> IslResult<(PwMultiAff, Option<Set>)> {
    let ctx = map.ctx().clone();
    let tick = &mut || ctx.check_tick();
    tick()?;
    let mut aligned_domain = None;
    if let Some(domain) = domain {
        let (aligned, domain) = aligned_maps(map, domain.into_map())?;
        let domain = domain.into_set();
        map = aligned;
        if expression_domain_space(map.space()) != *domain.space() {
            return Err(IslError::Invalid("lexopt domain space differs".into()));
        }
        map = restrict_to_domain(&map, &domain, tick)?;
        aligned_domain = Some(domain);
    }
    let mut result = PwMultiAff::empty_in_space(map.space().clone(), None);
    for part in map.basic_maps() {
        tick()?;
        let optimum = solve_basic(&part, maximize, tick)?;
        result = merge_lex(result, optimum, maximize, tick)?;
    }
    let empty = if let Some(domain) = aligned_domain {
        Some(domain.try_subtract(result.domain())?)
    } else {
        None
    };
    Ok((result, empty))
}

fn lexopt_graph(value: PwMultiAff) -> IslResult<Map> {
    let ctx = value.ctx().clone();
    super::subtract::pw_multi_graph(value, &mut || ctx.check_tick())
}

fn dimension_optimum(map: Map, pos: usize, maximize: bool) -> IslResult<PwAff> {
    let ctx = map.ctx().clone();
    ctx.check_tick()?;
    let dim = multi_result_dim(map.space());
    let size = map
        .space()
        .dim(dim)
        .ok_or_else(|| IslError::Invalid("no output dimensions".into()))?;
    if pos >= size {
        return Err(IslError::Invalid("output dimension out of bounds".into()));
    }
    let shortened = if map.space().is_map() {
        map.try_project_out(MapDim::Out, pos + 1, size - pos - 1)?
            .try_project_out(MapDim::Out, 0, pos)?
    } else {
        map.into_set()
            .try_project_out(crate::SetDim::Set, pos + 1, size - pos - 1)?
            .try_project_out(crate::SetDim::Set, 0, pos)?
            .into_map()
    };
    let (opt, _) = lexopt(shortened, None, maximize)?;
    let mut result = PwAff::empty_in_space(opt.space().clone());
    for (domain, value) in opt.pieces() {
        ctx.check_tick()?;
        result = result.add_piece(domain, value.at(0).clone());
    }
    Ok(result)
}

macro_rules! lexopt_direction {
    ($to_map:expr, $from_map:expr, $result:ty, $dom:ty, $to_set:expr, $max:literal;
     $lex:ident, $try_lex:ident, $partial:ident, $try_partial:ident,
     $pw:ident, $try_pw:ident, $partial_pw:ident, $try_partial_pw:ident,
     $dim:ident, $try_dim:ident) => {
        operation!($lex, $try_lex, $result);
        operation!($partial, $try_partial, ($result, Set), domain: $dom);
        operation!($pw, $try_pw, PwMultiAff);
        operation!($partial_pw, $try_partial_pw, (PwMultiAff, Set), domain: $dom);

        /// Compute the lexicographic optimum over the relation domain.
        ///
        /// # Errors
        ///
        /// Returns an error if the operation fails or is interrupted.
        pub fn $try_lex(self) -> IslResult<$result> {
            Ok($from_map(lexopt_graph(self.$try_pw()?)?))
        }

        /// Compute the optimum on the supplied domain and the inputs with no solution.
        ///
        /// # Errors
        ///
        /// Returns an error for incompatible spaces or interruption.
        ///
        /// # Panics
        ///
        /// Panics if the operands belong to different contexts.
        pub fn $try_partial(self, domain: $dom) -> IslResult<($result, Set)> {
            self.ctx().assert_same(domain.ctx());
            let (opt, empty) = self.$try_partial_pw(domain)?;
            Ok(($from_map(lexopt_graph(opt)?), empty))
        }

        /// Compute the lexicographic optimum as a piecewise multi-affine function.
        ///
        /// # Errors
        ///
        /// Returns an error if the operation fails or is interrupted.
        pub fn $try_pw(self) -> IslResult<PwMultiAff> {
            Ok(lexopt($to_map(self), None, $max)?.0)
        }

        /// Compute the piecewise multi-affine optimum and the inputs with no solution.
        ///
        /// # Errors
        ///
        /// Returns an error for incompatible spaces or interruption.
        ///
        /// # Panics
        ///
        /// Panics if the operands belong to different contexts.
        pub fn $try_partial_pw(self, domain: $dom) -> IslResult<(PwMultiAff, Set)> {
            self.ctx().assert_same(domain.ctx());
            let (opt, empty) = lexopt($to_map(self), Some($to_set(domain)), $max)?;
            Ok((opt, empty.expect("partial lexopt remainder")))
        }

        /// Compute the optimum of one output coordinate.
        ///
        /// # Panics
        ///
        /// Panics for an invalid dimension range or if the operation fails.
        #[must_use]
        #[track_caller]
        pub fn $dim(self, pos: usize) -> PwAff {
            self.$try_dim(pos).expect("dimension optimization failed")
        }

        /// Compute the optimum of one output coordinate.
        ///
        /// # Errors
        ///
        /// Returns an error for an invalid dimension range or interruption.
        pub fn $try_dim(self, pos: usize) -> IslResult<PwAff> {
            dimension_optimum($to_map(self), pos, $max)
        }
    };
}

macro_rules! lexopt_methods {
    ($to_map:expr, $from_map:expr, $result:ty, $dom:ty, $to_set:expr) => {
        lexopt_direction!($to_map, $from_map, $result, $dom, $to_set, false;
            lexmin, try_lexmin, partial_lexmin, try_partial_lexmin,
            lexmin_pw_multi_aff, try_lexmin_pw_multi_aff, partial_lexmin_pw_multi_aff, try_partial_lexmin_pw_multi_aff,
            dim_min, try_dim_min);
        lexopt_direction!($to_map, $from_map, $result, $dom, $to_set, true;
            lexmax, try_lexmax, partial_lexmax, try_partial_lexmax,
            lexmax_pw_multi_aff, try_lexmax_pw_multi_aff, partial_lexmax_pw_multi_aff, try_partial_lexmax_pw_multi_aff,
            dim_max, try_dim_max);
    };
}

impl BasicMap {
    lexopt_methods!(
        Map::from_basic_map,
        core::convert::identity,
        Map,
        BasicSet,
        Set::from_basic_set
    );
}

impl Map {
    lexopt_methods!(
        core::convert::identity,
        core::convert::identity,
        Map,
        Set,
        core::convert::identity
    );
}

impl BasicSet {
    lexopt_methods!(
        |set: BasicSet| Set::from_basic_set(set).into_map(),
        Map::into_set,
        Set,
        BasicSet,
        Set::from_basic_set
    );
}

impl Set {
    lexopt_methods!(
        Set::into_map,
        Map::into_set,
        Set,
        Set,
        core::convert::identity
    );
}

/// Look for an isolated pair of opposite bounds on an output coordinate.
fn opposite_bound(
    data: &BasicRelationData,
    out: usize,
    parameters: usize,
    context_start: usize,
    upper: bool,
    width: Option<&Int>,
    tick: &mut Tick<'_>,
) -> IslResult<Option<Vec<Int>>> {
    let first = 1 + parameters;
    for i in 0..data.ineq.rows() {
        tick()?;
        let a = data.ineq.row(i);
        let coeff = if upper { -&a[out] } else { a[out].clone() };
        if width.map_or(coeff <= 1, |_| coeff != 1)
            || seq::any_non_zero(&a[first..out])
            || seq::any_non_zero(&a[out + 1..context_start])
        {
            continue;
        }
        for j in 0..data.ineq.rows() {
            tick()?;
            let b = data.ineq.row(j);
            if &a[0] + &b[0] < *width.unwrap_or(&coeff)
                && a[1..].iter().zip(&b[1..]).all(|(a, b)| a == &-b)
            {
                return Ok(Some(a.to_vec()));
            }
        }
    }
    Ok(None)
}

fn install_context_div(
    data: &mut BasicRelationData,
    domain: &mut BasicRelationData,
    parameters: usize,
    mut div: Vec<Int>,
    tick: &mut Tick<'_>,
) -> IslResult<usize> {
    tick()?;
    simplify::normalize_div_expression(&mut div);
    let context_start = data.eq.columns() - domain.div.rows();
    for i in 0..domain.div.rows() {
        tick()?;
        if domain.div.row(i) == div {
            return Ok(context_start + i);
        }
    }
    let new_context_div = domain.alloc_div();
    let new_data_div = data.alloc_div();
    div.push(Int::zero());
    domain.div.row_mut(new_context_div).clone_from_slice(&div);
    simplify::add_div_constraints(domain, new_context_div);
    let full = data.div.row_mut(new_data_div);
    full[..=1 + parameters].clone_from_slice(&div[..=1 + parameters]);
    full[context_start + 1..].clone_from_slice(&div[2 + parameters..]);
    Ok(data.eq.columns() - 1)
}

/// When a bounded output is restricted to a residue class by an equality,
/// express it in terms of a division of the input part of that equality.
fn output_mod_eq(
    data: &mut BasicRelationData,
    domain: &mut BasicRelationData,
    out: usize,
    parameters: usize,
    tick: &mut Tick<'_>,
) -> IslResult<bool> {
    let first = 1 + parameters;
    for i in 0..data.eq.rows() {
        tick()?;
        let eq = data.eq.row(i);
        let m = eq[out].abs();
        if m.is_zero() {
            continue;
        }
        let mut period = Int::zero();
        for (j, coeff) in eq.iter().enumerate().skip(first) {
            tick()?;
            if j != out {
                period = period.gcd(coeff);
            }
        }
        if period <= m || !period.is_divisible_by(&m) {
            continue;
        }
        let modulus = period.div_exact(&m);
        let Some(lower) = opposite_bound(
            data,
            out,
            parameters,
            data.eq.columns(),
            false,
            Some(&modulus),
            tick,
        )?
        else {
            continue;
        };
        let mut numerator = eq[..first].to_vec();
        if eq[out] > 0 {
            seq::neg(&mut numerator);
        }
        let mut definition = Vec::with_capacity(1 + domain.eq.columns());
        definition.push(period.clone());
        for (f, g) in numerator.iter().zip(&lower[..first]) {
            tick()?;
            definition.push(f + &(g * &m));
        }
        definition.resize(1 + domain.eq.columns(), Int::zero());
        let div = install_context_div(data, domain, parameters, definition, tick)?;
        // The added equality is implied by the original equality and both
        // bounds. Keep them to retain any restrictions on the input residue.
        let mut equivalent = vec![Int::zero(); data.eq.columns()];
        equivalent[..first].clone_from_slice(&numerator);
        equivalent[out] = -&m;
        equivalent[div] -= &period;
        data.eq.push(equivalent);
        return Ok(true);
    }
    Ok(false)
}

/// Detect a remainder expression encoded by a floor definition and a bound
/// on its remainder, and constrain the bounded output to that expression.
fn output_mod_ineq(
    data: &mut BasicRelationData,
    domain: &mut BasicRelationData,
    out: usize,
    parameters: usize,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    let first = 1 + parameters;
    let locals = data.eq.columns() - data.div.rows();
    for i in 0..data.ineq.rows() {
        tick()?;
        let row = data.ineq.row(i);
        if row[out].is_zero()
            || seq::any_non_zero(&row[first..out])
            || seq::any_non_zero(&row[out + 1..locals])
        {
            continue;
        }
        let Some(e) = seq::last_non_zero(&row[locals..]) else {
            continue;
        };
        let coeff = &row[locals + e];
        let div = data.div.row(e);
        let m = row[out].abs();
        if *coeff >= 0
            || *coeff != -&div[0]
            || !coeff.is_divisible_by(&m)
            || seq::any_non_zero(&row[locals..locals + e])
            || row[1..locals + e] != div[2..=locals + e]
        {
            continue;
        }
        let modulus = div[0].div_exact(&m);
        let last_residue = &modulus - &Int::one();
        if modulus <= 1 || row[0] > &div[1] - &(&last_residue * &m) {
            continue;
        }
        let Some(lower) = opposite_bound(
            data,
            out,
            parameters,
            data.eq.columns(),
            false,
            Some(&modulus),
            tick,
        )?
        else {
            continue;
        };
        let sign = if row[out] > 0 {
            Int::one()
        } else {
            -Int::one()
        };
        let mut f = vec![m];
        f.extend_from_slice(&div[1..=first]);
        f.resize(1 + domain.eq.columns(), Int::zero());
        let floor = install_context_div(data, domain, parameters, f, tick)?;

        let mut remainder = vec![Int::zero(); 1 + domain.eq.columns()];
        remainder[0] = modulus.clone();
        remainder[1..=first].clone_from_slice(&lower[..first]);
        remainder[1] += &(&sign * &last_residue);
        let context_start = data.eq.columns() - domain.div.rows();
        remainder[first + 1 + floor - context_start] = -&sign;
        let mod_div = install_context_div(data, domain, parameters, remainder, tick)?;
        let mut eq = vec![Int::zero(); data.eq.columns()];
        eq[0] = &sign * &last_residue;
        eq[floor] -= &sign;
        eq[mod_div] -= &modulus;
        eq[out] -= &Int::one();
        data.eq.push(eq);
        break;
    }
    Ok(())
}

/// Introduce context divisions for outputs already defined by their bounds.
fn introduce_output_divs(
    data: &mut BasicRelationData,
    domain: &mut BasicRelationData,
    parameters: usize,
    outputs: usize,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    if data.flags.get().contains(F::RATIONAL) || simplify::plain_is_empty(data) {
        return Ok(());
    }
    let first = 1 + parameters;
    for out in first..first + outputs {
        tick()?;
        let context_start = data.eq.columns() - domain.div.rows();
        let Some(upper) = opposite_bound(data, out, parameters, context_start, true, None, tick)?
        else {
            if !output_mod_eq(data, domain, out, parameters, tick)? {
                output_mod_ineq(data, domain, out, parameters, tick)?;
            }
            continue;
        };
        let definition: Vec<_> = core::iter::once(-&upper[out])
            .chain(
                upper[..first]
                    .iter()
                    .chain(&upper[context_start..])
                    .cloned(),
            )
            .collect();
        let div = install_context_div(data, domain, parameters, definition, tick)?;
        let mut eq = vec![Int::zero(); data.eq.columns()];
        eq[out] = Int::one();
        eq[div] -= &Int::one();
        data.eq.push(eq);
    }
    Ok(())
}

/// Identify the inequalities with the same output coefficients whose input
/// variables occur only in those inequalities.
fn parallel_constraints(
    data: &BasicRelationData,
    parameters: usize,
    outputs: usize,
    tick: &mut Tick<'_>,
) -> IslResult<Vec<usize>> {
    use std::collections::BTreeMap;

    let first_out = 1 + parameters;
    let end_out = first_out + outputs;
    let mut occurrences = vec![0; parameters];
    for i in 0..data.ineq.rows() {
        tick()?;
        for (count, value) in occurrences.iter_mut().zip(&data.ineq.row(i)[1..first_out]) {
            tick()?;
            *count += usize::from(!value.is_zero());
        }
    }
    let mut groups: BTreeMap<&[Int], Vec<usize>> = BTreeMap::new();
    let mut selected = None;
    for i in 0..data.ineq.rows() {
        tick()?;
        let row = data.ineq.row(i);
        let output = &row[first_out..end_out];
        if !seq::any_non_zero(output) || seq::any_non_zero(&row[end_out..]) {
            continue;
        }
        if occurrences
            .iter()
            .zip(&row[1..first_out])
            .any(|(&count, c)| count != 1 && !c.is_zero())
        {
            continue;
        }
        let rows = groups.entry(output).or_default();
        rows.push(i);
        if rows.len() == 2 && selected.is_none() {
            selected = Some(output);
        }
    }
    Ok(selected.map_or_else(Vec::new, |key| groups.remove(key).expect("parallel group")))
}

/// Replace parallel bounds `a x + b_i(p) >= 0` by `a x + u >= 0` and
/// `u <= b_i(p)`, solve in the extended domain, then plug in `min_i b_i(p)`.
fn solve_symmetric(
    mut data: BasicRelationData,
    space: &Space,
    group: &[usize],
    maximize: bool,
    tick: &mut Tick<'_>,
) -> IslResult<PwMultiAff> {
    tick()?;
    let ctx = space.ctx();
    let layout = data.layout();
    let parameters = layout.parameters + layout.inputs;
    let first = 1 + parameters;
    let mut bounds = Vec::with_capacity(group.len());
    let output = data.ineq.row(group[0])[first..].to_vec();
    for &row in group {
        tick()?;
        bounds.push(data.ineq.row(row)[..first].to_vec());
    }
    for &row in group.iter().rev() {
        tick()?;
        data.ineq.drop_rows(row, 1);
    }
    let extended = if space.is_map() {
        space.clone()
    } else {
        space.clone().from_range_raw()
    }
    .insert_dims(SpaceDim::In, layout.inputs, 1);
    data.insert_columns(first, 1);
    data.update_layout(layout_for_space(&extended, layout.locals));
    data.clear_flags(F::CONSTRAINT_FACTS | F::COORDINATE_FACTS | F::FINAL);
    *data.sample.get_mut() = None;
    let mut row = vec![Int::zero(); data.eq.columns()];
    row[first] = Int::one();
    row[first + 1..].clone_from_slice(&output);
    data.ineq.push(row);
    for bound in &bounds {
        tick()?;
        let mut row = vec![Int::zero(); data.eq.columns()];
        row[..first].clone_from_slice(bound);
        row[first] = -Int::one();
        data.ineq.push(row);
    }
    let extended_domain = expression_domain_space(&extended);
    let extended_map = BasicMap::from_core(RelationCore::from_data(extended, data));
    let optimum = solve_basic(&extended_map, maximize, tick)?;
    let original_domain = expression_domain_space(space);
    let parameter_only = original_domain.is_params();
    let mapping_space = if parameter_only {
        extended_domain
    } else {
        MapSpace::from_domain_and_range(
            SetSpace::try_from_space(original_domain.clone()).expect("domain space"),
            SetSpace::try_from_space(extended_domain).expect("extended domain"),
        )
        .into_space()
    };
    let local = LocalSpace::from(original_domain.clone());
    let mut identity = Vec::with_capacity(layout.inputs + 1);
    for i in 0..layout.inputs {
        tick()?;
        let mut coefficients = vec![Int::zero(); first];
        coefficients[1 + layout.parameters + i] = Int::one();
        identity.push(Aff::from_coefficients(
            local.clone(),
            1,
            IntVec::from_ints(ctx, coefficients),
        ));
    }
    let mut result = PwMultiAff::empty_in_space(space.clone(), None);
    for (i, bound) in bounds.iter().enumerate() {
        tick()?;
        let cell_layout = layout_for_space(&original_domain, 0);
        let mut cell = BasicRelationData::new(cell_layout, DenseRows::empty(first + 1));
        for (j, other) in bounds.iter().enumerate() {
            tick()?;
            if i == j {
                continue;
            }
            let mut row = Vec::with_capacity(first);
            for (current, alternative) in bound.iter().zip(other) {
                tick()?;
                row.push(alternative - current);
            }
            if j < i {
                row[0] -= &Int::one();
            }
            cell.ineq.push(row);
        }
        let cell = domain_set(cell, original_domain.clone(), tick)?;
        let mut values = identity.clone();
        values.push(Aff::from_coefficients(
            local.clone(),
            1,
            IntVec::from_ints(ctx, bound.clone()),
        ));
        let minimum = MultiAff::new_in_space(mapping_space.clone(), values);
        let part = optimum
            .clone()
            .try_pullback_multi_aff(minimum)?
            .try_intersect_domain(cell)?;
        result = result.try_add_disjoint(part)?;
    }
    Ok(result)
}

fn detect_nonnegative_parameters(
    tab: &mut Tab,
    domain: &PipDomain,
    ctx: &Context,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    for (i, var) in (0..tab.n_param)
        .chain(tab.var.len() - tab.n_div..tab.var.len())
        .enumerate()
    {
        tick()?;
        let mut negative = vec![Int::zero(); domain.data.eq.columns()];
        negative[0] = -Int::one();
        negative[i + 1] = -Int::one();
        if domain.test_ineq(negative, ctx, tick)?.empty && !tab.rational {
            tab.var[var].is_nonneg = true;
        }
        tab.var[var].frozen = true;
    }
    Ok(())
}

/// Tableau for lexicographic optimization over nonnegative variables.
pub(crate) struct TabLexmin {
    tab: Tab,
}

#[allow(dead_code)] // The incremental interface is also used by the scheduling engine.
impl TabLexmin {
    pub(crate) fn from_basic_set(set: &BasicSet, tick: &mut Tick<'_>) -> IslResult<Self> {
        let data = set.clone().into_core();
        Ok(Self {
            tab: tab_for_lexmin(data.data(), 0, 0, false, false, tick)?,
        })
    }

    pub(crate) fn dim(&self) -> usize {
        self.tab.var.len()
    }

    pub(crate) fn add_eq(&mut self, line: &[Int], tick: &mut Tick<'_>) -> IslResult<()> {
        tick()?;
        if line.len() != self.dim() + 1 {
            return Err(IslError::Invalid("lexmin equality width differs".into()));
        }
        if self.tab.empty {
            return Ok(());
        }
        let negative: Vec<_> = line.iter().map(core::ops::Neg::neg).collect();
        add_lexmin_ineq(&mut self.tab, &negative, tick)?;
        if !self.tab.empty {
            add_lexmin_ineq(&mut self.tab, line, tick)?;
        }
        Ok(())
    }

    pub(crate) fn cut_to_integer(&mut self, tick: &mut Tick<'_>) -> IslResult<()> {
        cut_to_integer_lexmin(&mut self.tab, CutStrategy::One, tick)
    }

    pub(crate) fn solution(&self) -> Vec<Int> {
        if self.tab.empty {
            Vec::new()
        } else {
            self.tab.get_sample_value()
        }
    }
}

pub(crate) struct TrivialRegion {
    pub(crate) first: usize,
    pub(crate) directions: super::raw_mat::RawMat,
}

fn first_trivial_region(
    sample: &[Int],
    regions: &[TrivialRegion],
    tick: &mut Tick<'_>,
) -> IslResult<Option<usize>> {
    let mut trivial = None;
    for (i, region) in regions.iter().enumerate() {
        tick()?;
        let start = 1 + region.first;
        let mut is_trivial = region.directions.rows() != 0;
        for j in 0..region.directions.rows() {
            tick()?;
            if !seq::inner_product(
                region.directions.row(j),
                &sample[start..start + region.directions.columns()],
            )
            .is_zero()
            {
                is_trivial = false;
                break;
            }
        }
        if is_trivial {
            trivial = Some(i);
            break;
        }
    }
    Ok(trivial)
}

/// Find a sample nontrivial on every region, preferring samples with more
/// leading zero optimization coordinates.
#[allow(dead_code)] // The scheduling engine uses the nontrivial-region search.
pub(crate) fn non_trivial_lexmin(
    set: &BasicSet,
    optimized: usize,
    regions: &[TrivialRegion],
    mut conflict: Option<&mut Conflict<'_>>,
    tick: &mut Tick<'_>,
) -> IslResult<Vec<Int>> {
    enum Search {
        Solve(Tab),
        Split {
            tab: Tab,
            region: usize,
            side: usize,
        },
    }

    let initial = TabLexmin::from_basic_set(set, tick)?;
    if optimized > initial.dim()
        || regions.iter().any(|region| {
            region.first > initial.dim()
                || region.directions.columns() > initial.dim() - region.first
        })
    {
        return Err(IslError::Invalid(
            "invalid nontrivial region or objective dimensions".into(),
        ));
    }

    let mut best = Vec::new();
    let mut best_zeroes = None;
    let mut search = vec![Search::Solve(initial.tab)];
    while let Some(next) = search.pop() {
        tick()?;
        match next {
            Search::Solve(mut tab) => {
                cut_to_integer_reporting(&mut tab, CutStrategy::One, &mut conflict, tick)?;
                if tab.empty {
                    continue;
                }
                let sample = tab.get_sample_value();
                let trivial = first_trivial_region(&sample, regions, tick)?;
                if let Some(region) = trivial {
                    search.push(Search::Split {
                        tab,
                        region,
                        side: 0,
                    });
                } else {
                    let zeroes = sample[1..=optimized]
                        .iter()
                        .take_while(|a| a.is_zero())
                        .count();
                    if best_zeroes.is_none_or(|old| zeroes > old) {
                        best = sample;
                        best_zeroes = Some(zeroes);
                    }
                    if zeroes == optimized {
                        break;
                    }
                }
            }
            Search::Split {
                mut tab,
                region,
                side,
            } => {
                let directions = &regions[region].directions;
                if side == 2 * directions.rows() {
                    continue;
                }
                if let Some(zeroes) = best_zeroes {
                    for column in 1..=zeroes + 1 {
                        tick()?;
                        let mut line = vec![Int::zero(); 1 + tab.var.len()];
                        line[column] = -Int::one();
                        add_lexmin_ineq_reporting(&mut tab, &line, &mut conflict, tick)?;
                        if tab.empty {
                            break;
                        }
                    }
                }
                if tab.empty {
                    continue;
                }
                search.push(Search::Split {
                    tab: tab.clone(),
                    region,
                    side: side + 1,
                });
                let first = 1 + regions[region].first;
                let mut line = vec![Int::zero(); 1 + tab.var.len()];
                for previous in 0..side / 2 {
                    tick()?;
                    line[first..first + directions.columns()]
                        .clone_from_slice(directions.row(previous));
                    add_lexmin_eq(&mut tab, &line, tick)?;
                }
                line[first..first + directions.columns()]
                    .clone_from_slice(directions.row(side / 2));
                if side % 2 != 0 {
                    seq::neg(&mut line);
                }
                line[0] = -Int::one();
                add_lexmin_ineq_reporting(&mut tab, &line, &mut conflict, tick)?;
                search.push(Search::Solve(tab));
            }
        }
    }
    Ok(best)
}

#[cfg(test)]
mod tests {
    use super::super::raw_mat::RawMat;
    use super::*;
    use crate::Constraint;

    #[test]
    fn branch_and_cut_observes_quota_and_active_cancellation() {
        let ctx = Context::new();
        let space = ctx.map_space(0, 1, 1);
        let local = LocalSpace::from(space);
        let basic = BasicMap::from_constraints(
            local.clone(),
            [[0, -1, 3], [0, 0, 1], [0, 1, 0], [7, 0, -1]]
                .map(|row| Constraint::inequality(local.clone(), ctx.int_vec(row)))
                .to_vec(),
        );
        let result = ctx.with_max_operations(32, |_| basic.clone().try_lexmin());
        assert!(matches!(
            result,
            Err(IslError::QuotaExceeded { max_operations: 32 })
        ));
        let space = basic.space().clone();
        let core = basic.clone().into_core();
        let setup = &mut || ctx.check_tick();
        let (data, domain) = prepare(
            core.data().clone(),
            1,
            1,
            &expression_domain_space(&space),
            setup,
        )
        .unwrap();
        let tableau = tab_for_lexmin(&data, 1, domain.div.rows(), true, false, setup).unwrap();
        let domain = PipDomain::new(domain, &ctx, setup).unwrap();
        let token = ctx.cancel_token();
        let mut calls = 0;
        let result = find_solutions(tableau, domain, 1, false, &space, &mut || {
            calls += 1;
            if calls == 30 {
                token.cancel();
            }
            ctx.check_tick()
        });
        assert!(matches!(result, Err(IslError::Aborted)));
        assert_eq!(calls, 30);
        ctx.resume();
        assert!(basic.try_lexmin().is_ok());
    }

    #[test]
    fn nontrivial_region_search_checks_both_sides() {
        let ctx = Context::new();
        let local = LocalSpace::from(ctx.set_space(0, 2));
        let set = BasicSet::from_constraints(
            local.clone(),
            vec![Constraint::inequality(local, ctx.int_vec([2, -1, -1]))],
        );
        let mut dirs = RawMat::zero(1, 2);
        dirs.row_mut(0).clone_from_slice(&[Int::one(), -Int::one()]);
        let tick = &mut || ctx.check_tick();
        let solution = non_trivial_lexmin(
            &set,
            2,
            &[TrivialRegion {
                first: 0,
                directions: dirs,
            }],
            None,
            tick,
        )
        .unwrap();
        assert_eq!(solution, [Int::one(), Int::zero(), Int::one()]);
    }
}
