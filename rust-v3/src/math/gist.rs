//! Simplification under a polyhedral context, including lattice stride reduction.

use super::{
    BasicMap, BasicMapFlags as F, BasicRelationData, BasicSet, Map, RelationCore, Set, UnionCore,
    algebra,
};
use crate::math::{
    Tick, affine_hull, equalities,
    raw_mat::RawMat,
    seq, simplify,
    tab::{self, Tab},
};
use crate::storage::{DenseRows, RowLayout};
use crate::{GbrMode, IslError, IslResult, LocalSpace, SetDim, Space};
use std::collections::HashMap;

fn involved(rows: &DenseRows, relevant: &mut [bool], tick: &mut Tick<'_>) -> IslResult<()> {
    for i in 0..rows.rows() {
        mark_involved(rows.row(i), relevant, tick)?;
    }
    Ok(())
}

fn mark_involved(
    row: &[crate::int::Int],
    relevant: &mut [bool],
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    tick()?;
    for (coefficient, mark) in row[1..].iter().zip(relevant) {
        *mark |= !coefficient.is_zero();
    }
    Ok(())
}

fn mark_shifted(
    inequalities: &RawMat,
    context: &BasicRelationData,
    tick: &mut Tick<'_>,
) -> IslResult<Vec<Option<usize>>> {
    let mut bounds = HashMap::new();
    for i in 0..context.ineq.rows() {
        tick()?;
        let row = context.ineq.row(i);
        bounds
            .entry(&row[1..])
            .and_modify(|constant| {
                *constant = std::cmp::min(*constant, &row[0]);
            })
            .or_insert(&row[0]);
    }
    (0..inequalities.rows())
        .map(|i| {
            tick()?;
            let row = inequalities.row(i);
            let constant_true = !seq::any_non_zero(&row[1..]) && row[0] >= 0;
            let implied = bounds.get(&row[1..]).is_some_and(|&bound| row[0] >= *bound);
            Ok((!constant_true && !implied).then_some(0))
        })
        .collect()
}

fn update_inequalities(
    data: &mut BasicRelationData,
    indices: &[Option<usize>],
    tab: Option<&Tab>,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    if tab.is_some_and(|tab| tab.empty) {
        simplify::set_to_empty(data);
        return Ok(());
    }
    let mut found_equality = false;
    for (i, index) in indices.iter().enumerate().rev() {
        tick()?;
        match (index, tab) {
            (None, _) => simplify::drop_inequality(data, i),
            (Some(index), Some(tab)) if tab.is_equality(*index) => {
                found_equality = true;
                data.inequality_to_equality(i);
            }
            (Some(index), Some(tab)) if tab.is_redundant(*index) => {
                simplify::drop_inequality(data, i);
            }
            _ => {}
        }
    }
    if found_equality {
        simplify::gauss(data, &mut *tick)?;
    }
    simplify::finalize(data, tick)
}

fn gist_full(
    data: &mut BasicRelationData,
    inequalities: &RawMat,
    mut context: BasicRelationData,
    space: &Space,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    if inequalities.rows() == 0 || simplify::plain_is_universe(&context) {
        return Ok(());
    }
    let mut indices = mark_shifted(inequalities, &context, tick)?;
    if indices.iter().all(Option::is_none) {
        return update_inequalities(data, &indices, None, tick);
    }
    let mut relevant = vec![false; context.layout().variable_width()];
    for (i, _) in indices
        .iter()
        .enumerate()
        .filter(|(_, index)| index.is_some())
    {
        mark_involved(inequalities.row(i), &mut relevant, tick)?;
    }
    simplify::drop_unrelated_constraints(&mut context, relevant, &mut *tick)?;
    if simplify::plain_is_universe(&context) {
        return update_inequalities(data, &indices, None, tick);
    }
    let mut tab = Tab::from_basic_map(&context, false, tick)?;
    for i in 0..context.ineq.rows() {
        tick()?;
        tab.freeze_constraint(tab.n_eq + i);
    }
    tab.extend_cons(inequalities.rows());
    for (i, index) in indices
        .iter_mut()
        .enumerate()
        .filter(|(_, index)| index.is_some())
    {
        tick()?;
        if tab.empty {
            break;
        }
        *index = Some(tab.n_eq + context.ineq.rows());
        let row = inequalities.row(i);
        context.ineq.push(row.to_vec());
        tab.add_ineq(row, tick)?;
    }
    if !tab.empty {
        tab.detect_implicit_equalities(tick)?;
        tab.detect_redundant(tick)?;
        let rational = context.flags.get().contains(F::RATIONAL);
        // A feasible rational counterexample can still have no integer witness.
        // Walk in reverse order so mutually redundant rows preserve the earlier one.
        for index in indices.iter().rev().flatten().copied() {
            tick()?;
            if rational || tab.is_redundant(index) {
                continue;
            }
            let mut test = context.clone();
            test.clear_flags(F::CONSTRAINT_FACTS | F::COORDINATE_FACTS);
            let row = test.ineq.row_mut(index - tab.n_eq);
            seq::neg(row);
            row[0] -= &crate::int::Int::one();
            tab.update_basic_map(&mut test, tick)?;
            if RelationCore::semantic_is_empty(&RelationCore::from_data(space.clone(), test), tick)?
            {
                tab.con[index].is_redundant = true;
            }
        }
    }
    update_inequalities(data, &indices, Some(&tab), tick)?;
    data.set_flags(F::NO_IMPLICIT | F::NO_REDUNDANT);
    Ok(())
}

fn restrict_equalities(
    data: &mut BasicRelationData,
    mut context: BasicRelationData,
    relevant: &[bool],
    gbr: GbrMode,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    affine_hull::basic_affine_hull(&mut context, gbr, tick)?;
    for (position, involved) in relevant.iter().enumerate() {
        tick()?;
        if !involved {
            simplify::eliminate_vars(&mut context, position, 1, tick)?;
        }
    }
    let mut pivots = vec![None; relevant.len()];
    for i in 0..context.eq.rows() {
        let row = context.eq.row(i);
        if let Some(last) = seq::last_non_zero(&row[1..]) {
            pivots[last] = Some(row);
        }
    }
    for rows in [&mut data.eq, &mut data.ineq] {
        for i in 0..rows.rows() {
            tick()?;
            let row = rows.row_mut(i);
            for (position, pivot) in pivots.iter().enumerate().rev() {
                if let Some(pivot) = pivot {
                    seq::elim(row, pivot, position + 1, None);
                }
            }
        }
    }
    *data.sample.get_mut() = None;
    data.clear_flags(F::COORDINATE_FACTS | F::CONSTRAINT_FACTS);
    simplify::simplify(data, tick)?;
    simplify::finalize(data, tick)?;
    data.set_flags(F::NO_IMPLICIT | F::NO_REDUNDANT);
    Ok(())
}

fn underlying_gist(
    mut set: BasicSet,
    context: &BasicSet,
    tick: &mut Tick<'_>,
) -> IslResult<BasicSet> {
    let space = set.space().clone();
    let gbr = set.ctx().gbr();
    let data = RelationCore::make_mut(&mut set.core).data_mut();
    let mut context = context.core.data.clone();
    let mut relevant = vec![false; data.layout().variable_width()];
    involved(&data.eq, &mut relevant, tick)?;
    involved(&data.ineq, &mut relevant, tick)?;
    simplify::drop_unrelated_constraints(&mut context, relevant, &mut *tick)?;
    affine_hull::detect_equalities(data, gbr, tick)?;
    affine_hull::detect_equalities(&mut context, gbr, tick)?;
    if simplify::plain_is_empty(data) || simplify::plain_is_empty(&context) {
        simplify::set_to_empty(data);
        return Ok(set);
    }
    let mut affine = data.clone();
    simplify::plain_affine_hull(&mut affine, &mut *tick)?;
    for i in 0..context.eq.rows() {
        tick()?;
        affine.eq.push(context.eq.row(i).to_vec());
    }
    simplify::gauss(&mut affine, &mut *tick)?;
    if simplify::plain_is_empty(&affine) {
        simplify::set_to_empty(data);
        return Ok(set);
    }
    simplify::sort_constraints(data);
    let width = data.ineq.columns();
    let inequalities = simplify::matrix_from_rows(&data.ineq, 0..data.ineq.rows(), width);
    if affine.eq.rows() == 0 {
        gist_full(data, &inequalities, context, &space, tick)?;
        return Ok(set);
    }
    let matrix = simplify::matrix_from_rows(&affine.eq, 0..affine.eq.rows(), width);
    let (transform, _) = equalities::variable_compression(&matrix, false, &mut *tick)?;
    if transform.columns() == 0 {
        simplify::set_to_empty(data);
        return Ok(set);
    }
    let mut compressed = context.clone();
    equalities::basic_set_preimage_mat(&mut compressed, &transform, tick)?;
    if simplify::plain_is_empty(&compressed) {
        simplify::set_to_empty(data);
        return Ok(set);
    }
    // Test transformed inequalities while retaining the original coordinates
    // in the returned set. Transfer any integer tightening back to those rows.
    let mut inequalities = inequalities.product(&transform, &mut *tick)?;
    for i in 0..inequalities.rows() {
        tick()?;
        let row = inequalities.row_mut(i);
        let gcd = seq::gcd(&row[1..]);
        if gcd > 1 {
            let remainder = row[0].mod_floor(&gcd);
            row[0] = row[0].div_floor(&gcd);
            for coefficient in &mut row[1..] {
                *coefficient = coefficient.div_exact(&gcd);
            }
            data.ineq.row_mut(i)[0] -= &remainder;
        }
    }
    let compressed_space = space
        .ctx()
        .set_space(0, transform.columns() - 1)
        .into_space();
    let mut relevant = vec![false; data.layout().variable_width()];
    involved(&data.eq, &mut relevant, tick)?;
    involved(&data.ineq, &mut relevant, tick)?;
    gist_full(data, &inequalities, compressed, &compressed_space, tick)?;
    if !simplify::plain_is_empty(data) {
        restrict_equalities(data, context, &relevant, gbr, tick)?;
    }
    Ok(set)
}

fn stride_count(data: &BasicRelationData, width: usize) -> usize {
    (0..data.eq.rows())
        .take_while(|&i| seq::any_non_zero(&data.eq.row(i)[width..]))
        .count()
}

fn gist_strides(
    data: &mut BasicRelationData,
    context: &BasicRelationData,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    simplify::gauss(data, &mut *tick)?;
    let mut context = context.clone();
    simplify::gauss(&mut context, &mut *tick)?;
    let width = data.eq.columns() - data.div.rows();
    let n = stride_count(data, width);
    let m = stride_count(&context, width);
    if n == 0 || m == 0 {
        return Ok(());
    }
    let mut pure = BasicRelationData::new(
        RowLayout::for_set(0, width - 1, 0),
        DenseRows::empty(width + 1),
    );
    for (rows, start) in [(&data.eq, n), (&context.eq, m)] {
        for i in start..rows.rows() {
            tick()?;
            pure.eq.push(rows.row(i)[..width].to_vec());
        }
    }
    simplify::gauss(&mut pure, &mut *tick)?;
    let pure = simplify::matrix_from_rows(&pure.eq, 0..pure.eq.rows(), width);
    let (transform, _) = equalities::variable_compression(&pure, false, &mut *tick)?;
    if transform.columns() == 0 {
        return Ok(());
    }
    let base =
        simplify::matrix_from_rows(&context.eq, 0..m, width).product(&transform, &mut *tick)?;
    let mut locals = RawMat::zero(m, context.div.rows());
    for i in 0..m {
        tick()?;
        locals
            .row_mut(i)
            .clone_from_slice(&context.eq.row(i)[width..]);
    }
    let lattice = equalities::parameter_compression_ext(&base, locals, &mut *tick)?;
    let transform = transform.product(&lattice, &mut *tick)?;
    let compressed =
        simplify::matrix_from_rows(&data.eq, 0..n, width).product(&transform, &mut *tick)?;
    let mut changed = false;
    for i in 0..n {
        tick()?;
        let row = data.eq.row_mut(i);
        let Some(div) = seq::first_non_zero(&row[width..]) else {
            continue;
        };
        if seq::any_non_zero(&row[width + div + 1..]) {
            continue;
        }
        let coefficient = &mut row[width + div];
        let mut divisor = coefficient.gcd(&seq::gcd(compressed.row(i)));
        // Use gcds to remove prime powers that only partially divide the stride.
        loop {
            tick()?;
            let incomplete = divisor.gcd(&coefficient.div_exact(&divisor));
            if incomplete == 1 {
                break;
            }
            divisor = divisor.div_exact(&incomplete);
        }
        if divisor > 1 {
            changed = true;
            *coefficient = coefficient.div_exact(&divisor);
            seq::clr(data.div.row_mut(div));
        }
    }
    if changed {
        data.clear_flags(F::COORDINATE_FACTS | F::CONSTRAINT_FACTS);
        *data.sample.get_mut() = None;
        simplify::gauss(data, &mut *tick)?;
    }
    Ok(())
}

fn basic_gist(
    mut map: BasicMap,
    mut context: BasicMap,
    tick: &mut Tick<'_>,
) -> IslResult<BasicMap> {
    tick()?;
    if map.space() != context.space() {
        return Err(IslError::Invalid(
            "gist context has a different space".into(),
        ));
    }
    if map.plain_is_universe() {
        return Ok(map);
    }
    if context.plain_is_empty() {
        return Ok(universe(map.space())
            .basic_maps()
            .next()
            .expect("universe disjunct"));
    }
    if map.plain_is_empty() {
        return Ok(map);
    }
    let data = RelationCore::make_mut(&mut map.core).data_mut();
    let ctx_data = RelationCore::make_mut(&mut context.core).data_mut();
    tab::remove_redundancies(data, tick)?;
    tab::remove_redundancies(ctx_data, tick)?;
    simplify::order_divs(data, &mut *tick)?;
    simplify::align_divs(ctx_data, data, &mut *tick)?;
    let total = data.layout().variable_width();
    let extra = ctx_data.div.rows() - data.div.rows();
    let has_divs = ctx_data.div.rows() != 0;
    let underlying = map.clone().underlying_set().add_set_dims(extra);
    let underlying = underlying_gist(underlying, &context.clone().underlying_set(), tick)?
        .try_project_out(SetDim::Set, total, extra)?;
    if underlying.core.data.eq.rows() == 0 || !has_divs || underlying.plain_is_empty() {
        return algebra::overlying(underlying.core, map.core, tick).map(BasicMap::from_core);
    }
    let mut eq = underlying.clone();
    RelationCore::make_mut(&mut eq.core)
        .data_mut()
        .ineq
        .drop_rows(0, underlying.core.data.ineq.rows());
    let mut ineq = underlying;
    let data = RelationCore::make_mut(&mut ineq.core).data_mut();
    data.eq.drop_rows(0, data.eq.rows());
    let mut eq = algebra::overlying(eq.core, map.core.clone(), tick)?;
    let data = RelationCore::make_mut(&mut eq).data_mut();
    gist_strides(data, context.core.data(), tick)?;
    if data.ineq.rows() != 0 && context.core.data.ineq.rows() != 0 {
        let mut ctx_data = context.core.data.clone();
        simplify::drop_constraints_involving_unknown_divs(&mut ctx_data, tick)?;
        simplify::remove_unknown_divs(&mut ctx_data, &mut *tick)?;
        simplify::order_divs(&mut ctx_data, &mut *tick)?;
        simplify::align_divs(data, &ctx_data, &mut *tick)?;
        simplify::align_divs(&mut ctx_data, data, &mut *tick)?;
        // Remove shifted rows in the underlying space, then restore division bounds.
        let mut underlying = BasicMap::from_core(eq.clone()).underlying_set();
        let data = RelationCore::make_mut(&mut underlying.core).data_mut();
        simplify::drop_shifted_inequalities(data, &ctx_data, tick)?;
        eq = algebra::overlying(underlying.core, eq, tick)?;
    }
    let ineq = algebra::overlying(ineq.core, map.core, tick)?;
    let mut result = algebra::intersect(ineq, eq, None, tick)?;
    let data = RelationCore::make_mut(&mut result).data_mut();
    tab::remove_redundancies(data, tick)?;
    simplify::finalize(data, tick)?;
    Ok(BasicMap::from_core(result))
}

fn universe(space: &Space) -> Map {
    Map::from_basic_map(BasicMap::from_core(crate::cow::new(
        RelationCore::universe(LocalSpace::from(space.clone())),
    )))
}

macro_rules! gist_operation {
    ($name:ident, $fallible:ident, $arg:ty, $doc:literal, |$this:ident, $context:ident| $body:block) => {
        #[doc = $doc]
        ///
        /// # Panics
        ///
        /// Panics if the operands have different contexts, the computation fails, or it is interrupted.
        #[must_use]
        #[track_caller]
        pub fn $name(self, context: impl std::borrow::Borrow<$arg>) -> Self {
            self.$fallible(context)
                .expect(concat!(stringify!($name), " failed"))
        }

        #[doc = $doc]
        ///
        /// # Errors
        ///
        /// Returns an error if the context space is incompatible or the computation fails or is interrupted.
        ///
        /// # Panics
        ///
        /// Panics if the operands belong to different contexts.
        pub fn $fallible(self, context: impl std::borrow::Borrow<$arg>) -> IslResult<Self> {
            let context = context.borrow().clone();
            self.ctx().assert_same(context.ctx());
            let $this = self;
            let $context = context;
            $body
        }
    };
}

impl BasicMap {
    gist_operation!(
        gist,
        try_gist,
        Self,
        "Simplify the basic map under the given context.",
        |map, context| {
            let ctx = map.ctx().clone();
            basic_gist(map, context, &mut || ctx.check_tick())
        }
    );

    gist_operation!(
        gist_domain,
        try_gist_domain,
        BasicSet,
        "Simplify under constraints on the domain.",
        |map, context| {
            map.clone().try_gist(
                universe(map.space())
                    .basic_maps()
                    .next()
                    .expect("universe disjunct")
                    .try_intersect_domain(context)?,
            )
        }
    );

    gist_operation!(
        gist_range,
        try_gist_range,
        BasicSet,
        "Simplify under constraints on the range.",
        |map, context| {
            map.clone().try_gist(
                universe(map.space())
                    .basic_maps()
                    .next()
                    .expect("universe disjunct")
                    .try_intersect_range(context)?,
            )
        }
    );

    gist_operation!(
        gist_params,
        try_gist_params,
        BasicSet,
        "Simplify under constraints on the parameters.",
        |map, context| {
            map.clone().try_gist(
                universe(map.space())
                    .basic_maps()
                    .next()
                    .expect("universe disjunct")
                    .try_intersect_params(context)?,
            )
        }
    );
}

impl BasicSet {
    gist_operation!(
        gist,
        try_gist,
        Self,
        "Simplify the basic set under the given context.",
        |set, context| {
            set.into_basic_map()
                .try_gist(context.into_basic_map())
                .map(BasicMap::into_basic_set)
        }
    );

    gist_operation!(
        gist_params,
        try_gist_params,
        Self,
        "Simplify under constraints on the parameters.",
        |set, context| {
            set.into_basic_map()
                .try_gist_params(context)
                .map(BasicMap::into_basic_set)
        }
    );
}

impl Map {
    gist_operation!(
        gist_basic_map,
        try_gist_basic_map,
        BasicMap,
        "Simplify each disjunct under a basic context.",
        |map, context| {
            let ctx = map.ctx().clone();
            let tick = &mut || ctx.check_tick();
            tick()?;
            if context.plain_is_empty() {
                return Ok(universe(map.space()));
            }
            if map.space() != context.space() {
                return Err(IslError::Invalid(
                    "gist context has a different space".into(),
                ));
            }
            let context = context.try_remove_redundancies()?;
            let mut map = map.try_compute_divs()?;
            let core = UnionCore::make_mut(&mut map.core);
            for i in (0..core.disjuncts.len()).rev() {
                let part = BasicMap::from_core(core.disjuncts[i].clone());
                let part = basic_gist(part, context.clone(), tick)?;
                if part.plain_is_empty() {
                    core.disjuncts.swap_remove(i);
                } else {
                    core.disjuncts[i] = part.core;
                }
            }
            core.clear_normalized();
            Ok(map)
        }
    );

    gist_operation!(
        gist,
        try_gist,
        Self,
        "Simplify the map under the given context.",
        |map, context| {
            let mut map = map;
            let mut context = context;
            map.ctx().check_tick()?;
            if map.plain_is_universe() || context.plain_is_universe() {
                return Ok(map);
            }
            algebra::align_union(&mut map.core, context.space())?;
            algebra::align_union(&mut context.core, map.space())?;
            if map.space() != context.space() {
                return Err(IslError::Invalid(
                    "gist context has a different space".into(),
                ));
            }
            let count = context.n_basic_map();
            if map.try_plain_is_equal(&context)?
                || ((map.n_basic_map() != 1 || count != 1) && context.try_is_subset(&map)?)
            {
                return Ok(universe(map.space()));
            }
            let context = context.try_compute_divs()?;
            let hull = if count == 1 {
                context.try_simple_hull()?
            } else {
                context
                    .clone()
                    .try_unshifted_simple_hull_from_map_list(&[context, map.clone()])?
            };
            map.try_gist_basic_map(hull)
        }
    );

    gist_operation!(
        plain_gist,
        try_plain_gist,
        Self,
        "Remove constraints appearing in the unshifted simple hull of the context.",
        |map, context| { map.try_plain_gist_basic_map(context.try_unshifted_simple_hull()?) }
    );

    gist_operation!(
        gist_domain,
        try_gist_domain,
        Set,
        "Simplify under constraints on the domain.",
        |map, context| {
            let context = universe(map.space()).try_intersect_domain(context)?;
            map.try_gist(context)
        }
    );

    gist_operation!(
        gist_range,
        try_gist_range,
        Set,
        "Simplify under constraints on the range.",
        |map, context| {
            let context = universe(map.space()).try_intersect_range(context)?;
            map.try_gist(context)
        }
    );

    gist_operation!(
        gist_params,
        try_gist_params,
        Set,
        "Simplify under constraints on the parameters.",
        |map, context| {
            let context = universe(map.space()).try_intersect_params(context)?;
            map.try_gist(context)
        }
    );
}

impl Set {
    gist_operation!(
        gist,
        try_gist,
        Self,
        "Simplify the set under the given context.",
        |set, context| {
            set.into_map()
                .try_gist(context.into_map())
                .map(Map::into_set)
        }
    );

    gist_operation!(
        plain_gist,
        try_plain_gist,
        Self,
        "Remove constraints appearing in the unshifted simple hull of the context.",
        |set, context| {
            set.into_map()
                .try_plain_gist(context.into_map())
                .map(Map::into_set)
        }
    );

    gist_operation!(
        gist_basic_set,
        try_gist_basic_set,
        BasicSet,
        "Simplify each disjunct under a basic context.",
        |set, context| {
            set.into_map()
                .try_gist_basic_map(context.into_basic_map())
                .map(Map::into_set)
        }
    );

    gist_operation!(
        gist_params,
        try_gist_params,
        Self,
        "Simplify under constraints on the parameters.",
        |set, context| { set.into_map().try_gist_params(context).map(Map::into_set) }
    );

    gist_operation!(
        gist_params_basic_set,
        try_gist_params_basic_set,
        BasicSet,
        "Simplify under basic constraints on the parameters.",
        |set, context| {
            let context = universe(set.space())
                .basic_maps()
                .next()
                .expect("universe disjunct")
                .try_intersect_params(context)?;
            set.into_map()
                .try_gist_basic_map(context)
                .map(Map::into_set)
        }
    );
}
