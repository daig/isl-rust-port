// Based on isl_transitive_closure.c and isl_power_templ.c (MIT).
// Copyright 2010 INRIA Saclay.

use super::{BasicRelationData, RelationCore};
use crate::graph::try_sccs_by;
use crate::int::Int;
use crate::local_space::layout_for_space;
use crate::math::{seq, simplify};
use crate::storage::DenseRows;
use crate::{
    BasicMap, BasicSet, ClosureAlgorithm, IntVec, IntoVal, LimitResult, LpResult, Map, MapDim,
    MapSpace, Set, SetDim, SetSpace, Space, SpaceDim, SpaceTuple, UnionMap,
};

macro_rules! relation_powers {
    ($relation:ty, $reverse:ident) => {
        impl $relation {
            /// Test whether composition with itself adds any pairs to this relation.
            ///
            /// # Errors
            ///
            /// Returns an error if the context is aborted or its operation quota is exceeded.
            #[track_caller]
            pub fn is_transitively_closed(&self) -> LimitResult<bool> {
                let composed = self.clone().apply_range(self.clone())?;
                composed.is_subset(self)
            }

            /// Compute a nonzero integer power, using the reverse relation for negative powers.
            ///
            /// # Errors
            ///
            /// Returns an error if the context is aborted or its operation quota is exceeded.
            ///
            /// # Panics
            ///
            /// Panics if the exponent belongs to another context.
            #[track_caller]
            pub fn fixed_power(self, exp: impl IntoVal) -> LimitResult<Self> {
                let exp = exp.into_val(self.ctx());
                let ctx = self.ctx().clone();
                assert!(
                    exp.is_integer() && !exp.is_zero(),
                    "expecting non-zero integer exponent"
                );
                ctx.check_tick()?;
                let mut k = exp.into_integer();
                let mut base = self;
                if k < 0 {
                    k.neg_assign();
                    base = base.$reverse()?;
                }
                let two = Int::from(2);
                let mut result: Option<Self> = None;
                loop {
                    ctx.check_tick()?;
                    if !k.rem_trunc(&two).is_zero() {
                        result = Some(match result {
                            None => base.clone(),
                            Some(previous) => previous.fixed_power_apply(base.clone())?,
                        });
                    }
                    k = k.div_trunc(&two);
                    if k.is_zero() {
                        return Ok(result.expect("nonzero exponent has a set bit"));
                    }
                    base = base.clone().fixed_power_apply(base)?;
                }
            }

            fn fixed_power_apply(self, right: Self) -> LimitResult<Self> {
                self.apply_range(right)?.detect_equalities()?.coalesce()
            }
        }
    };
}

relation_powers!(Map, try_reverse_for_predicate);
relation_powers!(UnionMap, reverse);

fn is_transformation(space: &Space) -> bool {
    space.is_map() && space.tuple_is_equal(SpaceTuple::In, space, SpaceTuple::Out)
}

fn check_transformation(space: &Space) {
    assert!(is_transformation(space), "domain and range don't match");
}

fn map_space(space: &Space) -> MapSpace {
    MapSpace::try_from_space(space.clone()).expect("map space")
}

fn empty_map(space: &Space) -> Map {
    Map::empty(map_space(space))
}

fn anonymize(map: Map) -> LimitResult<Map> {
    let space = map
        .space()
        .clone()
        .clear_nested(SpaceTuple::In)
        .clear_nested(SpaceTuple::Out)
        .reset_tuple_id(SpaceTuple::In)
        .reset_tuple_id(SpaceTuple::Out);
    map.try_reset_space(space)
}

fn relation_data(space: &Space, locals: usize) -> LimitResult<BasicRelationData> {
    let layout = layout_for_space(space, locals);
    let mut div = DenseRows::empty(layout.constraint_width() + 1);
    for _ in 0..locals {
        space.ctx().check_tick()?;
        div.push_zero_row();
    }
    Ok(BasicRelationData::new(layout, div))
}

fn basic_map(space: Space, mut data: BasicRelationData) -> LimitResult<BasicMap> {
    simplify::finalize(&mut data, || space.ctx().check_tick())?;
    Ok(BasicMap::from_core(RelationCore::from_data(space, data)))
}

fn identity(space: &Space) -> LimitResult<BasicMap> {
    let mut data = relation_data(space, 0)?;
    let layout = data.layout();
    for i in 0..layout.inputs {
        space.ctx().check_tick()?;
        let mut row = vec![Int::zero(); layout.constraint_width()];
        row[1 + layout.parameters + i] = Int::from(-1);
        row[1 + layout.parameters + layout.inputs + i] = Int::one();
        data.eq.push(row);
    }
    basic_map(space.clone(), data)
}

// An extended path records its length as the difference of its last coordinates.
fn length_row(space: &Space) -> Vec<Int> {
    let layout = layout_for_space(space, 0);
    let mut row = vec![Int::zero(); layout.constraint_width()];
    row[layout.parameters + layout.inputs] = Int::from(-1);
    row[layout.parameters + layout.inputs + layout.outputs] = Int::one();
    row
}

fn set_path_length(map: Map, exactly: bool, length: i64) -> LimitResult<Map> {
    let space = map.space().clone();
    let mut data = relation_data(&space, 0)?;
    let mut row = length_row(&space);
    row[0] = Int::from(-length);
    if exactly {
        data.eq.push(row);
    } else {
        data.ineq.push(row);
    }
    map.intersect(Map::from_basic_map(basic_map(space, data)?))
}

fn equate_parameter_to_length(space: Space, param: usize) -> LimitResult<Map> {
    let mut data = relation_data(&space, 0)?;
    let mut row = length_row(&space);
    row[1 + param] = Int::from(-1);
    data.eq.push(row);
    let mut row = vec![Int::zero(); data.eq.columns()];
    row[0] = Int::from(-1);
    row[1 + param] = Int::one();
    data.ineq.push(row);
    Ok(Map::from_basic_map(basic_map(space, data)?))
}

fn extend_path_space(map: Map) -> Map {
    map.add_domain_dims(1).add_range_dims(1)
}

fn project_length(map: Map, d: usize) -> LimitResult<Map> {
    map.project_out(MapDim::In, d, 1)?
        .project_out(MapDim::Out, d, 1)
}

fn check_power_exactness(map: &Map, app: &Map) -> LimitResult<bool> {
    let map1 = set_path_length(extend_path_space(map.clone()), true, 1)?;
    if !set_path_length(app.clone(), true, 1)?.is_subset(&map1)? {
        return Ok(false);
    }
    let app1 = set_path_length(app.clone(), false, 1)?;
    let app2 = set_path_length(app.clone(), false, 2)?;
    app2.is_subset(&map1.apply_range(app1)?)
}

fn check_exactness(map: &Map, app: &Map, project: bool) -> LimitResult<bool> {
    if !project {
        return check_power_exactness(map, app);
    }
    let d = map.space().dim(SpaceDim::In).expect("map input");
    let app = project_length(set_path_length(app.clone(), false, 1)?, d)?;
    let app = app.try_reset_space(map.space().clone())?;
    let test = map.clone().apply_range(app.clone())?.union(map.clone())?;
    app.is_subset(&test)
}

fn is_acyclic(path: &Map) -> LimitResult<bool> {
    let d = path.space().dim(SpaceDim::In).expect("path input") - 1;
    let mut delta = path.clone().deltas()?;
    for i in 0..d {
        delta = delta.fix_si(SetDim::Set, i, 0)?;
    }
    delta.lower_bound_si(SetDim::Set, d, 1)?.is_empty()
}

fn path_along_steps(space: &Space, steps: &[Vec<Int>]) -> LimitResult<Map> {
    let ctx = space.ctx();
    let mut data = relation_data(space, steps.len())?;
    let layout = data.layout();
    let d = layout.inputs;
    let first = 1 + layout.parameters;
    let locals = first + 2 * d;
    for i in 0..d {
        ctx.check_tick()?;
        let mut row = vec![Int::zero(); layout.constraint_width()];
        row[first + i] = Int::one();
        row[first + d + i] = Int::from(-1);
        for (j, step) in steps.iter().enumerate() {
            ctx.check_tick()?;
            row[locals + j] = if i + 1 == d {
                Int::one()
            } else {
                step[i].clone()
            };
        }
        data.eq.push(row);
    }
    for j in 0..steps.len() {
        ctx.check_tick()?;
        let mut row = vec![Int::zero(); layout.constraint_width()];
        row[locals + j] = Int::one();
        data.ineq.push(row);
    }
    simplify::simplify(&mut data, &mut || ctx.check_tick())?;
    Ok(Map::from_basic_map(basic_map(space.clone(), data)?))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Purity {
    Param,
    Var,
    Mixed,
    Impure,
}

fn get_div_purity(delta: &BasicSet) -> LimitResult<Vec<Purity>> {
    let data = delta.core.data();
    let params = 2 + data.layout().parameters;
    let locals = params + data.layout().outputs;
    let mut purity = Vec::with_capacity(data.div.rows());
    for i in 0..data.div.rows() {
        delta.ctx().check_tick()?;
        let row = data.div.row(i);
        if row[0].is_zero() {
            purity.push(Purity::Impure);
            continue;
        }
        let mut param = seq::any_non_zero(&row[2..params]);
        let mut var = seq::any_non_zero(&row[params..locals]);
        for (coefficient, dependency) in row[locals..].iter().zip(&purity) {
            delta.ctx().check_tick()?;
            if !coefficient.is_zero() {
                param |= *dependency != Purity::Var;
                var |= *dependency != Purity::Param;
            }
        }
        purity.push(match (param, var) {
            (true, true) => Purity::Impure,
            (false, true) => Purity::Var,
            _ => Purity::Param,
        });
    }
    Ok(purity)
}

fn parametric_constant_never_positive(
    delta: &BasicSet,
    row: &[Int],
    div_purity: &[Purity],
) -> LimitResult<bool> {
    let mut data = delta.core.data().clone();
    let first = 1 + data.layout().parameters;
    let locals = first + data.layout().outputs;
    let mut test = vec![Int::zero(); row.len()];
    test[..first].clone_from_slice(&row[..first]);
    test[0] -= &Int::one();
    for (i, purity) in div_purity.iter().enumerate() {
        delta.ctx().check_tick()?;
        if *purity == Purity::Param {
            test[locals + i] = row[locals + i].clone();
        }
    }
    data.ineq.push(test);
    data.clear_flags(super::BasicMapFlags::CONSTRAINT_FACTS | super::BasicMapFlags::FINAL);
    *data.sample.get_mut() = None;
    BasicSet::from_core(RelationCore::from_data(delta.space().clone(), data)).is_empty()
}

// The equality may have to be negated to expose a nonpositive parametric term.
fn purity(
    delta: &BasicSet,
    row: &mut [Int],
    div_purity: &[Purity],
    equality: bool,
) -> LimitResult<Purity> {
    let first = 1 + delta.space().n_param();
    let locals = first + delta.core.data().layout().outputs;
    let mut param = seq::any_non_zero(&row[1..first]);
    let mut var = seq::any_non_zero(&row[first..locals]);
    for (value, purity) in row[locals..].iter().zip(div_purity) {
        delta.ctx().check_tick()?;
        if value.is_zero() {
            continue;
        }
        match purity {
            Purity::Param => param = true,
            Purity::Var => var = true,
            Purity::Mixed | Purity::Impure => return Ok(Purity::Impure),
        }
    }
    if !param {
        return Ok(Purity::Var);
    }
    if !var {
        return Ok(Purity::Param);
    }
    if parametric_constant_never_positive(delta, row, div_purity)? {
        return Ok(Purity::Mixed);
    }
    if equality {
        seq::neg(row);
        if parametric_constant_never_positive(delta, row, div_purity)? {
            return Ok(Purity::Mixed);
        }
    }
    Ok(Purity::Impure)
}

fn add_delta_constraints(
    path: &mut BasicRelationData,
    delta: &BasicSet,
    offset: usize,
    div_purity: Option<&[Purity]>,
) -> LimitResult<bool> {
    let data = delta.core.data();
    let first = 1 + data.layout().parameters;
    let d = data.layout().outputs;
    let mut impure = false;
    for (rows, equality) in [(&data.eq, true), (&data.ineq, false)] {
        for i in 0..rows.rows() {
            delta.ctx().check_tick()?;
            let mut source = rows.row(i).to_vec();
            let kind = match div_purity {
                Some(div_purity) => purity(delta, &mut source, div_purity, equality)?,
                None => Purity::Var,
            };
            impure |= matches!(kind, Purity::Mixed | Purity::Impure);
            if kind == Purity::Impure {
                continue;
            }
            let mut row = vec![Int::zero(); path.eq.columns()];
            if kind != Purity::Param {
                row[offset..offset + d].clone_from_slice(&source[first..first + d]);
            }
            if kind == Purity::Var {
                row[offset + d] = source[0].clone();
            } else {
                row[..first].clone_from_slice(&source[..first]);
            }
            row[offset - data.div.rows()..offset].clone_from_slice(&source[first + d..]);
            if equality && kind != Purity::Mixed {
                path.eq.push(row);
            } else {
                path.ineq.push(row);
            }
        }
    }
    Ok(impure)
}

fn empty_path_is_identity(
    space: &Space,
    path: &BasicRelationData,
    length: usize,
) -> LimitResult<bool> {
    let mut test = path.clone();
    let mut row = vec![Int::zero(); test.eq.columns()];
    row[length] = Int::one();
    test.eq.push(row);
    simplify::simplify(&mut test, &mut || space.ctx().check_tick())?;
    basic_map(space.clone(), test)?.is_equal(&identity(space)?)
}

fn path_along_delta(space: &Space, delta: BasicSet) -> LimitResult<Map> {
    let ctx = space.ctx();
    let d = delta.core.data().layout().outputs;
    let nparam = space.n_param();
    let ndiv = delta.core.data().div.rows();
    let mut path = relation_data(space, ndiv + d + 1)?;
    let first = 1 + nparam;
    let mut offset = first + 2 * (d + 1) + ndiv;
    for i in 0..=d {
        ctx.check_tick()?;
        let mut row = vec![Int::zero(); path.eq.columns()];
        row[first + i] = Int::one();
        row[first + d + 1 + i] = Int::from(-1);
        row[offset + i] = Int::one();
        path.eq.push(row);
    }
    let div_purity = get_div_purity(&delta)?;
    if add_delta_constraints(&mut path, &delta, offset, Some(&div_purity))? {
        let delta_space = delta.space().clone();
        let mut projected = delta
            .project_out(SetDim::Param, 0, nparam)?
            .add_params(nparam);
        RelationCore::replace_space(&mut projected.core, delta_space);
        // Allocate fresh existential locals so projected constraints do not
        // collide with divisions retained from the unprojected delta constraints.
        let extra = projected.core.data().div.rows();
        if extra > 0 {
            path.eq.insert_columns(offset, extra);
            path.ineq.insert_columns(offset, extra);
            path.div.insert_columns(offset + 1, extra);
            for _ in 0..extra {
                ctx.check_tick()?;
                path.div.push_zero_row();
            }
            offset += extra;
        }
        add_delta_constraints(&mut path, &projected, offset, None)?;
        simplify::gauss(&mut path, || ctx.check_tick())?;
    }
    let length = offset + d;
    let is_identity = empty_path_is_identity(space, &path, length)?;
    let mut row = vec![Int::zero(); path.eq.columns()];
    row[0] = Int::from(-i64::from(!is_identity));
    row[length] = Int::one();
    path.ineq.push(row);
    let path = Map::from_basic_map(basic_map(space.clone(), path)?);
    if is_identity {
        Ok(path)
    } else {
        path.union(Map::from_basic_map(identity(space)?))
    }
}

fn construct_extended_path(
    space: &Space,
    map: &Map,
    project: Option<&mut bool>,
) -> LimitResult<Map> {
    let ctx = map.ctx();
    let d = map.space().dim(SpaceDim::In).expect("map input");
    let first = 1 + map.space().n_param();
    let mut path = Map::from_basic_map(identity(space)?);
    let mut steps = Vec::new();
    for part in map.basic_maps() {
        ctx.check_tick()?;
        let delta = part.deltas()?;
        let mut step = Vec::with_capacity(d);
        for i in 0..d {
            ctx.check_tick()?;
            let Some(value) = simplify::plain_fixed(delta.core.data(), first + i) else {
                break;
            };
            step.push(value);
        }
        if step.len() == d {
            steps.push(step);
        } else {
            path = path
                .apply_range(path_along_delta(space, delta)?)?
                .coalesce()?;
        }
    }
    if !steps.is_empty() {
        path = path.apply_range(path_along_steps(space, &steps)?)?;
    }
    if let Some(project) = project
        && *project
    {
        *project = is_acyclic(&path)?;
    }
    Ok(path)
}

fn overlaps(left: &Set, right: &Set) -> LimitResult<bool> {
    left.ctx().check_tick()?;
    Ok(left
        .space()
        .tuple_is_equal(SpaceTuple::Set, right.space(), SpaceTuple::Set)
        && !left.is_disjoint_from(right)?)
}

fn construct_component(
    space: &Space,
    map: &Map,
    exact: &mut bool,
    project: bool,
) -> LimitResult<Map> {
    let domain = map.clone().domain()?.coalesce()?;
    let range = map.clone().range()?.coalesce()?;
    if !overlaps(&domain, &range)? {
        return set_path_length(extend_path_space(map.clone()), true, 1);
    }
    let mut project = project;
    let app = extend_path_space(Map::from_domain_and_range(domain, range)?);
    let path = construct_extended_path(space, map, exact.then_some(&mut project))?;
    let app = app.intersect(path)?;
    if *exact {
        *exact = check_exactness(map, &app, project)?;
    }
    set_path_length(app, false, 1)
}

fn construct_projected_component(
    space: &Space,
    map: &Map,
    exact: &mut bool,
    project: bool,
) -> LimitResult<Map> {
    let app = construct_component(space, map, exact, project)?;
    if project {
        project_length(app, space.dim(SpaceDim::In).expect("path input") - 1)
    } else {
        Ok(app)
    }
}

fn q_closure(space: &Space, domain: Set, part: &BasicMap) -> LimitResult<(Map, bool)> {
    let domain = domain.add_set_dims(1);
    let app = Map::from_domain_and_range(domain.clone(), domain)?;
    let map = Map::from_basic_map(part.clone());
    let mut project = true;
    let path = construct_extended_path(space, &map, Some(&mut project))?;
    let app = app.intersect(path)?;
    let exact = check_exactness(&map, &app, project)?;
    Ok((app, exact))
}

fn has_spurious_elements(qc: &Map, domain: &Set, range: &Set) -> LimitResult<bool> {
    let d = qc.space().dim(SpaceDim::In).expect("path input") - 1;
    let qc = project_length(set_path_length(qc.clone(), false, 1)?, d)?;
    Ok(!qc.clone().domain()?.is_subset(domain)? || !qc.range()?.is_subset(range)?)
}

#[derive(Default)]
struct Endpoints {
    domain: Option<Set>,
    range: Option<Set>,
}

impl Endpoints {
    fn domain(&mut self, part: &BasicMap) -> LimitResult<&Set> {
        if self.domain.is_none() {
            self.domain = Some(Set::from_basic_set(part.clone().domain()?));
        }
        Ok(self.domain.as_ref().expect("cached domain"))
    }

    fn range(&mut self, part: &BasicMap) -> LimitResult<&Set> {
        if self.range.is_none() {
            self.range = Some(Set::from_basic_set(part.clone().range()?));
        }
        Ok(self.range.as_ref().expect("cached range"))
    }
}

// Indicates where the reflexive closure of a selected disjunct can be inserted.
struct Composability {
    left: Option<Vec<bool>>,
    right: Option<Vec<bool>>,
}

fn composability(
    hull: &Set,
    i: usize,
    list: &[BasicMap],
    endpoints: &mut [Endpoints],
) -> LimitResult<Composability> {
    let domain = endpoints[i].domain(&list[i])?.clone();
    let range = endpoints[i].range(&list[i])?.clone();
    let mut left = Some(vec![false; list.len()]);
    let mut right = Some(vec![false; list.len()]);
    for (j, part) in list.iter().enumerate() {
        hull.ctx().check_tick()?;
        if left.is_none() && right.is_none() {
            break;
        }
        if j == i {
            continue;
        }
        if let Some(eligible) = &mut right {
            let target = endpoints[j].domain(part)?;
            if overlaps(&range, target)? {
                eligible[j] = target.is_subset(hull)?;
                if !eligible[j] {
                    right = None;
                }
            }
        }
        if let Some(eligible) = &mut left {
            let source = endpoints[j].range(part)?;
            if overlaps(&domain, source)? {
                eligible[j] = source.is_subset(hull)?;
                if !eligible[j] {
                    left = None;
                }
            }
        }
    }
    Ok(Composability { left, right })
}

fn compose(map: &Map, i: usize, qc: &Map, sides: &Composability) -> LimitResult<Map> {
    let mut result = anonymize(empty_map(map.space()))?;
    for (j, part) in map.basic_maps().enumerate() {
        map.ctx().check_tick()?;
        if j == i {
            continue;
        }
        let mut part = anonymize(Map::from_basic_map(part))?;
        if sides.left.as_ref().is_some_and(|left| left[j]) {
            part = part.apply_range(qc.clone())?;
        }
        if sides.right.as_ref().is_some_and(|right| right[j]) {
            part = qc.clone().apply_range(part)?;
        }
        result = result.union(part)?;
    }
    result.compute_divs()?.coalesce()
}

fn compute_incremental(
    space: &Space,
    part: &BasicMap,
    mut rest: Map,
    sides: &Composability,
) -> LimitResult<Option<Map>> {
    let mut exact = true;
    let map = Map::from_basic_map(part.clone());
    let tc = construct_projected_component(space, &map, &mut exact, true)?;
    if !exact {
        return Ok(None);
    }
    rest = rest.try_transitive_closure_impl(&mut exact)?;
    if !exact {
        return Ok(None);
    }
    if sides.left.is_none() || sides.right.is_none() {
        let rtc = tc
            .clone()
            .union(Map::from_basic_map(identity(tc.space())?))?;
        if sides.right.is_none() {
            rest = rtc.apply_range(rest)?;
        } else {
            rest = rest.apply_range(rtc)?;
        }
    }
    Ok(Some(tc.union(rest)?))
}

fn try_incremental_candidate(
    space: &Space,
    map: &Map,
    i: usize,
    part: &BasicMap,
    hull: Set,
    endpoints: &mut Endpoints,
    sides: &Composability,
) -> LimitResult<Option<Map>> {
    let (qc, exact) = q_closure(space, hull, part)?;
    if !exact {
        return Ok(None);
    }
    let domain = endpoints.domain(part)?.clone();
    if has_spurious_elements(&qc, &domain, endpoints.range(part)?)? {
        return Ok(None);
    }
    let d = map.space().dim(SpaceDim::In).expect("map input");
    let qc = project_length(qc, d)?.compute_divs()?;
    let rest = compose(map, i, &qc, sides)?;
    if rest.n_basic_map() >= map.n_basic_map() {
        return Ok(None);
    }
    compute_incremental(space, part, rest, sides)
}

fn domain_range_hull(domain: Set, range: Set) -> LimitResult<Set> {
    Ok(Set::from_basic_set(domain.union(range)?.simple_hull()?))
}

fn incremental_on_entire_domain(
    space: &Space,
    map: &Map,
    list: &[BasicMap],
    endpoints: &mut [Endpoints],
) -> LimitResult<Option<Map>> {
    let hull = domain_range_hull(map.clone().domain()?, map.clone().range()?)?;
    if hull.n_basic_set() != 1 {
        return Ok(None);
    }
    let sides = Composability {
        left: Some(vec![true; list.len()]),
        right: Some(vec![true; list.len()]),
    };
    for (i, part) in list.iter().enumerate() {
        map.ctx().check_tick()?;
        if let Some(result) =
            try_incremental_candidate(space, map, i, part, hull.clone(), &mut endpoints[i], &sides)?
        {
            return Ok(Some(result));
        }
    }
    Ok(None)
}

fn incremental_closure(
    space: &Space,
    map: &Map,
    exact: &mut bool,
    project: bool,
) -> LimitResult<Map> {
    if project && map.n_basic_map() > 1 {
        let list = map.basic_maps().collect::<Vec<_>>();
        let mut endpoints = (0..list.len())
            .map(|_| Endpoints::default())
            .collect::<Vec<_>>();
        if let Some(result) = incremental_on_entire_domain(space, map, &list, &mut endpoints)? {
            return Ok(result);
        }
        for (i, part) in list.iter().enumerate() {
            map.ctx().check_tick()?;
            let domain = endpoints[i].domain(part)?.clone();
            let range = endpoints[i].range(part)?.clone();
            let hull = domain_range_hull(domain, range)?;
            if hull.n_basic_set() != 1 {
                continue;
            }
            let sides = composability(&hull, i, &list, &mut endpoints)?;
            if sides.left.is_none() && sides.right.is_none() {
                continue;
            }
            if let Some(result) =
                try_incremental_candidate(space, map, i, part, hull, &mut endpoints[i], &sides)?
            {
                return Ok(result);
            }
        }
    }
    construct_projected_component(space, map, exact, project)
}

// Each group is rooted at the earliest endpoint that overlaps the group.
fn merge(sets: &mut Vec<Option<Set>>, groups: &mut Vec<usize>, endpoint: &Set) -> LimitResult<()> {
    let pos = sets.len();
    groups.push(pos);
    sets.push(Some(endpoint.clone()));
    for i in (0..pos).rev() {
        endpoint.ctx().check_tick()?;
        if let Some(set) = &sets[i]
            && overlaps(set, endpoint)?
        {
            let root = groups[pos];
            let current = sets[root].take().expect("group root");
            sets[i] = Some(sets[i].take().expect("earlier group root").union(current)?);
            groups[root] = i;
            groups[pos] = i;
        }
    }
    Ok(())
}

fn setup_groups(list: &[BasicMap]) -> LimitResult<(Vec<usize>, Vec<Set>)> {
    let mut sets = Vec::with_capacity(2 * list.len());
    let mut groups = Vec::with_capacity(2 * list.len());
    for part in list {
        part.ctx().check_tick()?;
        merge(
            &mut sets,
            &mut groups,
            &Set::from_basic_set(part.clone().domain()?),
        )?;
        merge(
            &mut sets,
            &mut groups,
            &Set::from_basic_set(part.clone().range()?),
        )?;
    }
    let ctx = list.first().expect("nonempty edge list").ctx();
    let mut roots = Vec::new();
    for (i, set) in sets.into_iter().enumerate() {
        ctx.check_tick()?;
        groups[i] = if let Some(set) = set {
            roots.push(set);
            roots.len() - 1
        } else {
            groups[groups[i]]
        };
    }
    Ok((groups, roots))
}

fn increment(params: &Space) -> LimitResult<Map> {
    let set = SetSpace::set_from_params(params.clone()).insert_set_dims(0, 1);
    set_path_length(Map::universe(MapSpace::from_set(set)), true, 1)
}

fn add_length(grid: &mut [Vec<Map>], step: &Map) -> LimitResult<()> {
    for row in grid {
        for map in row {
            step.ctx().check_tick()?;
            *map = map.clone().product(step.clone())?;
        }
    }
    Ok(())
}

fn floyd_warshall_iterate(grid: &mut [Vec<Map>], exact: &mut bool) -> LimitResult<()> {
    let n = grid.len();
    let ctx = grid[0][0].ctx().clone();
    for r in 0..n {
        ctx.check_tick()?;
        grid[r][r] = grid[r][r].clone().try_transitive_closure_impl(exact)?;
        for p in 0..n {
            ctx.check_tick()?;
            for q in 0..n {
                ctx.check_tick()?;
                if p == r && q == r {
                    continue;
                }
                let direct = grid[p][r].clone().apply_range(grid[r][q].clone())?;
                grid[p][q] = grid[p][q].clone().union(direct)?;
                let through_loop = grid[r][r].clone().apply_range(grid[r][q].clone())?;
                let through_loop = grid[p][r].clone().apply_range(through_loop)?;
                grid[p][q] = grid[p][q].clone().union(through_loop)?.coalesce()?;
            }
        }
    }
    Ok(())
}

fn populate_grid(grid: &mut [Vec<Map>], list: &[BasicMap], groups: &[usize]) -> LimitResult<()> {
    for (part, &[domain, range]) in list.iter().zip(groups.as_chunks::<2>().0) {
        part.ctx().check_tick()?;
        let entry = &mut grid[domain][range];
        *entry = entry.clone().union(Map::from_basic_map(part.clone()))?;
    }
    Ok(())
}

fn floyd_warshall_with_groups(
    space: &Space,
    map: &Map,
    list: &[BasicMap],
    exact: &mut bool,
    project: bool,
    groups: &[usize],
    n: usize,
) -> LimitResult<Map> {
    if n == 1 {
        return incremental_closure(space, map, exact, project);
    }
    let ctx = map.ctx();
    let mut grid = Vec::with_capacity(n);
    for _ in 0..n {
        ctx.check_tick()?;
        let mut row = Vec::with_capacity(n);
        for _ in 0..n {
            ctx.check_tick()?;
            row.push(empty_map(map.space()));
        }
        grid.push(row);
    }
    populate_grid(&mut grid, list, groups)?;
    if !project {
        add_length(&mut grid, &increment(&map.space().clone().params())?)?;
    }
    floyd_warshall_iterate(&mut grid, exact)?;
    let mut result = empty_map(grid[0][0].space());
    for entry in grid.into_iter().flatten() {
        ctx.check_tick()?;
        result = result.union(entry)?;
    }
    Ok(result)
}

fn floyd_warshall(space: &Space, map: &Map, exact: &mut bool, project: bool) -> LimitResult<Map> {
    if map.n_basic_map() <= 1 {
        return incremental_closure(space, map, exact, project);
    }
    let list = map.basic_maps().collect::<Vec<_>>();
    let (groups, sets) = setup_groups(&list)?;
    floyd_warshall_with_groups(space, map, &list, exact, project, &groups, sets.len())
}

fn basic_map_follows(
    after: &BasicMap,
    before: &BasicMap,
    check_closed: &mut bool,
) -> LimitResult<bool> {
    after.ctx().check_tick()?;
    if !before
        .space()
        .tuple_is_equal(SpaceTuple::Out, after.space(), SpaceTuple::In)
    {
        return Ok(false);
    }
    let forward = Map::from_basic_map(before.clone().apply_range(after.clone())?);
    if forward.is_empty()? {
        return Ok(false);
    }
    if !is_transformation(after.space()) || !is_transformation(before.space()) {
        return Ok(true);
    }
    let reverse = Map::from_basic_map(after.clone().apply_range(before.clone())?);
    let subset = forward.is_subset(&reverse)?;
    *check_closed |= subset;
    Ok(!subset)
}

fn closure_components(list: &[BasicMap]) -> LimitResult<(Vec<Vec<usize>>, bool)> {
    let mut check_closed = false;
    let sccs = try_sccs_by(0..list.len(), |&i, &j| {
        basic_map_follows(&list[i], &list[j], &mut check_closed)
    })?;
    Ok((sccs, check_closed))
}

fn construct_power_components(
    space: &Space,
    map: &Map,
    exact: &mut bool,
    project: bool,
) -> LimitResult<Map> {
    if map.n_basic_map() <= 1 {
        return floyd_warshall(space, map, exact, project);
    }

    let list = map.basic_maps().collect::<Vec<_>>();
    let (sccs, check_closed) = closure_components(&list)?;
    let mut path = anonymize(empty_map(if project { map.space() } else { space }))?;
    let mut component_exact = *exact || check_closed;
    for component in &sccs {
        map.ctx().check_tick()?;
        let mut comp = empty_map(map.space());
        for &i in component {
            map.ctx().check_tick()?;
            comp = comp.add_basic_map(list[i].clone());
        }
        let part = anonymize(floyd_warshall(space, &comp, &mut component_exact, project)?)?;
        let combined = path.clone().apply_range(part.clone())?;
        path = path.union(part)?.union(combined)?;
    }
    *exact &= component_exact;
    if sccs.len() > 1 && check_closed && !component_exact && !path.is_transitively_closed()? {
        return anonymize(floyd_warshall(space, map, exact, project)?);
    }
    Ok(path)
}

fn map_power(map: &Map, exact: &mut bool, project: bool) -> LimitResult<Map> {
    check_transformation(map.space());
    let space = map
        .space()
        .clone()
        .add_dims(SpaceDim::In, 1)
        .add_dims(SpaceDim::Out, 1);
    construct_power_components(&space, map, exact, project)
}

fn power_with_length(map: &Map, param: usize, exact: &mut bool) -> LimitResult<Map> {
    let path = map_power(map, exact, false)?.add_params(1);
    let length = equate_parameter_to_length(path.space().clone(), param)?;
    path.intersect(length)
}

impl Map {
    /// Compute the relation from each positive path length to the pairs it connects.
    ///
    /// The boolean indicates whether the resulting relation is exact.
    ///
    /// # Errors
    ///
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    #[track_caller]
    /// # Panics
    /// Panics if the domain and range tuples differ.
    pub fn power(self) -> LimitResult<(Self, bool)> {
        check_transformation(self.space());
        let Some(d) = self.space().dim(SpaceDim::In) else {
            panic!("expected map space");
        };
        let map = self.compute_divs()?.coalesce()?;
        let target = MapSpace::from_range(map.map_space().wrap())
            .into_space()
            .add_dims(SpaceDim::In, 1)
            .set_dim_name(SpaceDim::In, 0, "k");
        if map.plain_is_empty() {
            map.ctx().check_tick()?;
            return Ok((empty_map(&target), true));
        }

        let param = map.space().n_param();
        let mut exact = true;
        let path = project_length(power_with_length(&map, param, &mut exact)?, d)?;
        let result = Self::checked_from_range(path.wrap())?.move_dims(
            (MapDim::In, 0),
            (MapDim::Param, param),
            1,
        );
        Ok((result.try_reset_space(target)?, exact))
    }

    /// Map each reachable point to the positive lengths of paths reaching it.
    ///
    /// The boolean indicates whether the resulting relation is exact.
    ///
    /// # Errors
    ///
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    #[track_caller]
    /// # Panics
    /// Panics if the map space is invalid.
    pub fn reaching_path_lengths(self) -> LimitResult<(Self, bool)> {
        assert!(self.space().is_map(), "expected map space");
        let layout = layout_for_space(self.space(), 0);
        let map = self.compute_divs()?.coalesce()?;
        if map.plain_is_empty() {
            let map = map
                .project_out(MapDim::Out, 0, layout.outputs)?
                .add_range_dims(1);
            map.ctx().check_tick()?;
            return Ok((map, true));
        }

        let d = layout.inputs;
        let param = map.space().n_param();
        let mut exact = true;
        let path = power_with_length(&map, param, &mut exact)?
            .project_out(MapDim::In, 0, d + 1)?
            .project_out(MapDim::Out, d, 1)?
            .try_reverse_for_predicate()?
            .move_dims((MapDim::Out, 0), (MapDim::Param, param), 1);
        path.ctx().check_tick()?;
        Ok((path, exact))
    }

    /// Compute the positive transitive closure using the current context algorithm.
    ///
    /// The boolean indicates whether the resulting relation is exact.
    ///
    /// # Errors
    ///
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    #[track_caller]
    pub fn transitive_closure(self) -> LimitResult<(Self, bool)> {
        let mut exact = true;
        let result = self.try_transitive_closure_impl(&mut exact)?;
        Ok((result, exact))
    }

    fn try_transitive_closure_impl(self, exact: &mut bool) -> LimitResult<Self> {
        self.ctx().check_tick()?;
        check_transformation(self.space());
        if self.ctx().closure() == ClosureAlgorithm::Box {
            return transitive_closure_omega(&self, exact);
        }
        let map = self.compute_divs()?.coalesce()?;
        if map.is_transitively_closed()? {
            return Ok(map);
        }
        let result = map_power(&map, exact, true)?;
        result.try_reset_space(map.space().clone())
    }
}

// Kelly et al.'s Omega closure bounds each displacement coordinate independently.
fn add_box_strides(
    space: &Space,
    data: &mut BasicRelationData,
    affine: &BasicSet,
) -> LimitResult<()> {
    let aff = affine.core.data();
    let layout = data.layout();
    let d = layout.inputs;
    let first = 1 + layout.parameters;
    for i in 0..aff.eq.rows() {
        space.ctx().check_tick()?;
        let source = aff.eq.row(i);
        if seq::any_non_zero(&source[..first]) {
            continue;
        }
        let coordinates = &source[first..first + d];
        let divs = &source[first + d..];
        let mut nonzero = coordinates.iter().filter(|v| !v.is_zero());
        if nonzero.next().is_none_or(|v| v.abs() != 1)
            || nonzero.next().is_some()
            || divs.iter().filter(|v| !v.is_zero()).count() != 1
        {
            continue;
        }
        let mut row = vec![Int::zero(); layout.constraint_width()];
        for (j, coefficient) in coordinates.iter().enumerate() {
            space.ctx().check_tick()?;
            row[first + j] = -coefficient;
            row[first + d + j] = coefficient.clone();
        }
        row[first + 2 * d..first + 2 * d + divs.len()].clone_from_slice(divs);
        data.eq.push(row);
    }
    Ok(())
}

fn box_closure_on_domain(map: &Map, domain: Set, range: Set, with_id: bool) -> LimitResult<Map> {
    let space = map.space();
    let ctx = map.ctx();
    let delta = map.clone().deltas()?;
    let affine = delta.clone().affine_hull()?;
    let mut data = relation_data(space, affine.core.data().div.rows() + 1)?;
    add_box_strides(space, &mut data, &affine)?;
    let layout = data.layout();
    let d = layout.inputs;
    let first = 1 + layout.parameters;
    let length = layout.constraint_width() - 1;
    for i in 0..d {
        ctx.check_tick()?;
        let mut objective = vec![Int::zero(); first + d];
        objective[first + i] = Int::one();
        let objective = IntVec::from_ints(ctx, objective);
        for maximize in [false, true] {
            ctx.check_tick()?;
            if let LpResult::Optimal { value, .. } =
                delta.solve_lp_rounded(maximize, &objective, 1)?
            {
                let mut row = vec![Int::zero(); layout.constraint_width()];
                let sign = if maximize { 1 } else { -1 };
                row[first + i] = Int::from(sign);
                row[first + d + i] = Int::from(-sign);
                row[length] = &value.into_integer() * &Int::from(sign);
                data.ineq.push(row);
            }
        }
    }
    let mut row = vec![Int::zero(); layout.constraint_width()];
    row[0] = Int::from(-i64::from(!with_id));
    row[length] = Int::one();
    data.ineq.push(row);
    let app = Map::from_basic_map(basic_map(space.clone(), data)?);
    app.intersect(Map::from_domain_and_range(domain, range)?)
}

fn box_closure(map: &Map) -> LimitResult<Map> {
    let domain = map.clone().domain()?.coalesce()?;
    let range = map.clone().range()?.coalesce()?;
    box_closure_on_domain(map, domain, range, false)
}

fn check_exactness_omega(map: &Map, app: &Map) -> LimitResult<bool> {
    let mut delta = app.clone().deltas()?;
    let d = delta
        .space()
        .dim(SpaceDim::Set)
        .expect("displacement dimension");
    for i in 0..d {
        delta = delta.fix_si(SetDim::Set, i, 0)?;
    }
    if !delta.is_empty()? {
        return Ok(false);
    }
    let test = app.clone().apply_range(map.clone())?.union(map.clone())?;
    app.is_subset(&test)
}

fn can_be_split_off(map: &Map, i: usize, part: BasicMap) -> LimitResult<Option<(Map, Map)>> {
    let hull = domain_range_hull(map.clone().domain()?, map.clone().range()?)?;
    let part = Map::from_basic_map(part);
    let tc = box_closure(&part)?;
    let qc = box_closure_on_domain(&part, hull.clone(), hull, true)?;
    let id = qc.clone().subtract(tc.clone())?;
    if id.n_basic_map() != 1 || qc.n_basic_map() != 1 {
        return Ok(None);
    }
    for (j, other) in map.basic_maps().enumerate() {
        map.ctx().check_tick()?;
        if j != i {
            let other = Map::from_basic_map(other);
            let test = id
                .clone()
                .apply_range(other.clone())?
                .apply_range(id.clone())?;
            if !test.is_equal(&other)? {
                return Ok(None);
            }
        }
    }
    Ok(Some((tc, qc)))
}

fn box_closure_with_check(map: &Map, exact: &mut bool) -> LimitResult<Map> {
    let app = box_closure(map)?;
    if *exact {
        *exact = check_exactness_omega(map, &app)?;
    }
    Ok(app)
}

fn transitive_closure_omega(map: &Map, exact: &mut bool) -> LimitResult<Map> {
    if map.n_basic_map() == 1 {
        return box_closure_with_check(map, exact);
    }
    for (i, part) in map.basic_maps().enumerate() {
        map.ctx().check_tick()?;
        let Some((tc, qc)) = can_be_split_off(map, i, part)? else {
            continue;
        };
        let mut rest = empty_map(map.space());
        for (j, other) in map.basic_maps().enumerate() {
            map.ctx().check_tick()?;
            if j != i {
                rest = rest.add_basic_map(other);
            }
        }
        let rest = qc.clone().apply_range(rest)?.apply_range(qc)?;
        let app = tc.union(transitive_closure_omega(&rest, &mut false)?)?;
        if check_exactness_omega(map, &app)? {
            return Ok(app);
        }
    }
    box_closure_with_check(map, exact)
}

fn union_floyd_warshall_on_list(
    list: &[BasicMap],
    params: &Space,
    exact: &mut bool,
) -> LimitResult<UnionMap> {
    let (groups, sets) = setup_groups(list)?;
    let mut grid = Vec::with_capacity(sets.len());
    for domain in &sets {
        let mut row = Vec::with_capacity(sets.len());
        let domain = domain.set_space();
        for range in &sets {
            params.ctx().check_tick()?;
            let range = range.set_space();
            row.push(Map::empty(MapSpace::from_domain_and_range(
                domain.clone(),
                range,
            )));
        }
        grid.push(row);
    }
    populate_grid(&mut grid, list, &groups)?;
    floyd_warshall_iterate(&mut grid, exact)?;
    let mut result = UnionMap::empty(params.clone());
    for part in grid.into_iter().flatten() {
        params.ctx().check_tick()?;
        result = result.add_map(part);
    }
    Ok(result)
}

fn union_components(map: UnionMap, exact: &mut bool) -> LimitResult<UnionMap> {
    let mut list = Vec::new();
    for member in map.entries() {
        map.ctx().check_tick()?;
        for part in member.basic_maps() {
            map.ctx().check_tick()?;
            list.push(part);
        }
    }
    let params = map.parameter_space();
    match list.len() {
        0 => return Ok(map),
        1 => return union_floyd_warshall_on_list(&list, params, exact),
        _ => {}
    }
    let (sccs, check_closed) = closure_components(&list)?;
    let mut path = UnionMap::empty(params.clone());
    for component in &sccs {
        map.ctx().check_tick()?;
        let mut parts = Vec::with_capacity(component.len());
        for &i in component {
            map.ctx().check_tick()?;
            parts.push(list[i].clone());
        }
        let part = union_floyd_warshall_on_list(&parts, params, exact)?;
        let combined = path.clone().apply_range(part.clone())?;
        path = path.union(part)?.union(combined)?;
    }
    if sccs.len() > 1 && check_closed && !*exact && !path.is_transitively_closed()? {
        return union_floyd_warshall_on_list(&list, params, exact);
    }
    Ok(path)
}

fn deltas_map(params: &Space) -> LimitResult<UnionMap> {
    let set = SetSpace::set_from_params(params.clone()).insert_set_dims(0, 1);
    let space = MapSpace::from_set(set);
    let delta = Map::from_basic_map(BasicMap::universe(space).deltas_map()?);
    Ok(UnionMap::empty(params.clone()).add_map(delta))
}

impl UnionMap {
    /// Compute the positive transitive closure across all member tuple spaces.
    ///
    /// The boolean indicates whether the resulting relation is exact.
    ///
    /// # Errors
    ///
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    #[track_caller]
    pub fn transitive_closure(self) -> LimitResult<(Self, bool)> {
        let map = self.compute_divs()?.coalesce()?;
        if map.is_transitively_closed()? {
            return Ok((map, true));
        }
        let mut exact = true;
        let result = union_components(map, &mut exact)?;
        Ok((result, exact))
    }

    /// Compute the relation from each positive path length to the pairs it connects.
    ///
    /// The boolean indicates whether the resulting relation is exact.
    ///
    /// # Errors
    ///
    /// Returns an error if the context is aborted or its operation quota is exceeded.
    #[track_caller]
    /// # Panics
    /// Panics if the domain and range tuples differ.
    pub fn power(self) -> LimitResult<(Self, bool)> {
        self.ctx().check_tick()?;
        let params = self.parameter_space().clone();
        let empty = Self::empty(params.clone());
        match self.n_map() {
            0 => Ok((self, true)),
            1 => {
                let (power, exact) = self.as_map()?.power()?;
                Ok((empty.add_map(power), exact))
            }
            _ => {
                let step = empty.add_map(increment(&params)?);
                let (closure, exact) = step.product(self)?.transitive_closure()?;
                let power = closure.zip()?.apply_domain(deltas_map(&params)?)?;
                Ok((power, exact))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Constraint, Context, LocalSpace};

    #[test]
    fn fixed_power_validates_and_preserves_arbitrary_precision() {
        let ctx = Context::new();
        let map = increment(&ctx.params_space(0)).unwrap();
        let union = UnionMap::from_map(map.clone());
        for exp in [
            ctx.val(0),
            ctx.val_fraction(1, 2),
            ctx.val_nan(),
            ctx.val_infty(),
            ctx.val_neg_infty(),
        ] {
            for power in [
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    map.clone().fixed_power(exp.clone()).map(drop)
                })),
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    union.clone().fixed_power(exp.clone()).map(drop)
                })),
            ] {
                assert!(power.is_err());
            }
        }
        assert!(
            map.clone()
                .fixed_power(-3)
                .unwrap()
                .is_equal(map.clone().reverse().fixed_power(3).unwrap())
                .unwrap()
        );

        let mut bytes = [0; 17];
        bytes[16] = 1;
        let exp = ctx.val_from_chunks(1, &bytes);
        let power = map.fixed_power(exp.clone()).unwrap();
        let mut coeffs = ctx.int_vec([0, 1, -1]);
        coeffs = coeffs.set_element(0, exp);
        let local = LocalSpace::from(power.space().clone());
        let expected =
            BasicMap::from_constraints(local.clone(), vec![Constraint::equality(local, coeffs)]);
        assert!(power.is_equal(Map::from_basic_map(expected)).unwrap());
    }

    #[test]
    fn projected_impure_deltas_keep_disjoint_existential_locals() {
        let ctx = Context::new();
        // [n] -> { [x] -> [x + 3n] : n >= 2 and n mod 2 = 0 }
        let s1 = ctx.map_space(1, 1, 1).into_space();
        let ls1 = LocalSpace::from(s1).add_division(2, ctx.int_vec([0, 1, 0, 0]));
        let m1 = Map::from_basic_map(BasicMap::from_constraints(
            ls1.clone(),
            vec![
                Constraint::equality(ls1.clone(), ctx.int_vec([0, -1, 0, 0, 2])),
                Constraint::equality(ls1.clone(), ctx.int_vec([0, -3, -1, 1, 0])),
                Constraint::inequality(ls1, ctx.int_vec([-2, 1, 0, 0, 0])),
            ],
        ));
        let (tc1, _) = m1.clone().transitive_closure().unwrap();
        assert!(m1.clone().is_subset(&tc1).unwrap());
        assert!(m1.clone().fixed_power(2).unwrap().is_subset(&tc1).unwrap());
        assert!(m1.fixed_power(3).unwrap().is_subset(&tc1).unwrap());

        // [n, m] -> { [x] -> [y] : y - x = 4n + 6m and 1 <= n, m <= 5 }
        let ls2 = LocalSpace::from(ctx.map_space(2, 1, 1));
        let m2 = Map::from_basic_map(BasicMap::from_constraints(
            ls2.clone(),
            vec![
                Constraint::equality(ls2.clone(), ctx.int_vec([0, -4, -6, -1, 1])),
                Constraint::inequality(ls2.clone(), ctx.int_vec([-1, 1, 0, 0, 0])),
                Constraint::inequality(ls2.clone(), ctx.int_vec([5, -1, 0, 0, 0])),
                Constraint::inequality(ls2.clone(), ctx.int_vec([-1, 0, 1, 0, 0])),
                Constraint::inequality(ls2, ctx.int_vec([5, 0, -1, 0, 0])),
            ],
        ));
        let (tc2, _) = m2.clone().transitive_closure().unwrap();
        assert!(m2.clone().is_subset(&tc2).unwrap());
        assert!(m2.fixed_power(2).unwrap().is_subset(&tc2).unwrap());
    }
}
