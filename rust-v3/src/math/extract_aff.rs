/*
 * Copyright 2008-2009 Katholieke Universiteit Leuven
 * Copyright 2010-2011 INRIA Saclay
 * Copyright 2011,2016,2021 Sven Verdoolaege
 * Copyright 2012-2014 Ecole Normale Superieure
 * Copyright 2014      INRIA Rocquencourt
 * Copyright 2016      INRIA Paris
 * Copyright 2018-2022 Cerebras Systems
 *
 * Use of this software is governed by the MIT license.
 * Based on isl_aff.c and isl_map.c by Sven Verdoolaege.
 */

use super::{BasicRelationData as Data, Map, RelationCore, Set, UnionCore};
use crate::aff::{expression_domain_space, scalar_expression_space};
use crate::int::Int;
use crate::math::{Tick, seq, simplify, subtract::operation};
use crate::storage::IntVec;
use crate::{
    Aff, BasicSet, IslError, IslResult, LocalSpace, MapDim, MapSpace, MultiAff, PwMultiAff, SetDim,
    SetSpace, Space, Val,
};

fn invalid(message: &str) -> IslError {
    IslError::Invalid(message.into())
}

fn output_range(data: &Data) -> std::ops::Range<usize> {
    let layout = data.layout();
    let first = 1 + layout.parameters + layout.inputs;
    first..first + layout.outputs
}

/// Build an input expression from a constraint or division row, pruning all
/// local divisions not transitively referenced by `row`.
fn input_aff(
    space: &Space,
    data: &Data,
    row: &[Int],
    denominator: Int,
    tick: &mut Tick<'_>,
) -> IslResult<Aff> {
    let output = output_range(data);
    let domain = expression_domain_space(space);
    let mut divs = data.div.clone();
    divs.drop_columns(output.start + 1, output.len());
    let mut coeffs = row[..output.start].to_vec();
    coeffs.extend_from_slice(&row[output.end..]);
    let n_div = divs.rows();
    let mut active = vec![false; n_div];
    let mut stack = Vec::new();
    for (i, mark) in active.iter_mut().enumerate() {
        if !coeffs[output.start + i].is_zero() {
            *mark = true;
            stack.push(i);
        }
    }
    while let Some(i) = stack.pop() {
        tick()?;
        let div_row = divs.row(i);
        if div_row[0].is_zero() {
            return Err(invalid("unable to find suitable equality"));
        }
        for (j, mark) in active.iter_mut().enumerate() {
            if !*mark && !div_row[1 + output.start + j].is_zero() {
                *mark = true;
                stack.push(j);
            }
        }
    }
    for i in (0..n_div).rev() {
        tick()?;
        if !active[i] {
            let col = output.start + i;
            divs.drop_rows(i, 1);
            divs.drop_columns(1 + col, 1);
            coeffs.remove(col);
        }
    }
    let local = LocalSpace::from_parts(domain, divs);
    if !local.divs_known() {
        return Err(invalid("unable to find suitable equality"));
    }
    Ok(Aff::from_coefficients(
        local,
        Val::from_integer(space.ctx(), denominator),
        IntVec::from_ints(space.ctx(), coeffs),
    ))
}

fn input_linear(space: &Space, denominator: Int, coeffs: Vec<Int>) -> Aff {
    let domain = expression_domain_space(space);
    let ctx = space.ctx();
    Aff::from_coefficients(
        LocalSpace::from(domain),
        Val::from_integer(ctx, denominator),
        IntVec::from_ints(ctx, coeffs),
    )
}

fn subtract_initial(
    mut aff: Aff,
    previous: &[Aff],
    coefficients: &[Int],
    divisor: &Int,
    tick: &mut Tick<'_>,
) -> IslResult<Aff> {
    for (value, coefficient) in previous.iter().zip(coefficients) {
        tick()?;
        if !coefficient.is_zero() {
            let scale = Val::from_integers(value.ctx(), coefficient.clone(), divisor.clone());
            aff = aff.try_sub(value.clone().try_scale_val(scale)?)?;
        }
    }
    Ok(aff)
}

fn extract_multi_aff(space: &Space, data: &Data, tick: &mut Tick<'_>) -> IslResult<MultiAff> {
    if space.is_params() {
        return Err(invalid("expected a proper set or map space"));
    }
    let output = output_range(data);
    let depends = simplify::output_div_dependencies(data, tick)?;
    let mut expressions = Vec::with_capacity(output.len());
    for (pos, col) in output.clone().enumerate() {
        tick()?;
        let (equality, modulo) = simplify::output_defining_equality(data, pos, &depends, tick)?
            .ok_or_else(|| invalid("unable to find suitable equality"))?;
        let equality = data.eq.row(equality);
        let mut coeffs = equality.to_vec();
        if equality[col] > 0 {
            seq::neg(&mut coeffs);
        }
        if let Some((div, _)) = modulo {
            coeffs[output.end + div] = Int::zero();
        }
        let aff = input_aff(space, data, &coeffs, equality[col].abs(), tick)?;
        let mut aff = subtract_initial(
            aff,
            &expressions,
            &equality[output.start..col],
            &equality[col],
            tick,
        )?;
        if let Some((div, lower)) = modulo {
            let lower = data.ineq.row(lower);
            let shift = input_aff(space, data, lower, Int::one(), tick)?;
            let shift = subtract_initial(
                shift,
                &expressions,
                &lower[output.start..col],
                &Int::from(-1),
                tick,
            )?;
            let modulus = Val::from_integer(space.ctx(), equality[output.end + div].abs());
            aff = aff
                .try_add(shift.clone())?
                .try_mod_val(modulus)?
                .try_sub(shift)?;
        }
        expressions.push(aff);
    }
    Ok(MultiAff::new_in_space(space.clone(), expressions))
}

impl MultiAff {
    /// Extract a parametric expression for each set dimension from its defining equality.
    ///
    /// # Panics
    ///
    /// Panics if a suitable equality is missing or the computation is interrupted.
    #[must_use]
    pub fn from_basic_set_equalities(set: BasicSet) -> Self {
        Self::try_from_basic_set_equalities(set).expect("unable to extract multi-affine expression")
    }

    /// Extract a parametric expression for each set dimension from its defining equality.
    ///
    /// # Errors
    ///
    /// Returns an error if a suitable equality is missing or the computation is interrupted.
    #[expect(
        clippy::needless_pass_by_value,
        reason = "conversion consumes the public handle"
    )]
    pub fn try_from_basic_set_equalities(set: BasicSet) -> IslResult<Self> {
        let tick = &mut || set.ctx().check_tick();
        tick()?;
        extract_multi_aff(set.space(), set.core.data(), tick)
    }
}

fn plain_extract(map: Map, mut hull: Data, tick: &mut Tick<'_>) -> IslResult<PwMultiAff> {
    simplify::drop_constraints_involving_unknown_divs(&mut hull, &mut *tick)?;
    let (space, coordinates) = extract_multi_aff(map.space(), &hull, tick)?.into_elements();
    let value = MultiAff::new_in_space(
        space,
        coordinates
            .into_iter()
            .map(Aff::try_floor)
            .collect::<IslResult<_>>()?,
    );
    let domain = if map.space().is_map() {
        map.try_domain()?
    } else {
        map.into_set().try_params()?
    };
    PwMultiAff::try_from_piece(domain, value)
}

/// Replace a strided coordinate by its quotient, solve for that quotient,
/// and compose with the transformation back to the original coordinate.
fn remove_stride(
    map: Map,
    hull: &Data,
    pos: usize,
    eq: &[Int],
    gcd: Int,
    tick: &mut Tick<'_>,
) -> IslResult<PwMultiAff> {
    let target = map.space().clone();
    let output = output_range(hull);
    let inputs = hull.layout().inputs;
    let set = if target.is_map() {
        map.try_wrap()?
    } else {
        map.into_set()
    };
    let set_space = SetSpace::try_from_space(set.space().clone()).expect("set space");
    let local = LocalSpace::from(set.space().clone());
    let mut row = eq[..output.end].to_vec();
    let col = output.start + pos;
    if eq[col] > 0 {
        seq::neg(&mut row);
    }
    row[col] = gcd;
    let replace = Aff::from_coefficients(local.clone(), 1, IntVec::from_ints(set.ctx(), row));

    let mut transform = Vec::with_capacity(inputs + output.len());
    for k in 0..inputs + output.len() {
        tick()?;
        transform.push(if k == inputs + pos {
            replace.clone()
        } else {
            Aff::try_var_on_domain(local.clone(), SetDim::Set, k)?
        });
    }
    let domain_transform = MultiAff::new(MapSpace::from_set(set_space.clone()), transform.clone());
    let set = set.try_preimage_multi_aff(domain_transform)?;
    let range = if target.is_map() {
        target.clone().range_raw()
    } else {
        target.clone()
    };
    let range_transform = MultiAff::new(
        MapSpace::from_domain_and_range(
            set_space,
            SetSpace::try_from_space(range).expect("range space"),
        ),
        transform.split_off(inputs),
    );
    let mut solved = if target.is_map() {
        extract_map(set.try_unwrap()?, tick)?
    } else {
        extract_map(set.into_map(), tick)?
    };
    if target.is_map() {
        let identity = MultiAff::try_identity_on_domain(
            SetSpace::try_from_space(target.domain_raw()).expect("domain"),
        )?;
        solved = PwMultiAff::from_multi_aff(identity).try_range_product(solved)?;
    }
    PwMultiAff::from_multi_aff(range_transform).try_pullback_pw_multi_aff(solved)
}

fn stride(data: &Data, tick: &mut Tick<'_>) -> IslResult<Option<(usize, usize, Int)>> {
    if data.div.rows() == 0 {
        return Ok(None);
    }
    let output = output_range(data);
    for (pos, col) in output.clone().enumerate() {
        for k in 0..data.eq.rows() {
            tick()?;
            let row = data.eq.row(k);
            if row[col].abs() != 1
                || seq::any_non_zero(&row[output.start..col])
                || seq::any_non_zero(&row[col + 1..output.end])
            {
                continue;
            }
            let gcd = seq::gcd(&row[output.end..]);
            if gcd > 1 {
                return Ok(Some((pos, k, gcd)));
            }
        }
    }
    Ok(None)
}

fn only_output(row: &[Int], output: &std::ops::Range<usize>, col: usize) -> bool {
    !row[col].is_zero()
        && !seq::any_non_zero(&row[output.start..col])
        && !seq::any_non_zero(&row[col + 1..output.end])
}

/// Look up an opposite bound in the run of inequalities with the same
/// absolute leading coefficient. The hull's constraints are sorted.
fn opposite_bound(
    data: &Data,
    row: &[Int],
    positions: impl Iterator<Item = usize>,
    bound: &Int,
    tick: &mut Tick<'_>,
) -> IslResult<Option<usize>> {
    let leading = seq::last_non_zero(row).expect("bound has a variable coefficient");
    for index in positions {
        tick()?;
        let other = data.ineq.row(index);
        if !row[leading].cmp_abs(&other[leading]).is_eq()
            || seq::any_non_zero(&other[leading + 1..])
        {
            break;
        }
        if seq::is_neg(&row[1..=leading], &other[1..=leading]) {
            return Ok(((&row[0] + &other[0]).abs() < *bound).then_some(index));
        }
    }
    Ok(None)
}

fn div_bound(
    space: &Space,
    data: &Data,
    col: usize,
    depends: &[bool],
    tick: &mut Tick<'_>,
) -> IslResult<Option<Aff>> {
    let output = output_range(data);
    for k in 0..data.ineq.rows() {
        tick()?;
        let row = data.ineq.row(k);
        let modulus = row[col].abs();
        if modulus <= 1
            || !only_output(row, &output, col)
            || row[output.end..]
                .iter()
                .zip(depends)
                .any(|(v, &dep)| dep && !v.is_zero())
        {
            continue;
        }
        if let Some(j) = opposite_bound(data, row, k + 1..data.ineq.rows(), &modulus, tick)? {
            let upper = if row[col] < 0 { row } else { data.ineq.row(j) };
            return Ok(Some(
                input_aff(space, data, upper, modulus, tick)?.try_floor()?,
            ));
        }
    }
    Ok(None)
}

fn mod_lower(
    data: &Data,
    col: usize,
    modulus: &Int,
    tick: &mut Tick<'_>,
) -> IslResult<Option<usize>> {
    let output = output_range(data);
    for i in (0..data.ineq.rows()).rev() {
        tick()?;
        let row = data.ineq.row(i);
        if row[col].abs() != 1
            || !only_output(row, &output, col)
            || seq::any_non_zero(&row[output.end..])
        {
            continue;
        }
        if let Some(j) = opposite_bound(data, row, (0..i).rev(), modulus, tick)? {
            return Ok(Some(if row[col] == 1 { i } else { j }));
        }
    }
    Ok(None)
}

fn modulo(space: &Space, data: &Data, base: Aff, lower: usize, modulus: Int) -> IslResult<Aff> {
    let output = output_range(data);
    let low = data.ineq.row(lower);
    let shift = input_linear(
        space,
        Int::one(),
        low[..output.start].iter().map(|v| -v).collect(),
    );
    let modulus = Val::from_integer(space.ctx(), modulus);
    base.try_sub(shift.clone())?
        .try_mod_val(modulus)?
        .try_add(shift)
}

fn mod_equality(
    space: &Space,
    data: &Data,
    col: usize,
    tick: &mut Tick<'_>,
) -> IslResult<Option<Aff>> {
    let output = output_range(data);
    if data.ineq.rows() < 2 || output.len() == 1 {
        return Ok(None);
    }
    for j in 0..data.eq.rows() {
        tick()?;
        let row = data.eq.row(j);
        let a = row[col].abs();
        if a.is_zero() {
            continue;
        }
        let gcd = seq::gcd_with(&seq::gcd(&row[col + 1..]), &row[output.start..col]);
        if gcd <= a || !(&gcd % &a).is_zero() {
            continue;
        }
        let n = gcd.div_exact(&a);
        if let Some(lower) = mod_lower(data, col, &n, tick)? {
            let base = input_linear(space, -&row[col], row[..output.start].to_vec());
            return Ok(Some(modulo(space, data, base, lower, n)?));
        }
    }
    Ok(None)
}

fn mod_inequality(
    space: &Space,
    data: &Data,
    col: usize,
    tick: &mut Tick<'_>,
) -> IslResult<Option<Aff>> {
    let output = output_range(data);
    if data.div.rows() == 0 || data.ineq.rows() < 4 {
        return Ok(None);
    }
    for j in 0..data.ineq.rows() {
        tick()?;
        let row = data.ineq.row(j);
        if !only_output(row, &output, col) {
            continue;
        }
        let locals = &row[output.end..];
        let Some(k) = seq::last_non_zero(locals) else {
            continue;
        };
        let div = data.div.row(k);
        let m = row[col].abs();
        if locals[k] >= 0
            || seq::any_non_zero(&locals[..k])
            || div[0] != -&locals[k]
            || !(&div[0] % &m).is_zero()
            || row[1..output.end + k] != div[2..=output.end + k]
        {
            continue;
        }
        let n = div[0].div_exact(&m);
        let offset = &n - &Int::one();
        if row[0] > &div[1] - &(&offset * &m) {
            return Ok(None);
        }
        if let Some(lower) = mod_lower(data, col, &n, tick)? {
            let mut base = input_linear(space, m, div[1..=output.start].to_vec()).try_floor()?;
            if row[col] > 0 {
                base = base.neg();
            }
            let offset = if row[col] > 0 { offset } else { -offset };
            let base = base.try_add_constant_val(Val::from_integer(space.ctx(), offset))?;
            return Ok(Some(modulo(space, data, base, lower, n)?));
        }
        return Ok(None);
    }
    Ok(None)
}

fn plug_output(map: Map, pos: usize, affine: Aff, tick: &mut Tick<'_>) -> IslResult<PwMultiAff> {
    let domain = affine.local_space().space().clone();
    let arity = domain.dim(crate::SpaceDim::Set).unwrap_or(0);
    let extension = if map.space().is_map() {
        let identity = MultiAff::try_identity_on_domain(
            SetSpace::try_from_space(domain.clone()).expect("domain"),
        )?;
        let scalar = scalar_expression_space(domain);
        let product = MapSpace::try_from_space(identity.space().clone())
            .expect("identity map")
            .range_product(MapSpace::try_from_space(scalar).expect("scalar map"));
        let mut coordinates: Vec<_> = identity.iter().cloned().collect();
        coordinates.push(affine);
        MultiAff::new(product, coordinates)
    } else {
        MultiAff::from_aff(affine)
    };
    let map = if map.space().is_map() {
        map.try_apply_domain(Map::try_from_multi_aff(extension.clone())?)?
    } else {
        Map::try_from_domain_and_range(Set::try_from_multi_aff(extension.clone())?, map.into_set())?
    };
    let map = map.try_equate(MapDim::In, arity, MapDim::Out, pos)?;
    extract_map(map, tick)?.try_pullback_multi_aff(extension)
}

fn is_single_valued(map: &Map, tick: &mut Tick<'_>) -> IslResult<bool> {
    if map.space().is_map() || map.space().is_params() {
        return if map.space().is_params() {
            Ok(true)
        } else {
            map.try_is_single_valued()
        };
    }
    let space = map.space().clone().into_range_map_raw();
    let mut relation = UnionCore::empty(space.clone());
    for part in &map.core.disjuncts {
        tick()?;
        relation
            .disjuncts
            .push(RelationCore::from_data(space.clone(), part.data().clone()));
    }
    Map::from_core(crate::cow::new(relation)).try_is_single_valued()
}

fn extract_map(map: Map, tick: &mut Tick<'_>) -> IslResult<PwMultiAff> {
    tick()?;
    let space = map.space().clone();
    if space.is_params() {
        return Err(invalid("expected a proper set or map space"));
    }
    if map.n_basic_map() == 0 {
        return Ok(PwMultiAff::empty_in_space(space, None));
    }
    if map.n_basic_map() == 1 {
        let hull = map.clone().try_unshifted_simple_hull()?;
        let mut data = hull.core.data().clone();
        simplify::plain_affine_hull(&mut data, &mut *tick)?;
        if simplify::try_plain_is_single_valued(&data, tick)? {
            return plain_extract(map, data, tick);
        }
    }

    let map = map.try_detect_equalities()?;
    let hull = map.clone().try_unshifted_simple_hull()?;
    let mut data = hull.core.data().clone();
    if simplify::try_plain_is_single_valued(&data, tick)? {
        return plain_extract(map, data, tick);
    }
    if let Some((pos, eq, gcd)) = stride(&data, tick)? {
        return remove_stride(map, &data, pos, data.eq.row(eq), gcd, tick);
    }

    simplify::sort_constraints(&mut data);
    let depends = simplify::output_div_dependencies(&data, tick)?;
    for (pos, col) in output_range(&data).enumerate() {
        tick()?;
        if let Some(aff) = div_bound(&space, &data, col, &depends, tick)? {
            return plug_output(map, pos, aff, tick);
        }
        if let Some(aff) = mod_equality(&space, &data, col, tick)? {
            return plug_output(map, pos, aff, tick);
        }
        if let Some(aff) = mod_inequality(&space, &data, col, tick)? {
            return plug_output(map, pos, aff, tick);
        }
    }

    if !is_single_valued(&map, tick)? {
        return Err(invalid("map is not single-valued"));
    }
    let map = map.try_make_disjoint()?;
    let mut result = PwMultiAff::empty_in_space(space, None);
    for part in map.basic_maps() {
        tick()?;
        result = result.try_add_disjoint(part.try_lexmin_pw_multi_aff()?)?;
    }
    Ok(result)
}

impl PwMultiAff {
    /// Extract the piecewise multi-affine representation of a single-valued map.
    ///
    /// # Panics
    ///
    /// Panics if the relation is not single-valued or the computation is interrupted.
    #[must_use]
    pub fn from_map(map: Map) -> Self {
        Self::try_from_map(map).expect("cannot extract piecewise multi-affine expression")
    }

    /// Extract the piecewise multi-affine representation of a single-valued map.
    ///
    /// # Errors
    ///
    /// Returns an error if the relation is not single-valued or the computation is interrupted.
    pub fn try_from_map(map: Map) -> IslResult<Self> {
        let ctx = map.ctx().clone();
        extract_map(map, &mut || ctx.check_tick())
    }

    /// Extract the coordinates of a set with at most one point per parameter value.
    ///
    /// # Panics
    ///
    /// Panics if extraction fails or is interrupted.
    #[must_use]
    pub fn from_set(set: Set) -> Self {
        Self::try_from_set(set).expect("cannot extract parametric coordinates")
    }

    /// Extract the coordinates of a set with at most one point per parameter value.
    ///
    /// # Errors
    ///
    /// Returns an error if a parameter value has multiple points or computation is interrupted.
    pub fn try_from_set(set: Set) -> IslResult<Self> {
        Self::try_from_map(set.into_map())
    }
}

impl Map {
    operation!(as_pw_multi_aff, try_as_pw_multi_aff, PwMultiAff);

    /// Extract the piecewise multi-affine representation of the map.
    ///
    /// # Errors
    ///
    /// Returns an error if the map is not single-valued or computation is interrupted.
    pub fn try_as_pw_multi_aff(self) -> IslResult<PwMultiAff> {
        PwMultiAff::try_from_map(self)
    }
}

impl Set {
    operation!(as_pw_multi_aff, try_as_pw_multi_aff, PwMultiAff);

    /// Extract the coordinates of a set with at most one point per parameter value.
    ///
    /// # Errors
    ///
    /// Returns an error if a parameter value has multiple points or computation is interrupted.
    pub fn try_as_pw_multi_aff(self) -> IslResult<PwMultiAff> {
        PwMultiAff::try_from_set(self)
    }
}
