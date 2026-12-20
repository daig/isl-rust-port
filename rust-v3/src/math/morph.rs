// Copyright 2005-2007 Universiteit Leiden
// Copyright 2008-2009 Katholieke Universiteit Leuven
// Copyright 2010-2011 INRIA Saclay
// Copyright 2014 Ecole Normale Superieure
// MIT-licensed algorithms from isl_morph.c and isl_factorization.c.

use super::{Tick, affine_hull, equalities, raw_mat::RawMat, sample, seq, simplify};
use crate::int::Int;
use crate::relation::{BasicRelationData, RelationCore, UnionCore};
use crate::{
    Aff, BasicSet, GbrMode, IntVec, IslError, IslResult, LocalSpace, MapSpace, MultiAff, Set,
    SetDim, SetSpace, Space, SpaceDim, Val,
};
use std::rc::Rc;

struct FactorGroups {
    pivot: Vec<usize>,
    leader: Vec<usize>,
    count: Vec<usize>,
    row_seen: Vec<bool>,
}

impl FactorGroups {
    fn new(h: &RawMat) -> Self {
        let mut row = 0;
        let pivot = (0..h.columns())
            .map(|col| {
                while row < h.rows() && h.row(row)[col].is_zero() {
                    row += 1;
                }
                row
            })
            .collect();
        Self {
            pivot,
            leader: (0..h.columns()).collect(),
            count: vec![1; h.columns()],
            row_seen: vec![false; h.rows()],
        }
    }

    fn update_leader(&mut self, column: usize) -> usize {
        let mut leader = self.leader[column];
        while self.count[leader] == 0 {
            leader = self.leader[leader];
        }
        self.leader[column] = leader;
        leader
    }

    fn update(&mut self, h: &RawMat, tick: &mut Tick<'_>) -> IslResult<()> {
        for i in 0..h.columns() {
            tick()?;
            let pivot = self.pivot[i];
            if self.count[0] == h.columns() {
                break;
            }
            if pivot == h.rows() {
                continue;
            }
            self.row_seen[pivot] = true;
            for j in pivot + 1..h.rows() {
                if h.row(j)[i].is_zero() || self.row_seen[j] {
                    continue;
                }
                self.row_seen[j] = true;
                for k in i + 1..h.columns() {
                    if j < self.pivot[k] {
                        break;
                    }
                    let a = self.update_leader(i);
                    let b = self.update_leader(k);
                    if a != b && !h.row(j)[k].is_zero() {
                        let (first, second) = (a.min(b), a.max(b));
                        self.count[first] += self.count[second];
                        self.count[second] = 0;
                        self.leader[second] = first;
                    }
                }
            }
        }
        for i in 1..h.columns() {
            self.update_leader(i);
        }
        Ok(())
    }
}

pub(super) struct FactorBasis {
    pub(super) map: RawMat,
    pub(super) inv: RawMat,
    pub(super) groups: Vec<usize>,
}

pub(super) fn factor_basis(
    data: &BasicRelationData,
    tick: &mut Tick<'_>,
) -> IslResult<Option<FactorBasis>> {
    if data.div.rows() != 0 {
        return Err(IslError::Invalid(
            "factorization requires no local divisions".into(),
        ));
    }
    let layout = data.layout();
    let dim = layout.outputs;
    if dim <= 1 {
        return Ok(None);
    }
    let first = layout.parameters + layout.inputs;
    let mut h = RawMat::zero(data.eq.rows() + data.ineq.rows(), dim);
    for (rows, start) in [(&data.eq, 0), (&data.ineq, data.eq.rows())] {
        for i in 0..rows.rows() {
            h.row_mut(start + i)
                .clone_from_slice(&rows.row(i)[1 + first..]);
        }
    }
    let (h, mut u, mut q) = h.try_hermite_left(false, true, true, &mut *tick)?;
    let mut group = FactorGroups::new(&h);
    group.update(&h, tick)?;
    if group.count[0] == dim {
        return Ok(None);
    }
    let mut done = 0;
    let mut groups = Vec::new();
    while done != dim {
        tick()?;
        let leader = group.leader[done];
        let count = group.count[leader];
        for i in done + 1..done + count {
            if group.leader[i] == leader {
                continue;
            }
            let j = (done + count..dim)
                .find(|&j| group.leader[j] == leader)
                .ok_or_else(|| IslError::Internal("missing factor group column".into()))?;
            group.leader[j] = group.leader[i];
            q.swap_rows(i, j);
            u.swap_cols(i, j);
        }
        done += count;
        groups.push(count);
    }
    let prefix = RawMat::identity(1 + first);
    Ok(Some(FactorBasis {
        map: RawMat::try_block_diagonal(prefix.clone(), q, &mut *tick)?,
        inv: RawMat::try_block_diagonal(prefix, u, &mut *tick)?,
        groups,
    }))
}

#[derive(Clone)]
pub(crate) struct Morph {
    pub(crate) dom: Rc<RelationCore>,
    pub(crate) ran: Rc<RelationCore>,
    pub(crate) map: RawMat,
    pub(crate) inv: RawMat,
}

fn as_set(space: Space) -> SetSpace {
    space.try_into_set().expect("morphism set space")
}

// Compression and general morphism composition are also used by the PIP layer.
#[allow(dead_code)]
impl Morph {
    pub(crate) fn identity(core: &RelationCore) -> Self {
        let universe = BasicSet::universe(as_set(core.space().clone())).into_core();
        let id = RawMat::identity(1 + core.space().total_dim());
        Self {
            dom: universe.clone(),
            ran: universe,
            map: id.clone(),
            inv: id,
        }
    }

    pub(crate) fn empty(core: &RelationCore) -> Self {
        let empty = BasicSet::empty(as_set(core.space().clone())).into_core();
        let id = RawMat::identity(1 + core.space().total_dim());
        Self {
            dom: empty.clone(),
            ran: empty,
            map: id.clone(),
            inv: id,
        }
    }

    pub(crate) fn inverse(self) -> Self {
        Self {
            dom: self.ran,
            ran: self.dom,
            map: self.inv,
            inv: self.map,
        }
    }

    pub(crate) fn remove_dom_dims(
        mut self,
        dim: SetDim,
        first: usize,
        count: usize,
        tick: &mut Tick<'_>,
    ) -> IslResult<Self> {
        tick()?;
        if count == 0 {
            return Ok(self);
        }
        let offset = if dim == SetDim::Param {
            0
        } else {
            self.dom.space().n_param()
        };
        self.dom = BasicSet::from_core(self.dom)
            .try_remove_dims(dim, first, count)?
            .into_core();
        self.map.drop_cols(1 + offset + first, count);
        self.inv.drop_rows(1 + offset + first, count);
        Ok(self)
    }

    pub(crate) fn remove_ran_dims(
        mut self,
        dim: SetDim,
        first: usize,
        count: usize,
        tick: &mut Tick<'_>,
    ) -> IslResult<Self> {
        tick()?;
        if count == 0 {
            return Ok(self);
        }
        let offset = if dim == SetDim::Param {
            0
        } else {
            self.ran.space().n_param()
        };
        self.ran = BasicSet::from_core(self.ran)
            .try_remove_dims(dim, first, count)?
            .into_core();
        self.map.drop_rows(1 + offset + first, count);
        self.inv.drop_cols(1 + offset + first, count);
        Ok(self)
    }

    pub(crate) fn dom_params(self, tick: &mut Tick<'_>) -> IslResult<Self> {
        let n = self.dom.space().dim(SpaceDim::Set).unwrap_or(0);
        let mut morph = self.remove_dom_dims(SetDim::Set, 0, n, tick)?;
        morph.dom = BasicSet::from_core(morph.dom).try_params()?.into_core();
        Ok(morph)
    }

    pub(crate) fn ran_params(self, tick: &mut Tick<'_>) -> IslResult<Self> {
        let n = self.ran.space().dim(SpaceDim::Set).unwrap_or(0);
        let mut morph = self.remove_ran_dims(SetDim::Set, 0, n, tick)?;
        morph.ran = BasicSet::from_core(morph.ran).try_params()?.into_core();
        Ok(morph)
    }

    pub(crate) fn vec_product(&self, vec: &[Int]) -> Vec<Int> {
        sample::mat_vec_product(&self.map, vec)
    }

    fn inverse_affine(&self, tick: &mut Tick<'_>) -> IslResult<MultiAff> {
        let ctx = self.dom.space().ctx();
        let inputs = self.inv.columns() - 1;
        let outputs = self.inv.rows() - 1;
        let space = MapSpace::anonymous(ctx, 0, inputs, outputs);
        let local = LocalSpace::from(space.clone().domain().into_space());
        let denominator = Val::from_integer(ctx, self.inv.row(0)[0].clone());
        let mut elements = Vec::with_capacity(outputs);
        for i in 1..=outputs {
            tick()?;
            elements.push(Aff::from_coefficients(
                local.clone(),
                &denominator,
                IntVec::from_ints(ctx, self.inv.row(i).to_vec()),
            ));
        }
        Ok(MultiAff::new_in_space(space.into_space(), elements))
    }

    /// Expose variable compression and its inverse with parameters left as parameters.
    pub(crate) fn variable_affines(
        &self,
        compressed_id: crate::Id,
        tick: &mut Tick<'_>,
    ) -> IslResult<(MultiAff, MultiAff)> {
        let original = as_set(self.dom.space().clone());
        let compressed = as_set(
            self.ran
                .space()
                .clone()
                .set_tuple_id(crate::SpaceTuple::Set, compressed_id),
        );
        let params = original.as_space().n_param();
        let ctx = self.dom.space().ctx();
        let mut affine =
            |source: SetSpace, target: SetSpace, matrix: &RawMat| -> IslResult<MultiAff> {
                let local = LocalSpace::from(source.as_space().clone());
                let denominator = Val::from_integer(ctx, matrix.row(0)[0].clone());
                let mut elements = Vec::with_capacity(target.as_space().total_dim() - params);
                for i in 1 + params..matrix.rows() {
                    tick()?;
                    elements.push(Aff::from_coefficients(
                        local.clone(),
                        &denominator,
                        IntVec::from_ints(ctx, matrix.row(i).to_vec()),
                    ));
                }
                let space = MapSpace::from_domain_and_range(source, target);
                Ok(MultiAff::new_in_space(space.into_space(), elements))
            };
        Ok((
            affine(original.clone(), compressed.clone(), &self.map)?,
            affine(compressed, original, &self.inv)?,
        ))
    }

    pub(crate) fn apply_basic_set(
        &self,
        bset: Rc<RelationCore>,
        tick: &mut Tick<'_>,
    ) -> IslResult<Rc<RelationCore>> {
        if bset.space() != self.dom.space() {
            return Err(IslError::Invalid(
                "morphism domain does not match set".into(),
            ));
        }
        let affine = self.inverse_affine(tick)?;
        crate::relation::algebra::apply_basic_morph(bset, &self.ran, &affine, tick)
    }

    pub(crate) fn apply_set(
        &self,
        set: Rc<UnionCore>,
        tick: &mut Tick<'_>,
    ) -> IslResult<Rc<UnionCore>> {
        let set = Set::from_core(set);
        if set.space() != self.dom.space() {
            return Err(IslError::Invalid(
                "morphism domain does not match set".into(),
            ));
        }
        let affine = self.inverse_affine(tick)?;
        crate::relation::algebra::apply_union_morph(set.into_core(), &self.ran, affine, tick)
    }

    pub(crate) fn compose(self, next: Self, tick: &mut Tick<'_>) -> IslResult<Self> {
        let map = self.map.product(&next.map, &mut *tick)?;
        let inv = next.inv.product(&self.inv, &mut *tick)?;
        let dom = next
            .clone()
            .inverse()
            .apply_basic_set(self.dom.clone(), tick)?;
        let dom = crate::relation::algebra::intersect(dom, next.dom.clone(), None, tick)?;
        let ran = self.apply_basic_set(next.ran, tick)?;
        let ran = crate::relation::algebra::intersect(ran, self.ran, None, tick)?;
        Ok(Self { dom, ran, map, inv })
    }

    pub(crate) fn variable_compression(
        core: &RelationCore,
        dim: SpaceDim,
        tick: &mut Tick<'_>,
    ) -> IslResult<Self> {
        let data = core.data();
        if simplify::plain_is_empty(data) {
            return Ok(Self::empty(core));
        }
        if data.div.rows() != 0 || !matches!(dim, SpaceDim::Param | SpaceDim::Set) {
            return Err(IslError::Invalid(
                "variable compression requires set dimensions without locals".into(),
            ));
        }
        let count = core.space().dim(dim).expect("compression dimension");
        let first = if dim == SpaceDim::Param {
            0
        } else {
            core.space().n_param()
        };
        let end = 1 + first + count;
        let start_eq = (0..data.eq.rows())
            .find(|&i| !seq::any_non_zero(&data.eq.row(i)[end..]))
            .unwrap_or(data.eq.rows());
        let n_eq = (start_eq..data.eq.rows())
            .take_while(|&i| seq::any_non_zero(&data.eq.row(i)[1 + first..end]))
            .count();
        if n_eq == 0 {
            return Ok(Self::identity(core));
        }
        let matrix = simplify::matrix_from_rows(&data.eq, start_eq..start_eq + n_eq, end);
        let (inv, map) = equalities::final_variable_compression(&matrix, first, true, &mut *tick)?;
        if inv.columns() == 0 {
            return Ok(Self::empty(core));
        }
        let rest = RawMat::identity(data.eq.columns() - end);
        let inv = RawMat::try_block_diagonal(inv, rest.clone(), &mut *tick)?;
        let map = RawMat::try_block_diagonal(map.expect("compression map"), rest, &mut *tick)?;
        let space = core
            .space()
            .clone()
            .drop_dims(dim, 0, count)
            .insert_dims(dim, 0, count - n_eq);
        let ran = BasicSet::universe(as_set(space)).into_core();
        let mut dom = BasicSet::universe(as_set(core.space().clone())).into_core();
        let data_dom = RelationCore::make_mut(&mut dom).data_mut();
        for i in start_eq..start_eq + n_eq {
            data_dom.eq.push(data.eq.row(i).to_vec());
        }
        Ok(Self { dom, ran, map, inv })
    }

    pub(crate) fn parameter_compression(
        core: &RelationCore,
        tick: &mut Tick<'_>,
    ) -> IslResult<Self> {
        let data = core.data();
        if simplify::plain_is_empty(data) {
            return Ok(Self::empty(core));
        }
        let n_eq = data.eq.rows();
        if n_eq == 0 {
            return Ok(Self::identity(core));
        }
        let layout = data.layout();
        let first = 1 + layout.parameters;
        if n_eq > layout.outputs + layout.locals
            || !seq::any_non_zero(&data.eq.row(n_eq - 1)[first..])
        {
            return Err(IslError::Invalid(
                "parameter compression requires echelon equalities involving variables".into(),
            ));
        }
        let rows = simplify::matrix_from_rows(&data.eq, 0..n_eq, data.eq.columns());
        let b = rows.submatrix(0..n_eq, 0..first).to_owned();
        let h = rows.submatrix(0..n_eq, first..rows.columns()).to_owned();
        let inv = equalities::parameter_compression_ext(&b, h, &mut *tick)?;
        let inv = RawMat::try_block_diagonal(inv, RawMat::identity(layout.outputs), &mut *tick)?;
        let map = inv.clone().hermite_right_inverse::<IslError>(&mut *tick)?;
        let universe = BasicSet::universe(as_set(core.space().clone())).into_core();
        Ok(Self {
            dom: universe.clone(),
            ran: universe,
            map,
            inv,
        })
    }

    pub(crate) fn full_compression(
        mut core: Rc<RelationCore>,
        gbr: GbrMode,
        tick: &mut Tick<'_>,
    ) -> IslResult<Self> {
        affine_hull::detect_equalities(RelationCore::make_mut(&mut core).data_mut(), gbr, tick)?;
        let params = Self::variable_compression(&core, SpaceDim::Param, tick)?;
        core = params.apply_basic_set(core, tick)?;
        let strides = Self::parameter_compression(&core, tick)?;
        core = strides.apply_basic_set(core, tick)?;
        let params = strides.compose(params, tick)?;
        Self::variable_compression(&core, SpaceDim::Set, tick)?.compose(params, tick)
    }
}

pub(crate) struct Factorizer {
    bset: Rc<RelationCore>,
    pub(crate) morph: Morph,
    pub(crate) groups: Vec<usize>,
}

// Sampling shares the Hermite factorization with the context-owned entry point.
#[allow(dead_code)]
pub(crate) fn factorize_basic_set(
    core: &Rc<RelationCore>,
    tick: &mut Tick<'_>,
) -> IslResult<Option<Factorizer>> {
    let Some(basis) = factor_basis(core.data(), tick)? else {
        return Ok(None);
    };
    let dim = core.data().layout().outputs;
    let space = core
        .space()
        .clone()
        .drop_dims(SpaceDim::Set, 0, dim)
        .insert_dims(SpaceDim::Set, 0, dim);
    let dom = BasicSet::universe(as_set(core.space().clone())).into_core();
    let ran = BasicSet::universe(as_set(space)).into_core();
    Ok(Some(Factorizer {
        bset: core.clone(),
        morph: Morph {
            dom,
            ran,
            map: basis.map,
            inv: basis.inv,
        },
        groups: basis.groups,
    }))
}

#[allow(dead_code)]
impl Factorizer {
    pub(crate) fn every_factor_basic_set(
        &self,
        mut callback: impl FnMut(Rc<RelationCore>, &mut Tick<'_>) -> IslResult<bool>,
        tick: &mut Tick<'_>,
    ) -> IslResult<bool> {
        let transformed = self.morph.apply_basic_set(self.bset.clone(), tick)?;
        let mut first = 0;
        let dim = transformed.data().layout().outputs;
        for &len in &self.groups {
            tick()?;
            let mut factor = transformed.clone();
            let end = first + len;
            let prefix = 1 + factor.space().n_param();
            let data = RelationCore::make_mut(&mut factor).data_mut();
            simplify::drop_constraints_involving(data, prefix + end..prefix + dim);
            simplify::drop_constraints_involving(data, prefix..prefix + first);
            let space = factor
                .space()
                .clone()
                .drop_dims(SpaceDim::Set, end, dim - end)
                .drop_dims(SpaceDim::Set, 0, first);
            let data = RelationCore::make_mut(&mut factor).data_mut();
            data.drop_columns(prefix + end, dim - end);
            data.drop_columns(prefix, first);
            RelationCore::replace_space(&mut factor, space);
            if !callback(factor, tick)? {
                return Ok(false);
            }
            first = end;
        }
        Ok(true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Constraint, Context, SetDim};

    #[test]
    fn compression_projects_parameters_and_variables_and_restores_coordinates() {
        Context::with(|ctx| {
            let space = ctx
                .set_space(1, 1)
                .into_space()
                .set_dim_name(SpaceDim::Param, 0, "p");
            let local = LocalSpace::from(space);
            let set = BasicSet::from_constraints(
                local.clone(),
                vec![
                    Constraint::equality(local.clone(), ctx.int_vec([0, -1, 2])),
                    Constraint::inequality(local, ctx.int_vec([-1, 0, 1])),
                ],
            );
            let core = set.into_core();
            let tick = &mut || ctx.check_tick();
            let morph = Morph::full_compression(core.clone(), ctx.gbr(), tick).unwrap();
            let compressed = morph.apply_basic_set(core, tick).unwrap();
            assert_eq!(compressed.space().dim(SpaceDim::Set), Some(0));
            let point = BasicSet::from_core(compressed).sample_point();
            assert_eq!(point.coordinate(SetDim::Param, 0), ctx.val(1));
            let original = [Int::one(), Int::from(6), Int::from(3)];
            let mut restored = morph
                .clone()
                .inverse()
                .vec_product(&morph.vec_product(&original));
            seq::normalize(&mut restored);
            assert_eq!(restored, original);
        });
    }

    #[test]
    fn factorizer_builds_factors_in_order_and_honors_callback() {
        Context::with(|ctx| {
            let local = LocalSpace::from(ctx.set_space(0, 2));
            let set = BasicSet::from_constraints(
                local.clone(),
                vec![
                    Constraint::inequality(local.clone(), ctx.int_vec([0, 1, 0])),
                    Constraint::inequality(local.clone(), ctx.int_vec([3, -1, 0])),
                    Constraint::inequality(local.clone(), ctx.int_vec([-4, 0, 1])),
                    Constraint::inequality(local, ctx.int_vec([7, 0, -1])),
                ],
            );
            let core = set.into_core();
            let tick = &mut || ctx.check_tick();
            let factorizer = factorize_basic_set(&core, tick).unwrap().unwrap();
            assert_eq!(factorizer.groups, [1, 1]);
            let mut minima = Vec::new();
            let every = factorizer
                .every_factor_basic_set(
                    |core, _| {
                        minima.push(BasicSet::from_core(core).dim_min_val(0));
                        Ok(minima.len() == 1)
                    },
                    tick,
                )
                .unwrap();
            assert!(!every);
            assert_eq!(minima, [ctx.val(0), ctx.val(4)]);
        });
    }
}
