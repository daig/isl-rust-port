use super::loops::iterator_map;
use super::{AstBuild, DEFAULT_UNION_SIZE, Graft, dimensions, invalid, map_space, order_executed};
use crate::int::Int;
use crate::{
    Aff, AstLoopType, IslResult, LocalSpace, LocalSpaceDim, Map, MapDim, MultiAff, Set, SetDim,
    Space, SpaceDim, SpaceTuple, UnionMap, Val,
};
use std::rc::Rc;

pub(super) struct Shift {
    build: AstBuild,
    executed: UnionMap,
    insert_zero: MultiAff,
}

impl Shift {
    pub(super) fn generate(self) -> IslResult<Vec<Graft>> {
        let mut grafts = self.build.generate_component_regions(&self.executed)?;
        for graft in &mut grafts {
            self.build.ctx().check_tick()?;
            graft.guard = graft
                .guard
                .clone()
                .try_preimage_multi_aff(self.insert_zero.clone())?;
            graft.enforced = graft
                .enforced
                .clone()
                .try_preimage_multi_aff(self.insert_zero.clone())?;
        }
        Ok(grafts)
    }
}

impl AstBuild {
    pub(super) fn component_shift(&self, executed: &UnionMap) -> IslResult<Option<Shift>> {
        if executed.len() <= 1 || !self.can_shift()? {
            return Ok(None);
        }
        let depth = self.0.depth;
        let mut domains = Vec::new();
        for map in executed.entries() {
            self.ctx().check_tick()?;
            let domain = map.clone().try_domain()?;
            let fixed = !domain.plain_val_if_fixed(SetDim::Set, depth).is_nan();
            let domain = if fixed {
                domain
            } else {
                self.eliminate_inner(domain)?
            };
            domains.push((map, domain, fixed));
        }
        let mut varying = domains
            .iter()
            .enumerate()
            .filter(|(_, (_, _, fixed))| !fixed);
        let Some((base, (_, reference, _))) = varying.next() else {
            return Ok(None);
        };
        if varying.next().is_none() {
            return Ok(None);
        }
        let mut residues = Vec::with_capacity(domains.len());
        let mut modulus = Int::zero();
        for (_, domain, _) in &domains {
            self.ctx().check_tick()?;
            let deltas = self.join_prefix(reference, domain)?.try_deltas()?;
            let (factor, residue) = deltas.try_dim_residue_class(depth)?;
            modulus = modulus.gcd(&factor.into_integer());
            if modulus == Int::one() {
                return Ok(None);
            }
            residues.push(residue.into_integer());
        }
        if modulus.is_zero()
            || domains
                .iter()
                .zip(&residues)
                .all(|((_, _, fixed), offset)| *fixed || offset == &residues[base])
        {
            return Ok(None);
        }
        let first = self.first_shift_domain(domains.iter().map(|(_, domain, _)| domain))?;
        let maps = domains
            .into_iter()
            .zip(&residues)
            .map(|((map, _, _), residue)| {
                let offset = (residue - &residues[first]).mod_floor(&modulus);
                (map, offset)
            });
        Ok(Some(self.build_shift(executed, maps)?))
    }

    fn can_shift(&self) -> IslResult<bool> {
        if let Some(node) = &self.0.schedule_node {
            return Ok(!node.is_subtree_anchored());
        }
        for map in self.options().entries() {
            self.ctx().check_tick()?;
            if map.space().tuple_dim(SpaceTuple::In).unwrap_or(0) <= self.0.depth {
                continue;
            }
            for basic in map.basic_maps() {
                self.ctx().check_tick()?;
                let local = basic.local_space();
                let column = 1 + local.space().n_param() + self.0.depth;
                if local.involves_dims(LocalSpaceDim::In, self.0.depth, 1)
                    || basic
                        .constraints()
                        .iter()
                        .any(|c| !c.coefficients().into_values()[column].is_zero())
                {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    fn first_shift_domain<'a>(
        &self,
        domains: impl IntoIterator<Item = &'a Set>,
    ) -> IslResult<usize> {
        let mut best: Option<(usize, Map)> = None;
        for (index, domain) in domains.into_iter().enumerate() {
            self.ctx().check_tick()?;
            let minimum = iterator_map(domain.clone(), self.0.depth)?.try_lexmin()?;
            if let Some((_, previous)) = &best {
                let pairs = minimum.clone().try_apply_domain(previous.clone())?;
                let below = pairs.try_order_gt(MapDim::In, 0, MapDim::Out, 0)?;
                if below.try_is_empty()? {
                    continue;
                }
            }
            best = Some((index, minimum));
        }
        best.map(|(index, _)| index)
            .ok_or_else(|| invalid("missing shifted schedule domain"))
    }

    fn build_shift(
        &self,
        executed: &UnionMap,
        maps: impl IntoIterator<Item = (Map, Int)>,
    ) -> IslResult<Shift> {
        let depth = self.0.depth;
        let position = depth + 1;
        let original = self.context().space();
        let space = original.clone().insert_dims(SpaceDim::Set, position, 1);
        let project = insertion_projection(&space, original, position, false)?;
        let mut shifted = UnionMap::empty(executed.parameter_space().clone());
        for (map, offset) in maps {
            self.ctx().check_tick()?;
            let offset_val = Val::from_integer(self.ctx(), offset);
            let mut coords: Vec<_> = project.iter().cloned().collect();
            coords[depth] = coords[depth]
                .clone()
                .try_add_constant_val(offset_val.clone())?;
            let transform = MultiAff::new(map_space(&space, original)?, coords);
            let translation = Map::try_from_multi_aff(transform)?.reverse().try_fix_val(
                MapDim::Out,
                position,
                offset_val,
            )?;
            let map = map.try_apply_domain(translation)?;
            shifted = shifted.add_map(map);
        }
        let insert_zero = insertion_projection(original, &space, position, true)?;
        let mut build = self.clone();
        let state = Rc::make_mut(&mut build.0);
        state.context = state
            .context
            .clone()
            .try_preimage_multi_aff(project.clone())?;
        state.generated = state
            .generated
            .clone()
            .try_preimage_multi_aff(project.clone())?;
        state.pending = state
            .pending
            .clone()
            .try_preimage_multi_aff(project.clone())?;
        if let Some(values) = state.values.take() {
            let values = values.try_pullback_multi_aff(project.clone())?;
            let local = LocalSpace::from(space.clone());
            let mut coords: Vec<_> = values.iter().cloned().collect();
            coords.insert(
                position,
                Aff::try_var_on_domain(local, SetDim::Set, position)?,
            );
            state.values = Some(MultiAff::new(map_space(&space, &space)?, coords));
        }
        state.iterators.insert(position, self.ctx().id(""));
        state.eliminated.insert(position, false);
        state.internal_to_input = None;
        if state.schedule_node.is_some() {
            state
                .loop_types
                .insert(position - state.outer_pos, AstLoopType::Default);
            state.isolated = Some(Set::empty(super::set_space(&space)?));
        } else {
            state.options =
                insert_option_dimension(&state.options, &project, position - state.outer_pos)?;
        }
        Ok(Shift {
            build,
            executed: order_executed(shifted, DEFAULT_UNION_SIZE)?,
            insert_zero,
        })
    }
}

fn insertion_projection(
    domain: &Space,
    range: &Space,
    position: usize,
    insert: bool,
) -> IslResult<MultiAff> {
    let local = LocalSpace::from(domain.clone());
    let mut coordinates = Vec::new();
    for i in 0..dimensions(range) {
        domain.ctx().check_tick()?;
        if insert && i == position {
            coordinates.push(Aff::zero_on_domain(local.clone()));
        } else {
            let source = if insert {
                i - usize::from(i > position)
            } else {
                i + usize::from(i >= position)
            };
            coordinates.push(Aff::try_var_on_domain(local.clone(), SetDim::Set, source)?);
        }
    }
    Ok(MultiAff::new(map_space(domain, range)?, coordinates))
}

fn insert_option_dimension(
    options: &UnionMap,
    projection: &MultiAff,
    position: usize,
) -> IslResult<UnionMap> {
    let ctx = options.ctx();
    let options = options
        .clone()
        .try_preimage_domain_multi_aff(projection.clone())?;
    let mut result = UnionMap::empty(options.parameter_space().clone());
    for option in options.entries() {
        ctx.check_tick()?;
        let range = option.space().clone().range_raw();
        if dimensions(&range) == 0 {
            continue;
        }
        let local = LocalSpace::from(range.clone());
        let index = Aff::try_var_on_domain(local.clone(), SetDim::Set, 0)?;
        let boundary = Aff::val_on_domain(local, ctx.val(position));
        let lower = index.clone().try_lt_set(boundary.clone())?;
        let upper = index.try_ge_set(boundary)?;
        let identity = super::coordinate_mapping(&range, &range, 0)?;
        let mut elements: Vec<_> = identity.iter().cloned().collect();
        elements[0] = elements[0].clone().try_add_constant_val(1)?;
        let inc = Map::try_from_multi_aff(MultiAff::new(map_space(&range, &range)?, elements))?;
        let before = option.clone().try_intersect_range(lower)?;
        let after = option.try_intersect_range(upper)?.try_apply_range(inc)?;
        result = result.add_map(before.try_union(after)?);
    }
    Ok(result)
}
