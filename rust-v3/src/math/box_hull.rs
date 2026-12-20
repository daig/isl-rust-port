// Fixed-box construction based on MIT-licensed isl_box.c.

use super::RelationCore;
use crate::aff::expression_domain_space;
use crate::int::Int;
use crate::math::seq;
use crate::{
    Aff, BasicSet, FixedBox, IntVec, IslError, IslResult, LocalSpace, Map, MapDim, MapSpace,
    MultiAff, MultiVal, Set, SetDim, SetSpace, Space, SpaceDim, Val,
};

fn box_size_space(space: &Space) -> IslResult<SetSpace> {
    SetSpace::try_from_space(space.clone().range_raw().project_out_all_params())
        .map_err(|_| IslError::Invalid("fixed box requires a range tuple".into()))
}

fn fixed_box(map: &Map, lattice: bool) -> IslResult<FixedBox> {
    let ctx = map.ctx();
    ctx.check_tick()?;
    let space = map.space().clone();
    let mut size = MultiVal::zero(box_size_space(&space)?);
    let n = size.len();
    let mut offsets = Vec::with_capacity(n);
    let map = if lattice {
        map.clone()
    } else {
        map.clone().try_detect_equalities()?
    };
    for pos in 0..n {
        ctx.check_tick()?;
        let extent = if lattice {
            let stride = map.try_range_stride_info(pos)?;
            Some((stride.offset().clone(), stride.stride()))
        } else {
            dimension_extent(&map, pos)?
        };
        let Some((offset, extent)) = extent else {
            let nan = Aff::nan_on_domain(LocalSpace::from(expression_domain_space(&space)));
            for pos in 0..n {
                ctx.check_tick()?;
                size = size.set_at(pos, ctx.val_infty());
            }
            return Ok(FixedBox::new(
                MultiAff::new_in_space(space, vec![nan; n]),
                size,
            ));
        };
        offsets.push(offset);
        size = size.set_at(pos, extent);
    }
    Ok(FixedBox::new(MultiAff::new_in_space(space, offsets), size))
}

fn dimension_extent(map: &Map, pos: usize) -> IslResult<Option<(Aff, Val)>> {
    let map = map.clone().try_project_onto(MapDim::Out, pos, 1)?;
    let ctx = map.ctx().clone();
    let n_in = map.space().dim(SpaceDim::In).unwrap_or(0);
    let stride = map.try_range_stride_info(0)?;
    let step = stride.stride();
    let wrapped = map.space().clone().wrap();
    let mut hull = map.try_simple_hull()?.into_core();
    RelationCore::replace_space(&mut hull, wrapped.clone());
    let original = BasicSet::from_core(hull);
    let local = LocalSpace::from(wrapped.clone());
    let coordinate = Aff::try_var_on_domain(local.clone(), SetDim::Set, n_in)?;

    let (contracted, residue) = if step.is_one() {
        (original.clone(), None)
    } else {
        let mut residue = stride.offset().clone().add_domain_dims(1);
        residue.reset_domain_space(&wrapped);
        let expanded = coordinate
            .clone()
            .try_scale_val(&step)?
            .try_add(residue.clone())?;
        let mut elements = (0..n_in)
            .map(|i| Aff::try_var_on_domain(local.clone(), SetDim::Set, i))
            .collect::<IslResult<Vec<_>>>()?;
        elements.push(expanded);
        let space = SetSpace::try_from_space(wrapped).expect("wrapped set space");
        let expansion = MultiAff::new(
            MapSpace::from_domain_and_range(space.clone(), space),
            elements,
        );
        (
            original.clone().try_preimage_multi_aff(expansion)?,
            Some(residue),
        )
    };
    let bounds = contracted
        .try_remove_unknown_divs()?
        .try_remove_divs_involving_dims(SetDim::Set, n_in, 1)?;
    let local = bounds.local_space();
    let data = bounds.core.data();
    let col = 1 + original.space().n_param() + n_in;
    let mut best_size = ctx.val_infty();
    let mut best_offset = None;

    for rows in [&data.eq, &data.ineq] {
        for i in 0..rows.rows() {
            ctx.check_tick()?;
            let row = rows.row(i);
            if row[col] <= 0 {
                continue;
            }
            let denom = Val::from_integer(&ctx, row[col].clone());
            let mut coefficients = row.to_vec();
            seq::neg(&mut coefficients);
            coefficients[col] = Int::zero();
            let mut bound =
                Aff::from_coefficients(local.clone(), denom, IntVec::from_ints(&ctx, coefficients))
                    .try_ceil()?;
            if let Some(residue) = &residue {
                bound = bound.try_scale_val(&step)?.try_add(residue.clone())?;
            }
            let difference = coordinate.clone().try_sub(bound.clone())?;
            let size = original.try_max_val(&difference)? + 1;
            if size < best_size {
                best_size = size;
                best_offset = Some(bound.try_domain_factor_domain()?);
            }
        }
    }
    Ok(best_offset
        .filter(|_| best_size.is_integer())
        .map(|offset| (offset, best_size)))
}

fn set_box(set: &Set, lattice: bool) -> IslResult<FixedBox> {
    if !set.space().is_proper_set() {
        return Err(IslError::Invalid("fixed box requires a set tuple".into()));
    }
    set.ctx().check_tick()?;
    let result = fixed_box(&Map::from_range(set.clone()), lattice)?;
    if !result.is_valid() {
        return Ok(result);
    }
    let params = set.space().clone().params();
    let mut offsets = Vec::with_capacity(result.offset().len());
    for affine in result.offset().iter() {
        set.ctx().check_tick()?;
        let mut affine = affine.clone();
        affine.reset_domain_space(&params);
        offsets.push(affine);
    }
    let space = result.space().clone().range_raw();
    Ok(FixedBox::new(
        MultiAff::new_in_space(space, offsets),
        result.size().clone(),
    ))
}

macro_rules! box_method {
    ($name:ident, $try_name:ident, $doc:literal, $body:ident, $lattice:literal) => {
        #[doc = $doc]
        ///
        /// # Panics
        ///
        /// Panics if computation fails or is interrupted.
        #[must_use]
        #[track_caller]
        pub fn $name(&self) -> FixedBox {
            self.$try_name().expect("fixed box computation failed")
        }

        #[doc = $doc]
        ///
        /// # Errors
        ///
        /// Returns an error for incompatible spaces or interruption.
        pub fn $try_name(&self) -> IslResult<FixedBox> {
            $body(self, $lattice)
        }
    };
}

impl Map {
    box_method!(
        range_simple_fixed_box_hull,
        try_range_simple_fixed_box_hull,
        "Find a fixed extents box with affine offsets for the fibers of this map.",
        fixed_box,
        false
    );
    box_method!(
        range_lattice_tile,
        try_range_lattice_tile,
        "Find a rectangular lattice tile for the fibers of this map.",
        fixed_box,
        true
    );
}

impl Set {
    box_method!(
        simple_fixed_box_hull,
        try_simple_fixed_box_hull,
        "Find a fixed extents box with parameter-dependent offsets.",
        set_box,
        false
    );
    box_method!(
        lattice_tile,
        try_lattice_tile,
        "Find a rectangular lattice tile with parameter-dependent offsets.",
        set_box,
        true
    );
}
