use super::{
    AstLoopType, BandState, CursorSubtree, LOOP_TYPES, ResolvedNode, ScheduleNode, ScheduleTree,
    ScheduleTreeKind, add_loop_types_with, loop_type_space,
};
use crate::{
    IslError, IslResult, MapDim, MapSpace, MultiUnionPwAff, MultiVal, Set, SetSpace, Space,
    SpaceDim, SpaceTuple, UnionMap, UnionPwAff, UnionSet, Val,
};
use std::rc::Rc;

macro_rules! transform {
    ($name:ident, $fallible:ident $(, $arg:ident: $ty:ty)*) => {
        #[doc = concat!("Panicking form of [`Self::", stringify!($fallible), "`].")]
        #[must_use]
        #[track_caller]
        pub fn $name(self $(, $arg: $ty)*) -> Self {
            self.$fallible($($arg),*).expect("schedule band transformation failed")
        }
    };
}

impl BandState {
    pub(super) fn from_partial_schedule(partial: MultiUnionPwAff) -> IslResult<Self> {
        let partial = partial.floor()?;
        let n = partial.len();
        let options = UnionSet::empty(partial.space().clone().params());
        Ok(Self::new(
            partial,
            vec![false; n],
            false,
            false,
            options,
            vec![AstLoopType::Default; n],
            vec![AstLoopType::Default; n],
        ))
    }

    fn slice(&self, first: usize, end: usize) -> IslResult<Self> {
        let partial = &self.partial_schedule;
        let space = partial
            .space()
            .clone()
            .reset_tuple_id(SpaceTuple::Set)
            .drop_dims(SpaceDim::Set, end, partial.len() - end)
            .drop_dims(SpaceDim::Set, 0, first);
        let explicit = if first == end {
            Some(partial.explicit_domain().cloned().unwrap_or_else(|| {
                UnionSet::from_set(Set::universe(set_space(space.clone().params())))
            }))
        } else {
            None
        };
        let mut elements = Vec::with_capacity(end - first);
        for i in first..end {
            partial.ctx().check_tick()?;
            elements.push(partial.at(i));
        }
        let mut options = UnionSet::empty(self.ast_build_options.parameter_space().clone());
        for set in self.ast_build_options.entries() {
            partial.ctx().check_tick()?;
            let is_loop_type = [false, true].into_iter().any(|isolated| {
                LOOP_TYPES.iter().any(|(_, name)| {
                    loop_type_space(options.parameter_space(), name, isolated).as_space()
                        == set.space()
                })
            });
            if !is_loop_type {
                options = options.add_set(set);
            }
        }
        let loop_types = self.loop_types[first..end].to_vec();
        let isolate_loop_types = self.isolate_loop_types[first..end].to_vec();
        let options = add_loop_types_with(options, &loop_types, false, |ctx| {
            ctx.check_tick().map_err(Into::into)
        })?;
        let options = add_loop_types_with(options, &isolate_loop_types, true, |ctx| {
            ctx.check_tick().map_err(Into::into)
        })?;
        Ok(Self::new(
            MultiUnionPwAff::new(set_space(space), elements, explicit),
            self.coincident[first..end].to_vec(),
            self.permutable,
            self.anchored,
            options,
            loop_types,
            isolate_loop_types,
        ))
    }
}

fn set_space(space: Space) -> SetSpace {
    SetSpace::try_from_space(space).expect("schedule range is set-shaped")
}

fn map_coordinates(
    partial: &MultiUnionPwAff,
    mut f: impl FnMut(UnionPwAff) -> IslResult<UnionPwAff>,
) -> IslResult<MultiUnionPwAff> {
    partial.ctx().check_tick()?;
    let mut coordinates = Vec::with_capacity(partial.len());
    for coordinate in partial.iter() {
        partial.ctx().check_tick()?;
        coordinates.push(f(coordinate)?);
    }
    Ok(MultiUnionPwAff::new(
        partial.set_space(),
        coordinates,
        partial.explicit_domain().cloned(),
    ))
}

fn apply_factors(
    partial: &MultiUnionPwAff,
    values: &[Val],
    mut f: impl FnMut(UnionPwAff, Val) -> IslResult<UnionPwAff>,
) -> IslResult<MultiUnionPwAff> {
    let mut values = values.iter();
    map_coordinates(partial, |coordinate| {
        f(
            coordinate,
            values.next().expect("matched schedule tuple").clone(),
        )
    })
}

impl ScheduleNode {
    pub(super) fn try_band_parts(&self) -> IslResult<(&BandState, &Option<Rc<ScheduleTree>>)> {
        self.ctx().check_tick()?;
        match self.resolved() {
            ResolvedNode::Explicit(ScheduleTree {
                kind: ScheduleTreeKind::Band { state, child },
                ..
            }) => Ok((state, child)),
            _ => Err(IslError::__Bridge("not a band node".into())),
        }
    }

    /// Get the result space of this band's partial schedule.
    #[must_use]
    pub fn band_space(&self) -> &Space {
        self.band_partial_schedule().space()
    }

    /// Get the result space of this band's partial schedule.
    ///
    /// # Errors
    ///
    /// Returns an error if the node is not a band or the query is interrupted.
    pub fn try_band_space(&self) -> IslResult<&Space> {
        let (state, _) = self.try_band_parts()?;
        Ok(state.partial_schedule.space())
    }

    /// Get the graph of this band's partial schedule.
    ///
    /// # Panics
    ///
    /// Panics if this cursor is not on a band or the computation fails.
    #[must_use]
    pub fn band_partial_schedule_union_map(&self) -> UnionMap {
        self.try_band_partial_schedule_union_map()
            .expect("cannot construct band schedule map")
    }

    /// Get the graph of this band's partial schedule.
    ///
    /// # Errors
    ///
    /// Returns an error if the band query or transformation fails or is interrupted.
    pub fn try_band_partial_schedule_union_map(&self) -> IslResult<UnionMap> {
        let (state, _) = self.try_band_parts()?;
        UnionMap::from_multi_union_pw_aff(state.partial_schedule.clone()).map_err(Into::into)
    }

    /// Extract the isolate option in the space of the outer schedule and this band.
    ///
    /// # Panics
    ///
    /// Panics if this cursor is not on a band or the computation fails.
    #[must_use]
    pub fn band_ast_isolate_option(&self) -> Set {
        self.try_band_ast_isolate_option()
            .expect("cannot extract band isolate option")
    }

    /// Extract the isolate option in the space of the outer schedule and this band.
    ///
    /// # Errors
    ///
    /// Returns an error if the band query or transformation fails or is interrupted.
    pub fn try_band_ast_isolate_option(&self) -> IslResult<Set> {
        let (state, _) = self.try_band_parts()?;
        let options = &state.ast_build_options;
        let depth = self.try_schedule_depth()?;
        let partial = state.partial_schedule.space();
        crate::relation::check_named_alignment(partial, options.parameter_space());
        let range = set_space(partial.align_params_to(options.parameter_space()).0);
        let domain = set_space(
            SetSpace::set_from_params(range.as_space().clone().params())
                .into_space()
                .insert_dims(SpaceDim::Set, 0, depth),
        );
        let wrapped = MapSpace::from_domain_and_range(domain, range)
            .wrap()
            .into_space()
            .set_tuple_name(SpaceTuple::Set, "isolate");
        for entry in options.entries() {
            self.ctx().check_tick()?;
            if entry.space() == &wrapped {
                return Ok(entry);
            }
        }
        Ok(Set::empty(set_space(wrapped)))
    }

    transform!(band_scale, try_band_scale, factors: impl std::borrow::Borrow<MultiVal>);
    transform!(band_scale_down, try_band_scale_down, factors: impl std::borrow::Borrow<MultiVal>);
    transform!(band_mod, try_band_mod, factors: impl std::borrow::Borrow<MultiVal>);
    transform!(band_shift, try_band_shift, shift: impl std::borrow::Borrow<MultiUnionPwAff>);
    transform!(band_tile, try_band_tile, sizes: impl std::borrow::Borrow<MultiVal>);
    transform!(band_split, try_band_split, position: usize);
    transform!(band_gist, try_band_gist, context: impl std::borrow::Borrow<UnionSet>);
    transform!(band_sink, try_band_sink);

    /// Multiply by the given factors and round each coordinate down.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid band or operand, or if the computation is interrupted.
    ///
    /// # Panics
    ///
    /// Panics if any operand belongs to another context.
    pub fn try_band_scale(self, factors: impl std::borrow::Borrow<MultiVal>) -> IslResult<Self> {
        self.try_band_factors(factors.borrow().clone(), |coordinate, value| {
            coordinate.scale_val(value)?.floor().map_err(Into::into)
        })
    }

    /// Divide by the given factors and round each coordinate down.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid band or operand, or if the computation is interrupted.
    ///
    /// # Panics
    ///
    /// Panics if any operand belongs to another context.
    pub fn try_band_scale_down(
        self,
        factors: impl std::borrow::Borrow<MultiVal>,
    ) -> IslResult<Self> {
        self.try_band_factors(factors.borrow().clone(), |coordinate, value| {
            coordinate
                .scale_down_val(value)?
                .floor()
                .map_err(Into::into)
        })
    }

    /// Take the remainder of each coordinate under its given positive modulus.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid band or operand, or if the computation is interrupted.
    ///
    /// # Panics
    ///
    /// Panics if any operand belongs to another context.
    pub fn try_band_mod(self, factors: impl std::borrow::Borrow<MultiVal>) -> IslResult<Self> {
        self.try_band_factors(factors.borrow().clone(), |a, b| {
            UnionPwAff::mod_val(a, b).map_err(Into::into)
        })
    }

    fn try_band_factors(
        self,
        factors: MultiVal,
        f: impl FnMut(UnionPwAff, Val) -> IslResult<UnionPwAff>,
    ) -> IslResult<Self> {
        self.ctx().assert_same(factors.ctx());
        let (state, child) = self.try_band_parts()?;
        self.check_unanchored_band()?;
        check_factor_space(&state.partial_schedule, factors.space())?;
        let (_, factors) = factors.into_values();
        let mut state = state.clone();
        state.partial_schedule = apply_factors(&state.partial_schedule, &factors, f)?;
        let child = child.clone();
        self.try_replace_band(state, child)
    }

    /// Add a shift defined on every instance in the partial schedule.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid band or operand, or if the computation is interrupted.
    ///
    /// # Panics
    ///
    /// Panics if any operand belongs to another context.
    pub fn try_band_shift(
        self,
        shift: impl std::borrow::Borrow<MultiUnionPwAff>,
    ) -> IslResult<Self> {
        let shift = shift.borrow().clone();
        self.ctx().assert_same(shift.ctx());
        let (state, child) = self.try_band_parts()?;
        self.check_unanchored_band()?;
        if !state
            .partial_schedule
            .domain()?
            .is_subset(&shift.domain()?)?
        {
            return Err(IslError::__Bridge(
                "domain of shift needs to include domain of partial schedule".into(),
            ));
        }
        let mut state = state.clone();
        state.partial_schedule = state.partial_schedule.add(shift)?;
        let child = child.clone();
        self.try_replace_band(state, child)
    }

    /// Replace this band with nested tile and point bands.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid band or operand, or if the computation is interrupted.
    ///
    /// # Panics
    ///
    /// Panics if any operand belongs to another context.
    pub fn try_band_tile(self, sizes: impl std::borrow::Borrow<MultiVal>) -> IslResult<Self> {
        let sizes = sizes.borrow().clone();
        self.ctx().assert_same(sizes.ctx());
        let (original, child) = self.try_band_parts()?;
        self.check_unanchored_band()?;
        check_factor_space(&original.partial_schedule, sizes.space())?;
        let (_, sizes) = sizes.into_values();
        let mut tile = original.clone();
        let mut point = original.clone();
        let scale = self.ctx().tile_scale_tile_loops();
        tile.partial_schedule =
            apply_factors(&original.partial_schedule, &sizes, |coordinate, size| {
                let tile = coordinate.scale_down_val(&size)?.floor()?;
                if scale {
                    tile.scale_val(size).map_err(Into::into)
                } else {
                    Ok(tile)
                }
            })?;
        if self.ctx().tile_shift_point_loops() {
            let offset = if scale {
                tile.partial_schedule.clone()
            } else {
                apply_factors(&tile.partial_schedule, &sizes, |a, b| {
                    UnionPwAff::scale_val(a, b).map_err(Into::into)
                })?
            };
            point.partial_schedule = point.partial_schedule.sub(offset)?;
        }
        let child = ScheduleTree::new(ScheduleTreeKind::Band {
            state: point,
            child: child.clone(),
        });
        self.try_replace_band(tile, Some(child))
    }

    /// Split this band at the given position, partitioning its loop and isolate options.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid band or operand, or if the computation is interrupted.
    pub fn try_band_split(self, position: usize) -> IslResult<Self> {
        let (state, child) = self.try_band_parts()?;
        let n = state.partial_schedule.len();
        if position > n {
            return Err(IslError::__Bridge(
                "band split position out of bounds".into(),
            ));
        }
        let mut outer = state.slice(0, position)?;
        let mut inner = state.slice(position, n)?;
        let isolate = self.try_band_ast_isolate_option()?;
        if !isolate.is_empty()? {
            let depth = self.try_schedule_depth()?;
            let map = isolate.clone().unwrap();
            let initial = map
                .clone()
                .project_out(MapDim::Out, position, n - position)?;
            let final_part = map.move_dims((MapDim::In, depth), (MapDim::Out, 0), position);
            for (part, state) in [(initial, &mut outer), (final_part, &mut inner)] {
                self.ctx().check_tick()?;
                let wrapped = part.wrap();
                let space = wrapped
                    .space()
                    .clone()
                    .set_tuple_name(SpaceTuple::Set, "isolate");
                let wrapped = wrapped.into_map().try_reset_space(space)?.into_set();
                state.ast_build_options = state
                    .ast_build_options
                    .clone()
                    .subtract(UnionSet::from_set(isolate.clone()))?
                    .union(UnionSet::from_set(wrapped))?;
            }
        }
        let child = ScheduleTree::new(ScheduleTreeKind::Band {
            state: inner,
            child: child.clone(),
        });
        self.try_replace_band(outer, Some(child))
    }

    /// Simplify this band's partial schedule in the given domain.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid band or operand, or if the computation is interrupted.
    ///
    /// # Panics
    ///
    /// Panics if any operand belongs to another context.
    pub fn try_band_gist(self, context: impl std::borrow::Borrow<UnionSet>) -> IslResult<Self> {
        let context = context.borrow().clone();
        self.ctx().assert_same(context.ctx());
        let (state, child) = self.try_band_parts()?;
        if state.partial_schedule.is_empty() {
            return Ok(self);
        }
        let mut state = state.clone();
        state.partial_schedule = state.partial_schedule.gist(context)?;
        let child = child.clone();
        self.try_replace_band(state, child)
    }

    /// Move this band to the leaves of its former subtree.
    ///
    /// # Errors
    ///
    /// Returns an error if the band query or transformation fails or is interrupted.
    pub fn try_band_sink(self) -> IslResult<Self> {
        let (state, child) = self.try_band_parts()?;
        self.check_unanchored_band()?;
        if child.is_none() {
            return Ok(self);
        }
        let mut state = state.clone();
        state.partial_schedule = state
            .partial_schedule
            .pullback_union_pw_multi_aff(self.try_subtree_contraction()?)?;
        let subtree = self
            .clone()
            .first_child()
            .try_map_descendant_bottom_up(|node| {
                if node.child_count() == 0 {
                    node.try_replace_band(state.clone(), None)
                } else {
                    Ok(node)
                }
            })?;
        self.try_replace_subtree(subtree.0.current.clone())
    }

    fn check_unanchored_band(&self) -> IslResult<()> {
        if self.is_subtree_anchored() {
            return Err(IslError::__Bridge(
                "cannot transform band node with anchored subtree".into(),
            ));
        }
        Ok(())
    }

    fn try_replace_band(
        self,
        state: BandState,
        child: Option<Rc<ScheduleTree>>,
    ) -> IslResult<Self> {
        self.try_replace_subtree(CursorSubtree::Explicit(ScheduleTree::new(
            ScheduleTreeKind::Band { state, child },
        )))
    }
}

fn check_factor_space(partial: &MultiUnionPwAff, factors: &Space) -> IslResult<()> {
    if !partial
        .space()
        .tuple_is_equal(SpaceTuple::Set, factors, SpaceTuple::Set)
    {
        return Err(IslError::__Bridge("spaces don't match".into()));
    }
    Ok(())
}
