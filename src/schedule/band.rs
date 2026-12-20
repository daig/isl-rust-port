use super::{
    AstLoopType, BandState, CursorSubtree, LOOP_TYPES, ResolvedNode, ScheduleNode, ScheduleTree,
    ScheduleTreeKind, add_loop_types_with, loop_type_space,
};
use crate::{
    MapDim, MapSpace, MultiUnionPwAff, MultiVal, ScheduleResult, Set, SetSpace, Space, SpaceDim,
    SpaceTuple, UnionMap, UnionPwAff, UnionSet, Val,
};
use std::rc::Rc;

impl BandState {
    pub(super) fn from_partial_schedule(partial: MultiUnionPwAff) -> ScheduleResult<Self> {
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

    fn slice(&self, first: usize, end: usize) -> ScheduleResult<Self> {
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
        let options = add_loop_types_with(options, &loop_types, false, crate::Context::check_tick)?;
        let options = add_loop_types_with(
            options,
            &isolate_loop_types,
            true,
            crate::Context::check_tick,
        )?;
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
    mut f: impl FnMut(UnionPwAff) -> ScheduleResult<UnionPwAff>,
) -> ScheduleResult<MultiUnionPwAff> {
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
    mut f: impl FnMut(UnionPwAff, Val) -> ScheduleResult<UnionPwAff>,
) -> ScheduleResult<MultiUnionPwAff> {
    let mut values = values.iter();
    map_coordinates(partial, |coordinate| {
        f(
            coordinate,
            values.next().expect("matched schedule tuple").clone(),
        )
    })
}

impl ScheduleNode {
    pub(super) fn try_band_parts(&self) -> ScheduleResult<(&BandState, &Option<Rc<ScheduleTree>>)> {
        self.ctx().check_tick()?;
        match self.resolved() {
            ResolvedNode::Explicit(ScheduleTree {
                kind: ScheduleTreeKind::Band { state, child },
                ..
            }) => Ok((state, child)),
            _ => panic!("not a band node"),
        }
    }

    /// Get the result space of this band's partial schedule.
    #[must_use]
    pub fn band_space(&self) -> &Space {
        self.band_partial_schedule().space()
    }

    /// Get the graph of this band's partial schedule.
    ///
    /// # Errors
    ///
    /// Returns an error if the band query or transformation fails or is interrupted.
    #[track_caller]
    pub fn band_partial_schedule_union_map(&self) -> ScheduleResult<UnionMap> {
        let (state, _) = self.try_band_parts()?;
        UnionMap::from_multi_union_pw_aff(state.partial_schedule.clone()).map_err(Into::into)
    }

    /// Extract the isolate option in the space of the outer schedule and this band.
    ///
    /// # Errors
    ///
    /// Returns an error if the band query or transformation fails or is interrupted.
    #[track_caller]
    pub fn band_ast_isolate_option(&self) -> ScheduleResult<Set> {
        let (state, _) = self.try_band_parts()?;
        let options = &state.ast_build_options;
        let depth = self.schedule_depth()?;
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

    /// Multiply by the given factors and round each coordinate down.
    ///
    /// # Errors
    ///
    /// Returns an error for an invalid band or operand, or if the computation is interrupted.
    ///
    /// # Panics
    ///
    /// Panics if any operand belongs to another context.
    #[track_caller]
    pub fn band_scale(self, factors: impl std::borrow::Borrow<MultiVal>) -> ScheduleResult<Self> {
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
    #[track_caller]
    pub fn band_scale_down(
        self,
        factors: impl std::borrow::Borrow<MultiVal>,
    ) -> ScheduleResult<Self> {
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
    #[track_caller]
    pub fn band_mod(self, factors: impl std::borrow::Borrow<MultiVal>) -> ScheduleResult<Self> {
        self.try_band_factors(factors.borrow().clone(), |a, b| {
            UnionPwAff::mod_val(a, b).map_err(Into::into)
        })
    }

    fn try_band_factors(
        self,
        factors: MultiVal,
        f: impl FnMut(UnionPwAff, Val) -> ScheduleResult<UnionPwAff>,
    ) -> ScheduleResult<Self> {
        self.ctx().assert_same(factors.ctx());
        let (state, child) = self.try_band_parts()?;
        self.check_unanchored_band()?;
        check_factor_space(&state.partial_schedule, factors.space());
        let (_, factors) = factors.into_values();
        assert!(
            factors.iter().all(|v| v.is_integer() && v.is_positive()),
            "band factors must be positive integers"
        );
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
    #[track_caller]
    pub fn band_shift(
        self,
        shift: impl std::borrow::Borrow<MultiUnionPwAff>,
    ) -> ScheduleResult<Self> {
        let shift = shift.borrow().clone();
        self.ctx().assert_same(shift.ctx());
        let (state, child) = self.try_band_parts()?;
        self.check_unanchored_band()?;
        if !state
            .partial_schedule
            .domain()?
            .is_subset(&shift.domain()?)?
        {
            panic!("domain of shift needs to include domain of partial schedule");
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
    #[track_caller]
    pub fn band_tile(self, sizes: impl std::borrow::Borrow<MultiVal>) -> ScheduleResult<Self> {
        let sizes = sizes.borrow().clone();
        self.ctx().assert_same(sizes.ctx());
        let (original, child) = self.try_band_parts()?;
        self.check_unanchored_band()?;
        check_factor_space(&original.partial_schedule, sizes.space());
        let (_, sizes) = sizes.into_values();
        assert!(
            sizes.iter().all(|v| v.is_integer() && v.is_positive()),
            "band factors must be positive integers"
        );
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
    #[track_caller]
    /// # Panics
    /// Panics if the position exceeds the band width.
    pub fn band_split(self, position: usize) -> ScheduleResult<Self> {
        let (state, child) = self.try_band_parts()?;
        let n = state.partial_schedule.len();
        assert!(position <= n, "band split position out of bounds");
        let mut outer = state.slice(0, position)?;
        let mut inner = state.slice(position, n)?;
        let isolate = self.band_ast_isolate_option()?;
        if !isolate.is_empty()? {
            let depth = self.schedule_depth()?;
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
    #[track_caller]
    pub fn band_gist(self, context: impl std::borrow::Borrow<UnionSet>) -> ScheduleResult<Self> {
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
    #[track_caller]
    pub fn band_sink(self) -> ScheduleResult<Self> {
        let (state, child) = self.try_band_parts()?;
        self.check_unanchored_band()?;
        if child.is_none() {
            return Ok(self);
        }
        let mut state = state.clone();
        state.partial_schedule = state
            .partial_schedule
            .pullback_union_pw_multi_aff(self.subtree_contraction()?)?;
        let subtree = self
            .clone()
            .first_child()
            .map_descendant_bottom_up(|node| {
                if node.child_count() == 0 {
                    node.try_replace_band(state.clone(), None)
                } else {
                    Ok(node)
                }
            })?;
        self.try_replace_subtree(subtree.0.current.clone())
    }

    fn check_unanchored_band(&self) -> ScheduleResult<()> {
        if self.is_subtree_anchored() {
            return Err(crate::ScheduleError::AnchoredBandTransform);
        }
        Ok(())
    }

    fn try_replace_band(
        self,
        state: BandState,
        child: Option<Rc<ScheduleTree>>,
    ) -> ScheduleResult<Self> {
        self.try_replace_subtree(CursorSubtree::Explicit(ScheduleTree::new(
            ScheduleTreeKind::Band { state, child },
        )))
    }
}

#[track_caller]
fn check_factor_space(partial: &MultiUnionPwAff, factors: &Space) {
    assert!(
        partial
            .space()
            .tuple_is_equal(SpaceTuple::Set, factors, SpaceTuple::Set),
        "spaces don't match"
    );
}
