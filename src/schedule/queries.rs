use super::{CursorFrame, Schedule, ScheduleNode, ScheduleTreeKind};
use crate::{
    MultiUnionPwAff, ScheduleResult, SetSpace, SpaceTuple, UnionMap, UnionPwMultiAff, UnionSet,
};

impl ScheduleNode {
    /// Return the outer bands restricted by the reaching filters.
    ///
    /// # Errors
    ///
    /// Returns an error for a reaching extension or interruption.
    #[track_caller]
    pub fn prefix_schedule_multi_union_pw_aff(&self) -> ScheduleResult<MultiUnionPwAff> {
        let (prefix, filter) = self.try_collect_prefix(true)?;
        if let Some(filter) = filter {
            prefix.intersect_domain(filter).map_err(Into::into)
        } else {
            Ok(prefix)
        }
    }

    /// Return the outer bands restricted by the reaching filters as a union function.
    ///
    /// # Errors
    ///
    /// Returns an error for a reaching extension or interruption.
    #[track_caller]
    pub fn prefix_schedule_union_pw_multi_aff(&self) -> ScheduleResult<UnionPwMultiAff> {
        let (prefix, filter) = self.try_collect_prefix(true)?;
        let Some(filter) = filter else {
            return Ok(UnionPwMultiAff::empty(
                self.schedule().parameter_space().clone(),
            ));
        };
        if prefix.is_empty() {
            UnionPwMultiAff::from_domain(filter).map_err(Into::into)
        } else {
            UnionPwMultiAff::from_multi_union_pw_aff(prefix)?
                .intersect_domain(filter)
                .map_err(Into::into)
        }
    }

    /// Return the graph of the outer bands restricted by the reaching filters.
    ///
    /// # Errors
    ///
    /// Returns an error for a reaching extension or interruption.
    #[track_caller]
    pub fn prefix_schedule_union_map(&self) -> ScheduleResult<UnionMap> {
        UnionMap::from_union_pw_multi_aff(self.prefix_schedule_union_pw_multi_aff()?)
            .map_err(Into::into)
    }

    /// Return the graph of the outer bands on the domain reaching this node.
    ///
    /// # Errors
    ///
    /// Returns an error for a reaching extension or interruption.
    #[track_caller]
    pub fn prefix_schedule_relation(&self) -> ScheduleResult<UnionMap> {
        let (prefix, filter) = self.try_collect_prefix(false)?;
        let Some(filter) = filter else {
            return Ok(UnionMap::empty(self.schedule().parameter_space().clone()));
        };
        if prefix.is_empty() {
            UnionMap::from_domain(filter).map_err(Into::into)
        } else {
            UnionMap::from_multi_union_pw_aff(prefix)?
                .intersect_domain(filter)
                .map_err(Into::into)
        }
    }

    /// Return the domain elements that reach this node.
    ///
    /// # Errors
    ///
    /// Returns an error for a reaching extension or interruption.
    #[track_caller]
    pub fn domain(&self) -> ScheduleResult<UnionSet> {
        self.try_reaching_domain(false)
    }

    /// Return the universe of the domain spaces that reach this node.
    ///
    /// # Errors
    ///
    /// Returns an error if the query fails or is interrupted.
    #[track_caller]
    pub fn universe_domain(&self) -> ScheduleResult<UnionSet> {
        self.try_reaching_domain(true)
    }

    fn try_reaching_domain(&self, universe: bool) -> ScheduleResult<UnionSet> {
        self.ctx().check_tick()?;
        if !self.has_parent() {
            return Ok(UnionSet::empty(self.try_root_domain_parameters()?.clone()));
        }
        let mut data = FilterPrefix::default();
        data.collect(self.ctx(), self.0.path.as_deref(), universe, universe)?;
        Ok(data
            .filter
            .unwrap_or_else(|| UnionSet::empty(self.schedule().parameter_space().clone())))
    }

    fn try_collect_prefix(
        &self,
        universe_domain: bool,
    ) -> ScheduleResult<(MultiUnionPwAff, Option<UnionSet>)> {
        self.ctx().check_tick()?;
        let mut data = FilterPrefix {
            prefix: Some(zero_prefix(self.schedule().parameter_space())),
            filter: None,
        };
        data.collect(self.ctx(), self.0.path.as_deref(), universe_domain, false)?;
        self.try_root_domain_parameters()?;
        Ok((data.prefix.expect("requested prefix"), data.filter))
    }

    // The C prefix queries obtain parameters from the root domain. An
    // extension-rooted tree has no domain payload for that lookup.
    fn try_root_domain_parameters(&self) -> ScheduleResult<&crate::Space> {
        let schedule = self.schedule();
        if matches!(schedule.0.root.kind, ScheduleTreeKind::Domain { .. }) {
            Ok(schedule.parameter_space())
        } else {
            Err(crate::ScheduleError::DomainRootRequired)
        }
    }
}

fn zero_prefix(parameters: &crate::Space) -> MultiUnionPwAff {
    MultiUnionPwAff::zero(SetSpace::set_from_params(parameters.clone()))
}

#[derive(Default)]
struct FilterPrefix {
    filter: Option<UnionSet>,
    prefix: Option<MultiUnionPwAff>,
}

impl FilterPrefix {
    fn intersect(&mut self, filter: UnionSet) -> ScheduleResult<()> {
        self.filter = Some(if let Some(inner) = self.filter.take() {
            inner.intersect(filter)?
        } else {
            filter
        });
        Ok(())
    }

    fn collect(
        &mut self,
        ctx: &crate::Context,
        mut path: Option<&CursorFrame>,
        universe_domain: bool,
        universe_filter: bool,
    ) -> ScheduleResult<()> {
        while let Some(frame) = path {
            path = frame.parent.as_deref();
            ctx.check_tick()?;
            match &frame.parent_tree.kind {
                ScheduleTreeKind::Domain { domain, .. } if !universe_domain => {
                    self.intersect(domain.clone())?;
                }
                ScheduleTreeKind::Domain { domain, .. } if self.filter.is_none() => {
                    self.intersect(domain.clone().universe()?)?;
                }
                ScheduleTreeKind::Filter { filter, .. } => self.intersect(if universe_filter {
                    filter.clone().universe()?
                } else {
                    filter.clone()
                })?,
                ScheduleTreeKind::Band { state, .. } if !state.partial_schedule.is_empty() => {
                    let band = &state.partial_schedule;
                    if self.filter.is_none() {
                        self.filter = Some(band.domain()?.universe()?);
                        if self.prefix.is_some() {
                            self.prefix = Some(band.clone().reset_tuple_id(SpaceTuple::Set));
                        }
                    } else if let Some(prefix) = self.prefix.take() {
                        self.prefix = Some(band.clone().flat_range_product(prefix)?);
                    }
                }
                ScheduleTreeKind::Expansion {
                    contraction,
                    expansion,
                    ..
                } => {
                    let mut outer = Self {
                        filter: Some(expansion.clone().universe()?.domain()?),
                        prefix: self
                            .prefix
                            .as_ref()
                            .map(|_| zero_prefix(expansion.parameter_space())),
                    };
                    outer.collect(ctx, path, universe_domain, universe_filter)?;
                    if let Some(prefix) = self.prefix.take() {
                        let outer = outer
                            .prefix
                            .expect("requested prefix")
                            .pullback_union_pw_multi_aff(contraction.clone())?;
                        self.prefix = Some(outer.flat_range_product(prefix)?);
                    }
                    let outer = outer.filter.expect("initialized outer filter");
                    self.intersect(if universe_domain {
                        outer.preimage_union_pw_multi_aff(contraction.clone())?
                    } else {
                        outer.apply(expansion.clone())?
                    })?;
                    return Ok(());
                }
                ScheduleTreeKind::Extension { extension, .. }
                    if universe_domain && self.prefix.is_none() =>
                {
                    let mut outer = Self::default();
                    outer.collect(ctx, path, universe_domain, universe_filter)?;
                    let mut domain = extension.clone().universe()?.range()?;
                    if let Some(filter) = outer.filter {
                        domain = domain.union(filter)?;
                    }
                    return self.intersect(domain);
                }
                ScheduleTreeKind::Extension { extension, .. } => {
                    let Some(filter) = &self.filter else {
                        return Err(crate::ScheduleError::ExtensionSubtreeSchedule);
                    };
                    if !extension
                        .clone()
                        .intersect_range(filter.clone())?
                        .is_empty()?
                    {
                        return Err(crate::ScheduleError::ExtensionSubtreeSchedule);
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }
}

impl Schedule {
    /// Apply a fallible edit to each node in postorder and return the edited schedule.
    ///
    /// # Errors
    ///
    /// Returns a callback error or an interruption.
    ///
    /// # Panics
    ///
    /// Panics if a callback returns a cursor from another context.
    #[track_caller]
    pub fn map_schedule_node_bottom_up(
        self,
        f: impl FnMut(ScheduleNode) -> ScheduleResult<ScheduleNode>,
    ) -> ScheduleResult<Self> {
        Ok(self
            .into_root()
            .map_descendant_bottom_up(f)?
            .schedule()
            .clone())
    }
}

impl ScheduleNode {
    /// Test this subtree in preorder, stopping at the first false result.
    ///
    /// # Errors
    ///
    /// Returns a callback error or an interruption.
    #[track_caller]
    pub fn every_descendant(
        &self,
        mut f: impl FnMut(&Self) -> ScheduleResult<bool>,
    ) -> ScheduleResult<bool> {
        let mut node = self.clone();
        loop {
            self.ctx().check_tick()?;
            if !f(&node)? {
                return Ok(false);
            }
            if node.child_count() != 0 {
                node = node.first_child();
                continue;
            }
            while node.depth() > self.depth() && !node.has_next_sibling() {
                self.ctx().check_tick()?;
                node = node.parent();
            }
            if node.depth() == self.depth() {
                return Ok(true);
            }
            node = node.next_sibling();
        }
    }

    /// Apply a fallible postorder edit, continuing from each returned cursor.
    ///
    /// # Errors
    ///
    /// Returns a callback error or an interruption.
    ///
    /// # Panics
    ///
    /// Panics if a callback returns a cursor from another context.
    #[track_caller]
    pub fn map_descendant_bottom_up(
        self,
        mut f: impl FnMut(Self) -> ScheduleResult<Self>,
    ) -> ScheduleResult<Self> {
        let ctx = self.ctx().clone();
        let depth = self.depth();
        let mut node = self;
        loop {
            while node.child_count() != 0 {
                ctx.check_tick()?;
                node = node.first_child();
            }
            loop {
                ctx.check_tick()?;
                node = f(node)?;
                ctx.assert_same(node.ctx());
                if node.depth() <= depth {
                    return Ok(node);
                }
                if node.has_next_sibling() {
                    node = node.next_sibling();
                    break;
                }
                node = node.parent();
            }
        }
    }
}
