use super::{CursorFrame, Schedule, ScheduleNode, ScheduleTreeKind};
use crate::{
    IslError, IslResult, MultiUnionPwAff, SetSpace, SpaceTuple, UnionMap, UnionPwMultiAff, UnionSet,
};

impl Schedule {
    /// Visit the schedule in depth-first preorder, including its root and leaves.
    /// A false callback result skips the children of the current node.
    ///
    /// # Errors
    ///
    /// Returns the first callback error or an interruption.
    pub fn try_foreach_schedule_node_top_down(
        &self,
        f: impl FnMut(&ScheduleNode) -> IslResult<bool>,
    ) -> IslResult<()> {
        self.root().try_foreach_descendant_top_down(f)
    }

    /// Visit the schedule in depth-first preorder. A false result skips children.
    ///
    /// # Panics
    ///
    /// Panics if the traversal is interrupted.
    pub fn foreach_schedule_node_top_down(&self, f: impl FnMut(&ScheduleNode) -> bool) {
        self.root().foreach_descendant_top_down(f);
    }
}

macro_rules! query {
    ($name:ident, $try_name:ident, $result:ty, $doc:literal) => {
        #[doc = $doc]
        ///
        /// # Panics
        ///
        /// Panics if the query fails or is interrupted.
        #[must_use]
        #[track_caller]
        pub fn $name(&self) -> $result {
            self.$try_name().expect("schedule node query failed")
        }
    };
}

impl ScheduleNode {
    /// Visit this node and its descendants in depth-first preorder.
    /// A false callback result skips the children of the current node.
    ///
    /// # Errors
    ///
    /// Returns the first callback error or an interruption.
    pub fn try_foreach_descendant_top_down(
        &self,
        mut f: impl FnMut(&ScheduleNode) -> IslResult<bool>,
    ) -> IslResult<()> {
        let mut node = self.clone();
        loop {
            self.ctx().check_tick()?;
            if f(&node)? && node.child_count() != 0 {
                node = node.child(0);
                continue;
            }
            while node.depth() > self.depth() && !node.has_next_sibling() {
                self.ctx().check_tick()?;
                node = node.parent();
            }
            if node.depth() == self.depth() {
                return Ok(());
            }
            node = node.next_sibling();
        }
    }

    /// Visit this node and its descendants in depth-first preorder.
    /// A false callback result skips the children of the current node.
    ///
    /// # Panics
    ///
    /// Panics if the traversal is interrupted.
    pub fn foreach_descendant_top_down(&self, mut f: impl FnMut(&ScheduleNode) -> bool) {
        self.try_foreach_descendant_top_down(|node| Ok(f(node)))
            .expect("schedule traversal interrupted");
    }

    query!(
        prefix_schedule_multi_union_pw_aff,
        try_prefix_schedule_multi_union_pw_aff,
        MultiUnionPwAff,
        "Return the outer bands restricted by the reaching filters."
    );

    /// Return the outer bands restricted by the reaching filters.
    ///
    /// # Errors
    ///
    /// Returns an error for a reaching extension or interruption.
    pub fn try_prefix_schedule_multi_union_pw_aff(&self) -> IslResult<MultiUnionPwAff> {
        let (prefix, filter) = self.try_collect_prefix(true)?;
        if let Some(filter) = filter {
            prefix.intersect_domain(filter).map_err(Into::into)
        } else {
            Ok(prefix)
        }
    }

    query!(
        prefix_schedule_union_pw_multi_aff,
        try_prefix_schedule_union_pw_multi_aff,
        UnionPwMultiAff,
        "Return the outer bands restricted by the reaching filters as a union function."
    );

    /// Return the outer bands restricted by the reaching filters as a union function.
    ///
    /// # Errors
    ///
    /// Returns an error for a reaching extension or interruption.
    pub fn try_prefix_schedule_union_pw_multi_aff(&self) -> IslResult<UnionPwMultiAff> {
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

    query!(
        prefix_schedule_union_map,
        try_prefix_schedule_union_map,
        UnionMap,
        "Return the graph of the outer bands restricted by the reaching filters."
    );

    /// Return the graph of the outer bands restricted by the reaching filters.
    ///
    /// # Errors
    ///
    /// Returns an error for a reaching extension or interruption.
    pub fn try_prefix_schedule_union_map(&self) -> IslResult<UnionMap> {
        UnionMap::from_union_pw_multi_aff(self.try_prefix_schedule_union_pw_multi_aff()?)
            .map_err(Into::into)
    }

    query!(
        prefix_schedule_relation,
        try_prefix_schedule_relation,
        UnionMap,
        "Return the graph of the outer bands on the domain reaching this node."
    );

    /// Return the graph of the outer bands on the domain reaching this node.
    ///
    /// # Errors
    ///
    /// Returns an error for a reaching extension or interruption.
    pub fn try_prefix_schedule_relation(&self) -> IslResult<UnionMap> {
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

    query!(
        domain,
        try_domain,
        UnionSet,
        "Return the domain elements that reach this node."
    );

    /// Return the domain elements that reach this node.
    ///
    /// # Errors
    ///
    /// Returns an error for a reaching extension or interruption.
    pub fn try_domain(&self) -> IslResult<UnionSet> {
        self.try_reaching_domain(false)
    }

    query!(
        universe_domain,
        try_universe_domain,
        UnionSet,
        "Return the universe of the domain spaces that reach this node."
    );

    /// Return the universe of the domain spaces that reach this node.
    ///
    /// # Errors
    ///
    /// Returns an error if the query fails or is interrupted.
    pub fn try_universe_domain(&self) -> IslResult<UnionSet> {
        self.try_reaching_domain(true)
    }

    fn try_reaching_domain(&self, universe: bool) -> IslResult<UnionSet> {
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
    ) -> IslResult<(MultiUnionPwAff, Option<UnionSet>)> {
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
    fn try_root_domain_parameters(&self) -> IslResult<&crate::Space> {
        let schedule = self.schedule();
        if matches!(schedule.0.root.kind, ScheduleTreeKind::Domain { .. }) {
            Ok(schedule.parameter_space())
        } else {
            Err(IslError::__Bridge("root node not a domain node".into()))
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
    fn intersect(&mut self, filter: UnionSet) -> IslResult<()> {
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
    ) -> IslResult<()> {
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
                        return Err(IslError::__Bridge("cannot handle extension nodes".into()));
                    };
                    if !extension
                        .clone()
                        .intersect_range(filter.clone())?
                        .is_empty()?
                    {
                        return Err(IslError::__Bridge("cannot handle extension nodes".into()));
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
    pub fn try_map_schedule_node_bottom_up(
        self,
        f: impl FnMut(ScheduleNode) -> IslResult<ScheduleNode>,
    ) -> IslResult<Self> {
        Ok(self
            .into_root()
            .try_map_descendant_bottom_up(f)?
            .schedule()
            .clone())
    }

    /// Apply an edit to each node in postorder and return the edited schedule.
    ///
    /// # Panics
    ///
    /// Panics if a returned cursor belongs to another context or the traversal fails.
    #[must_use]
    pub fn map_schedule_node_bottom_up(
        self,
        mut f: impl FnMut(ScheduleNode) -> ScheduleNode,
    ) -> Self {
        self.try_map_schedule_node_bottom_up(|node| Ok(f(node)))
            .expect("schedule traversal failed")
    }
}

impl ScheduleNode {
    /// Test this subtree in preorder, stopping at the first false result.
    ///
    /// # Errors
    ///
    /// Returns a callback error or an interruption.
    pub fn try_every_descendant(
        &self,
        mut f: impl FnMut(&Self) -> IslResult<bool>,
    ) -> IslResult<bool> {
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

    /// Test this subtree in preorder, stopping at the first false result.
    ///
    /// # Panics
    ///
    /// Panics if the traversal is interrupted.
    pub fn every_descendant(&self, mut f: impl FnMut(&Self) -> bool) -> bool {
        self.try_every_descendant(|node| Ok(f(node)))
            .expect("schedule traversal failed")
    }

    /// Visit the ancestors of this cursor in order from the root to its parent.
    ///
    /// # Errors
    ///
    /// Returns a callback error or an interruption.
    pub fn try_foreach_ancestor_top_down(
        &self,
        mut f: impl FnMut(&Self) -> IslResult<()>,
    ) -> IslResult<()> {
        self.ctx().check_tick()?;
        let mut ancestors = Vec::with_capacity(self.depth());
        let mut node = self.clone();
        while node.has_parent() {
            self.ctx().check_tick()?;
            node = node.parent();
            ancestors.push(node.clone());
        }
        for ancestor in ancestors.iter().rev() {
            self.ctx().check_tick()?;
            f(ancestor)?;
        }
        Ok(())
    }

    /// Visit the ancestors of this cursor in order from the root to its parent.
    ///
    /// # Panics
    ///
    /// Panics if the traversal is interrupted.
    pub fn foreach_ancestor_top_down(&self, mut f: impl FnMut(&Self)) {
        self.try_foreach_ancestor_top_down(|node| {
            f(node);
            Ok(())
        })
        .expect("schedule traversal failed");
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
    pub fn try_map_descendant_bottom_up(
        self,
        mut f: impl FnMut(Self) -> IslResult<Self>,
    ) -> IslResult<Self> {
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

    /// Apply a postorder edit, continuing from each returned cursor.
    ///
    /// # Panics
    ///
    /// Panics if a returned cursor belongs to another context or the traversal fails.
    pub fn map_descendant_bottom_up(self, mut f: impl FnMut(Self) -> Self) -> Self {
        self.try_map_descendant_bottom_up(|node| Ok(f(node)))
            .expect("schedule traversal failed")
    }

    query!(
        schedule_depth,
        try_schedule_depth,
        usize,
        "Return the number of outer schedule dimensions."
    );
}
