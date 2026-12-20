// Based on the schedule grouping algorithm in isl_schedule_node.c, MIT license.
use super::{Schedule, ScheduleNode, ScheduleTree, ScheduleTreeKind as Tree, replace_child};
use crate::relation::check_named_alignment;
use crate::{
    Id, IslError, IslResult, MapDim, MultiAff, MultiPwAff, MultiUnionPwAff, Set, SetDim, SetSpace,
    Space, SpaceDim, SpaceTuple, UnionMap, UnionPwMultiAff, UnionSet,
};

impl ScheduleNode {
    /// Group instances reaching this node by their outer schedule coordinates.
    ///
    /// # Panics
    ///
    /// Panics if the identifier belongs to another context or grouping fails.
    #[track_caller]
    pub fn group(self, id: Id) -> Self {
        self.try_group(id).expect("cannot group schedule instances")
    }

    /// Group instances reaching this node by their outer schedule coordinates.
    ///
    /// # Errors
    ///
    /// Returns an error if the identifier already reaches this position, the
    /// tree cannot be grouped at this position, or computation is interrupted.
    ///
    /// # Panics
    ///
    /// Panics if the identifier belongs to another context.
    pub fn try_group(self, id: Id) -> IslResult<Self> {
        self.ctx().assert_same(id.ctx());
        self.ctx().check_tick()?;
        self.try_check_insert()?;
        let ctx = self.ctx().clone();
        let mut grouping = Grouping::new(&self, id)?;
        let mut child = Some(ScheduleTree::new(Tree::Expansion {
            contraction: grouping.contraction.clone(),
            expansion: grouping.expansion.clone(),
            child: self.current_subtree(),
        }));
        let mut path = Vec::with_capacity(self.depth());
        let mut position = self;
        while position.has_parent() {
            ctx.check_tick()?;
            let index = position.child_position();
            path.push(index);
            position = position.parent();
            let mut kind = replace_child(
                &position.current_subtree().expect("ancestor").kind,
                index,
                child,
            );
            if !grouping.finished {
                grouping.update(&position, &mut kind)?;
            }
            child = Some(ScheduleTree::new(kind));
        }
        let mut result = Schedule::from_root(child.expect("grouped schedule root")).into_root();
        for index in path.into_iter().rev() {
            ctx.check_tick()?;
            result = result.child(index);
        }
        Ok(result.first_child())
    }
}

struct Grouping {
    domain: UnionSet,
    universe: UnionSet,
    group: UnionSet,
    group_universe: UnionSet,
    contraction: UnionPwMultiAff,
    expansion: UnionMap,
    identity: MultiAff,
    depth: usize,
    finished: bool,
}

impl Grouping {
    fn new(node: &ScheduleNode, id: Id) -> IslResult<Self> {
        let depth = node.try_schedule_depth()?;
        let domain = node.try_domain()?;
        let universe = domain.clone().try_universe()?;
        let (space, contraction, expansion) = if depth == 0 {
            let space = SetSpace::set_from_params(domain.parameter_space().clone())
                .into_space()
                .set_tuple_id(SpaceTuple::Set, id);
            let space = SetSpace::try_from_space(space).expect("group tuple");
            let target = UnionSet::from_set(Set::universe(space.clone()));
            let graph = UnionMap::try_from_domain_and_range(domain.clone(), target)?;
            let contraction = UnionPwMultiAff::try_from_union_map(graph.clone().try_universe()?)?;
            (space, contraction, graph.try_reverse()?)
        } else {
            let prefix = node
                .try_prefix_schedule_multi_union_pw_aff()?
                .set_tuple_id(SpaceTuple::Set, id);
            let space = SetSpace::try_from_space(prefix.space().clone()).expect("group tuple");
            let contraction = UnionPwMultiAff::try_from_multi_union_pw_aff(prefix)?
                .try_intersect_domain(universe.clone())?;
            let expansion = UnionMap::try_from_union_pw_multi_aff(contraction.clone())?
                .try_reverse()?
                .try_intersect_range(domain.clone())?;
            (space, contraction, expansion)
        };
        let group = expansion.clone().try_domain()?.try_coalesce()?;
        let group_universe = group.clone().try_universe()?;
        if !group_universe.try_is_disjoint(&universe)? {
            return Err(IslError::Invalid(
                "group instances already reach node".into(),
            ));
        }
        Ok(Self {
            domain,
            universe,
            group,
            group_universe,
            contraction,
            expansion,
            depth,
            identity: MultiAff::try_identity_on_domain(space)?,
            finished: false,
        })
    }

    fn update(&mut self, node: &ScheduleNode, kind: &mut Tree) -> IslResult<()> {
        match kind {
            Tree::Band { state, .. } => {
                state.partial_schedule = self.update_band(node, state.partial_schedule.clone())?;
            }
            Tree::Filter { filter, .. } => {
                if self.covers(node)? {
                    *filter = filter.clone().try_subtract(self.universe.clone())?;
                }
                *filter = filter.clone().try_union(self.group_universe.clone())?;
            }
            Tree::Domain { domain: outer, .. } => {
                if !self.domain.try_is_subset(outer)? {
                    return Err(IslError::Internal(
                        "grouped domain should be part of outer domain".into(),
                    ));
                }
                *outer = outer
                    .clone()
                    .try_subtract(self.domain.clone())?
                    .try_union(self.group.clone())?;
                self.finished = true;
            }
            Tree::Context { .. } if node.depth() > 1 => {
                let outer = node.try_universe_domain()?;
                self.drop_local_parameters(outer.parameter_space())?;
            }
            Tree::Expansion {
                contraction,
                expansion,
                ..
            } => {
                self.update_expansion(contraction, expansion)?;
                self.finished = true;
            }
            Tree::Extension { .. } => {
                return Err(IslError::Unsupported(
                    "grouping not allowed in extended tree".into(),
                ));
            }
            _ => {}
        }
        Ok(())
    }

    fn covers(&self, node: &ScheduleNode) -> IslResult<bool> {
        node.try_domain()?
            .try_intersect(self.universe.clone())?
            .try_is_subset(&self.domain)
    }

    fn update_band(
        &self,
        node: &ScheduleNode,
        mut partial: MultiUnionPwAff,
    ) -> IslResult<MultiUnionPwAff> {
        if self.covers(node)? {
            let keep = node
                .try_domain()?
                .try_universe()?
                .try_subtract(self.universe.clone())?;
            partial = partial.try_intersect_domain(keep)?;
        }
        let start = node.try_schedule_depth()?;
        let schedule = self
            .identity
            .clone()
            .drop_range_dims(start + partial.len()..self.depth)
            .drop_range_dims(0..start)
            .reset_tuple_id(SpaceTuple::Out);
        let extra = MultiUnionPwAff::try_from_multi_pw_aff(MultiPwAff::from_multi_aff(schedule))?;
        let extra = if let Some(id) = partial.space().tuple_id(SpaceTuple::Set) {
            extra.set_tuple_id(SpaceTuple::Set, id)
        } else {
            extra
        };
        partial.try_union_add(extra)
    }

    fn update_expansion(
        &self,
        contraction: &mut UnionPwMultiAff,
        expansion: &mut UnionMap,
    ) -> IslResult<()> {
        if !self.domain.try_is_subset(&expansion.clone().try_range()?)? {
            return Err(IslError::Internal(
                "grouped domain should be part of outer expansion domain".into(),
            ));
        }
        let graph = UnionMap::try_from_union_pw_multi_aff(self.contraction.clone())?;
        let transformed = expansion.clone().try_apply_range(graph)?;
        *expansion = expansion
            .clone()
            .try_subtract_range(self.domain.clone())?
            .try_union(transformed)?;
        let range = expansion.clone().try_universe()?.try_range()?;
        let old_graph = UnionMap::try_from_union_pw_multi_aff(contraction.clone())?;
        let new_graph = self.expansion.clone().try_apply_range(old_graph)?;
        let new_domain = new_graph.clone().try_domain()?;
        let transformed = UnionPwMultiAff::try_from_union_map(new_graph)?.try_gist(new_domain)?;
        *contraction = contraction
            .clone()
            .try_intersect_domain(range)?
            .try_union_add(transformed)?;
        Ok(())
    }

    fn drop_local_parameters(&mut self, model: &Space) -> IslResult<()> {
        check_named_alignment(self.expansion.parameter_space(), model)?;
        let aligned = self.expansion.clone().align_params(model);
        let first = model.n_param();
        let count = aligned.parameter_space().n_param() - first;
        if count == 0 {
            return Ok(());
        }
        self.expansion = drop_mapping_parameters(&aligned, model)?;
        let contraction =
            UnionMap::try_from_union_pw_multi_aff(self.contraction.clone())?.align_params(model);
        self.contraction =
            UnionPwMultiAff::try_from_union_map(drop_mapping_parameters(&contraction, model)?)?;
        for set in [
            &mut self.domain,
            &mut self.universe,
            &mut self.group,
            &mut self.group_universe,
        ] {
            model.ctx().check_tick()?;
            let aligned = set.clone().align_params(model);
            let mut projected = UnionSet::empty(model.clone());
            for member in aligned.entries() {
                model.ctx().check_tick()?;
                let count = member.space().n_param() - first;
                projected =
                    projected.add_set(member.try_project_out(SetDim::Param, first, count)?);
            }
            *set = projected;
        }
        let space = self
            .identity
            .space()
            .clone()
            .domain_raw()
            .align_params_to_owned(model)
            .0;
        let count = space.n_param() - first;
        let domain = SetSpace::try_from_space(space.drop_dims(SpaceDim::Param, first, count))
            .expect("group domain");
        self.identity = MultiAff::try_identity_on_domain(domain)?;
        Ok(())
    }
}

fn drop_mapping_parameters(mapping: &UnionMap, model: &Space) -> IslResult<UnionMap> {
    let mut result = UnionMap::empty(model.clone());
    let first = model.n_param();
    let end = mapping.parameter_space().n_param();
    for map in mapping.entries() {
        mapping.ctx().check_tick()?;
        for basic in map.basic_maps() {
            mapping.ctx().check_tick()?;
            let core = basic.into_core();
            let data = core.data();
            for (rows, offset) in [(&data.eq, 1), (&data.ineq, 1), (&data.div, 2)] {
                for i in 0..rows.rows() {
                    mapping.ctx().check_tick()?;
                    if rows.row(i)[first + offset..end + offset]
                        .iter()
                        .any(|v| !v.is_zero())
                    {
                        return Err(IslError::Invalid(
                            "grouping above context uses a local parameter".into(),
                        ));
                    }
                }
            }
        }
        result = result.add_map(map.try_project_out(MapDim::Param, first, end - first)?);
    }
    Ok(result)
}
