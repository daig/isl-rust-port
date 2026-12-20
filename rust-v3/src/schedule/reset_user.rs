use super::{Schedule, ScheduleNode, ScheduleTreeKind as Tree};
use crate::{
    Id, MultiAff, MultiUnionPwAff, PwAff, PwMultiAff, ScheduleResult, SetSpace, Space, UnionMap,
    UnionPwAff, UnionPwMultiAff, UnionSet,
};

impl Schedule {
    /// Strip [`crate::IdToken`]s from tuple and parameter identifiers throughout the schedule.
    ///
    /// # Errors
    ///
    /// Returns an error if the computation fails or is interrupted.
    #[track_caller]
    pub fn strip_id_tokens(self) -> crate::LimitResult<Self> {
        let mut reset = ResetUser::default();
        self.map_schedule_node_bottom_up(|node| reset.node(node))
            .map_err(crate::ScheduleError::limit)
    }
}

impl ScheduleNode {
    /// Strip [`crate::IdToken`]s from tuple and parameter identifiers in this node.
    ///
    /// # Errors
    ///
    /// Returns an error if the computation fails or is interrupted.
    ///
    /// # Panics
    ///
    /// Panics if the tree contains an internally inconsistent expression space.
    #[track_caller]
    pub fn strip_id_tokens(self) -> crate::LimitResult<Self> {
        ResetUser::default()
            .node(self)
            .map_err(crate::ScheduleError::limit)
    }
}

#[derive(Default)]
struct ResetUser {
    anonymous: Option<Id>,
}

impl ResetUser {
    fn node(&mut self, node: ScheduleNode) -> ScheduleResult<ScheduleNode> {
        node.try_edit_payload(|kind| {
            match kind {
                Tree::Band { state, .. } => {
                    let partial = &state.partial_schedule;
                    let space = self.space(partial.space())?;
                    let mut elements = Vec::with_capacity(partial.len());
                    for scalar in partial.iter() {
                        partial.ctx().check_tick()?;
                        elements.push(self.scalar(&scalar)?);
                    }
                    let domain = partial
                        .explicit_domain()
                        .map(|domain| self.union_set(domain))
                        .transpose()?;
                    state.partial_schedule = MultiUnionPwAff::new(
                        SetSpace::try_from_space(space).expect("schedule range"),
                        elements,
                        domain,
                    );
                    state.ast_build_options = self.union_set(&state.ast_build_options)?;
                }
                Tree::Context { context, .. } | Tree::Guard { guard: context, .. } => {
                    let space = self.space(context.space())?;
                    context.reset_equal_dim_space(space);
                }
                Tree::Domain { domain, .. } | Tree::Filter { filter: domain, .. } => {
                    *domain = self.union_set(domain)?;
                }
                Tree::Expansion {
                    contraction,
                    expansion,
                    ..
                } => {
                    *contraction = self.contraction(contraction)?;
                    *expansion = self.union_map(expansion)?;
                }
                Tree::Extension { extension, .. } => *extension = self.union_map(extension)?,
                _ => return Ok(false),
            }
            Ok(true)
        })
    }

    fn space(&mut self, space: &Space) -> ScheduleResult<Space> {
        space
            .clone()
            .reset_user_ids(&mut self.anonymous)
            .map_err(Into::into)
    }

    fn consistent_space(&mut self, space: &Space, model: &Space) -> ScheduleResult<Space> {
        let mut space = self.space(space)?;
        space.replace_param_ids(model);
        Ok(space)
    }

    fn union_set(&mut self, set: &UnionSet) -> ScheduleResult<UnionSet> {
        let params = self.space(set.parameter_space())?;
        let mut result = UnionSet::empty(params.clone());
        for mut member in set.entries() {
            set.ctx().check_tick()?;
            let space = self.consistent_space(member.space(), &params)?;
            member.reset_equal_dim_space(space);
            result = result.add_set(member);
        }
        Ok(result)
    }

    fn union_map(&mut self, map: &UnionMap) -> ScheduleResult<UnionMap> {
        let params = self.space(map.parameter_space())?;
        let mut result = UnionMap::empty(params.clone());
        for member in map.entries() {
            map.ctx().check_tick()?;
            let space = self.consistent_space(member.space(), &params)?;
            result = result.add_map(member.try_reset_space(space)?);
        }
        Ok(result)
    }

    fn scalar(&mut self, value: &UnionPwAff) -> ScheduleResult<UnionPwAff> {
        let params = self.space(value.parameter_space())?;
        let mut result = UnionPwAff::empty(params.clone());
        for member in value.entries() {
            value.ctx().check_tick()?;
            let space = self.consistent_space(member.space(), &params)?;
            let mut part = PwAff::empty_in_space(space);
            for (mut domain, mut affine) in member.into_pieces() {
                value.ctx().check_tick()?;
                let space = self.consistent_space(domain.space(), &params)?;
                domain.reset_equal_dim_space(space.clone());
                affine.reset_domain_space(&space);
                part = part.add_piece(domain, affine);
            }
            result = result.add_pw_aff(part)?;
        }
        Ok(result)
    }

    fn contraction(&mut self, value: &UnionPwMultiAff) -> ScheduleResult<UnionPwMultiAff> {
        let params = self.space(value.parameter_space())?;
        let mut result = UnionPwMultiAff::empty(params.clone());
        for member in value.entries() {
            value.ctx().check_tick()?;
            let space = self.consistent_space(member.space(), &params)?;
            let mut part = PwMultiAff::empty_in_space(space.clone(), None);
            for (mut domain, affine) in member.into_pieces() {
                value.ctx().check_tick()?;
                let dom = self.consistent_space(domain.space(), &params)?;
                domain.reset_equal_dim_space(dom.clone());
                let mut elements = Vec::with_capacity(affine.len());
                for mut coordinate in affine.iter().cloned() {
                    value.ctx().check_tick()?;
                    coordinate.reset_domain_space(&dom);
                    elements.push(coordinate);
                }
                part = part.add_piece(domain, MultiAff::new_in_space(space.clone(), elements));
            }
            result = result.add_pw_multi_aff(part)?;
        }
        Ok(result)
    }
}

#[cfg(test)]
mod tests {
    use crate::{Context, IdToken, MultiUnionPwAff, Schedule, Set, SpaceTuple, UnionMap, UnionSet};

    #[test]
    fn stripping_id_tokens_preserves_tuple_identity_across_payloads() {
        let ctx = Context::new();
        let id = ctx.anonymous_id_with_token(IdToken::fresh());
        let space = ctx.set_space(0, 1).set_tuple_id(id);
        let domain = UnionSet::from_set(Set::universe(space));
        let identity = UnionMap::from_union_pw_multi_aff(
            domain.clone().identity_union_pw_multi_aff().unwrap(),
        );
        let schedule = Schedule::from_domain(domain)
            .insert_partial_schedule(
                MultiUnionPwAff::from_union_map(identity.unwrap())
                    .unwrap()
                    .unwrap(),
            )
            .unwrap()
            .strip_id_tokens()
            .unwrap();
        assert!(
            schedule
                .map()
                .unwrap()
                .domain()
                .unwrap()
                .is_equal(schedule.domain())
                .unwrap()
        );
        let band = schedule.root().first_child();
        assert!(
            band.band_space()
                .tuple_id(SpaceTuple::Set)
                .unwrap()
                .token()
                .is_none()
        );
    }
}
