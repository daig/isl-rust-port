use super::{ResolvedNode, Schedule, ScheduleNode, ScheduleNodeKind, ScheduleTreeKind};
use crate::{
    IslError, IslResult, MultiUnionPwAff, MultiVal, SetSpace, UnionMap, UnionPwMultiAff, UnionSet,
};

macro_rules! query {
    ($name:ident, $fallible:ident, $result:ty) => {
        #[doc = concat!("Panicking form of [`Self::", stringify!($fallible), "`].")]
        ///
        /// # Panics
        ///
        /// Panics if the query fails or is interrupted.
        #[must_use]
        #[track_caller]
        pub fn $name(&self) -> $result {
            self.$fallible().expect("schedule query failed")
        }
    };
}

impl Schedule {
    /// Compare schedule trees, including band properties and AST options.
    ///
    /// # Panics
    ///
    /// Panics if contexts differ or the comparison is interrupted.
    #[must_use]
    pub fn plain_is_equal(&self, other: impl std::borrow::Borrow<Self>) -> bool {
        let other = other.borrow();
        self.try_plain_is_equal(other)
            .expect("schedule comparison failed")
    }

    /// Compare schedule trees, propagating quota, cancellation and relation errors.
    ///
    /// # Errors
    ///
    /// Returns an error if the computation fails or is interrupted.
    ///
    /// # Panics
    ///
    /// Panics if any operand belongs to another context.
    pub fn try_plain_is_equal(&self, other: impl std::borrow::Borrow<Self>) -> IslResult<bool> {
        let other = other.borrow();
        self.ctx().assert_same(other.ctx());
        let mut pending = vec![(self.root(), other.root())];
        while let Some((a, b)) = pending.pop() {
            self.ctx().check_tick()?;
            if !equal_payload(&a, &b)? || a.child_count() != b.child_count() {
                return Ok(false);
            }
            for i in (0..a.child_count()).rev() {
                self.ctx().check_tick()?;
                pending.push((a.child_at(i), b.child_at(i)));
            }
        }
        Ok(true)
    }

    query!(map, try_map, UnionMap);

    /// Extract the subtree schedule below the domain node.
    ///
    /// # Errors
    ///
    /// Returns an error for an unsupported tree or an interrupted computation.
    pub fn try_map(&self) -> IslResult<UnionMap> {
        self.ctx().check_tick()?;
        if self.root().kind() != ScheduleNodeKind::Domain {
            return Err(IslError::__Bridge("root node not a domain node".into()));
        }
        self.root().first_child().try_subtree_schedule_union_map()
    }
}

fn equal_payload(a: &ScheduleNode, b: &ScheduleNode) -> IslResult<bool> {
    use ScheduleTreeKind as Tree;
    let (ResolvedNode::Explicit(a), ResolvedNode::Explicit(b)) = (a.resolved(), b.resolved())
    else {
        return Ok(a.kind() == b.kind());
    };
    match (&a.kind, &b.kind) {
        (Tree::Band { state: a, .. }, Tree::Band { state: b, .. }) => Ok(a.permutable
            == b.permutable
            && a.coincident == b.coincident
            && a.loop_types == b.loop_types
            && a.isolate_loop_types == b.isolate_loop_types
            && a.partial_schedule.plain_is_equal(&b.partial_schedule)
            && a.ast_build_options.is_equal(&b.ast_build_options)?),
        (Tree::Context { context: a, .. }, Tree::Context { context: b, .. })
        | (Tree::Guard { guard: a, .. }, Tree::Guard { guard: b, .. }) => {
            a.is_equal(b).map_err(Into::into)
        }
        (Tree::Filter { filter: a, .. }, Tree::Filter { filter: b, .. })
        | (Tree::Domain { domain: a, .. }, Tree::Domain { domain: b, .. }) => {
            a.is_equal(b).map_err(Into::into)
        }
        (Tree::Extension { extension: a, .. }, Tree::Extension { extension: b, .. }) => {
            a.is_equal(b).map_err(Into::into)
        }
        (
            Tree::Expansion {
                contraction: ac,
                expansion: ae,
                ..
            },
            Tree::Expansion {
                contraction: bc,
                expansion: be,
                ..
            },
        ) => Ok(ac.plain_is_equal(bc) && ae.is_equal(be)?),
        (Tree::Mark { mark: a, .. }, Tree::Mark { mark: b, .. }) => Ok(a == b),
        (a, b) => Ok(a.kind() == b.kind()),
    }
}

impl ScheduleNode {
    /// Compare cursor positions in the same schedule.
    ///
    /// # Panics
    ///
    /// Panics if contexts differ or the comparison is interrupted.
    #[must_use]
    pub fn is_equal(&self, other: impl std::borrow::Borrow<Self>) -> bool {
        let other = other.borrow();
        self.try_is_equal(other)
            .expect("schedule position comparison failed")
    }

    /// Compare cursor positions, propagating interruption.
    ///
    /// # Errors
    ///
    /// Returns an error if the computation fails or is interrupted.
    ///
    /// # Panics
    ///
    /// Panics if any operand belongs to another context.
    pub fn try_is_equal(&self, other: impl std::borrow::Borrow<Self>) -> IslResult<bool> {
        let other = other.borrow();
        self.ctx().assert_same(other.ctx());
        self.ctx().check_tick()?;
        self.try_same_position(other)
    }

    /// Compare cursor positions in the same schedule.
    ///
    /// # Panics
    ///
    /// Panics if contexts differ or the comparison is interrupted.
    #[must_use]
    pub fn plain_is_equal(&self, other: impl std::borrow::Borrow<Self>) -> bool {
        let other = other.borrow();
        self.is_equal(other)
    }

    /// Compare cursor positions, propagating interruption.
    ///
    /// # Errors
    ///
    /// Returns an error if the computation fails or is interrupted.
    ///
    /// # Panics
    ///
    /// Panics if any operand belongs to another context.
    pub fn try_plain_is_equal(&self, other: impl std::borrow::Borrow<Self>) -> IslResult<bool> {
        let other = other.borrow();
        self.try_is_equal(other)
    }

    query!(
        subtree_schedule_union_map,
        try_subtree_schedule_union_map,
        UnionMap
    );

    /// Extract the remaining schedule, using expanded domains below expansions.
    ///
    /// # Errors
    ///
    /// Returns an error for an unsupported tree or an interrupted computation.
    pub fn try_subtree_schedule_union_map(&self) -> IslResult<UnionMap> {
        use ScheduleNodeKind as Kind;
        let mut node = self.clone();
        loop {
            self.ctx().check_tick()?;
            match node.kind() {
                Kind::Context | Kind::Guard | Kind::Mark => {}
                Kind::Band if node.band_n_member() == 0 => {}
                Kind::Leaf => {
                    return UnionMap::from_domain(self.try_universe_domain()?).map_err(Into::into);
                }
                _ => break,
            }
            node = node.first_child();
        }
        let initial = UnionMap::from_domain(initial_domain(&node)?)?;
        extend_schedule(node, initial)
    }

    query!(subtree_expansion, try_subtree_expansion, UnionMap);

    /// Compose expansions from the reaching domain to the leaves.
    ///
    /// # Errors
    ///
    /// Returns an error if an expansion, contraction or traversal fails.
    pub fn try_subtree_expansion(&self) -> IslResult<UnionMap> {
        let domain = self.try_universe_domain()?;
        let initial = UnionMap::from_union_pw_multi_aff(domain.identity_union_pw_multi_aff()?)?;
        let result = UnionMap::empty(initial.parameter_space().clone());
        collect_leaf_maps(
            self,
            initial,
            result,
            |node, map| {
                if node.kind() == ScheduleNodeKind::Expansion {
                    map.apply_range(node.expansion_expansion().clone())
                        .map_err(Into::into)
                } else if is_branch_filter(node) {
                    map.intersect_range(node.filter_set().clone())
                        .map_err(Into::into)
                } else {
                    Ok(map)
                }
            },
            |a, b| UnionMap::union(a, b).map_err(Into::into),
        )
    }

    query!(
        subtree_contraction,
        try_subtree_contraction,
        UnionPwMultiAff
    );

    /// Compose contractions from the leaves to the reaching domain.
    ///
    /// # Errors
    ///
    /// Returns an error if an expansion, contraction or traversal fails.
    pub fn try_subtree_contraction(&self) -> IslResult<UnionPwMultiAff> {
        let initial = self.try_universe_domain()?.identity_union_pw_multi_aff()?;
        let result = UnionPwMultiAff::empty(initial.parameter_space().clone());
        collect_leaf_maps(
            self,
            initial,
            result,
            |node, map| {
                if node.kind() == ScheduleNodeKind::Expansion {
                    map.pullback_union_pw_multi_aff(node.expansion_contraction().clone())
                        .map_err(Into::into)
                } else if is_branch_filter(node) {
                    map.intersect_domain(node.filter_set().clone())
                        .map_err(Into::into)
                } else {
                    Ok(map)
                }
            },
            |a, b| UnionPwMultiAff::union_add(a, b).map_err(Into::into),
        )
    }
}

fn is_branch_filter(node: &ScheduleNode) -> bool {
    node.kind() == ScheduleNodeKind::Filter
        && node.has_parent()
        && matches!(
            node.parent_kind(),
            ScheduleNodeKind::Sequence | ScheduleNodeKind::Set
        )
}

fn collect_leaf_maps<T: Clone>(
    root: &ScheduleNode,
    initial: T,
    mut result: T,
    enter: impl Fn(&ScheduleNode, T) -> IslResult<T>,
    combine: impl Fn(T, T) -> IslResult<T>,
) -> IslResult<T> {
    let mut pending = vec![(root.clone(), initial)];
    while let Some((node, outer)) = pending.pop() {
        root.ctx().check_tick()?;
        let inner = enter(&node, outer)?;
        if node.child_count() == 0 {
            result = combine(result, inner)?;
        } else {
            for i in (0..node.child_count()).rev() {
                root.ctx().check_tick()?;
                pending.push((node.child_at(i), inner.clone()));
            }
        }
    }
    Ok(result)
}

fn initial_domain(node: &ScheduleNode) -> IslResult<UnionSet> {
    use ScheduleNodeKind as Kind;
    node.ctx().check_tick()?;
    match node.kind() {
        Kind::Band => node
            .band_partial_schedule()
            .domain()?
            .universe()
            .map_err(Into::into),
        Kind::Domain => node.domain_set().clone().universe().map_err(Into::into),
        Kind::Filter => node.filter_set().clone().universe().map_err(Into::into),
        Kind::Expansion => node
            .expansion_expansion()
            .clone()
            .universe()?
            .domain()
            .map_err(Into::into),
        Kind::Sequence | Kind::Set => {
            let mut domain =
                UnionSet::empty(node.child_at(0).filter_set().parameter_space().clone());
            for i in 0..node.child_count() {
                node.ctx().check_tick()?;
                domain = domain.union(initial_domain(&node.child_at(i))?)?;
            }
            Ok(domain)
        }
        Kind::Extension => Err(extension_error()),
        _ => Err(IslError::__Bridge(
            "expected a node with schedule information".into(),
        )),
    }
}

fn extension_error() -> IslError {
    IslError::__Bridge("cannot construct subtree schedule of tree with extension nodes".into())
}

fn extend_schedule(mut node: ScheduleNode, mut outer: UnionMap) -> IslResult<UnionMap> {
    use ScheduleNodeKind as Kind;
    loop {
        node.ctx().check_tick()?;
        outer = match node.kind() {
            Kind::Leaf => return Ok(outer),
            Kind::Extension => return Err(extension_error()),
            Kind::Sequence | Kind::Set => return extend_branches(&node, &outer),
            Kind::Band if node.band_n_member() != 0 => outer.flat_range_product(
                UnionMap::from_multi_union_pw_aff(node.band_partial_schedule().clone())?,
            )?,
            Kind::Domain => outer.intersect_domain(node.domain_set().clone())?,
            Kind::Filter => outer.intersect_domain(node.filter_set().clone())?,
            Kind::Expansion => outer.apply_domain(node.expansion_expansion().clone())?,
            _ => outer,
        };
        node = node.first_child();
    }
}

fn extend_branches(node: &ScheduleNode, outer: &UnionMap) -> IslResult<UnionMap> {
    let separate = node.child_count() > 1
        && (node.kind() == ScheduleNodeKind::Sequence || node.ctx().schedule_separate_components());
    let mut result = UnionMap::empty(outer.parameter_space().clone());
    let mut width = 0;
    for i in 0..node.child_count() {
        node.ctx().check_tick()?;
        let filter = node.child_at(i);
        let domain = filter.filter_set().clone();
        let prefix = if separate {
            outer
                .clone()
                .flat_range_product(constant_schedule(domain, 1, i)?)?
        } else {
            outer.clone().intersect_domain(domain)?
        };
        let mut branch = extend_schedule(filter.first_child(), prefix)?;
        if branch.is_empty()? {
            continue;
        }
        let dim = branch
            .entries()
            .next()
            .expect("nonempty branch")
            .space()
            .tuple_dim(crate::SpaceTuple::Out)
            .expect("schedule range");
        if dim > width {
            result = pad_schedule(result, dim - width)?;
            width = dim;
        } else if dim < width {
            branch = pad_schedule(branch, width - dim)?;
        }
        result = result.union(branch)?;
    }
    Ok(result)
}

fn pad_schedule(map: UnionMap, extra: usize) -> IslResult<UnionMap> {
    if map.plain_is_empty() {
        return Ok(map);
    }
    let domain = map.clone().universe()?.domain()?;
    map.flat_range_product(constant_schedule(domain, extra, 0)?)
        .map_err(Into::into)
}

fn constant_schedule(domain: UnionSet, width: usize, value: usize) -> IslResult<UnionMap> {
    let space = SetSpace::anonymous(domain.ctx(), 0, width);
    let mut constants = MultiVal::zero(space);
    if width == 1 {
        constants = constants.set_at(0, domain.ctx().val(value));
    }
    let expression = MultiUnionPwAff::multi_val_on_domain(domain, constants)?;
    UnionMap::from_multi_union_pw_aff(expression).map_err(Into::into)
}
