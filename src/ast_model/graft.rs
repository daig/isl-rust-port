use super::build::{intersect_domain, set_space};
use super::codegen::{hash_byte, hash_word, order_by_hash};
use super::{AstBuild, AstNode, AstNodeData};
use crate::int::Int;
use crate::{BasicSet, CodegenResult, Set, SetDim, SpaceTuple};
use std::cmp::Ordering;

pub(super) struct Graft {
    pub(super) node: AstNode,
    pub(super) guard: Set,
    pub(super) enforced: BasicSet,
}

impl Graft {
    pub(super) fn new(node: AstNode, guard: Set) -> CodegenResult<Self> {
        node.ctx().assert_same(guard.ctx());
        node.ctx().check_tick()?;
        let enforced = BasicSet::universe(guard.set_space());
        Ok(Self {
            node,
            guard,
            enforced,
        })
    }
}

pub(super) fn block(build: &AstBuild, mut children: Vec<AstNode>) -> AstNode {
    if children.len() == 1 {
        children.remove(0)
    } else {
        build.ctx().ast_block(children)
    }
}

pub(super) fn hoist(build: &AstBuild, grafts: &[Graft]) -> CodegenResult<Set> {
    let Some(first) = grafts.first() else {
        return Ok(Set::universe(set_space(build.context().space())?));
    };
    if equal_independent_guards(build, grafts)? {
        return Ok(first.guard.clone());
    }
    let guard = if grafts.len() == 1 {
        first.guard.clone()
    } else {
        let mut union = Set::empty(set_space(first.guard.space())?);
        let mut guards = Vec::with_capacity(grafts.len());
        for graft in grafts {
            build.ctx().check_tick()?;
            guards.push(graft.guard.clone());
            let effective = graft
                .guard
                .clone()
                .intersect(Set::from_basic_set(graft.enforced.clone()))?;
            union = union.union(intersect_domain(effective, build.context().clone())?)?;
        }
        Set::from_basic_set(
            union
                .unshifted_simple_hull_from_set_list(&guards)?
                .simplify()?,
        )
    };
    if build.0.depth < guard.space().tuple_dim(SpaceTuple::Set).unwrap_or(0) {
        guard
            .remove_divs_involving_dims(SetDim::Set, build.0.depth, 1)?
            .eliminate(SetDim::Set, build.0.depth, 1)?
            .compute_divs()
            .map_err(Into::into)
    } else {
        Ok(guard)
    }
}

fn equal_independent_guards(build: &AstBuild, grafts: &[Graft]) -> CodegenResult<bool> {
    let guard = &grafts[0].guard;
    let depth = build.0.depth;
    if depth < guard.space().tuple_dim(SpaceTuple::Set).unwrap_or(0) {
        let column = 1 + guard.space().n_param() + depth;
        for basic in guard.basic_sets() {
            build.ctx().check_tick()?;
            for constraint in basic.constraints() {
                if constraint.involves_column(column) {
                    return Ok(false);
                }
            }
        }
    }
    for graft in &grafts[1..] {
        build.ctx().check_tick()?;
        if !graft.guard.is_equal(&grafts[0].guard)? {
            return Ok(false);
        }
    }
    Ok(true)
}

pub(super) fn shared_enforced(build: &AstBuild, children: &[Graft]) -> CodegenResult<BasicSet> {
    let mut enforced = BasicSet::empty(set_space(build.context().space())?);
    for child in children {
        enforced = update_enforced(build, enforced, &child.enforced)?;
    }
    Ok(enforced)
}

fn update_enforced(build: &AstBuild, prior: BasicSet, next: &BasicSet) -> CodegenResult<BasicSet> {
    let mut next = next.clone();
    if build.0.depth < next.space().tuple_dim(SpaceTuple::Set).unwrap_or(0) {
        next = next.eliminate(SetDim::Set, build.0.depth, 1)?;
    }
    let next = next.remove_unknown_divs()?;
    Set::from_basic_set(prior)
        .union(Set::from_basic_set(next))?
        .simple_hull()
        .map_err(Into::into)
}

pub(super) fn store_guard(build: &AstBuild, guard: Set) -> CodegenResult<Set> {
    if guard.plain_is_universe() {
        return Ok(guard);
    }
    guard
        .gist(build.0.generated.clone())?
        .coalesce()
        .map_err(Into::into)
}

pub(super) fn from_children(
    build: &AstBuild,
    sub: &AstBuild,
    children: Vec<Graft>,
    guard: Set,
    enforced: BasicSet,
) -> CodegenResult<Graft> {
    let node = under_guard(sub, children, &guard)?;
    let guard = store_guard(build, guard)?;
    Ok(Graft {
        node,
        guard,
        enforced,
    })
}

pub(super) fn fuse(build: &AstBuild, children: Vec<Graft>) -> CodegenResult<Vec<Graft>> {
    if children.len() <= 1 {
        return Ok(children);
    }
    let guard = hoist(build, &children)?;
    let enforced = shared_enforced(build, &children)?;
    Ok(vec![from_children(
        build, build, children, guard, enforced,
    )?])
}

pub(super) fn under_guard(
    build: &AstBuild,
    mut children: Vec<Graft>,
    guard: &Set,
) -> CodegenResult<AstNode> {
    gist_guards(&mut children, guard)?;
    let build = build.clone().replace_pending(guard.clone())?;
    materialize(&build, children)
}

pub(super) fn gist_guards(children: &mut [Graft], guard: &Set) -> CodegenResult<()> {
    for child in children {
        child.guard = child.guard.clone().gist(guard.clone())?;
    }
    Ok(())
}

pub(super) fn group_on_guard(build: &AstBuild, grafts: Vec<Graft>) -> CodegenResult<Vec<Graft>> {
    if grafts.len() <= 2 {
        return Ok(grafts);
    }
    let count = grafts.len();
    let mut groups: Vec<(u32, Vec<Graft>)> = Vec::new();
    'grafts: for graft in grafts {
        build.ctx().check_tick()?;
        let hash = guard_hash(&graft.guard)?;
        for (key, group) in &mut groups {
            build.ctx().check_tick()?;
            if *key == hash && group[0].guard.plain_is_equal(&graft.guard) {
                group.push(graft);
                continue 'grafts;
            }
        }
        groups.push((hash, vec![graft]));
    }
    if groups.len() < count {
        groups = order_by_hash(build.ctx(), groups, count, |(hash, _)| *hash)?;
    }
    Ok(groups.into_iter().flat_map(|(_, group)| group).collect())
}

fn guard_hash(guard: &Set) -> CodegenResult<u32> {
    let mut basics = guard
        .basic_sets()
        .map(BasicSet::normalize)
        .collect::<crate::LimitResult<Vec<_>>>()?;
    basics.retain(|basic| !basic.plain_is_empty());
    basics.sort_by(BasicSet::plain_cmp);
    basics.dedup_by(|a, b| a.plain_cmp(b).is_eq());
    let mut hash = 2_166_136_261;
    for basic in basics {
        guard.ctx().check_tick()?;
        let local = basic.local_space();
        let constraints = basic.constraints();
        let (equalities, inequalities) = constraints.split_at(basic.n_equality());
        let mut part = 2_166_136_261;
        for constraints in [equalities, inequalities] {
            part = hash_byte(part, constraints.len().to_le_bytes()[0]);
            for constraint in constraints {
                part = hash_word(part, row_hash(&constraint.coefficients().into_values()));
            }
        }
        part = hash_byte(part, local.n_div().to_le_bytes()[0]);
        for i in 0..local.n_div() {
            if let Some((denominator, coefficients)) = local.division(i) {
                let mut row = coefficients.into_values();
                row.insert(0, denominator.into_integer());
                row.insert(2 + local.space().total_dim() + i, Int::zero());
                part = hash_byte(part, i.to_le_bytes()[0]);
                part = hash_word(part, row_hash(&row));
            }
        }
        hash = hash_word(hash, part);
    }
    Ok(hash)
}

fn row_hash(row: &[Int]) -> u32 {
    let mut hash = 2_166_136_261;
    for (i, value) in row.iter().enumerate().filter(|(_, value)| !value.is_zero()) {
        hash = hash_byte(hash, i.to_le_bytes()[0]);
        if *value < Int::zero() {
            hash = hash_byte(hash, 0xff);
        }
        hash = value.abs_num_chunks(8).into_iter().fold(hash, hash_byte);
    }
    hash
}

pub(super) fn materialize(build: &AstBuild, grafts: Vec<Graft>) -> CodegenResult<AstNode> {
    let grafts = insert_pending_guards(build, grafts)?;
    Ok(block(
        build,
        grafts.into_iter().map(|graft| graft.node).collect(),
    ))
}

pub(super) fn insert_pending_guards(
    build: &AstBuild,
    grafts: Vec<Graft>,
) -> CodegenResult<Vec<Graft>> {
    let mut open = Vec::<OpenIf>::new();
    let mut result = Vec::<Graft>::new();
    let n = grafts.len();
    for (i, mut graft) in grafts.into_iter().enumerate() {
        build.ctx().check_tick()?;
        let original = graft.guard.clone();
        let mut branch = None;
        if !open.is_empty() {
            let test = intersect_domain(original.clone(), build.context().clone())?;
            for (j, entry) in open.iter().enumerate().rev() {
                if test.is_subset(&entry.guard)? {
                    branch = Some((j, false));
                    break;
                }
                if build.ctx().ast_build_allow_else() && test.is_subset(&entry.complement)? {
                    branch = Some((j, true));
                    break;
                }
            }
        }
        open.truncate(branch.map_or(0, |(j, _)| j + 1));
        let parent = match (open.last(), branch) {
            (Some(entry), Some((_, false))) => &entry.guard,
            (Some(entry), Some((_, true))) => &entry.complement,
            _ => build.context(),
        };
        if branch.is_some() {
            graft.guard = graft.guard.gist(parent.clone())?;
        }
        let wrapped = !graft.guard.plain_is_universe();
        let single_if =
            wrapped && (build.ctx().ast_build_allow_or() || graft.guard.n_basic_set() <= 1);
        if single_if {
            graft.node = AstNode::if_node(build.lower_set(&graft.guard)?, graft.node, None);
        } else if wrapped {
            graft.node = split_guard(build, &graft.node, graft.guard)?;
            graft.guard = original.clone();
        }
        let complement = if single_if && i + 1 < n {
            Some(
                intersect_domain(Set::universe(original.set_space()), parent.clone())?
                    .subtract(original.clone())?,
            )
        } else {
            None
        };
        let path = if let Some((_, is_else)) = branch {
            let last = result
                .last_mut()
                .expect("open if belongs to the last graft");
            let mut path = open.last().expect("matched if remains open").path.clone();
            let parent = node_at_path(&mut last.node, &path);
            let index = extend_branch(parent, is_else, graft.node);
            path.push((is_else, index));
            let space = set_space(build.context().space())?;
            let enforced = update_enforced(build, BasicSet::empty(space), &last.enforced)?;
            last.enforced = update_enforced(build, enforced, &graft.enforced)?;
            path
        } else {
            result.push(graft);
            Vec::new()
        };
        if let Some(complement) = complement {
            open.push(OpenIf {
                path,
                guard: original,
                complement,
            });
        }
    }
    for graft in &mut result {
        graft.guard = Set::universe(set_space(graft.guard.space())?);
    }
    Ok(result)
}

struct OpenIf {
    path: Vec<(bool, Option<usize>)>,
    guard: Set,
    complement: Set,
}

fn node_at_path<'a>(mut node: &'a mut AstNode, path: &[(bool, Option<usize>)]) -> &'a mut AstNode {
    for &(is_else, index) in path {
        let AstNodeData::If {
            then_node,
            else_node,
            ..
        } = &mut crate::cow::make_mut(&mut node.0).data
        else {
            unreachable!("open if path");
        };
        node = if is_else {
            else_node.as_mut().expect("open else branch")
        } else {
            then_node
        };
        if let Some(index) = index {
            let AstNodeData::Block { children, .. } = &mut crate::cow::make_mut(&mut node.0).data
            else {
                unreachable!("open if block");
            };
            node = &mut children[index];
        }
    }
    node
}

fn extend_branch(parent: &mut AstNode, is_else: bool, node: AstNode) -> Option<usize> {
    let AstNodeData::If {
        then_node,
        else_node,
        ..
    } = &mut crate::cow::make_mut(&mut parent.0).data
    else {
        unreachable!("open if branch");
    };
    let body = if is_else {
        let Some(body) = else_node else {
            *else_node = Some(node);
            return None;
        };
        body
    } else {
        then_node
    };
    if let AstNodeData::Block { children, .. } = &mut crate::cow::make_mut(&mut body.0).data {
        let index = children.len();
        children.push(node);
        Some(index)
    } else {
        *body = body.ctx().ast_block(vec![body.clone(), node]);
        Some(1)
    }
}

fn split_guard(build: &AstBuild, node: &AstNode, guard: Set) -> CodegenResult<AstNode> {
    let mut nodes = Vec::new();
    for basic in guard.make_disjoint()?.basic_sets() {
        build.ctx().check_tick()?;
        nodes.push(AstNode::if_node(
            build.lower_set(&Set::from_basic_set(basic))?,
            node.clone(),
            None,
        ));
    }
    Ok(build.ctx().ast_block(nodes))
}

pub(super) fn compare_guard(left: &Set, right: &Set) -> Ordering {
    left.n_basic_set().cmp(&right.n_basic_set()).then_with(|| {
        left.basic_sets()
            .zip(right.basic_sets())
            .map(|(left, right)| left.plain_cmp(&right))
            .find(|order| *order != Ordering::Equal)
            .unwrap_or(Ordering::Equal)
    })
}

pub(super) fn merge(
    build: &AstBuild,
    first: &mut Vec<Graft>,
    second: Vec<Graft>,
) -> CodegenResult<()> {
    let mut lower = 0;
    for graft in second {
        let mut index = first.len();
        while index > lower {
            build.ctx().check_tick()?;
            let preceding = &first[index - 1];
            match compare_guard(&preceding.guard, &graft.guard) {
                Ordering::Equal => {
                    index -= 1;
                    break;
                }
                Ordering::Greater if graft.guard.is_disjoint_from(&preceding.guard)? => {
                    index -= 1;
                }
                _ => break,
            }
        }
        if index < first.len() && compare_guard(&first[index].guard, &graft.guard).is_eq() {
            let prior = first.remove(index);
            first.splice(index..index, fuse(build, vec![prior, graft])?);
        } else {
            first.insert(index, graft);
        }
        lower = index + 1;
    }
    Ok(())
}
