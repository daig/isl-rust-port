// Based on isl_scheduler_scc.c, copyright 2021 Sven Verdoolaege, MIT license.
use super::{CONDITIONAL, Graph, ScheduleTree, ScheduleTreeKind, VALIDITY};
use crate::{Context, ScheduleResult, UnionSet};
use std::rc::Rc;

pub(super) type Subtree = Option<Rc<ScheduleTree>>;

pub(super) fn decompose(
    ctx: &Context,
    graph: &Graph,
    groups: &[Vec<usize>],
    mut finish: impl FnMut(usize) -> ScheduleResult<Subtree>,
) -> ScheduleResult<Subtree> {
    if groups.len() == 1 {
        return finish(0);
    }
    let mut indices = vec![0; graph.nodes.len()];
    let mut domains = Vec::with_capacity(groups.len());
    for (i, group) in groups.iter().enumerate() {
        ctx.check_tick()?;
        for &j in group {
            ctx.check_tick()?;
            indices[j] = i;
        }
        domains.push(graph.domain(ctx, group)?);
    }
    let n = groups.len();
    let mut arcs = vec![vec![false; n]; n];
    for edge in &graph.edges {
        ctx.check_tick()?;
        let (a, b) = (indices[edge.source], indices[edge.sink]);
        if a != b && edge.has(VALIDITY | CONDITIONAL) {
            debug_assert!(a < b);
            arcs[a][b] = true;
        }
    }
    reduce(ctx, &mut arcs)?;
    let dag = Dag { ctx, arcs, domains };
    let nodes: Vec<_> = (0..n).collect();
    dag.split(&nodes, &mut finish)
}

fn reduce(ctx: &Context, arcs: &mut [Vec<bool>]) -> ScheduleResult<()> {
    let n = arcs.len();
    let mut reachable = vec![vec![false; n]; n];
    for i in (0..n).rev() {
        ctx.check_tick()?;
        for j in i + 1..n {
            ctx.check_tick()?;
            if !arcs[i][j] {
                continue;
            }
            if reachable[i][j] {
                arcs[i][j] = false;
                continue;
            }
            reachable[i][j] = true;
            for k in j + 1..n {
                ctx.check_tick()?;
                reachable[i][k] |= reachable[j][k];
            }
        }
    }
    Ok(())
}

struct Dag<'a> {
    ctx: &'a Context,
    arcs: Vec<Vec<bool>>,
    domains: Vec<UnionSet>,
}

impl Dag<'_> {
    fn split(
        &self,
        nodes: &[usize],
        finish: &mut impl FnMut(usize) -> ScheduleResult<Subtree>,
    ) -> ScheduleResult<Subtree> {
        self.ctx.check_tick()?;
        if nodes.len() == 1 {
            return finish(nodes[0]);
        }
        let mut best = None;
        let mut high = 0;
        for (i, &node) in nodes.iter().enumerate() {
            self.ctx.check_tick()?;
            let (mut incoming, mut outgoing) = (0, 0);
            for &other in nodes {
                self.ctx.check_tick()?;
                incoming += usize::from(self.arcs[other][node]);
                outgoing += usize::from(self.arcs[node][other]);
            }
            if (incoming > 1 || outgoing > 1) && incoming + outgoing > high {
                best = Some(i);
                high = incoming + outgoing;
            }
        }
        let mut children = Vec::new();
        if let Some(i) = best {
            for part in [&nodes[..i], &nodes[i..=i], &nodes[i + 1..]] {
                self.ctx.check_tick()?;
                if part.is_empty() {
                    continue;
                }
                let filter = self.domain(part)?;
                let child = self.components(part, finish)?;
                append_sequence_branch(self.ctx, &mut children, filter, child)?;
            }
        } else {
            for &node in nodes {
                self.ctx.check_tick()?;
                let filter = self.domains[node].clone();
                let child = finish(node)?;
                children.push(ScheduleTree::new(ScheduleTreeKind::Filter {
                    filter,
                    child,
                }));
            }
        }
        Ok(Some(ScheduleTree::new(ScheduleTreeKind::Sequence(
            children,
        ))))
    }

    fn domain(&self, nodes: &[usize]) -> ScheduleResult<UnionSet> {
        let mut domain = UnionSet::empty(self.domains[nodes[0]].parameter_space().clone());
        for &node in nodes {
            self.ctx.check_tick()?;
            domain = domain.union(self.domains[node].clone())?;
        }
        Ok(domain)
    }

    fn components(
        &self,
        nodes: &[usize],
        finish: &mut impl FnMut(usize) -> ScheduleResult<Subtree>,
    ) -> ScheduleResult<Subtree> {
        let mut parent: Vec<_> = (0..nodes.len()).collect();
        for (i, &a) in nodes.iter().enumerate() {
            self.ctx.check_tick()?;
            for (j, &b) in nodes.iter().enumerate().skip(i + 1) {
                self.ctx.check_tick()?;
                if self.arcs[a][b] {
                    let a = representative(self.ctx, &parent, i)?;
                    let b = representative(self.ctx, &parent, j)?;
                    parent[a.max(b)] = a.min(b);
                }
            }
        }
        let mut groups = vec![Vec::new(); nodes.len()];
        for (i, &node) in nodes.iter().enumerate() {
            self.ctx.check_tick()?;
            groups[representative(self.ctx, &parent, i)?].push(node);
        }
        let mut children = Vec::new();
        for group in groups.into_iter().filter(|g| !g.is_empty()) {
            self.ctx.check_tick()?;
            if group.len() == nodes.len() {
                return self.split(&group, finish);
            }
            let filter = self.domain(&group)?;
            let child = self.split(&group, finish)?;
            children.push(ScheduleTree::new(ScheduleTreeKind::Filter {
                filter,
                child,
            }));
        }
        Ok(Some(ScheduleTree::new(ScheduleTreeKind::Set(children))))
    }
}

pub(super) fn append_sequence_branch(
    ctx: &Context,
    children: &mut Vec<Rc<ScheduleTree>>,
    filter: UnionSet,
    child: Subtree,
) -> ScheduleResult<()> {
    ctx.check_tick()?;
    if let Some(tree) = &child
        && let ScheduleTreeKind::Sequence(inner) = &tree.kind
    {
        for node in inner {
            ctx.check_tick()?;
            let ScheduleTreeKind::Filter {
                filter: inner_filter,
                child,
            } = &node.kind
            else {
                unreachable!("sequence child must be a filter");
            };
            children.push(ScheduleTree::new(ScheduleTreeKind::Filter {
                filter: inner_filter.clone().intersect(filter.clone())?,
                child: child.clone(),
            }));
        }
    } else {
        children.push(ScheduleTree::new(ScheduleTreeKind::Filter {
            filter,
            child,
        }));
    }
    Ok(())
}

fn representative(ctx: &Context, parent: &[usize], mut i: usize) -> ScheduleResult<usize> {
    while parent[i] != i {
        ctx.check_tick()?;
        i = parent[i];
    }
    Ok(i)
}
