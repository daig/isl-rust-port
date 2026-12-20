// Based on isl_scheduler.c in isl 0.27, MIT license.
// Copyright 2011 INRIA Saclay
// Copyright 2012-2014 Ecole Normale Superieure
// Copyright 2015-2017 Sven Verdoolaege
// Copyright 2016 INRIA Paris
mod clustering;
mod lp;
mod scc;

use super::{BandState, Schedule, ScheduleConstraints, ScheduleTree, ScheduleTreeKind};
use crate::int::Int;
use crate::math::{morph::Morph, raw_mat::RawMat};
use crate::{
    Aff, BasicSet, Context, IntVec, IslError, IslResult, LocalSpace, Map, MapDim, MapSpace,
    MultiAff, MultiUnionPwAff, PwMultiAff, ScheduleAlgorithm, Set, SetDim, SetSpace, Space,
    SpaceDim, SpaceTuple, UnionMap, UnionSet, Val,
};
use std::rc::Rc;

const VALIDITY: usize = 1 << 0;
const COINCIDENCE: usize = 1 << 1;
const PROXIMITY: usize = 1 << 2;
const CONDITION: usize = 1 << 3;
const CONDITIONAL: usize = 1 << 4;

impl ScheduleConstraints {
    /// Compute a schedule satisfying the dependence constraints.
    ///
    /// # Panics
    ///
    /// Panics if scheduling fails or the computation is interrupted.
    #[must_use]
    pub fn compute_schedule(self) -> Schedule {
        self.try_compute_schedule()
            .expect("cannot compute schedule")
    }

    /// Compute a schedule satisfying the dependence constraints.
    ///
    /// # Errors
    ///
    /// Returns an error if scheduling fails or the computation is interrupted.
    pub fn try_compute_schedule(self) -> IslResult<Schedule> {
        let constraints = self.try_align_params()?;
        let domain = constraints.domain().clone();
        let ctx = domain.ctx();
        ctx.check_tick()?;
        let graph = Graph::new(&constraints)?;
        let child = schedule_graph(ctx, graph)?;
        Ok(Schedule::from_root(ScheduleTree::new(
            ScheduleTreeKind::Domain { domain, child },
        )))
    }
}

impl UnionSet {
    /// Compute a schedule on this domain from validity and proximity relations.
    ///
    /// # Panics
    ///
    /// Panics if contexts differ, scheduling fails or the computation is interrupted.
    #[must_use]
    pub fn compute_schedule(
        self,
        validity: impl std::borrow::Borrow<UnionMap>,
        proximity: impl std::borrow::Borrow<UnionMap>,
    ) -> Schedule {
        self.try_compute_schedule(validity, proximity)
            .expect("cannot compute schedule")
    }

    /// Compute a schedule on this domain from validity and proximity relations.
    ///
    /// # Errors
    ///
    /// Returns an error if scheduling fails or the computation is interrupted.
    ///
    /// # Panics
    ///
    /// Panics if either relation belongs to another context.
    pub fn try_compute_schedule(
        self,
        validity: impl std::borrow::Borrow<UnionMap>,
        proximity: impl std::borrow::Borrow<UnionMap>,
    ) -> IslResult<Schedule> {
        let validity = validity.borrow();
        let proximity = proximity.borrow();
        self.ctx().assert_same(validity.ctx());
        self.ctx().assert_same(proximity.ctx());
        self.ctx().check_tick()?;
        crate::relation::check_named_alignment(self.parameter_space(), validity.parameter_space())?;
        crate::relation::check_named_alignment(
            self.parameter_space(),
            proximity.parameter_space(),
        )?;
        ScheduleConstraints::on_domain(self)
            .set_validity(validity)
            .set_proximity(proximity)
            .try_compute_schedule()
    }
}

#[derive(Clone)]
struct Statement {
    space: SetSpace,
    compression: Option<Compression>,
    sizes: Vec<Val>,
    bounds: Vec<Option<Int>>,
    n_parameter: usize,
    rows: Vec<Vec<Int>>,
}

#[derive(Clone)]
struct Compression {
    hull: Set,
    compress: MultiAff,
    decompress: PwMultiAff,
}

impl Statement {
    fn new(domain: &Set, index: usize) -> IslResult<Self> {
        let ctx = domain.ctx();
        ctx.check_tick()?;
        let space = domain.set_space();
        let n_parameter = if ctx.schedule_parametric() {
            domain.space().n_param()
        } else {
            0
        };
        let hull = domain.clone().try_affine_hull()?.try_remove_divs()?;
        let mut compression = None;
        if has_defining_equality(&hull)? {
            let id = ctx.id_with_token(format!("compressed_{index}"), crate::IdToken::fresh());
            let morph =
                Morph::variable_compression(&hull.clone().into_core(), SpaceDim::Set, &mut || {
                    ctx.check_tick()
                })?;
            let (compress, decompress) = morph.variable_affines(id, &mut || ctx.check_tick())?;
            compression = Some(Compression {
                hull: Set::from_basic_set(hull),
                compress,
                decompress: PwMultiAff::from_multi_aff(decompress),
            });
        }
        let mut statement = Self {
            space,
            compression,
            sizes: Vec::new(),
            bounds: Vec::new(),
            n_parameter,
            rows: Vec::new(),
        };
        if ctx.schedule_treat_coalescing() {
            statement.compute_sizes(domain, index)?;
        }
        for i in 0..statement.n_variable() {
            ctx.check_tick()?;
            let maximum = ctx.schedule_max_coefficient();
            let mut bound = (maximum >= 0).then(|| Int::from(i64::from(maximum) * 2));
            for (j, size) in statement.sizes.iter().enumerate() {
                ctx.check_tick()?;
                if i != j
                    && let Some(size) = lp::integer(size)
                {
                    bound = Some(bound.map_or_else(|| size.clone(), |old| old.min(size.clone())));
                }
            }
            statement
                .bounds
                .push(bound.map(|max| max.div_ceil(&Int::from(2))));
        }
        Ok(statement)
    }

    fn compute_sizes(&mut self, domain: &Set, index: usize) -> IslResult<()> {
        let ctx = domain.ctx();
        loop {
            ctx.check_tick()?;
            self.sizes.clear();
            let compressed = if let Some(compression) = &self.compression {
                domain
                    .clone()
                    .try_preimage_pw_multi_aff(compression.decompress.clone())?
            } else {
                domain.clone()
            };
            let hull = Set::from_basic_set(compressed.try_simple_hull()?);
            let mut fixed = None;
            for i in 0..self.n_variable() {
                ctx.check_tick()?;
                let projection = hull
                    .clone()
                    .try_project_onto_map(SetDim::Set, i, 1)?
                    .try_project_out(MapDim::In, i, 1)?;
                let delta = projection
                    .clone()
                    .try_range_product(projection)?
                    .try_range()?
                    .try_unwrap()?
                    .try_deltas()?;
                let objective =
                    Aff::var_on_domain(LocalSpace::from(delta.space().clone()), SetDim::Set, 0);
                let size = delta.try_max_val(&objective)?;
                if size.is_zero() {
                    fixed = Some(i);
                    break;
                }
                self.sizes.push(size);
            }
            let Some(position) = fixed else { return Ok(()) };
            self.project_fixed(&hull, position, index)?;
        }
    }

    fn project_fixed(&mut self, hull: &Set, position: usize, index: usize) -> IslResult<()> {
        let ctx = hull.ctx();
        let id = ctx.id_with_token(
            format!("compressed_{index}_{}", self.n_variable() - 1),
            crate::IdToken::fresh(),
        );
        let compress = MultiAff::try_identity_on_domain(self.compressed_space())?
            .drop_range_dims(position..=position)
            .set_tuple_id(SpaceTuple::Out, id);
        let mapping = Map::try_from_multi_aff(compress.clone())?
            .try_intersect_domain(hull.clone())?
            .reverse();
        let domain = mapping.clone().try_domain()?;
        let decompress = mapping.try_as_pw_multi_aff()?.try_gist(domain)?;
        let hull = Map::try_from_pw_multi_aff(decompress.clone())?.try_range()?;
        let compression = if let Some(old) = self.compression.take() {
            Compression {
                hull: old
                    .hull
                    .try_intersect(hull.try_preimage_multi_aff(old.compress.clone())?)?,
                compress: compress.try_pullback_multi_aff(old.compress)?,
                decompress: old.decompress.try_pullback_pw_multi_aff(decompress)?,
            }
        } else {
            Compression {
                hull,
                compress,
                decompress,
            }
        };
        self.compression = Some(compression);
        Ok(())
    }

    fn compressed_space(&self) -> SetSpace {
        self.compression.as_ref().map_or_else(
            || self.space.clone(),
            |compression| {
                compression
                    .compress
                    .space()
                    .clone()
                    .try_into_map()
                    .expect("compression map")
                    .range()
            },
        )
    }

    fn n_variable(&self) -> usize {
        self.compressed_space()
            .as_space()
            .tuple_dim(SpaceTuple::Set)
            .expect("statement space")
    }

    fn linear_schedule(&self) -> IslResult<RawMat> {
        let ctx = self.space.ctx();
        let n = self.n_variable();
        let mut matrix = RawMat::zero(self.rows.len(), n);
        for (i, row) in self.rows.iter().enumerate() {
            ctx.check_tick()?;
            matrix
                .row_mut(i)
                .clone_from_slice(&row[1 + self.n_parameter..]);
        }
        Ok(matrix)
    }

    fn basis(&self) -> IslResult<(usize, RawMat)> {
        let ctx = self.space.ctx();
        let (h, _, q) = self
            .linear_schedule()?
            .try_hermite_left(false, false, true, || ctx.check_tick())?;
        Ok((h.hermite_first_zero_col(0, self.rows.len()), q))
    }

    fn basis_map(&self, basis: &RawMat) -> IslResult<MultiAff> {
        let domain = self.compressed_space();
        let ctx = domain.ctx();
        let n = self.n_variable();
        let parameters = domain.as_space().n_param();
        let local = LocalSpace::from(domain.as_space().clone());
        let mut elements = Vec::with_capacity(n);
        for j in 0..n {
            ctx.check_tick()?;
            let mut row = vec![Int::zero(); 1 + parameters + n];
            for i in 0..n {
                ctx.check_tick()?;
                row[1 + parameters + i] = basis.row(i)[j].clone();
            }
            elements.push(Aff::from_coefficients(
                local.clone(),
                1,
                IntVec::from_ints(ctx, row),
            ));
        }
        Ok(MultiAff::new(MapSpace::from_set(domain), elements))
    }

    fn independence(&self) -> IslResult<(usize, RawMat)> {
        let ctx = self.space.ctx();
        let n_var = self.n_variable();
        let (h, u, _) = self
            .linear_schedule()?
            .try_hermite_left(false, true, false, || ctx.check_tick())?;
        let rank = h.hermite_first_zero_col(0, self.rows.len());
        let transposed = u.transpose(|| ctx.check_tick())?;
        let mut indep = transposed.submatrix(rank..n_var, 0..n_var).to_owned();
        lp::normalize_independent(ctx, &mut indep)?;
        Ok((rank, indep))
    }

    fn partial(&self, first: usize, end: usize) -> IslResult<MultiAff> {
        let domain = self.compressed_space();
        let ctx = domain.ctx();
        let local = LocalSpace::from(domain.as_space().clone());
        let mut elements = Vec::with_capacity(end - first);
        for row in &self.rows[first..end] {
            ctx.check_tick()?;
            let mut line = row.clone();
            let first_variable = 1 + self.n_parameter;
            line.splice(
                first_variable..first_variable,
                std::iter::repeat_n(Int::zero(), domain.as_space().n_param() - self.n_parameter),
            );
            elements.push(Aff::from_coefficients(
                local.clone(),
                1,
                IntVec::from_ints(ctx, line),
            ));
        }
        let space =
            MapSpace::from_domain(domain)
                .into_space()
                .insert_dims(SpaceDim::Out, 0, end - first);
        let affine = MultiAff::new_in_space(space, elements);
        match &self.compression {
            Some(compression) => affine.try_pullback_multi_aff(compression.compress.clone()),
            None => Ok(affine),
        }
    }
}

fn has_defining_equality(hull: &BasicSet) -> IslResult<bool> {
    let core = hull.clone().into_core();
    let data = core.data();
    for i in 0..data.eq.rows() {
        hull.ctx().check_tick()?;
        if data.eq.row(i)[1 + hull.space().n_param()..]
            .iter()
            .any(|v| !v.is_zero())
        {
            return Ok(true);
        }
    }
    Ok(false)
}

#[derive(Clone)]
struct Edge {
    source: usize,
    sink: usize,
    map: Map,
    kinds: usize,
    local: bool,
    condition: Option<UnionMap>,
    conditional: Option<UnionMap>,
}

impl Edge {
    fn has(&self, kinds: usize) -> bool {
        self.kinds & kinds != 0
    }

    fn compressed(&self, nodes: &[Statement]) -> IslResult<Map> {
        let mut map = self.map.clone();
        if let Some(compression) = &nodes[self.source].compression {
            map = map.try_preimage_domain_pw_multi_aff(compression.decompress.clone())?;
        }
        if let Some(compression) = &nodes[self.sink].compression {
            map = map.try_preimage_range_pw_multi_aff(compression.decompress.clone())?;
        }
        Ok(map)
    }
}

struct Graph {
    nodes: Vec<Statement>,
    edges: Vec<Edge>,
    independent_rows: usize,
}

impl Graph {
    fn new(constraints: &ScheduleConstraints) -> IslResult<Self> {
        let ctx = constraints.ctx();
        let domain = constraints
            .domain()
            .clone()
            .try_intersect_params(constraints.context().clone())?;
        let mut nodes = Vec::with_capacity(domain.len());
        for set in domain.entries() {
            ctx.check_tick()?;
            nodes.push(Statement::new(&set, nodes.len())?);
        }
        let mut graph = Self {
            nodes,
            edges: Vec::new(),
            independent_rows: 0,
        };
        let tag = ctx.anonymous_id();
        for (kind, relation) in [
            (VALIDITY, constraints.validity()),
            (COINCIDENCE, constraints.coincidence()),
            (CONDITION, constraints.condition()),
            (CONDITIONAL, constraints.conditional_validity()),
            (PROXIMITY, constraints.proximity()),
        ] {
            ctx.check_tick()?;
            for map in relation.clone().try_detect_equalities()?.entries() {
                ctx.check_tick()?;
                graph.add_edge(map, kind, constraints.context(), &tag)?;
            }
        }
        Ok(graph)
    }

    fn add_edge(
        &mut self,
        mut map: Map,
        kind: usize,
        context: &Set,
        tag: &crate::Id,
    ) -> IslResult<()> {
        let ctx = context.ctx();
        let mut tagged = None;
        if kind & (CONDITION | CONDITIONAL) != 0 {
            if map
                .space()
                .clone()
                .try_into_map()
                .expect("dependence map")
                .can_zip()
            {
                tagged = Some(map.clone());
                map = map.try_zip()?.try_domain()?.try_unwrap()?;
            } else {
                let space = SetSpace::set_from_params(map.space().clone().params())
                    .into_space()
                    .set_tuple_id(SpaceTuple::Set, tag.clone());
                let tag_space = MapSpace::from_set(set_space(space));
                let tags = Map::universe(tag_space).try_wrap()?;
                tagged =
                    Some(Map::try_from_domain_and_range(map.clone().try_wrap()?, tags)?.try_zip()?);
            }
        }
        let space = map.space().clone().try_into_map().expect("edge map space");
        let source_space = space.clone().domain();
        let sink_space = space.range();
        let mut source = None;
        let mut sink = None;
        for (i, node) in self.nodes.iter().enumerate() {
            ctx.check_tick()?;
            if node.space == source_space {
                source = Some(i);
            }
            if node.space == sink_space {
                sink = Some(i);
            }
        }
        let (Some(source), Some(sink)) = (source, sink) else {
            return Ok(());
        };
        map = map.try_gist_params(context.clone())?;
        let sc = &self.nodes[source].compression;
        let dc = &self.nodes[sink].compression;
        if sc.is_some() || dc.is_some() {
            let hull = Map::try_from_domain_and_range(
                sc.as_ref()
                    .map_or_else(|| Set::universe(source_space), |c| c.hull.clone()),
                dc.as_ref()
                    .map_or_else(|| Set::universe(sink_space), |c| c.hull.clone()),
            )?;
            if let Some(t) = tagged {
                tagged = Some(
                    t.try_zip()?
                        .try_intersect_domain(hull.clone().try_wrap()?)?
                        .try_zip()?,
                );
            }
            map = map.try_intersect(hull)?;
        }
        if map.try_is_empty()? {
            return Ok(());
        }
        let mut existing = None;
        for edge in &mut self.edges {
            ctx.check_tick()?;
            if edge.source == source && edge.sink == sink && edge.map.try_plain_is_equal(&map)? {
                existing = Some(edge);
                break;
            }
        }
        let edge = if let Some(edge) = existing {
            edge.kinds |= kind;
            edge
        } else {
            self.edges.push(Edge {
                source,
                sink,
                map,
                kinds: kind,
                local: false,
                condition: None,
                conditional: None,
            });
            self.edges.last_mut().expect("inserted edge")
        };
        if let Some(tagged) = tagged {
            let slot = if kind == CONDITION {
                &mut edge.condition
            } else {
                &mut edge.conditional
            };
            let map = UnionMap::from_map(tagged);
            *slot = Some(if let Some(old) = slot.take() {
                old.try_union(map)?
            } else {
                map
            });
        }
        Ok(())
    }

    fn components(&self, ctx: &Context, weak: bool) -> IslResult<Vec<Vec<usize>>> {
        let n = self.nodes.len();
        let mut arcs = vec![vec![false; n]; n];
        for edge in &self.edges {
            ctx.check_tick()?;
            if weak || edge.has(VALIDITY | CONDITIONAL) {
                arcs[edge.sink][edge.source] = true;
                if weak {
                    arcs[edge.source][edge.sink] = true;
                }
            }
        }
        let mut components = crate::graph::try_sccs_by(0..n, |&a, &b| {
            ctx.check_tick()?;
            Ok::<_, IslError>(arcs[a][b])
        })?;
        for component in &mut components {
            ctx.check_tick()?;
            component.sort_unstable();
        }
        Ok(components)
    }

    fn subgraph(&self, ctx: &Context, component: &[usize]) -> IslResult<Self> {
        let mut positions = vec![None; self.nodes.len()];
        let mut nodes = Vec::with_capacity(component.len());
        for &i in component {
            ctx.check_tick()?;
            positions[i] = Some(nodes.len());
            nodes.push(self.nodes[i].clone());
        }
        let mut edges = Vec::new();
        for edge in &self.edges {
            ctx.check_tick()?;
            if let (Some(source), Some(sink)) = (positions[edge.source], positions[edge.sink]) {
                edges.push(Edge {
                    source,
                    sink,
                    ..edge.clone()
                });
            }
        }
        Ok(Self {
            nodes,
            edges,
            independent_rows: self.independent_rows,
        })
    }

    fn domain(&self, ctx: &Context, component: &[usize]) -> IslResult<UnionSet> {
        let parameters = self.nodes[0].space.as_space().clone().params();
        let mut domain = UnionSet::empty(parameters);
        for &i in component {
            ctx.check_tick()?;
            domain = domain.add_set(Set::universe(self.nodes[i].space.clone()));
        }
        Ok(domain)
    }

    fn restrict_edges(&mut self, ctx: &Context) -> IslResult<()> {
        let mut schedules = Vec::with_capacity(self.nodes.len());
        for node in &self.nodes {
            ctx.check_tick()?;
            schedules.push(Map::try_from_multi_aff(node.partial(0, node.rows.len())?)?);
        }
        let mut condition_source = UnionSet::empty(self.nodes[0].space.as_space().clone().params());
        let mut condition_sink = condition_source.clone();
        for edge in &mut self.edges {
            ctx.check_tick()?;
            let relation = schedules[edge.source]
                .clone()
                .try_apply_range(schedules[edge.sink].clone().reverse())?;
            if let Some(old) = edge.condition.take() {
                let equal = restrict_tagged(old.clone(), &relation)?;
                if !edge.local && !old.try_is_subset(&equal)? {
                    condition_source = condition_source.try_union(old.clone().try_domain()?)?;
                    condition_sink = condition_sink.try_union(old.try_range()?)?;
                }
                edge.condition = Some(equal);
            }
            if let Some(old) = edge.conditional.take() {
                edge.conditional = Some(restrict_tagged(old, &relation)?);
            }
            edge.map = edge.map.clone().try_intersect(relation)?;
        }
        let mut retained = Vec::with_capacity(self.edges.len());
        for mut edge in self.edges.drain(..) {
            ctx.check_tick()?;
            if edge.map.try_is_empty()? {
                continue;
            }
            if let Some(tags) = &edge.conditional
                && adjacent(tags, &condition_source, &condition_sink)?
            {
                edge.kinds |= VALIDITY;
            }
            edge.local = false;
            retained.push(edge);
        }
        self.edges = retained;
        Ok(())
    }
}

fn adjacent(map: &UnionMap, source: &UnionSet, sink: &UnionSet) -> IslResult<bool> {
    Ok(!map
        .clone()
        .try_intersect_domain(sink.clone())?
        .try_is_empty()?
        || !map
            .clone()
            .try_intersect_range(source.clone())?
            .try_is_empty()?)
}

fn restrict_tagged(tagged: UnionMap, relation: &Map) -> IslResult<UnionMap> {
    tagged
        .try_zip()?
        .try_intersect_domain(UnionSet::from_set(relation.clone().try_wrap()?))?
        .try_zip()
}

fn schedule_graph(ctx: &Context, graph: Graph) -> IslResult<Option<Rc<ScheduleTree>>> {
    ctx.check_tick()?;
    if graph.nodes.is_empty() {
        return Ok(None);
    }
    let weak = !ctx.schedule_serialize_sccs();
    let groups = graph.components(ctx, weak)?;
    if groups.len() > 1 {
        if weak && groups.len() == graph.nodes.len() && is_complete(ctx, &graph)? {
            return Ok(None);
        }
        return schedule_components(ctx, &graph, &groups, !weak);
    }
    schedule_connected(ctx, graph)
}

fn schedule_components(
    ctx: &Context,
    graph: &Graph,
    groups: &[Vec<usize>],
    sequence: bool,
) -> IslResult<Option<Rc<ScheduleTree>>> {
    let mut children = Vec::with_capacity(groups.len());
    for group in groups {
        ctx.check_tick()?;
        let filter = graph.domain(ctx, group)?;
        let child = schedule_connected(ctx, graph.subgraph(ctx, group)?)?;
        children.push(ScheduleTree::new(ScheduleTreeKind::Filter {
            filter,
            child,
        }));
    }
    let kind = if sequence {
        ScheduleTreeKind::Sequence(children)
    } else {
        ScheduleTreeKind::Set(children)
    };
    Ok(Some(ScheduleTree::new(kind)))
}

fn is_complete(ctx: &Context, graph: &Graph) -> IslResult<bool> {
    for node in &graph.nodes {
        ctx.check_tick()?;
        if node.independence()?.0 < node.n_variable() {
            return Ok(false);
        }
    }
    Ok(true)
}

fn component_order(
    ctx: &Context,
    n: usize,
    groups: &[Vec<usize>],
) -> IslResult<(Vec<usize>, Vec<usize>)> {
    let mut order = Vec::with_capacity(n);
    let mut component = vec![0; n];
    for (i, group) in groups.iter().enumerate() {
        ctx.check_tick()?;
        for &node in group {
            ctx.check_tick()?;
            component[node] = i;
            order.push(node);
        }
    }
    Ok((order, component))
}

fn max_rows(ctx: &Context, graph: &Graph) -> IslResult<usize> {
    let mut max = graph.independent_rows;
    for node in &graph.nodes {
        ctx.check_tick()?;
        max = max.max(graph.independent_rows + node.n_variable() - node.independence()?.0);
    }
    Ok(max)
}

struct BandProgress {
    flags: Vec<bool>,
    conflict: Option<usize>,
    max_rows: usize,
}

fn compute_band(
    ctx: &Context,
    graph: &mut Graph,
    order: &[usize],
    component: &[usize],
    max_rows: usize,
) -> IslResult<BandProgress> {
    let start = graph.nodes[0].rows.len();
    let has_coincidence = graph.edges.iter().any(|edge| edge.has(COINCIDENCE));
    let mut coincidence = has_coincidence;
    let mut flags = Vec::new();
    let mut conflict = None;
    let mut duals = vec![[None, None]; graph.edges.len()];
    while graph.independent_rows < max_rows {
        ctx.check_tick()?;
        let remaining = max_rows - graph.independent_rows;
        let (row, split) = lp::band_row(
            ctx,
            graph,
            order,
            component,
            remaining,
            coincidence,
            &mut duals,
        )?;
        conflict = split;
        if let Some(row) = row {
            push_row(ctx, graph, row)?;
            graph.independent_rows += 1;
            flags.push(!has_coincidence || coincidence);
            if violated_conditional(ctx, graph)? {
                graph.independent_rows -= flags.len();
                for node in &mut graph.nodes {
                    ctx.check_tick()?;
                    node.rows.truncate(start);
                }
                flags.clear();
                coincidence = has_coincidence;
            }
        } else if coincidence && (!ctx.schedule_outer_coincidence() || !flags.is_empty()) {
            coincidence = false;
        } else {
            break;
        }
    }
    Ok(BandProgress {
        flags,
        conflict,
        max_rows,
    })
}

fn schedule_connected(ctx: &Context, mut graph: Graph) -> IslResult<Option<Rc<ScheduleTree>>> {
    ctx.check_tick()?;
    let start = graph.nodes[0].rows.len();
    let groups = graph.components(ctx, false)?;
    let n = graph.nodes.len();
    let (order, component) = component_order(ctx, n, &groups)?;
    let max_rows = max_rows(ctx, &graph)?;
    let feautrier = ctx.schedule_algorithm() == ScheduleAlgorithm::Feautrier
        && graph
            .edges
            .iter()
            .any(|edge| edge.has(VALIDITY | CONDITIONAL));
    if !feautrier && groups.len() > 1 && !ctx.schedule_whole_component() {
        return clustering::schedule(ctx, graph, &groups, &component);
    }
    let progress = if feautrier {
        BandProgress {
            flags: Vec::new(),
            conflict: None,
            max_rows,
        }
    } else {
        compute_band(ctx, &mut graph, &order, &component, max_rows)?
    };
    finish_connected(ctx, graph, start, &groups, progress, feautrier)
}

fn finish_connected(
    ctx: &Context,
    mut graph: Graph,
    start: usize,
    groups: &[Vec<usize>],
    progress: BandProgress,
    feautrier: bool,
) -> IslResult<Option<Rc<ScheduleTree>>> {
    let BandProgress {
        flags,
        conflict,
        max_rows,
    } = progress;
    let n = graph.nodes.len();
    let (order, component) = component_order(ctx, n, groups)?;
    if let Some(split) = conflict
        && graph.independent_rows < max_rows
        && (flags.is_empty() || ctx.schedule_maximize_band_depth())
    {
        graph.independent_rows -= flags.len();
        for node in &mut graph.nodes {
            ctx.check_tick()?;
            node.rows.truncate(start);
        }
        let mut groups = vec![Vec::new(); 2];
        for (i, &scc) in component.iter().enumerate() {
            ctx.check_tick()?;
            groups[usize::from(scc > split)].push(i);
        }
        let mut children = Vec::new();
        for group in groups {
            ctx.check_tick()?;
            let filter = graph.domain(ctx, &group)?;
            let child = schedule_graph(ctx, graph.subgraph(ctx, &group)?)?;
            scc::append_sequence_branch(ctx, &mut children, filter, child)?;
        }
        return Ok(Some(ScheduleTree::new(ScheduleTreeKind::Sequence(
            children,
        ))));
    }
    if !flags.is_empty() {
        return finish_band(ctx, graph, start, &flags, true);
    }
    if !feautrier && graph.independent_rows >= max_rows {
        if n == 1 || graph.edges.is_empty() {
            return Ok(None);
        }
        if groups.len() == n {
            return schedule_components(ctx, &graph, groups, true);
        }
    } else if !feautrier && groups.len() > 1 {
        return schedule_components(ctx, &graph, groups, true);
    }
    let row = lp::carry_row(
        ctx,
        &graph,
        &order,
        !feautrier,
        !feautrier && ctx.schedule_outer_coincidence(),
    )?;
    let Some(row) = row else {
        if groups.len() > 1 {
            return schedule_components(ctx, &graph, groups, true);
        }
        return Err(IslError::Invalid("unable to carry dependences".into()));
    };
    if row_is_independent(ctx, &graph, &row, max_rows)? {
        graph.independent_rows += 1;
    } else if groups.len() > 1 {
        return schedule_components(ctx, &graph, groups, true);
    }
    let row = reduce_scaled(ctx, row)?;
    push_row(ctx, &mut graph, row)?;
    finish_band(ctx, graph, start, &[false], false)
}

fn reduce_scaled(ctx: &Context, mut row: Vec<Vec<Int>>) -> IslResult<Vec<Vec<Int>>> {
    if !ctx.schedule_split_scaled() || row.len() <= 1 {
        return Ok(row);
    }
    let mut gcd = Int::zero();
    for coefficients in &row {
        ctx.check_tick()?;
        for value in &coefficients[1..] {
            ctx.check_tick()?;
            gcd = gcd.gcd(value);
        }
    }
    if gcd > Int::one() {
        for coefficients in &mut row {
            ctx.check_tick()?;
            coefficients[0] = coefficients[0].div_floor(&gcd);
            for value in &mut coefficients[1..] {
                ctx.check_tick()?;
                *value = value.div_exact(&gcd);
            }
        }
    }
    Ok(row)
}

fn push_row(ctx: &Context, graph: &mut Graph, row: Vec<Vec<Int>>) -> IslResult<()> {
    for (node, coefficients) in graph.nodes.iter_mut().zip(row) {
        ctx.check_tick()?;
        node.rows.push(coefficients);
    }
    Ok(())
}

fn row_is_independent(
    ctx: &Context,
    graph: &Graph,
    row: &[Vec<Int>],
    max: usize,
) -> IslResult<bool> {
    let remaining = max.saturating_sub(graph.independent_rows);
    for (node, row) in graph.nodes.iter().zip(row) {
        ctx.check_tick()?;
        let (rank, indep) = node.independence()?;
        if rank < node.n_variable() && node.n_variable() - rank >= remaining {
            let mut nontrivial = false;
            for i in 0..indep.rows() {
                ctx.check_tick()?;
                if !crate::math::seq::inner_product(indep.row(i), &row[1 + node.n_parameter..])
                    .is_zero()
                {
                    nontrivial = true;
                    break;
                }
            }
            if !nontrivial {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

fn finish_band(
    ctx: &Context,
    mut graph: Graph,
    start: usize,
    coincident: &[bool],
    permutable: bool,
) -> IslResult<Option<Rc<ScheduleTree>>> {
    let mut partial = None::<MultiUnionPwAff>;
    for node in &graph.nodes {
        ctx.check_tick()?;
        let function = node.partial(start, start + coincident.len())?;
        let value =
            MultiUnionPwAff::try_from_multi_pw_aff(crate::MultiPwAff::from_multi_aff(function))?;
        partial = Some(if let Some(old) = partial {
            old.try_union_add(value)?
        } else {
            value
        });
    }
    let mut state = BandState::from_partial_schedule(partial.expect("nonempty graph"))?;
    state.coincident.copy_from_slice(coincident);
    state.permutable = permutable;
    graph.restrict_edges(ctx)?;
    let child = schedule_graph(ctx, graph)?;
    Ok(Some(ScheduleTree::new(ScheduleTreeKind::Band {
        state,
        child,
    })))
}

fn violated_conditional(ctx: &Context, graph: &mut Graph) -> IslResult<bool> {
    let params = graph.nodes[0].space.as_space().clone().params();
    let mut sources = UnionSet::empty(params.clone());
    let mut sinks = UnionSet::empty(params);
    for edge in &graph.edges {
        ctx.check_tick()?;
        let Some(tags) = &edge.conditional else {
            continue;
        };
        let src = &graph.nodes[edge.source];
        let dst = &graph.nodes[edge.sink];
        let stm = Map::try_from_multi_aff(src.partial(src.rows.len() - 1, src.rows.len())?)?;
        let dtm = Map::try_from_multi_aff(dst.partial(dst.rows.len() - 1, dst.rows.len())?)?;
        let distances = edge
            .map
            .clone()
            .try_apply_domain(stm)?
            .try_apply_range(dtm)?
            .try_deltas()?;
        let local = LocalSpace::from(distances.space().clone());
        let witness = BasicSet::from_constraints(
            local.clone(),
            vec![crate::Constraint::inequality(
                local,
                ctx.int_vec(
                    [-1].into_iter()
                        .chain(std::iter::repeat_n(0, distances.space().n_param()))
                        .chain([-1]),
                ),
            )],
        );
        if !distances
            .try_intersect(Set::from_basic_set(witness))?
            .try_is_empty()?
        {
            sources = sources
                .try_union(tags.clone().try_domain()?)?
                .try_coalesce()?;
            sinks = sinks.try_union(tags.clone().try_range()?)?.try_coalesce()?;
        }
    }
    if sources.plain_is_empty() && sinks.plain_is_empty() {
        return Ok(false);
    }
    let mut retry = false;
    for edge in &mut graph.edges {
        ctx.check_tick()?;
        let Some(tags) = &edge.condition else {
            continue;
        };
        if edge.local || !adjacent(tags, &sources, &sinks)? {
            continue;
        }
        edge.local = true;
        let src = &graph.nodes[edge.source];
        let dst = &graph.nodes[edge.sink];
        let stm = Map::try_from_multi_aff(src.partial(0, src.rows.len())?)?;
        let dtm = Map::try_from_multi_aff(dst.partial(0, dst.rows.len())?)?;
        let same = stm.try_apply_range(dtm.reverse())?;
        retry |= !tags.try_is_subset(&restrict_tagged(tags.clone(), &same)?)?;
    }
    Ok(retry)
}

fn set_space(space: Space) -> SetSpace {
    SetSpace::try_from_space(space).expect("set-shaped space")
}
