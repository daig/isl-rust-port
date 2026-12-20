// Based on isl_scheduler_clustering.c, copyright 2015 Sven Verdoolaege, MIT license.
use super::{
    BandProgress, CONDITIONAL, Graph, PROXIMITY, Statement, VALIDITY, compute_band,
    finish_connected, max_rows, scc, set_space,
};
use crate::int::Int;
use crate::{
    Context, IslError, IslResult, Map, MapDim, ScheduleConstraints, ScheduleConstraintsData, Set,
    SetDim, SpaceDim, SpaceTuple, UnionMap, UnionSet,
};

struct ClusterBand {
    graph: Graph,
    progress: BandProgress,
}

impl ClusterBand {
    fn unusable(&self) -> bool {
        self.progress.flags.is_empty() && self.graph.independent_rows < self.progress.max_rows
    }

    fn coincident(&self) -> usize {
        self.progress.flags.iter().take_while(|&&flag| flag).count()
    }

    fn slack(&self, ctx: &Context) -> IslResult<usize> {
        let mut slack = 0;
        for node in &self.graph.nodes {
            ctx.check_tick()?;
            slack = slack.max(node.n_variable() - node.independence()?.0);
        }
        Ok(slack)
    }
}

#[derive(Clone, Default)]
struct Weight {
    value: isize,
    no_merge: bool,
}

struct Clustering<'a> {
    ctx: &'a Context,
    graph: Graph,
    bands: Vec<ClusterBand>,
    component: &'a [usize],
    members: &'a [Vec<usize>],
    representative: Vec<usize>,
    weights: Vec<Weight>,
    max_weight: isize,
    arcs: Vec<Vec<bool>>,
    start: usize,
}

pub(super) fn schedule(
    ctx: &Context,
    graph: Graph,
    groups: &[Vec<usize>],
    component: &[usize],
) -> IslResult<scc::Subtree> {
    let start = graph.nodes[0].rows.len();
    let mut bands = Vec::with_capacity(groups.len());
    for group in groups {
        ctx.check_tick()?;
        let mut subgraph = graph.subgraph(ctx, group)?;
        let n = subgraph.nodes.len();
        let max = max_rows(ctx, &subgraph)?;
        let order: Vec<_> = (0..n).collect();
        let progress = compute_band(ctx, &mut subgraph, &order, &vec![0; n], max)?;
        bands.push(ClusterBand {
            graph: subgraph,
            progress,
        });
    }
    let n = graph.nodes.len();
    let mut arcs = vec![vec![false; n]; n];
    for edge in &graph.edges {
        ctx.check_tick()?;
        arcs[edge.sink][edge.source] |= edge.has(VALIDITY | CONDITIONAL);
    }
    let mut clustering = Clustering {
        ctx,
        component,
        members: groups,
        representative: (0..groups.len()).collect(),
        weights: vec![Weight::default(); graph.edges.len()],
        max_weight: 0,
        graph,
        bands,
        arcs,
        start,
    };
    clustering.compute_weights()?;
    while let Some(edge) = clustering.best_proximity()? {
        ctx.check_tick()?;
        clustering.try_merge_along(edge)?;
    }
    clustering.finish()
}

impl Clustering<'_> {
    fn edge_components(&self, i: usize) -> (usize, usize) {
        let edge = &self.graph.edges[i];
        (self.component[edge.source], self.component[edge.sink])
    }

    fn compute_weights(&mut self) -> IslResult<()> {
        for (i, edge) in self.graph.edges.iter().enumerate() {
            self.ctx.check_tick()?;
            let (a, b) = self.edge_components(i);
            if a == b
                || !edge.has(PROXIMITY)
                || self.bands[a].unusable()
                || self.bands[b].unusable()
            {
                continue;
            }
            let source = &self.graph.nodes[edge.source];
            let sink = &self.graph.nodes[edge.sink];
            let hull = edge.compressed(&self.graph.nodes)?.try_affine_hull()?;
            let mut hull = Map::from_basic_map(hull);
            let (src_rank, src_basis) = source.basis()?;
            let (dst_rank, dst_basis) = sink.basis()?;
            if src_rank > 0 {
                hull = hull.try_preimage_domain_multi_aff(source.basis_map(&src_basis)?)?;
            }
            if dst_rank > 0 {
                hull = hull.try_preimage_range_multi_aff(sink.basis_map(&dst_basis)?)?;
            }
            let hull = hull
                .try_project_out(MapDim::In, 0, src_rank)?
                .try_project_out(MapDim::Out, 0, dst_rank)?
                .try_remove_divs()?
                .try_affine_hull()?;
            let core = hull.into_core();
            let data = core.data();
            let layout = data.layout();
            let input = 1 + layout.parameters;
            let output = input + layout.inputs;
            let mut weight = 0;
            for row in 0..data.eq.rows() {
                self.ctx.check_tick()?;
                let row = data.eq.row(row);
                if row[input..output].iter().any(|value| !value.is_zero())
                    && row[output..output + layout.outputs]
                        .iter()
                        .any(|value| !value.is_zero())
                {
                    weight += 1;
                }
            }
            self.weights[i].value = weight;
            self.max_weight = self.max_weight.max(weight);
        }
        Ok(())
    }

    fn best_proximity(&self) -> IslResult<Option<usize>> {
        let mut best = None;
        let mut best_score = None;
        for (i, edge) in self.graph.edges.iter().enumerate() {
            self.ctx.check_tick()?;
            let weight = &self.weights[i];
            let (a, b) = self.edge_components(i);
            let (ra, rb) = (self.representative[a], self.representative[b]);
            if ra == rb
                || !edge.has(PROXIMITY)
                || weight.no_merge
                || self.bands[a].unusable()
                || self.bands[b].unusable()
            {
                continue;
            }
            let score = (weight.value, signed_index(ra)? - signed_index(rb)?);
            if best_score.is_none_or(|old| score > old) {
                best_score = Some(score);
                best = Some(i);
            }
        }
        Ok(best)
    }

    fn try_merge_along(&mut self, index: usize) -> IslResult<()> {
        let edge = &self.graph.edges[index];
        let n = self.graph.nodes.len();
        let groups = crate::graph::try_component_sccs_by(0..n, edge.sink, |&i, &j| {
            self.ctx.check_tick()?;
            let paired =
                (i == edge.source && j == edge.sink) || (i == edge.sink && j == edge.source);
            Ok::<_, IslError>(paired || self.same_cluster(i, j) || self.arcs[i][j])
        })?;
        let mut selected = vec![false; self.bands.len()];
        for &node in groups.last().expect("component of merge edge") {
            self.ctx.check_tick()?;
            selected[self.component[node]] = true;
        }
        let before = self.weights[index].value;
        for i in 0..self.graph.edges.len() {
            self.ctx.check_tick()?;
            let (a, b) = self.edge_components(i);
            if !selected[a] || !selected[b] {
                continue;
            }
            if self.weights[i].no_merge {
                self.weights[index].no_merge = true;
                return Ok(());
            }
            if before >= 0 && self.weights[i].value < 0 {
                self.weights[index].value -= self.max_weight + 1;
                return Ok(());
            }
        }
        if !self.try_merge(&selected)? && self.weights[index].value == before {
            self.weights[index].no_merge = true;
        }
        Ok(())
    }

    fn same_cluster(&self, a: usize, b: usize) -> bool {
        self.representative[self.component[a]] == self.representative[self.component[b]]
    }

    fn try_merge(&mut self, selected: &[bool]) -> IslResult<bool> {
        let ctx = self.ctx;
        let mut merge = self.merge_graph(selected)?;
        let n = merge.nodes.len();
        let maximum = max_rows(ctx, &merge)?;
        let limit = self.slack_limit(selected, maximum)?;
        if limit == 0 {
            return Ok(false);
        }
        let order: Vec<_> = (0..n).collect();
        // The selected clusters are strongly connected when the candidate edge
        // is treated as bidirectional. They share a single scheduling band.
        let progress = compute_band(ctx, &mut merge, &order, &vec![0; n], limit)?;
        let width = progress.flags.len();
        if width == 0 || ctx.schedule_maximize_band_depth() && width < limit {
            return Ok(false);
        }
        if ctx.schedule_maximize_coincidence() {
            let coincident = progress.flags.iter().take_while(|&&f| f).count();
            for (i, &selected) in selected.iter().enumerate() {
                ctx.check_tick()?;
                if selected && self.bands[i].coincident() > coincident {
                    return Ok(false);
                }
            }
        }
        let transformations = self.transformations(selected, &merge, width)?;
        if !self.optimizes_proximity(selected, &transformations, width)? {
            return Ok(false);
        }
        let representative = selected
            .iter()
            .position(|&flag| flag)
            .expect("selected cluster");
        for (i, &selected) in selected.iter().enumerate() {
            ctx.check_tick()?;
            if !selected {
                continue;
            }
            let band = &mut self.bands[i];
            let transform = cluster_node(&merge, self.representative[i])?;
            for node in &mut band.graph.nodes {
                ctx.check_tick()?;
                apply_transformation(ctx, node, transform, self.start)?;
            }
            band.graph.independent_rows =
                band.graph.independent_rows - band.progress.flags.len() + width;
            band.progress.flags.clone_from(&progress.flags);
            self.representative[i] = representative;
        }
        Ok(true)
    }

    fn slack_limit(&self, selected: &[bool], maximum: usize) -> IslResult<usize> {
        let mut slack = 0;
        for (i, &selected) in selected.iter().enumerate() {
            self.ctx.check_tick()?;
            if selected && self.bands[i].progress.flags.len() == maximum {
                slack = slack.max(self.bands[i].slack(self.ctx)?);
            }
        }
        let mut limit = maximum;
        for (i, &selected) in selected.iter().enumerate() {
            self.ctx.check_tick()?;
            let band = &self.bands[i];
            if selected && band.progress.flags.len() < limit && band.slack(self.ctx)? > slack {
                limit = band.progress.flags.len();
            }
        }
        if self.ctx.schedule_maximize_band_depth() && limit < maximum {
            return Ok(0);
        }
        Ok(limit)
    }

    fn merge_graph(&self, selected: &[bool]) -> IslResult<Graph> {
        let ctx = self.ctx;
        let params = self.graph.nodes[0].space.as_space().clone().params();
        let mut domain = UnionSet::empty(params.clone());
        let mut mapping = UnionMap::empty(params.clone());
        for (i, &selected) in selected.iter().enumerate() {
            ctx.check_tick()?;
            if !selected {
                continue;
            }
            let band = &self.bands[i];
            let id = ctx.id(cluster_name(self.representative[i]));
            let width = band.progress.flags.len();
            if self.representative[i] == i {
                let space = crate::SetSpace::set_from_params(params.clone())
                    .into_space()
                    .insert_dims(SpaceDim::Set, 0, width)
                    .set_tuple_id(SpaceTuple::Set, id.clone());
                domain = domain.add_set(Set::universe(set_space(space)));
            }
            for node in &band.graph.nodes {
                ctx.check_tick()?;
                let partial = node
                    .partial(self.start, self.start + width)?
                    .set_tuple_id(SpaceTuple::Out, id.clone());
                mapping = mapping.add_map(Map::try_from_multi_aff(partial)?);
            }
        }
        let mut data = ScheduleConstraintsData::on_domain(order_cluster_domain(&domain)?);
        for (i, edge) in self.graph.edges.iter().enumerate() {
            ctx.check_tick()?;
            let (a, b) = self.edge_components(i);
            if !selected[a] || !selected[b] {
                continue;
            }
            let transformed = UnionMap::from_map(edge.map.clone())
                .try_apply_domain(mapping.clone())?
                .try_apply_range(mapping.clone())?;
            for (flag, relation) in [
                (VALIDITY, &mut data.validity),
                (super::COINCIDENCE, &mut data.coincidence),
                (PROXIMITY, &mut data.proximity),
            ] {
                ctx.check_tick()?;
                if edge.has(flag) {
                    *relation = relation.clone().try_union(transformed.clone())?;
                }
            }
            for (tags, relation) in [
                (&edge.condition, &mut data.condition),
                (&edge.conditional, &mut data.conditional_validity),
            ] {
                ctx.check_tick()?;
                if let Some(tags) = tags {
                    let left = mapping
                        .clone()
                        .try_intersect_domain(self.graph.domain(ctx, &[edge.source])?)?;
                    let right = mapping
                        .clone()
                        .try_intersect_domain(self.graph.domain(ctx, &[edge.sink])?)?;
                    let transformed = tags
                        .clone()
                        .try_zip()?
                        .try_apply_domain(left.try_product(right)?)?
                        .try_zip()?;
                    *relation = relation.clone().try_union(transformed)?;
                }
            }
        }
        Graph::new(&ScheduleConstraints::new(data))
    }

    fn transformations(
        &self,
        selected: &[bool],
        merge: &Graph,
        width: usize,
    ) -> IslResult<Vec<Option<Map>>> {
        let ctx = self.ctx;
        let mut maps = vec![None; self.graph.nodes.len()];
        for (i, &selected) in selected.iter().enumerate() {
            ctx.check_tick()?;
            if !selected {
                continue;
            }
            let cluster = self.representative[i];
            let transform = cluster_node(merge, cluster)?.partial(0, width)?;
            let band = &self.bands[i];
            for (&index, source) in self.members[i].iter().zip(&band.graph.nodes) {
                ctx.check_tick()?;
                let partial = source
                    .partial(self.start, self.start + band.progress.flags.len())?
                    .set_tuple_id(SpaceTuple::Out, ctx.id(cluster_name(cluster)));
                maps[index] = Some(Map::try_from_multi_aff(
                    transform.clone().try_pullback_multi_aff(partial)?,
                )?);
            }
        }
        Ok(maps)
    }

    fn optimizes_proximity(
        &mut self,
        selected: &[bool],
        transformations: &[Option<Map>],
        width: usize,
    ) -> IslResult<bool> {
        for (i, edge) in self.graph.edges.iter().enumerate() {
            self.ctx.check_tick()?;
            let (a, b) = self.edge_components(i);
            if !edge.has(PROXIMITY)
                || !selected[a]
                || !selected[b]
                || self.same_cluster(edge.source, edge.sink)
            {
                continue;
            }
            let src = transformations[edge.source]
                .clone()
                .expect("selected source");
            let dst = transformations[edge.sink].clone().expect("selected sink");
            let map = edge
                .map
                .clone()
                .try_apply_domain(src)?
                .try_apply_range(dst)?;
            let delta = map.clone().try_deltas()?;
            let weight = &mut self.weights[i].value;
            let postponed = *weight < 0;
            let expected = if postponed {
                *weight + self.max_weight + 1
            } else {
                *weight
            };
            let mut slack = signed_index(width)? - expected;
            let mut bounded = true;
            let mut acceptable = true;
            for pos in 0..width {
                self.ctx.check_tick()?;
                if delta
                    .clone()
                    .try_lower_bound_val(SetDim::Set, pos, 3)?
                    .try_is_empty()?
                    && delta
                        .clone()
                        .try_upper_bound_val(SetDim::Set, pos, -3)?
                        .try_is_empty()?
                {
                    continue;
                }
                bounded = false;
                slack -= 1;
                if slack < 0 || !singular(&map, width, pos)? {
                    acceptable = false;
                    break;
                }
            }
            if bounded || postponed && acceptable {
                return Ok(true);
            }
            if acceptable && !postponed {
                *weight -= self.max_weight + 1;
            }
        }
        Ok(false)
    }

    fn finish(self) -> IslResult<scc::Subtree> {
        let ctx = self.ctx;
        let groups = crate::graph::try_sccs_by(0..self.graph.nodes.len(), |&i, &j| {
            ctx.check_tick()?;
            Ok::<_, IslError>(self.same_cluster(i, j) || self.arcs[i][j])
        })?;
        let mut groups = groups;
        let mut clusters = Vec::with_capacity(groups.len());
        for group in &mut groups {
            ctx.check_tick()?;
            group.sort_unstable();
            let mut graph = self.graph.subgraph(ctx, group)?;
            let component = self.component[group[0]];
            let representative = self.representative[component];
            let band = &self.bands[representative];
            let mut max_rows = band.progress.max_rows;
            for (node, &original) in graph.nodes.iter_mut().zip(group.iter()) {
                ctx.check_tick()?;
                let scc = self.component[original];
                let index = self.members[scc]
                    .binary_search(&original)
                    .expect("SCC member");
                node.rows
                    .clone_from(&self.bands[scc].graph.nodes[index].rows);
                max_rows = max_rows.max(self.bands[scc].progress.max_rows);
            }
            graph.independent_rows = band.graph.independent_rows;
            clusters.push(Some((
                graph,
                BandProgress {
                    flags: band.progress.flags.clone(),
                    conflict: None,
                    max_rows,
                },
            )));
        }
        scc::decompose(ctx, &self.graph, &groups, |index| {
            let (graph, progress) = clusters[index].take().expect("cluster visited once");
            let groups = graph.components(ctx, false)?;
            finish_connected(ctx, graph, self.start, &groups, progress, false)
        })
    }
}

fn apply_transformation(
    ctx: &Context,
    node: &mut Statement,
    transform: &Statement,
    start: usize,
) -> IslResult<()> {
    let n = node.n_parameter;
    let width = node.rows.len() - start;
    let mut rows = Vec::with_capacity(transform.rows.len());
    for coefficients in &transform.rows {
        ctx.check_tick()?;
        let mut row = vec![Int::zero(); 1 + n + node.n_variable()];
        row[..=n].clone_from_slice(&coefficients[..=n]);
        for j in 0..width {
            ctx.check_tick()?;
            let factor = &coefficients[1 + n + j];
            for (value, basis) in row.iter_mut().zip(&node.rows[start + j]) {
                ctx.check_tick()?;
                *value += &(factor * basis);
            }
        }
        rows.push(row);
    }
    node.rows.splice(start.., rows);
    Ok(())
}

fn cluster_name(i: usize) -> String {
    format!("cluster_{i}")
}

fn cluster_node(graph: &Graph, i: usize) -> IslResult<&Statement> {
    let name = cluster_name(i);
    for node in &graph.nodes {
        node.space.ctx().check_tick()?;
        if node.space.as_space().tuple_name(SpaceTuple::Set) == Some(&name) {
            return Ok(node);
        }
    }
    Err(IslError::Internal("missing cluster in merge graph".into()))
}

fn singular(map: &Map, width: usize, pos: usize) -> IslResult<bool> {
    for set in [map.clone().try_domain()?, map.clone().try_range()?] {
        map.ctx().check_tick()?;
        let coordinate = set
            .try_project_out(SetDim::Set, pos + 1, width - pos - 1)?
            .try_project_out(SetDim::Set, 0, pos)?;
        if Map::from_range(coordinate).try_is_single_valued()? {
            return Ok(true);
        }
    }
    Ok(false)
}

// The synthetic union in isl starts as a parameter-free empty union.
// Introducing its first named parameters rebuilds the initially empty hash
// table at minimum capacity. Bucket traversal determines the order of the
// nontriviality regions and hence the sign of a tied schedule row.
fn order_cluster_domain(domain: &UnionSet) -> IslResult<UnionSet> {
    let ctx = domain.ctx().clone();
    let mut table = vec![
        None;
        if domain.parameter_space().n_param() == 0 {
            32
        } else {
            4
        }
    ];
    for (len, set) in domain.entries().enumerate() {
        ctx.check_tick()?;
        if 4 * len == 3 * table.len() {
            let mut larger = vec![None; table.len() * 2];
            for item in table.into_iter().flatten() {
                place_cluster(&ctx, &mut larger, item)?;
            }
            table = larger;
        }
        let space = set.space();
        let hash = |h: u32, byte: u8| h.wrapping_mul(16_777_619) ^ u32::from(byte);
        let name = space.tuple_name(SpaceTuple::Set).expect("named cluster");
        let id = name.bytes().fold(2_166_136_261, hash);
        let width = space.dim(SpaceDim::Set).expect("cluster coordinates") % 256;
        let bytes = [0, u8::try_from(width).expect("byte"), 0, 0, 0, 0];
        let key = bytes
            .into_iter()
            .chain(id.to_le_bytes())
            .fold(2_166_136_261, hash);
        place_cluster(&ctx, &mut table, (key, set))?;
    }
    let mut ordered = UnionSet::empty(domain.parameter_space().clone());
    for (_, set) in table.into_iter().flatten() {
        ctx.check_tick()?;
        ordered = ordered.add_set(set);
    }
    Ok(ordered)
}

fn place_cluster(
    ctx: &Context,
    table: &mut [Option<(u32, Set)>],
    item: (u32, Set),
) -> IslResult<()> {
    let mask = table.len() - 1;
    let bits = table.len().trailing_zeros();
    let mut i = ((item.0 ^ (item.0 >> bits)) as usize) & mask;
    while table[i].is_some() {
        ctx.check_tick()?;
        i = (i + 1) & mask;
    }
    table[i] = Some(item);
    Ok(())
}

fn signed_index(index: usize) -> IslResult<isize> {
    isize::try_from(index).map_err(|_| IslError::Invalid("schedule graph is too large".into()))
}
