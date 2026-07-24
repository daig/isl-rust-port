use crate::graph::sccs_by;
use crate::native_relation::RelationData;
use crate::relation::{MapCore, SetCore, TupleShape, map_space};
use rug::{Integer, Rational};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct SchedulerError {
    message: String,
}

impl SchedulerError {
    fn new(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
        }
    }

    pub(crate) fn message(&self) -> &str {
        &self.message
    }
}

impl fmt::Display for SchedulerError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&self.message)
    }
}

impl std::error::Error for SchedulerError {}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ScheduleOptions {
    pub(crate) whole_component: bool,
    pub(crate) maximize_coincidence: bool,
    pub(crate) outer_coincidence: bool,
    pub(crate) max_coefficient: Option<Integer>,
    pub(crate) max_constant: Option<Integer>,
}

impl Default for ScheduleOptions {
    fn default() -> Self {
        Self {
            whole_component: true,
            maximize_coincidence: false,
            outer_coincidence: false,
            max_coefficient: None,
            max_constant: None,
        }
    }
}

pub(crate) struct ScheduleProblem<'a> {
    pub(crate) domain: &'a [SetCore],
    pub(crate) context: Option<&'a RelationData>,
    pub(crate) validity: &'a [MapCore],
    pub(crate) coincidence: &'a [MapCore],
    pub(crate) proximity: &'a [MapCore],
    pub(crate) condition: &'a [MapCore],
    pub(crate) conditional_validity: &'a [MapCore],
    pub(crate) options: ScheduleOptions,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct AffineRow {
    pub(crate) constant: Integer,
    pub(crate) parameters: Vec<Integer>,
    pub(crate) variables: Vec<Integer>,
}

impl AffineRow {
    fn zero(parameter_count: usize, variable_count: usize) -> Self {
        Self {
            constant: Integer::from(0),
            parameters: vec![Integer::from(0); parameter_count],
            variables: vec![Integer::from(0); variable_count],
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) struct TupleSchedule {
    pub(crate) tuple: TupleShape,
    pub(crate) parameters: Vec<String>,
    pub(crate) domain: RelationData,
    pub(crate) rows: Vec<AffineRow>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum PlanTree {
    Band {
        members: Vec<usize>,
        permutable: bool,
        coincident: Vec<bool>,
        child: Box<PlanTree>,
    },
    Sequence(Vec<PlanTree>),
    Set(Vec<PlanTree>),
    Filter {
        tuples: Vec<usize>,
        child: Box<PlanTree>,
    },
    Leaf,
}

#[derive(Clone, Debug)]
pub(crate) struct SchedulePlan {
    pub(crate) tuples: Vec<TupleSchedule>,
    pub(crate) tree: PlanTree,
}

impl SchedulePlan {
    pub(crate) fn map_cores(&self) -> Vec<MapCore> {
        self.tuples
            .iter()
            .map(|tuple| {
                let range = TupleShape::Flat {
                    name: None,
                    arity: tuple.rows.len(),
                };
                let space = map_space(
                    tuple.domain.space().ctx(),
                    &tuple.parameters,
                    &tuple.tuple,
                    &range,
                );
                let visible_map =
                    (0..tuple.parameters.len() + tuple.tuple.arity()).collect::<Vec<_>>();
                let mut relation = tuple
                    .domain
                    .clone()
                    .remap_visible(space.clone(), &visible_map);
                for (position, row) in tuple.rows.iter().enumerate() {
                    let mut equality = vec![Integer::from(0); 1 + space.total_dim()];
                    equality[0] = -row.constant.clone();
                    for (index, coefficient) in row.parameters.iter().enumerate() {
                        equality[1 + index] = -coefficient.clone();
                    }
                    for (index, coefficient) in row.variables.iter().enumerate() {
                        equality[1 + tuple.parameters.len() + index] = -coefficient.clone();
                    }
                    equality[1 + tuple.parameters.len() + tuple.tuple.arity() + position] =
                        Integer::from(1);
                    relation = relation.add_equality(equality);
                }
                MapCore {
                    params: tuple.parameters.clone(),
                    domain: tuple.tuple.clone(),
                    range,
                    relation,
                }
            })
            .collect()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum EdgeKind {
    Validity,
    Coincidence,
    Proximity,
    Condition,
    ConditionalValidity,
}

#[derive(Clone)]
struct Edge {
    src: usize,
    dst: usize,
    relation: RelationData,
    kind: EdgeKind,
}

#[derive(Clone)]
struct Candidate {
    rows: Vec<AffineRow>,
    generation: usize,
}

#[derive(Clone)]
struct ChosenRow {
    rows: Vec<AffineRow>,
    coincident: bool,
}

struct Engine {
    tuples: Vec<TupleSchedule>,
    edges: Vec<Edge>,
    options: ScheduleOptions,
}

pub(crate) fn build_plan(problem: ScheduleProblem<'_>) -> Result<SchedulePlan, SchedulerError> {
    validate_options(&problem.options)?;
    let mut engine = Engine::new(problem)?;
    if engine.tuples.is_empty() {
        return Ok(SchedulePlan {
            tuples: Vec::new(),
            tree: PlanTree::Leaf,
        });
    }

    let components = weak_components(engine.tuples.len(), &engine.edges);
    let mut branches = Vec::with_capacity(components.len());
    for component in components {
        branches.push(engine.schedule_component(&component)?);
    }
    let tree = match branches.len() {
        0 => PlanTree::Leaf,
        1 => branches.pop().unwrap(),
        _ => PlanTree::Set(branches),
    };
    Ok(SchedulePlan {
        tuples: engine.tuples,
        tree,
    })
}

fn validate_options(options: &ScheduleOptions) -> Result<(), SchedulerError> {
    if options
        .max_coefficient
        .as_ref()
        .is_some_and(|value| value < &0)
    {
        return Err(SchedulerError::new(
            "maximum schedule coefficient must be nonnegative",
        ));
    }
    if options
        .max_constant
        .as_ref()
        .is_some_and(|value| value < &0)
    {
        return Err(SchedulerError::new(
            "maximum schedule constant must be nonnegative",
        ));
    }
    Ok(())
}

impl Engine {
    fn new(problem: ScheduleProblem<'_>) -> Result<Self, SchedulerError> {
        let mut tuples = Vec::with_capacity(problem.domain.len());
        for set in problem.domain {
            if !matches!(set.tuple, TupleShape::Flat { .. }) {
                return Err(SchedulerError::new(
                    "nested domain tuples are not supported by the affine scheduler",
                ));
            }
            if tuples
                .iter()
                .any(|tuple: &TupleSchedule| tuple.tuple == set.tuple)
            {
                return Err(SchedulerError::new(format!(
                    "duplicate schedule domain tuple {:?}",
                    set.tuple
                )));
            }
            tuples.push(TupleSchedule {
                tuple: set.tuple.clone(),
                parameters: set.params.clone(),
                domain: set.relation.clone(),
                rows: Vec::new(),
            });
        }

        let mut edges = Vec::new();
        for (kind, maps) in [
            (EdgeKind::Validity, problem.validity),
            (EdgeKind::Coincidence, problem.coincidence),
            (EdgeKind::Proximity, problem.proximity),
            (EdgeKind::Condition, problem.condition),
            (EdgeKind::ConditionalValidity, problem.conditional_validity),
        ] {
            for map in maps {
                let src = tuples
                    .iter()
                    .position(|tuple| tuple.tuple == map.domain)
                    .ok_or_else(|| {
                        SchedulerError::new("dependence source is outside the schedule domain")
                    })?;
                let dst = tuples
                    .iter()
                    .position(|tuple| tuple.tuple == map.range)
                    .ok_or_else(|| {
                        SchedulerError::new("dependence destination is outside the schedule domain")
                    })?;
                if tuples[src].parameters != map.params || tuples[dst].parameters != map.params {
                    return Err(SchedulerError::new(
                        "schedule domain and dependence parameters do not match",
                    ));
                }
                let relation =
                    edge_relation(&tuples[src], &tuples[dst], &map.relation, problem.context);
                if !relation.is_empty() {
                    edges.push(Edge {
                        src,
                        dst,
                        relation,
                        kind,
                    });
                }
            }
        }

        Ok(Self {
            tuples,
            edges,
            options: problem.options,
        })
    }

    fn schedule_component(&mut self, nodes: &[usize]) -> Result<PlanTree, SchedulerError> {
        let components = ordered_strong_components(nodes, &self.edges);
        if !self.options.whole_component && components.len() > 1 {
            self.schedule_separate_components(&components)
        } else {
            self.schedule_band(nodes)
        }
    }

    fn schedule_separate_components(
        &mut self,
        components: &[Vec<usize>],
    ) -> Result<PlanTree, SchedulerError> {
        let order_index = self.append_empty_row();
        for (rank, component) in components.iter().enumerate() {
            let rank = Integer::from(rank);
            for &node in component {
                self.tuples[node].rows[order_index].constant = rank.clone();
            }
        }
        if let Some(max) = &self.options.max_constant {
            let largest = Integer::from(components.len().saturating_sub(1));
            if &largest > max {
                return Err(SchedulerError::new(
                    "maximum constant term cannot represent the component sequence",
                ));
            }
        }

        let mut branches = Vec::with_capacity(components.len());
        for component in components {
            branches.push(self.schedule_band(component)?);
        }
        Ok(PlanTree::Sequence(branches))
    }

    fn schedule_band(&mut self, nodes: &[usize]) -> Result<PlanTree, SchedulerError> {
        let chosen = self.synthesize_rows(nodes)?;
        let mut members = Vec::with_capacity(chosen.len());
        let mut coincident = Vec::with_capacity(chosen.len());
        for row in chosen {
            let position = self.append_rows(row.rows);
            members.push(position);
            coincident.push(row.coincident);
        }
        let child = PlanTree::Leaf;
        let band = if members.is_empty() {
            child
        } else {
            PlanTree::Band {
                members,
                permutable: true,
                coincident,
                child: Box::new(child),
            }
        };
        if nodes.len() == self.tuples.len() && nodes.iter().copied().eq(0..self.tuples.len()) {
            Ok(band)
        } else {
            Ok(PlanTree::Filter {
                tuples: nodes.to_vec(),
                child: Box::new(band),
            })
        }
    }

    fn append_empty_row(&mut self) -> usize {
        let position = self.tuples.first().map_or(0, |tuple| tuple.rows.len());
        for tuple in &mut self.tuples {
            tuple
                .rows
                .push(AffineRow::zero(tuple.parameters.len(), tuple.tuple.arity()));
        }
        position
    }

    fn append_rows(&mut self, rows: Vec<AffineRow>) -> usize {
        let position = self.tuples.first().map_or(0, |tuple| tuple.rows.len());
        for (node, tuple) in self.tuples.iter_mut().enumerate() {
            tuple.rows.push(
                rows.get(node).cloned().unwrap_or_else(|| {
                    AffineRow::zero(tuple.parameters.len(), tuple.tuple.arity())
                }),
            );
        }
        position
    }

    fn synthesize_rows(&self, nodes: &[usize]) -> Result<Vec<ChosenRow>, SchedulerError> {
        if self
            .options
            .max_coefficient
            .as_ref()
            .is_some_and(|value| value == &0)
            && nodes
                .iter()
                .any(|&node| self.tuples[node].tuple.arity() != 0)
        {
            return Err(SchedulerError::new(
                "maximum coefficient zero prevents a full-dimensional affine schedule",
            ));
        }

        let node_set = nodes.iter().copied().collect::<BTreeSet<_>>();
        let validity = self
            .edges
            .iter()
            .filter(|edge| {
                edge.kind == EdgeKind::Validity
                    && node_set.contains(&edge.src)
                    && node_set.contains(&edge.dst)
            })
            .cloned()
            .collect::<Vec<_>>();
        let mut active = validity.clone();
        let conditional = self
            .edges
            .iter()
            .filter(|edge| {
                edge.kind == EdgeKind::ConditionalValidity
                    && node_set.contains(&edge.src)
                    && node_set.contains(&edge.dst)
            })
            .cloned()
            .collect::<Vec<_>>();
        let mut previous = vec![Vec::<Vec<Integer>>::new(); self.tuples.len()];
        let mut chosen = Vec::new();
        let target_rank = nodes
            .iter()
            .map(|&node| self.tuples[node].tuple.arity())
            .sum::<usize>();
        let mut current_rank = 0usize;
        let max_rows = target_rank + nodes.len() + active.len() + 1;
        let domains_are_bounded = nodes.iter().all(|&node| {
            (0..self.tuples[node].tuple.arity()).all(|position| {
                self.tuples[node]
                    .domain
                    .coordinate_is_bounded(self.tuples[node].parameters.len() + position)
            })
        });

        while current_rank < target_rank && chosen.len() < max_rows {
            let candidates = self.candidates(nodes, &active)?;
            let force_outer = chosen.is_empty() && self.options.outer_coincidence;
            let mut evaluated = Vec::new();
            for candidate in candidates {
                let Some(candidate) = self.complete_constants(candidate, &validity)? else {
                    continue;
                };
                if !self.conditional_valid(&candidate.rows, &conditional)? {
                    continue;
                }
                let rank_gain = nodes
                    .iter()
                    .map(|&node| {
                        usize::from(increases_rank(
                            &previous[node],
                            &candidate.rows[node].variables,
                        ))
                    })
                    .sum::<usize>();
                let carried = active
                    .iter()
                    .map(|edge| self.edge_is_carried(edge, &candidate.rows))
                    .collect::<Result<Vec<_>, _>>()?;
                let carried_count = carried.iter().filter(|&&value| value).count();
                if rank_gain == 0 && carried_count == 0 {
                    continue;
                }
                let coincident = self.row_is_coincident(nodes, &candidate.rows)?;
                let proximity = self.proximity_local_count(nodes, &candidate.rows)?;
                let norm = row_norm(&candidate.rows, nodes);
                evaluated.push((
                    candidate,
                    rank_gain,
                    carried_count,
                    coincident,
                    proximity,
                    norm,
                ));
            }
            if evaluated.is_empty() {
                return Err(SchedulerError::new(
                    "unable to synthesize another valid independent affine schedule row",
                ));
            }
            let prefer_rank = domains_are_bounded && !chosen.is_empty();
            evaluated.sort_by(|left, right| {
                let prefer_coincidence = self.options.maximize_coincidence || force_outer;
                prefer_coincidence
                    .then(|| right.3.cmp(&left.3))
                    .unwrap_or(std::cmp::Ordering::Equal)
                    .then_with(|| right.2.cmp(&left.2))
                    .then_with(|| right.4.cmp(&left.4))
                    .then_with(|| {
                        if left.2 == 0 && right.2 == 0 {
                            if prefer_rank {
                                right.1.cmp(&left.1).then_with(|| left.5.cmp(&right.5))
                            } else {
                                left.5.cmp(&right.5).then_with(|| right.1.cmp(&left.1))
                            }
                        } else if domains_are_bounded {
                            left.5.cmp(&right.5).then_with(|| right.1.cmp(&left.1))
                        } else {
                            right.1.cmp(&left.1).then_with(|| left.5.cmp(&right.5))
                        }
                    })
                    .then_with(|| left.0.generation.cmp(&right.0.generation))
            });
            let (winner, rank_gain, _, coincident, _, _) = evaluated.remove(0);
            for &node in nodes {
                if increases_rank(&previous[node], &winner.rows[node].variables) {
                    previous[node].push(winner.rows[node].variables.clone());
                }
            }
            current_rank += rank_gain;
            let mut residual = Vec::new();
            for edge in active {
                let distance = edge_distance(&winner.rows, &self.tuples, edge.src, edge.dst);
                let relation = restrict_equal(edge.relation.clone(), &distance);
                if !relation.is_empty() {
                    residual.push(Edge { relation, ..edge });
                }
            }
            active = residual;
            chosen.push(ChosenRow {
                rows: winner.rows,
                coincident,
            });
        }

        if current_rank != target_rank {
            return Err(SchedulerError::new(
                "affine candidate space did not contain a full-dimensional schedule",
            ));
        }
        Ok(chosen)
    }

    fn candidates(
        &self,
        nodes: &[usize],
        active: &[Edge],
    ) -> Result<Vec<Candidate>, SchedulerError> {
        let mut patterns = Vec::<Vec<Vec<Integer>>>::new();
        let mut seen = BTreeSet::new();
        let dimensions = self
            .tuples
            .iter()
            .map(|tuple| tuple.tuple.arity())
            .collect::<Vec<_>>();

        let components = ordered_strong_components(nodes, active);

        let max_arity = nodes
            .iter()
            .map(|&node| dimensions[node])
            .max()
            .unwrap_or(0);
        for depth in 0..max_arity {
            let participants = nodes
                .iter()
                .filter_map(|&node| {
                    let arity = dimensions[node];
                    (arity + depth >= max_arity).then(|| (node, arity + depth - max_arity))
                })
                .collect::<Vec<_>>();
            let mut pattern = dimensions
                .iter()
                .map(|&arity| vec![Integer::from(0); arity])
                .collect::<Vec<_>>();
            for &(node, position) in &participants {
                pattern[node][position] = Integer::from(1);
            }
            push_pattern(&mut patterns, &mut seen, pattern.clone());
            for &(node, position) in &participants {
                let mut flipped = pattern.clone();
                flipped[node][position] = Integer::from(-1);
                push_pattern(&mut patterns, &mut seen, flipped);
            }
            for &(node, position) in &participants {
                pattern[node][position] = Integer::from(-1);
            }
            push_pattern(&mut patterns, &mut seen, pattern);
        }

        for position in 0..max_arity {
            for sign in [1, -1] {
                let mut pattern = dimensions
                    .iter()
                    .map(|&arity| vec![Integer::from(0); arity])
                    .collect::<Vec<_>>();
                for &node in nodes {
                    if position < dimensions[node] {
                        pattern[node][position] = Integer::from(sign);
                    }
                }
                push_pattern(&mut patterns, &mut seen, pattern);
            }
        }

        let groups = equivalent_dimension_groups(nodes, &self.tuples, &self.edges)?;
        for group in groups {
            for sign in [1, -1] {
                let mut pattern = dimensions
                    .iter()
                    .map(|&arity| vec![Integer::from(0); arity])
                    .collect::<Vec<_>>();
                for &(node, position) in &group {
                    pattern[node][position] = Integer::from(sign);
                }
                push_pattern(&mut patterns, &mut seen, pattern);
            }
        }

        for &node in nodes {
            for position in 0..dimensions[node] {
                for sign in [1, -1] {
                    let mut pattern = dimensions
                        .iter()
                        .map(|&arity| vec![Integer::from(0); arity])
                        .collect::<Vec<_>>();
                    pattern[node][position] = Integer::from(sign);
                    push_pattern(&mut patterns, &mut seen, pattern);
                }
            }
        }

        let mut candidates = Vec::with_capacity(patterns.len() * 2 + 1);
        let component_constants = if components.len() > 1 {
            let mut constants = vec![Integer::from(0); self.tuples.len()];
            for (rank, component) in components.iter().enumerate() {
                for &node in component {
                    constants[node] = Integer::from(rank);
                }
            }
            let mut rows = self.zero_rows();
            for &node in nodes {
                rows[node].constant = constants[node].clone();
            }
            if constant_bound_holds(&rows, nodes, self.options.max_constant.as_ref()) {
                candidates.push(Candidate {
                    rows,
                    generation: 0,
                });
            }
            Some(constants)
        } else {
            None
        };
        for (generation, pattern) in patterns.into_iter().enumerate() {
            let mut rows = self.zero_rows();
            for &node in nodes {
                rows[node].variables = pattern[node].clone();
            }
            if coefficient_bound_holds(&rows, nodes, self.options.max_coefficient.as_ref()) {
                candidates.push(Candidate {
                    rows: rows.clone(),
                    generation: generation * 2 + 1,
                });
                if let Some(constants) = &component_constants {
                    for &node in nodes {
                        rows[node].constant = constants[node].clone();
                    }
                    if constant_bound_holds(&rows, nodes, self.options.max_constant.as_ref()) {
                        candidates.push(Candidate {
                            rows,
                            generation: generation * 2 + 2,
                        });
                    }
                }
            }
        }
        Ok(candidates)
    }

    fn zero_rows(&self) -> Vec<AffineRow> {
        self.tuples
            .iter()
            .map(|tuple| AffineRow::zero(tuple.parameters.len(), tuple.tuple.arity()))
            .collect()
    }

    fn complete_constants(
        &self,
        mut candidate: Candidate,
        active: &[Edge],
    ) -> Result<Option<Candidate>, SchedulerError> {
        let mut lower = BTreeMap::<(usize, usize), Integer>::new();
        for _ in 0..128 {
            let mut changed = false;
            for edge in active {
                let distance = edge_distance(&candidate.rows, &self.tuples, edge.src, edge.dst);
                let violation = restrict_negative(edge.relation.clone(), &distance);
                let Some(sample) = violation.sample() else {
                    continue;
                };
                let value = evaluate_row(&distance, &sample);
                let required = -value + &candidate.rows[edge.dst].constant
                    - &candidate.rows[edge.src].constant;
                let entry = lower
                    .entry((edge.src, edge.dst))
                    .or_insert_with(|| required.clone());
                if required > *entry {
                    *entry = required;
                }
                let Some(constants) = solve_difference_constraints(
                    self.tuples.len(),
                    &lower,
                    self.options.max_constant.as_ref(),
                ) else {
                    return Ok(None);
                };
                for (row, constant) in candidate.rows.iter_mut().zip(constants) {
                    row.constant = constant;
                }
                changed = true;
            }
            if !changed {
                return Ok(Some(candidate));
            }
        }
        Ok(None)
    }

    fn conditional_valid(
        &self,
        rows: &[AffineRow],
        conditional: &[Edge],
    ) -> Result<bool, SchedulerError> {
        for edge in conditional {
            if edge_nonnegative(edge, rows, &self.tuples)? {
                continue;
            }
            for condition in self.edges.iter().filter(|condition| {
                condition.kind == EdgeKind::Condition
                    && (condition.src == edge.dst || condition.dst == edge.src)
            }) {
                if !edge_local(condition, rows, &self.tuples)? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    fn edge_is_carried(&self, edge: &Edge, rows: &[AffineRow]) -> Result<bool, SchedulerError> {
        let distance = edge_distance(rows, &self.tuples, edge.src, edge.dst);
        Ok(restrict_equal(edge.relation.clone(), &distance).is_empty())
    }

    fn row_is_coincident(
        &self,
        nodes: &[usize],
        rows: &[AffineRow],
    ) -> Result<bool, SchedulerError> {
        let node_set = nodes.iter().copied().collect::<BTreeSet<_>>();
        for edge in self.edges.iter().filter(|edge| {
            edge.kind == EdgeKind::Coincidence
                && node_set.contains(&edge.src)
                && node_set.contains(&edge.dst)
        }) {
            if !edge_local(edge, rows, &self.tuples)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn proximity_local_count(
        &self,
        nodes: &[usize],
        rows: &[AffineRow],
    ) -> Result<usize, SchedulerError> {
        let node_set = nodes.iter().copied().collect::<BTreeSet<_>>();
        let mut count = 0;
        for edge in self.edges.iter().filter(|edge| {
            edge.kind == EdgeKind::Proximity
                && node_set.contains(&edge.src)
                && node_set.contains(&edge.dst)
        }) {
            count += usize::from(edge_local(edge, rows, &self.tuples)?);
        }
        Ok(count)
    }
}

fn edge_relation(
    source: &TupleSchedule,
    destination: &TupleSchedule,
    relation: &RelationData,
    context: Option<&RelationData>,
) -> RelationData {
    let space = relation.space().clone();
    let parameters = source.parameters.len();
    let inputs = source.tuple.arity();
    let source_visible = (0..parameters + inputs).collect::<Vec<_>>();
    let mut destination_visible = (0..parameters).collect::<Vec<_>>();
    destination_visible
        .extend((0..destination.tuple.arity()).map(|position| parameters + inputs + position));
    let mut result = relation
        .clone()
        .intersect(
            source
                .domain
                .clone()
                .remap_visible(space.clone(), &source_visible),
        )
        .intersect(
            destination
                .domain
                .clone()
                .remap_visible(space.clone(), &destination_visible),
        );
    if let Some(context) = context {
        let context_visible = (0..parameters).collect::<Vec<_>>();
        result = result.intersect(context.clone().remap_visible(space, &context_visible));
    }
    result
}

fn edge_distance(
    rows: &[AffineRow],
    tuples: &[TupleSchedule],
    source: usize,
    destination: usize,
) -> Vec<Integer> {
    let parameters = tuples[source].parameters.len();
    let inputs = tuples[source].tuple.arity();
    let outputs = tuples[destination].tuple.arity();
    let mut distance = vec![Integer::from(0); 1 + parameters + inputs + outputs];
    distance[0] = rows[destination].constant.clone() - &rows[source].constant;
    for position in 0..parameters {
        distance[1 + position] =
            rows[destination].parameters[position].clone() - &rows[source].parameters[position];
    }
    for position in 0..inputs {
        distance[1 + parameters + position] = -rows[source].variables[position].clone();
    }
    for position in 0..outputs {
        distance[1 + parameters + inputs + position] =
            rows[destination].variables[position].clone();
    }
    distance
}

fn edge_nonnegative(
    edge: &Edge,
    rows: &[AffineRow],
    tuples: &[TupleSchedule],
) -> Result<bool, SchedulerError> {
    let distance = edge_distance(rows, tuples, edge.src, edge.dst);
    Ok(restrict_negative(edge.relation.clone(), &distance).is_empty())
}

fn edge_local(
    edge: &Edge,
    rows: &[AffineRow],
    tuples: &[TupleSchedule],
) -> Result<bool, SchedulerError> {
    let distance = edge_distance(rows, tuples, edge.src, edge.dst);
    Ok(restrict_nonzero(edge.relation.clone(), &distance).is_empty())
}

fn restrict_equal(relation: RelationData, row: &[Integer]) -> RelationData {
    relation.add_equality(row.to_vec())
}

fn restrict_negative(relation: RelationData, row: &[Integer]) -> RelationData {
    let mut inequality = row.iter().cloned().map(|value| -value).collect::<Vec<_>>();
    inequality[0] -= 1;
    relation.add_inequality(inequality)
}

fn restrict_nonzero(relation: RelationData, row: &[Integer]) -> RelationData {
    let mut positive = row.to_vec();
    positive[0] -= 1;
    let mut negative = row.iter().cloned().map(|value| -value).collect::<Vec<_>>();
    negative[0] -= 1;
    relation
        .clone()
        .add_inequality(positive)
        .union(relation.add_inequality(negative))
}

fn evaluate_row(row: &[Integer], point: &[Integer]) -> Integer {
    row[1..]
        .iter()
        .zip(point)
        .fold(row[0].clone(), |value, (coefficient, coordinate)| {
            value + coefficient * coordinate
        })
}

fn coefficient_bound_holds(rows: &[AffineRow], nodes: &[usize], bound: Option<&Integer>) -> bool {
    let Some(bound) = bound else {
        return true;
    };
    nodes.iter().all(|&node| {
        rows[node]
            .parameters
            .iter()
            .chain(&rows[node].variables)
            .all(|coefficient| coefficient.clone().abs() <= *bound)
    })
}

fn constant_bound_holds(rows: &[AffineRow], nodes: &[usize], bound: Option<&Integer>) -> bool {
    let Some(bound) = bound else {
        return true;
    };
    nodes
        .iter()
        .all(|&node| rows[node].constant >= 0 && rows[node].constant <= *bound)
}

fn solve_difference_constraints(
    count: usize,
    constraints: &BTreeMap<(usize, usize), Integer>,
    max_constant: Option<&Integer>,
) -> Option<Vec<Integer>> {
    let mut values = vec![Integer::from(0); count];
    for pass in 0..count {
        let mut changed = false;
        for (&(source, destination), bound) in constraints {
            let required = values[source].clone() + bound;
            if required > values[destination] {
                values[destination] = required;
                changed = true;
            }
        }
        if !changed {
            break;
        }
        if pass + 1 == count {
            return None;
        }
    }
    let minimum = values
        .iter()
        .min()
        .cloned()
        .unwrap_or_else(|| Integer::from(0));
    if minimum < 0 {
        for value in &mut values {
            *value -= &minimum;
        }
    }
    if let Some(maximum) = max_constant {
        if values.iter().any(|value| value > maximum) {
            return None;
        }
    }
    Some(values)
}

fn row_norm(rows: &[AffineRow], nodes: &[usize]) -> Integer {
    nodes.iter().fold(Integer::from(0), |sum, &node| {
        let row = &rows[node];
        row.parameters
            .iter()
            .chain(&row.variables)
            .fold(sum + row.constant.clone().abs(), |sum, coefficient| {
                sum + coefficient.clone().abs()
            })
    })
}

fn increases_rank(previous: &[Vec<Integer>], candidate: &[Integer]) -> bool {
    if candidate.iter().all(|coefficient| coefficient == &0) {
        return false;
    }
    matrix_rank(previous.iter().cloned().collect())
        < matrix_rank(
            previous
                .iter()
                .cloned()
                .chain(std::iter::once(candidate.to_vec()))
                .collect(),
        )
}

fn matrix_rank(matrix: Vec<Vec<Integer>>) -> usize {
    if matrix.is_empty() || matrix[0].is_empty() {
        return 0;
    }
    let mut matrix = matrix
        .into_iter()
        .map(|row| row.into_iter().map(Rational::from).collect::<Vec<_>>())
        .collect::<Vec<_>>();
    let rows = matrix.len();
    let columns = matrix[0].len();
    let mut rank = 0;
    for column in 0..columns {
        let Some(pivot) = (rank..rows).find(|&row| matrix[row][column] != 0) else {
            continue;
        };
        matrix.swap(rank, pivot);
        let divisor = matrix[rank][column].clone();
        for entry in &mut matrix[rank][column..] {
            *entry /= &divisor;
        }
        for row in 0..rows {
            if row == rank || matrix[row][column] == 0 {
                continue;
            }
            let factor = matrix[row][column].clone();
            for index in column..columns {
                let pivot_value = matrix[rank][index].clone();
                matrix[row][index] -= factor.clone() * pivot_value;
            }
        }
        rank += 1;
        if rank == rows {
            break;
        }
    }
    rank
}

fn pattern_key(pattern: &[Vec<Integer>]) -> Vec<Integer> {
    pattern.iter().flat_map(|row| row.iter().cloned()).collect()
}

fn push_pattern(
    patterns: &mut Vec<Vec<Vec<Integer>>>,
    seen: &mut BTreeSet<Vec<Integer>>,
    pattern: Vec<Vec<Integer>>,
) {
    let key = pattern_key(&pattern);
    if key.iter().any(|coefficient| coefficient != &0) && seen.insert(key) {
        patterns.push(pattern);
    }
}

fn equivalent_dimension_groups(
    nodes: &[usize],
    tuples: &[TupleSchedule],
    edges: &[Edge],
) -> Result<Vec<Vec<(usize, usize)>>, SchedulerError> {
    let slots = nodes
        .iter()
        .flat_map(|&node| (0..tuples[node].tuple.arity()).map(move |position| (node, position)))
        .collect::<Vec<_>>();
    let mut parent = (0..slots.len()).collect::<Vec<_>>();
    let lookup = slots
        .iter()
        .enumerate()
        .map(|(index, &slot)| (slot, index))
        .collect::<BTreeMap<_, _>>();
    let node_set = nodes.iter().copied().collect::<BTreeSet<_>>();
    for edge in edges.iter().filter(|edge| {
        node_set.contains(&edge.src)
            && node_set.contains(&edge.dst)
            && matches!(
                edge.kind,
                EdgeKind::Validity | EdgeKind::Coincidence | EdgeKind::Proximity
            )
    }) {
        for source in 0..tuples[edge.src].tuple.arity() {
            for destination in 0..tuples[edge.dst].tuple.arity() {
                let mut difference = vec![Integer::from(0); 1 + edge.relation.space().total_dim()];
                let parameters = tuples[edge.src].parameters.len();
                difference[1 + parameters + source] = Integer::from(1);
                difference[1 + parameters + tuples[edge.src].tuple.arity() + destination] =
                    Integer::from(-1);
                if restrict_nonzero(edge.relation.clone(), &difference).is_empty() {
                    let left = lookup[&(edge.src, source)];
                    let right = lookup[&(edge.dst, destination)];
                    union(&mut parent, left, right);
                }
            }
        }
    }
    let mut groups = BTreeMap::<usize, Vec<(usize, usize)>>::new();
    for (index, slot) in slots.into_iter().enumerate() {
        let root = find(&mut parent, index);
        groups.entry(root).or_default().push(slot);
    }
    Ok(groups
        .into_values()
        .filter(|group| group.len() > 1)
        .collect())
}

fn weak_components(count: usize, edges: &[Edge]) -> Vec<Vec<usize>> {
    let mut parent = (0..count).collect::<Vec<_>>();
    for edge in edges.iter().filter(|edge| {
        matches!(
            edge.kind,
            EdgeKind::Validity | EdgeKind::ConditionalValidity
        )
    }) {
        union(&mut parent, edge.src, edge.dst);
    }
    let mut groups = BTreeMap::<usize, Vec<usize>>::new();
    for node in 0..count {
        let root = find(&mut parent, node);
        groups.entry(root).or_default().push(node);
    }
    groups.into_values().collect()
}

fn ordered_strong_components(nodes: &[usize], edges: &[Edge]) -> Vec<Vec<usize>> {
    let node_set = nodes.iter().copied().collect::<BTreeSet<_>>();
    let follows = |source: &usize, destination: &usize| {
        edges.iter().any(|edge| {
            matches!(
                edge.kind,
                EdgeKind::Validity | EdgeKind::ConditionalValidity
            ) && edge.src == *source
                && edge.dst == *destination
        })
    };
    let mut components = sccs_by(nodes.iter().copied(), follows);
    for component in &mut components {
        component.sort_unstable();
    }
    let mut node_component = BTreeMap::new();
    for (index, component) in components.iter().enumerate() {
        for &node in component {
            node_component.insert(node, index);
        }
    }
    let mut incoming = vec![0usize; components.len()];
    let mut outgoing = vec![BTreeSet::new(); components.len()];
    for edge in edges.iter().filter(|edge| {
        matches!(
            edge.kind,
            EdgeKind::Validity | EdgeKind::ConditionalValidity
        ) && node_set.contains(&edge.src)
            && node_set.contains(&edge.dst)
    }) {
        let source = node_component[&edge.src];
        let destination = node_component[&edge.dst];
        if source != destination && outgoing[source].insert(destination) {
            incoming[destination] += 1;
        }
    }
    let mut ready = (0..components.len())
        .filter(|&index| incoming[index] == 0)
        .collect::<BTreeSet<_>>();
    let mut order = Vec::with_capacity(components.len());
    while let Some(index) = ready.pop_first() {
        order.push(index);
        for &destination in &outgoing[index] {
            incoming[destination] -= 1;
            if incoming[destination] == 0 {
                ready.insert(destination);
            }
        }
    }
    order
        .into_iter()
        .map(|index| components[index].clone())
        .collect()
}

fn find(parent: &mut [usize], node: usize) -> usize {
    if parent[node] != node {
        parent[node] = find(parent, parent[node]);
    }
    parent[node]
}

fn union(parent: &mut [usize], left: usize, right: usize) {
    let left = find(parent, left);
    let right = find(parent, right);
    if left != right {
        let (small, large) = if left < right {
            (left, right)
        } else {
            (right, left)
        };
        parent[large] = small;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::formula::{CompareOp, ParsedExpr, ParsedFormula};
    use crate::relation::{input_var, output_var, set_var};

    thread_local! {
        static TEST_CTX: crate::Context = crate::Context::new();
    }

    fn ctx() -> crate::Context {
        TEST_CTX.with(Clone::clone)
    }

    fn flat(name: &str, arity: usize) -> TupleShape {
        TupleShape::Flat {
            name: Some(name.to_owned()),
            arity,
        }
    }

    fn set(name: &str, arity: usize) -> SetCore {
        let ctx = ctx();
        let tuple = flat(name, arity);
        SetCore {
            params: Vec::new(),
            relation: RelationData::universe(crate::relation::set_space(&ctx, &[], &tuple)),
            tuple,
        }
    }

    fn relation(source: &str, destination: &str, arity: usize, formula: ParsedFormula) -> MapCore {
        relation_shapes(source, arity, destination, arity, formula)
    }

    fn relation_shapes(
        source: &str,
        source_arity: usize,
        destination: &str,
        destination_arity: usize,
        formula: ParsedFormula,
    ) -> MapCore {
        let ctx = ctx();
        let domain = flat(source, source_arity);
        let range = flat(destination, destination_arity);
        let space = map_space(&ctx, &[], &domain, &range);
        let names = (0..source_arity)
            .map(input_var)
            .chain((0..destination_arity).map(output_var))
            .collect::<Vec<_>>();
        MapCore {
            params: Vec::new(),
            domain,
            range,
            relation: RelationData::compile_parsed(space, &names, &formula)
                .expect("test relation must be Presburger"),
        }
    }

    fn equal_coordinates(arity: usize) -> ParsedFormula {
        (0..arity).fold(ParsedFormula::True, |formula, position| {
            formula.and(ParsedFormula::Compare(
                CompareOp::Eq,
                ParsedExpr::var(input_var(position)),
                ParsedExpr::var(output_var(position)),
            ))
        })
    }

    fn shifted(offset: i32) -> ParsedFormula {
        ParsedFormula::Compare(
            CompareOp::Eq,
            ParsedExpr::var(output_var(0)),
            ParsedExpr::Add(
                Box::new(ParsedExpr::var(input_var(0))),
                Box::new(ParsedExpr::integer(offset)),
            ),
        )
    }

    fn problem<'a>(domain: &'a [SetCore], validity: &'a [MapCore]) -> ScheduleProblem<'a> {
        ScheduleProblem {
            domain,
            context: None,
            validity,
            coincidence: &[],
            proximity: &[],
            condition: &[],
            conditional_validity: &[],
            options: ScheduleOptions::default(),
        }
    }

    fn band(tree: &PlanTree) -> (&[usize], &[bool]) {
        match tree {
            PlanTree::Filter { child, .. } => band(child),
            PlanTree::Band {
                members,
                coincident,
                ..
            } => (members, coincident),
            _ => panic!("expected a band, got {tree:?}"),
        }
    }

    #[test]
    fn dependent_chain_is_carried_by_ordering_row() {
        let domain = vec![set("A", 1), set("B", 1), set("C", 1)];
        let validity = vec![
            relation("A", "B", 1, equal_coordinates(1)),
            relation("B", "C", 1, equal_coordinates(1)),
        ];
        let plan = build_plan(problem(&domain, &validity)).unwrap();
        let (members, _) = band(&plan.tree);
        assert_eq!(members.len(), 1);
        let first = members[0];
        assert!(plan.tuples[0].rows[first].constant < plan.tuples[1].rows[first].constant);
        assert!(plan.tuples[1].rows[first].constant < plan.tuples[2].rows[first].constant);
        assert_eq!(plan.map_cores().len(), 3);
    }

    #[test]
    fn independent_components_form_a_set_in_whole_component_mode() {
        let domain = vec![set("A", 1), set("B", 1)];
        let plan = build_plan(problem(&domain, &[])).unwrap();
        let PlanTree::Set(branches) = plan.tree else {
            panic!("independent weak components must form a set");
        };
        assert_eq!(branches.len(), 2);
        assert_eq!(plan.tuples[0].rows.len(), 2);
    }

    #[test]
    fn separate_component_mode_sequences_connected_sccs() {
        let domain = vec![set("A", 1), set("B", 1)];
        let validity = vec![relation("A", "B", 1, equal_coordinates(1))];
        let mut input = problem(&domain, &validity);
        input.options.whole_component = false;
        let plan = build_plan(input).unwrap();
        let PlanTree::Sequence(branches) = plan.tree else {
            panic!("separate SCC mode must emit a sequence");
        };
        assert_eq!(branches.len(), 2);
        assert!(plan.tuples[0].rows[0].constant < plan.tuples[1].rows[0].constant);
    }

    #[test]
    fn coincidence_is_demoted_when_validity_requires_distance() {
        let domain = vec![set("A", 1)];
        let validity = vec![relation("A", "A", 1, shifted(1))];
        let coincidence = vec![relation("A", "A", 1, shifted(1))];
        let mut input = problem(&domain, &validity);
        input.coincidence = &coincidence;
        input.options.maximize_coincidence = true;
        let plan = build_plan(input).unwrap();
        let (_, coincident) = band(&plan.tree);
        assert_eq!(coincident, &[false]);
    }

    #[test]
    fn coefficient_and_constant_bounds_are_respected() {
        let domain = vec![set("S2", 2), set("S4", 3), set("S6", 2)];
        let first = ParsedFormula::True
            .and(ParsedFormula::Compare(
                CompareOp::Eq,
                ParsedExpr::var(input_var(0)),
                ParsedExpr::integer(0),
            ))
            .and(ParsedFormula::Compare(
                CompareOp::Eq,
                ParsedExpr::var(output_var(0)),
                ParsedExpr::integer(0),
            ))
            .and(ParsedFormula::Compare(
                CompareOp::Eq,
                ParsedExpr::var(output_var(1)),
                ParsedExpr::var(input_var(1)),
            ))
            .and(ParsedFormula::Compare(
                CompareOp::Eq,
                ParsedExpr::var(output_var(2)),
                ParsedExpr::integer(0),
            ));
        let second = ParsedFormula::True
            .and(ParsedFormula::Compare(
                CompareOp::Eq,
                ParsedExpr::var(input_var(0)),
                ParsedExpr::integer(0),
            ))
            .and(ParsedFormula::Compare(
                CompareOp::Eq,
                ParsedExpr::var(input_var(2)),
                ParsedExpr::integer(100),
            ))
            .and(ParsedFormula::Compare(
                CompareOp::Eq,
                ParsedExpr::var(output_var(0)),
                ParsedExpr::integer(0),
            ))
            .and(ParsedFormula::Compare(
                CompareOp::Eq,
                ParsedExpr::var(output_var(1)),
                ParsedExpr::var(input_var(1)),
            ));
        let validity = vec![
            relation_shapes("S2", 2, "S4", 3, first),
            relation_shapes("S4", 3, "S6", 2, second),
        ];
        let mut input = problem(&domain, &validity);
        input.options.max_coefficient = Some(Integer::from(4));
        input.options.max_constant = Some(Integer::from(10));
        let plan = build_plan(input).unwrap();
        let (members, _) = band(&plan.tree);
        assert_eq!(members.len(), 3);
        assert!(
            plan.tuples[0].rows[members[0]].constant < plan.tuples[1].rows[members[0]].constant
        );
        assert!(
            plan.tuples[1].rows[members[0]].constant < plan.tuples[2].rows[members[0]].constant
        );
        for tuple in &plan.tuples {
            for row in &tuple.rows {
                assert!(row.constant <= 10);
                assert!(row.variables.iter().all(|value| value.clone().abs() <= 4));
            }
        }
    }

    #[test]
    fn proximity_prefers_a_shared_coordinate() {
        let domain = vec![set("A", 1), set("B", 1)];
        let validity = vec![
            relation("A", "B", 1, equal_coordinates(1)),
            relation("B", "A", 1, equal_coordinates(1)),
        ];
        let proximity = vec![relation("A", "B", 1, equal_coordinates(1))];
        let mut input = problem(&domain, &validity);
        input.proximity = &proximity;
        let plan = build_plan(input).unwrap();
        let (members, _) = band(&plan.tree);
        let row = members[0];
        assert_eq!(plan.tuples[0].rows[row].variables, vec![Integer::from(1)]);
        assert_eq!(plan.tuples[1].rows[row].variables, vec![Integer::from(1)]);
    }

    #[test]
    fn conditional_validity_rejects_a_nonlocal_violating_row() {
        let domain = vec![set("A", 1)];
        let condition = vec![relation("A", "A", 1, shifted(1))];
        let conditional = vec![relation("A", "A", 1, shifted(-1))];
        let mut input = problem(&domain, &[]);
        input.condition = &condition;
        input.conditional_validity = &conditional;
        let plan = build_plan(input).unwrap();
        let (members, coincident) = band(&plan.tree);
        let row = members[0];
        assert_eq!(plan.tuples[0].rows[row].variables, vec![Integer::from(-1)]);
        assert!(coincident[0]);
    }

    #[test]
    fn nonlinear_input_is_rejected_by_native_compilation() {
        let ctx = ctx();
        let tuple = flat("A", 1);
        let formula = ParsedFormula::Compare(
            CompareOp::Ge,
            ParsedExpr::Mul(
                Box::new(ParsedExpr::var(set_var(0))),
                Box::new(ParsedExpr::var(set_var(0))),
            ),
            ParsedExpr::integer(0),
        );
        assert!(
            RelationData::compile_parsed(
                crate::relation::set_space(&ctx, &[], &tuple),
                &[set_var(0)],
                &formula,
            )
            .is_none()
        );
    }
}
