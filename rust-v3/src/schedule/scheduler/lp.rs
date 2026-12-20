use super::{COINCIDENCE, CONDITIONAL, Edge, Graph, PROXIMITY, Statement, VALIDITY};
use crate::int::Int;
use crate::math::{
    pip::{self, TabLexmin, TrivialRegion},
    raw_mat::RawMat,
};
use crate::{
    Aff, BasicSet, Constraint, Context, IntVec, IslResult, LocalSpace, Map, MapSpace, MultiAff,
    Set, SetSpace, SpaceDim,
};

struct Layout {
    starts: Vec<usize>,
    width: usize,
}

impl Layout {
    fn new(ctx: &Context, graph: &Graph, order: &[usize], first: usize) -> IslResult<Self> {
        let mut starts = vec![0; graph.nodes.len()];
        let mut width = first + 1;
        for &i in order {
            ctx.check_tick()?;
            starts[i] = width;
            width += 2 * graph.nodes[i].n_variable() + graph.nodes[i].n_parameter + 1;
        }
        Ok(Self { starts, width })
    }

    fn parameters(&self, i: usize, node: &Statement) -> usize {
        self.starts[i] + 2 * node.n_variable()
    }

    fn constant(&self, i: usize, node: &Statement) -> usize {
        self.parameters(i, node) + node.n_parameter
    }

    fn variable(&self, i: usize, node: &Statement, j: usize) -> usize {
        self.starts[i] + 2 * (node.n_variable() - 1 - j)
    }

    fn extract(&self, ctx: &Context, graph: &Graph, solution: &[Int]) -> IslResult<Vec<Vec<Int>>> {
        let mut rows = Vec::with_capacity(graph.nodes.len());
        for (i, node) in graph.nodes.iter().enumerate() {
            ctx.check_tick()?;
            let mut row = vec![solution[self.constant(i, node)].clone()];
            row.extend_from_slice(&solution[self.parameters(i, node)..self.constant(i, node)]);
            for j in 0..node.n_variable() {
                ctx.check_tick()?;
                let col = self.variable(i, node, j);
                row.push(&solution[col + 1] - &solution[col]);
            }
            rows.push(row);
        }
        Ok(rows)
    }

    fn add_schedule_sums(
        &self,
        lp: &mut Program,
        graph: &Graph,
        params: Option<usize>,
        vars: usize,
    ) -> IslResult<()> {
        let ctx = lp.set.ctx().clone();
        let mut variables = self.zero();
        let mut parameters = self.zero();
        variables[vars] = -Int::one();
        if let Some(col) = params {
            parameters[col] = -Int::one();
        }
        for (i, node) in graph.nodes.iter().enumerate() {
            ctx.check_tick()?;
            variables[self.starts[i]..self.parameters(i, node)].fill(Int::one());
            parameters[self.parameters(i, node)..self.constant(i, node)].fill(Int::one());
        }
        if params.is_some() {
            lp.add(parameters, true)?;
        }
        lp.add(variables, true)
    }

    fn zero(&self) -> Vec<Int> {
        vec![Int::zero(); self.width]
    }
}

struct Program {
    set: BasicSet,
    local: LocalSpace,
}

impl Program {
    fn new(ctx: &Context, layout: &Layout, rational: bool) -> Self {
        let space = SetSpace::anonymous(ctx, 0, layout.width - 1);
        let local = LocalSpace::from(space.as_space().clone());
        let set = BasicSet::universe(space).set_rational(rational);
        Self { set, local }
    }

    fn add(&mut self, row: Vec<Int>, equality: bool) -> IslResult<()> {
        let ctx = self.set.ctx();
        ctx.check_tick()?;
        let row = IntVec::from_ints(ctx, row);
        let constraint = if equality {
            Constraint::equality(self.local.clone(), row)
        } else {
            Constraint::inequality(self.local.clone(), row)
        };
        self.set = self.set.clone().add_constraint(constraint);
        Ok(())
    }

    fn substitute(
        &mut self,
        coefficients: &BasicSet,
        mut map: impl FnMut(&[Int], &mut [Int]) -> IslResult<()>,
    ) -> IslResult<()> {
        let core = coefficients.clone().into_core();
        let data = core.data();
        for (rows, equality) in [(&data.eq, true), (&data.ineq, false)] {
            for i in 0..rows.rows() {
                self.set.ctx().check_tick()?;
                let original = rows.row(i);
                let mut row = vec![Int::zero(); self.set.space().total_dim() + 1];
                row[0] = original[0].clone();
                map(&original[1..], &mut row)?;
                self.add(row, equality)?;
            }
        }
        Ok(())
    }
}

pub(super) fn normalize_independent(ctx: &Context, matrix: &mut RawMat) -> IslResult<()> {
    let mut upper = matrix.rows();
    for column in (0..matrix.columns()).rev() {
        ctx.check_tick()?;
        let mut pivot = None;
        for i in (0..upper).rev() {
            ctx.check_tick()?;
            if !matrix.row(i)[column].is_zero() {
                pivot = Some(i);
                break;
            }
        }
        let Some(pivot) = pivot else { continue };
        upper -= 1;
        matrix.swap_rows(upper, pivot);
        let basis = matrix.row(upper).to_vec();
        for i in 0..matrix.rows() {
            ctx.check_tick()?;
            if i == upper || matrix.row(i)[column].is_zero() {
                continue;
            }
            let row = matrix.row_mut(i);
            let gcd = row[column].gcd(&basis[column]);
            let a = basis[column].div_exact(&gcd);
            let b = row[column].div_exact(&gcd);
            for (slot, value) in row.iter_mut().zip(&basis) {
                ctx.check_tick()?;
                *slot = &(&*slot * &a) - &(value * &b);
            }
            crate::math::seq::normalize(row);
        }
    }
    for i in 0..matrix.rows() {
        ctx.check_tick()?;
        let row = matrix.row_mut(i);
        if row
            .iter()
            .find(|value| !value.is_zero())
            .is_some_and(|value| value < &Int::zero())
        {
            for value in row {
                ctx.check_tick()?;
                value.neg_assign();
            }
        }
    }
    Ok(())
}

struct Distances<'a> {
    graph: &'a Graph,
    layout: &'a Layout,
}

impl Distances<'_> {
    fn substitute_distance(
        &self,
        edge: &Edge,
        input: &[Int],
        row: &mut [Int],
        sign: i32,
    ) -> IslResult<()> {
        let source = &self.graph.nodes[edge.source];
        let sink = &self.graph.nodes[edge.sink];
        let mut variable_start = input.len() - source.n_variable();
        if edge.source == edge.sink {
            return self.substitute_variables(edge.source, &input[variable_start..], row, sign);
        }
        variable_start -= sink.n_variable();
        for (i, start, sign) in [
            (edge.source, variable_start, -sign),
            (edge.sink, variable_start + source.n_variable(), sign),
        ] {
            let node = &self.graph.nodes[i];
            let ctx = node.space.ctx();
            ctx.check_tick()?;
            row[self.layout.constant(i, node)] += &signed(&input[0], sign);
            for j in 0..node.n_parameter {
                ctx.check_tick()?;
                row[self.layout.parameters(i, node) + j] += &signed(&input[1 + j], sign);
            }
            self.substitute_variables(i, &input[start..start + node.n_variable()], row, sign)?;
        }
        Ok(())
    }

    fn substitute_variables(
        &self,
        node: usize,
        input: &[Int],
        row: &mut [Int],
        sign: i32,
    ) -> IslResult<()> {
        let statement = &self.graph.nodes[node];
        for (j, value) in input.iter().enumerate() {
            statement.space.ctx().check_tick()?;
            let index = self.layout.variable(node, statement, j);
            let value = signed(value, sign);
            row[index] -= &value;
            row[index + 1] += &value;
        }
        Ok(())
    }
}

fn signed(value: &Int, sign: i32) -> Int {
    if sign > 0 { value.clone() } else { -value }
}

fn coalescing_gist(delta: &Set, statement: &Statement) -> IslResult<Set> {
    let ctx = delta.ctx().clone();
    let space = super::set_space(delta.space().clone());
    let local = LocalSpace::from(space.as_space().clone());
    let mut bounds = BasicSet::universe(space);
    for (i, size) in statement.sizes.iter().enumerate() {
        ctx.check_tick()?;
        if let Some(size) = integer(size) {
            for sign in [-1, 1] {
                ctx.check_tick()?;
                let mut row = vec![Int::zero(); 1 + delta.space().total_dim()];
                row[0] = size.clone();
                row[1 + i] = Int::from(sign);
                bounds = bounds.add_constraint(Constraint::inequality(
                    local.clone(),
                    IntVec::from_ints(&ctx, row),
                ));
            }
        }
    }
    let mut result = Set::empty(super::set_space(delta.space().clone()));
    for part in delta.basic_sets() {
        ctx.check_tick()?;
        result = result.try_union(Set::from_basic_set(part.try_plain_gist(bounds.clone())?))?;
    }
    Ok(result)
}

pub(super) fn integer(value: &crate::Val) -> Option<&Int> {
    value
        .finite_parts()
        .filter(|(_, den)| *den == &Int::one())
        .map(|(num, _)| num)
}

fn dual(graph: &Graph, edge: &Edge, parametric: bool) -> IslResult<BasicSet> {
    let map = edge.compressed(&graph.nodes)?;
    let ctx = map.ctx().clone();
    if edge.source != edge.sink {
        return map.try_remove_divs()?.try_wrap()?.try_coefficients();
    }
    let mut delta = map.try_deltas()?;
    if !parametric && ctx.schedule_treat_coalescing() {
        delta = delta.try_project_out_all_params()?.try_remove_divs()?;
        delta = coalescing_gist(&delta, &graph.nodes[edge.source])?;
    }
    delta.try_remove_divs()?.try_coefficients()
}

fn cached_dual<'a>(
    slot: &'a mut Option<BasicSet>,
    graph: &Graph,
    edge: &Edge,
    parameters: bool,
) -> IslResult<&'a BasicSet> {
    if slot.is_none() {
        *slot = Some(dual(graph, edge, parameters)?);
    }
    Ok(slot.as_ref().expect("cached dual cone"))
}

pub(super) type DualCache = [[Option<BasicSet>; 2]];

pub(super) type BandRow = (Option<Vec<Vec<Int>>>, Option<usize>);

pub(super) fn band_row(
    ctx: &Context,
    graph: &Graph,
    order: &[usize],
    components: &[usize],
    remaining: usize,
    coincidence: bool,
    duals: &mut DualCache,
) -> IslResult<BandRow> {
    let nparam = graph.nodes[0].space.as_space().n_param();
    let layout = Layout::new(ctx, graph, order, 4 + 2 * nparam)?;
    let mut lp = Program::new(ctx, &layout, false);
    let distances = Distances {
        graph,
        layout: &layout,
    };
    let mut sum = layout.zero();
    sum[1] = -Int::one();
    sum[5..5 + 2 * nparam].fill(Int::one());
    lp.add(sum, true)?;
    layout.add_schedule_sums(&mut lp, graph, ctx.schedule_parametric().then_some(3), 4)?;

    add_band_bounds(ctx, graph, &layout, &mut lp)?;
    let local = |edge: &Edge| edge.local || coincidence && edge.has(COINCIDENCE);
    let mut ranges = Vec::new();
    for intra in [true, false] {
        for (i, edge) in graph.edges.iter().enumerate() {
            ctx.check_tick()?;
            if intra != (edge.source == edge.sink) || !(edge.has(VALIDITY) || local(edge)) {
                continue;
            }
            let coef = cached_dual(&mut duals[i][0], graph, edge, false)?;
            let start = lp.set.n_inequality();
            lp.substitute(coef, |input, row| {
                distances.substitute_distance(edge, input, row, 1)
            })?;
            ranges.push((edge, start..lp.set.n_inequality()));
        }
    }
    for (i, edge) in graph.edges.iter().enumerate() {
        ctx.check_tick()?;
        let zero = local(edge);
        if !zero && !edge.has(PROXIMITY) {
            continue;
        }
        let parametric = !zero && edge.source == edge.sink && ctx.schedule_treat_coalescing();
        let coef = cached_dual(
            &mut duals[i][usize::from(parametric)],
            graph,
            edge,
            parametric,
        )?;
        for sign in if zero || edge.has(VALIDITY) {
            &[-1][..]
        } else {
            &[-1, 1][..]
        } {
            lp.substitute(coef, |input, row| {
                distances.substitute_distance(edge, input, row, *sign)?;
                if !zero {
                    row[2] += &input[0];
                    for j in 0..nparam {
                        ctx.check_tick()?;
                        row[5 + 2 * j] -= &input[1 + j];
                        row[6 + 2 * j] += &input[1 + j];
                    }
                }
                Ok(())
            })?;
        }
    }
    let regions = non_trivial_regions(ctx, graph, &layout, remaining)?;
    let mut split = None;
    let equations = lp.set.n_equality();
    let mut conflict = |constraint: usize| {
        ctx.check_tick()?;
        if split.is_none()
            && let Some(ineq) = constraint.checked_sub(equations)
        {
            for (edge, range) in &ranges {
                ctx.check_tick()?;
                if edge.has(VALIDITY)
                    && range.contains(&ineq)
                    && components[edge.source] != components[edge.sink]
                {
                    split = Some(components[edge.source]);
                    break;
                }
            }
        }
        Ok(())
    };
    let solution = pip::non_trivial_lexmin(&lp.set, 2, &regions, Some(&mut conflict), &mut || {
        ctx.check_tick()
    })?;
    let row = if solution.is_empty() {
        None
    } else {
        Some(layout.extract(ctx, graph, &solution)?)
    };
    Ok((row, split))
}

fn add_band_bounds(
    ctx: &Context,
    graph: &Graph,
    layout: &Layout,
    lp: &mut Program,
) -> IslResult<()> {
    for (i, node) in graph.nodes.iter().enumerate() {
        ctx.check_tick()?;
        let cst = ctx.schedule_max_constant_term();
        if cst >= 0 {
            let mut row = layout.zero();
            row[0] = Int::from(cst);
            row[layout.constant(i, node)] = -Int::one();
            lp.add(row, false)?;
        }
    }
    for (i, node) in graph.nodes.iter().enumerate() {
        ctx.check_tick()?;
        let max = ctx.schedule_max_coefficient();
        if max >= 0 {
            for j in 0..node.n_parameter {
                ctx.check_tick()?;
                let mut row = layout.zero();
                row[0] = Int::from(max);
                row[layout.parameters(i, node) + j] = -Int::one();
                lp.add(row, false)?;
            }
        }
        for (j, bound) in node.bounds.iter().enumerate() {
            ctx.check_tick()?;
            let Some(bound) = bound else { continue };
            for sign in [1, -1] {
                let mut row = layout.zero();
                let index = layout.variable(i, node, j);
                row[0] = bound.clone();
                row[index] = Int::from(sign);
                row[index + 1] = Int::from(-sign);
                lp.add(row, false)?;
            }
        }
    }
    Ok(())
}

fn non_trivial_regions(
    ctx: &Context,
    graph: &Graph,
    layout: &Layout,
    remaining: usize,
) -> IslResult<Vec<TrivialRegion>> {
    let mut regions = Vec::with_capacity(graph.nodes.len());
    for (i, node) in graph.nodes.iter().enumerate() {
        ctx.check_tick()?;
        let (rank, indep) = node.independence()?;
        if node.n_variable() - rank < remaining {
            continue;
        }
        let mut directions = RawMat::zero(indep.rows(), 2 * indep.columns());
        for k in 0..indep.rows() {
            ctx.check_tick()?;
            for (j, value) in indep.row(k).iter().rev().enumerate() {
                ctx.check_tick()?;
                directions.row_mut(k)[2 * j] = -value;
                directions.row_mut(k)[2 * j + 1] = value.clone();
            }
        }
        regions.push(TrivialRegion {
            first: layout.starts[i] - 1,
            directions,
        });
    }
    Ok(regions)
}

struct CarryGroup<'a> {
    edge: &'a Edge,
    coefficients: BasicSet,
}

pub(super) fn carry_row(
    ctx: &Context,
    graph: &Graph,
    order: &[usize],
    integral: bool,
    coincidence: bool,
) -> IslResult<Option<Vec<Vec<Int>>>> {
    let (intra, inter) = collect_carry_groups(ctx, graph, coincidence)?;
    if integral && ctx.schedule_carry_self_first() && !intra.is_empty() && !inter.is_empty() {
        let row = solve_carry(ctx, graph, order, &intra, &inter, false, integral)?;
        if row.is_some() {
            return Ok(row);
        }
    }
    solve_carry(ctx, graph, order, &intra, &inter, true, integral)
}

fn collect_carry_groups<'a>(
    ctx: &Context,
    graph: &'a Graph,
    coincidence: bool,
) -> IslResult<(Vec<CarryGroup<'a>>, Vec<CarryGroup<'a>>)> {
    let n = graph.nodes.len();
    let mut intra = vec![None::<(Set, &Edge)>; n];
    let mut inter = Vec::<(Map, &Edge)>::new();
    for edge in &graph.edges {
        ctx.check_tick()?;
        if !(edge.has(VALIDITY | CONDITIONAL) || coincidence && edge.has(COINCIDENCE)) {
            continue;
        }
        let map = edge.compressed(&graph.nodes)?;
        if edge.source == edge.sink {
            let slot = &mut intra[edge.source];
            let delta = map
                .try_deltas()?
                .try_project_out_all_params()?
                .try_remove_divs()?;
            let delta = if let Some((old, _)) = slot.take() {
                old.try_union(delta)?
            } else {
                delta
            };
            *slot = Some((delta, edge));
        } else {
            let mut matching = None;
            for (old, other) in &mut inter {
                ctx.check_tick()?;
                if (other.source, other.sink) == (edge.source, edge.sink) {
                    matching = Some(old);
                    break;
                }
            }
            if let Some(old) = matching {
                *old = old.clone().try_union(map)?;
            } else {
                inter.push((map, edge));
            }
        }
    }

    let mut intra_groups = Vec::new();
    let mut equivalence = vec![None; n];
    for (i, member) in intra.into_iter().enumerate() {
        ctx.check_tick()?;
        let Some((mut delta, edge)) = member else {
            continue;
        };
        if ctx.schedule_treat_coalescing() {
            delta = coalescing_gist(&delta, &graph.nodes[i])?;
        }
        let lineality = delta
            .clone()
            .try_combined_lineality_space()?
            .try_remove_divs()?;
        let width = delta.space().total_dim();
        if lineality.n_equality() < width {
            let same = lineality_equivalence(lineality)?;
            delta = delta.try_apply(same.clone())?.try_remove_divs()?;
            equivalence[i] = Some(same);
        }
        for piece in delta.basic_sets() {
            ctx.check_tick()?;
            intra_groups.push(CarryGroup {
                edge,
                coefficients: piece.try_coefficients()?,
            });
        }
    }

    let mut inter_groups = Vec::new();
    for (mut map, edge) in inter {
        ctx.check_tick()?;
        if let Some(same) = &equivalence[edge.sink] {
            map = map.try_apply_range(same.clone())?;
        }
        if let Some(same) = &equivalence[edge.source] {
            map = map.try_apply_domain(same.clone())?;
        }
        for piece in map.try_remove_divs()?.try_wrap()?.basic_sets() {
            ctx.check_tick()?;
            inter_groups.push(CarryGroup {
                edge,
                coefficients: piece.try_coefficients()?,
            });
        }
    }
    Ok((intra_groups, inter_groups))
}

fn lineality_equivalence(lineality: BasicSet) -> IslResult<Map> {
    let domain = super::set_space(lineality.space().clone());
    let ctx = domain.ctx();
    let local = LocalSpace::from(domain.as_space().clone());
    let core = lineality.into_core();
    let rows = &core.data().eq;
    let mut coordinates = Vec::with_capacity(rows.rows());
    for i in 0..rows.rows() {
        ctx.check_tick()?;
        coordinates.push(Aff::from_coefficients(
            local.clone(),
            1,
            IntVec::from_ints(ctx, rows.row(i).to_vec()),
        ));
    }
    let space =
        MapSpace::from_domain(domain)
            .into_space()
            .insert_dims(SpaceDim::Out, 0, coordinates.len());
    let graph = Map::try_from_multi_aff(MultiAff::new_in_space(space, coordinates))?;
    graph.clone().try_apply_range(graph.reverse())
}

fn solve_carry(
    ctx: &Context,
    graph: &Graph,
    order: &[usize],
    intra: &[CarryGroup<'_>],
    inter: &[CarryGroup<'_>],
    carry_inter: bool,
    integral: bool,
) -> IslResult<Option<Vec<Vec<Int>>>> {
    let count = intra.len() + if carry_inter { inter.len() } else { 0 };
    if count == 0 {
        return Ok(None);
    }
    let layout = Layout::new(ctx, graph, order, 3 + count)?;
    let distances = Distances {
        graph,
        layout: &layout,
    };
    let mut lp = Program::new(ctx, &layout, true);
    let mut sum = layout.zero();
    sum[0] = -Int::from(count);
    sum[1] = Int::one();
    sum[4..4 + count].fill(Int::one());
    lp.add(sum, true)?;
    layout.add_schedule_sums(&mut lp, graph, Some(2), 3)?;
    for i in 0..count {
        ctx.check_tick()?;
        let mut row = layout.zero();
        row[0] = Int::one();
        row[4 + i] = -Int::one();
        lp.add(row, false)?;
    }
    for (i, group) in intra.iter().chain(inter).enumerate() {
        ctx.check_tick()?;
        lp.substitute(&group.coefficients, |input, row| {
            distances.substitute_distance(group.edge, input, row, 1)?;
            if i < count {
                row[4 + i] -= &input[0];
            }
            Ok(())
        })?;
    }
    let mut tableau = TabLexmin::from_basic_set(&lp.set, &mut || ctx.check_tick())?;
    let mut previous = None;
    loop {
        ctx.check_tick()?;
        let solution = tableau.solution();
        if solution.is_empty() || solution[1] >= &solution[0] * &Int::from(count) {
            return Ok(previous);
        }
        let row = layout.extract(ctx, graph, &solution)?;
        if ctx.schedule_treat_coalescing()
            && let Some((i, j)) = coalesced_dimension(ctx, graph, &row)?
        {
            let mut line = layout.zero();
            let col = layout.variable(i, &graph.nodes[i], j);
            line[col] = Int::one();
            line[col + 1] = -Int::one();
            tableau.add_eq(&line, &mut || ctx.check_tick())?;
            previous = Some(row);
            continue;
        }
        if integral && solution[0] != Int::one() {
            tableau.cut_to_integer(&mut || ctx.check_tick())?;
            previous = Some(row);
            continue;
        }
        return Ok(Some(row));
    }
}

fn coalesced_dimension(
    ctx: &Context,
    graph: &Graph,
    rows: &[Vec<Int>],
) -> IslResult<Option<(usize, usize)>> {
    for (i, (node, schedule)) in graph.nodes.iter().zip(rows).enumerate() {
        ctx.check_tick()?;
        let variables = &schedule[1 + node.n_parameter..];
        for (j, size) in node.sizes.iter().enumerate() {
            ctx.check_tick()?;
            let Some(size) = integer(size) else { continue };
            if variables[j].is_zero() {
                continue;
            }
            let limit = &variables[j].abs() * &size.div_ceil(&Int::from(2));
            for (k, variable) in variables.iter().enumerate() {
                ctx.check_tick()?;
                if j != k && variable.abs() > limit {
                    return Ok(Some((i, j)));
                }
            }
        }
    }
    Ok(None)
}
