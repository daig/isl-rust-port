// Parametric vertex and chamber algorithms from MIT-licensed isl_vertices.c.

use super::{BasicRelationData, RelationCore};
use crate::int::Int;
use crate::math::morph::Morph;
use crate::math::raw_mat::RawMat;
use crate::math::tab::{IneqType, Tab, TabSnap};
use crate::math::{Tick, seq, simplify};
use crate::{BasicSet, Cell, IslError, IslResult, Space, SpaceDim, Vertices};

type Chamber = (BasicSet, Vec<usize>);

struct Geometry {
    vertices: Vec<BasicSet>,
    chambers: Vec<Chamber>,
    dimension: usize,
}

impl Geometry {
    fn empty(dimension: usize) -> Self {
        Self {
            vertices: Vec::new(),
            chambers: Vec::new(),
            dimension,
        }
    }
}

impl BasicSet {
    /// Compute parametric vertices and chamber domains.
    ///
    /// # Panics
    ///
    /// Panics if computation fails or is interrupted.
    #[must_use]
    #[track_caller]
    pub fn compute_vertices(&self) -> Vertices {
        self.try_compute_vertices()
            .expect("parametric vertex computation failed")
    }

    /// Compute parametric vertices and chamber domains.
    ///
    /// # Errors
    ///
    /// Returns an error for local divisions or interruption.
    pub fn try_compute_vertices(&self) -> IslResult<Vertices> {
        let tick = &mut || self.ctx().check_tick();
        let Geometry {
            vertices,
            chambers,
            dimension,
        } = compute(self, tick)?;
        let vertices = vertices
            .into_iter()
            .map(|vertex| {
                tick()?;
                let activity = vertex.clone().try_params()?.set_rational(false);
                Ok((vertex.set_rational(true), Some(activity)))
            })
            .collect::<IslResult<_>>()?;
        let chambers = chambers
            .into_iter()
            .map(|(domain, ids)| {
                tick()?;
                Ok((domain.set_rational(true), ids))
            })
            .collect::<IslResult<_>>()?;
        Ok(Vertices::from_parts_with_dimension(
            self.clone().set_rational(true),
            vertices,
            chambers,
            dimension,
        ))
    }
}

fn compute(set: &BasicSet, tick: &mut Tick<'_>) -> IslResult<Geometry> {
    tick()?;
    let dimension = set.space().dim(SpaceDim::Set).unwrap_or(0);
    if set.plain_is_empty() {
        return Ok(Geometry::empty(dimension));
    }
    if set.local_space().n_div() != 0 {
        return Err(IslError::Invalid(
            "parametric vertices require no local divisions".into(),
        ));
    }
    if set.n_equality() != 0 {
        return lower_dimensional(set, tick);
    }
    if dimension == 0 {
        // Preserve integer constraints until any inverse compression is applied.
        let domain = set.clone().try_params()?;
        return Ok(Geometry {
            vertices: vec![set.clone()],
            chambers: vec![(domain, vec![0])],
            dimension,
        });
    }
    let copy = set.clone().set_rational(true);
    let mut tab = Tab::from_basic_map(copy.core.data(), false, tick)?;
    tab.strict_redundant = true;
    if tab.empty {
        return Ok(Geometry::empty(dimension));
    }
    tab.detect_implicit_equalities(tick)?;
    let mut test = set.clone();
    tab.update_basic_map(RelationCore::make_mut(&mut test.core).data_mut(), tick)?;
    if test.n_equality() != 0 {
        return lower_dimensional(&test, tick);
    }

    let (vertices, domains) = enumerate_vertices(&copy, dimension, &mut tab, tick)?;
    let chambers = compute_chambers(&copy, &domains, tick)?;
    Ok(Geometry {
        vertices,
        chambers,
        dimension,
    })
}

fn lower_dimensional(set: &BasicSet, tick: &mut Tick<'_>) -> IslResult<Geometry> {
    let morph = Morph::full_compression(set.core.clone(), set.ctx().gbr(), tick)?;
    let compressed = BasicSet::from_core(morph.apply_basic_set(set.core.clone(), tick)?);
    let mut geometry = compute(&compressed, tick)?;
    let inverse = morph.inverse();
    let params = inverse.clone().dom_params(tick)?.ran_params(tick)?;
    for vertex in &mut geometry.vertices {
        tick()?;
        *vertex = BasicSet::from_core(inverse.apply_basic_set(vertex.core.clone(), tick)?);
    }
    for (domain, _) in &mut geometry.chambers {
        tick()?;
        *domain = BasicSet::from_core(params.apply_basic_set(domain.core.clone(), tick)?);
    }
    Ok(geometry)
}

#[derive(Clone, Copy)]
enum Selection {
    Unselected,
    Selected(TabSnap),
    Deselected,
}

struct Facets<'a> {
    set: &'a BasicSet,
    selection: Vec<Selection>,
    rows: RawMat,
    selected: usize,
}

impl Facets<'_> {
    fn try_select(&mut self, level: usize, tab: &mut Tab, tick: &mut Tick<'_>) -> IslResult<()> {
        if tab.is_redundant(level) {
            return Ok(());
        }
        let row = self.set.core.data().ineq.row(level);
        let coefficients = &row[1 + self.set.space().n_param()..];
        if !seq::any_non_zero(coefficients) {
            return Ok(());
        }
        let n = self.selected + 1;
        self.rows
            .row_mut(self.selected)
            .clone_from_slice(coefficients);
        let matrix = self.rows.submatrix(0..n, 0..self.rows.columns()).to_owned();
        if matrix.try_rank(tick)? != n {
            return Ok(());
        }

        let snap = tab.snap();
        tab.select_facet(level, tick)?;
        if !tab.empty {
            let mut duplicate = false;
            for (i, selection) in self.selection[..level].iter().enumerate() {
                tick()?;
                if matches!(selection, Selection::Deselected)
                    && (tab.is_equality(i)
                        || (!tab.is_redundant(i) && tab.tab_sign_of_max(i, tick)? <= 0))
                {
                    duplicate = true;
                    break;
                }
            }
            if !duplicate {
                self.selection[level] = Selection::Selected(snap);
                self.selected = n;
                return Ok(());
            }
        }
        tab.rollback(snap, tick)?;
        Ok(())
    }
}

fn enumerate_vertices(
    set: &BasicSet,
    dimension: usize,
    tab: &mut Tab,
    tick: &mut Tick<'_>,
) -> IslResult<(Vec<BasicSet>, Vec<BasicSet>)> {
    let count = set.n_inequality();
    let mut facets = Facets {
        set,
        selection: vec![Selection::Unselected; count],
        rows: RawMat::zero(dimension, dimension),
        selected: 0,
    };
    let mut level = 0;
    let mut enter = true;
    let mut vertices = Vec::new();
    let mut domains = Vec::new();

    loop {
        tick()?;
        if level == count || (!enter && !matches!(facets.selection[level], Selection::Selected(_)))
        {
            if level == 0 {
                break;
            }
            level -= 1;
            enter = false;
            continue;
        }
        if enter {
            facets.selection[level] = Selection::Unselected;
            facets.try_select(level, tab, tick)?;
        } else if let Selection::Selected(snap) = facets.selection[level] {
            tab.rollback(snap, tick)?;
            facets.selection[level] = Selection::Deselected;
            facets.selected -= 1;
        }
        if facets.selected == dimension {
            if tab.n_dead == dimension {
                tab.detect_implicit_equalities(tick)?;
                let vertex = extract_set(set.space(), set.core.data().clone(), tab, tick)?;
                let domain = vertex.clone().try_params()?;
                if domain.n_equality() == 0 {
                    vertices.push(vertex);
                    domains.push(domain);
                }
            }
            enter = false;
        } else {
            level += 1;
            enter = true;
        }
    }
    vertices.reverse();
    domains.reverse();
    Ok((vertices, domains))
}

fn extract_set(
    space: &Space,
    data: BasicRelationData,
    tab: &Tab,
    tick: &mut Tick<'_>,
) -> IslResult<BasicSet> {
    let mut core = RelationCore::from_data(space.clone(), data);
    let data = RelationCore::make_mut(&mut core).data_mut();
    tab.update_basic_map(data, tick)?;
    simplify::simplify(data, &mut *tick)?;
    simplify::finalize(data, &mut *tick)?;
    Ok(BasicSet::from_core(core))
}

fn covers_sample(domain: &BasicSet, sample: &[Int], tick: &mut Tick<'_>) -> IslResult<bool> {
    let rows = &domain.core.data().ineq;
    for i in 0..rows.rows() {
        tick()?;
        if seq::inner_product(rows.row(i), sample) < 0 {
            return Ok(false);
        }
    }
    Ok(true)
}

fn covers_facet(domain: &BasicSet, tab: &mut Tab, tick: &mut Tick<'_>) -> IslResult<bool> {
    let rows = &domain.core.data().ineq;
    for i in 0..rows.rows() {
        tick()?;
        if tab.ineq_type(rows.row(i), tick)? != IneqType::Redundant {
            return Ok(false);
        }
    }
    Ok(true)
}

fn intersect_interior(tab: &mut Tab, domain: &BasicSet, tick: &mut Tick<'_>) -> IslResult<bool> {
    let rows = &domain.core.data().ineq;
    let snapshot = tab.snap();
    tab.extend_cons(rows.rows());
    for i in 0..rows.rows() {
        tick()?;
        let row = rows.row(i);
        if tab.ineq_type(row, tick)? != IneqType::Redundant {
            tab.add_ineq(row, tick)?;
            if tab.empty {
                break;
            }
        }
    }
    tab.detect_implicit_equalities(tick)?;
    if tab.empty || tab.n_dead != 0 {
        tab.rollback(snapshot, tick)?;
        return Ok(false);
    }
    Ok(true)
}

fn chamber_set(tab: &Tab, space: &Space, tick: &mut Tick<'_>) -> IslResult<BasicSet> {
    extract_set(
        space,
        tab.bmap.clone().expect("tracked chamber tableau"),
        tab,
        tick,
    )
}

fn unfreeze(tab: &mut Tab) -> usize {
    let mut frozen = 0;
    for constraint in tab
        .con
        .iter_mut()
        .take_while(|constraint| constraint.frozen)
    {
        constraint.frozen = false;
        frozen += 1;
    }
    frozen
}

fn restore_frozen(tab: &mut Tab, frozen: usize) {
    for constraint in &mut tab.con[..frozen] {
        constraint.frozen = true;
    }
}

struct PendingFacet {
    tab: Tab,
    domain: BasicSet,
    opposite: Vec<Int>,
}

fn collect_facets(
    pending: &mut Vec<PendingFacet>,
    tab: &mut Tab,
    space: &Space,
    initial: bool,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    let snapshot = tab.snap();
    for i in 0..tab.con.len() {
        tick()?;
        if tab.con[i].frozen || tab.con[i].is_redundant {
            continue;
        }
        tab.select_facet(i, tick)?;
        let frozen = unfreeze(tab);
        tab.detect_redundant(tick)?;
        let data = tab.bmap.as_ref().expect("tracked chamber tableau");
        let opposite = data.ineq.row(i).iter().map(core::ops::Neg::neg).collect();
        let domain = chamber_set(tab, space, tick)?.sort_constraints();
        let mut matching = None;
        if !initial {
            for (index, other) in pending.iter().enumerate().rev() {
                tick()?;
                if domain.plain_is_equal(&other.domain) {
                    matching = Some(index);
                    break;
                }
            }
        }
        if let Some(index) = matching {
            pending.remove(index);
        } else {
            pending.push(PendingFacet {
                tab: tab.clone(),
                domain,
                opposite,
            });
        }
        restore_frozen(tab, frozen);
        tab.rollback(snapshot, tick)?;
    }
    Ok(())
}

fn compute_chambers(
    set: &BasicSet,
    domains: &[BasicSet],
    tick: &mut Tick<'_>,
) -> IslResult<Vec<Chamber>> {
    let parameters = set.clone().try_params()?;
    if parameters.n_equality() != 0 {
        return Err(IslError::Internal(
            "expected full-dimensional chamber parameters".into(),
        ));
    }
    let space = parameters.space();
    let mut tab = Tab::from_basic_map(parameters.core.data(), true, tick)?;
    for i in 0..parameters.n_inequality() {
        tick()?;
        tab.freeze_constraint(i);
    }
    let snapshot = tab.snap();
    let sample = tab.get_sample_value();
    let mut chambers = Vec::new();
    let mut pending = Vec::new();
    let mut facet: Option<PendingFacet> = None;
    loop {
        tick()?;
        if let Some(facet) = &facet {
            tab.rollback(snapshot, tick)?;
            tab.add_ineq(&facet.opposite, tick)?;
            tab.freeze_constraint(tab.con.len() - 1);
        }
        let mut active = Vec::new();
        for (i, domain) in domains.iter().enumerate() {
            tick()?;
            let touches = if let Some(facet) = &mut facet {
                covers_facet(domain, &mut facet.tab, tick)?
            } else {
                covers_sample(domain, &sample, tick)?
            };
            if touches && intersect_interior(&mut tab, domain, tick)? {
                active.push(i);
            }
        }
        tab.detect_redundant(tick)?;
        let chamber_snapshot = tab.snap();
        let frozen = unfreeze(&mut tab);
        tab.detect_redundant(tick)?;
        chambers.push((chamber_set(&tab, space, tick)?, active));
        restore_frozen(&mut tab, frozen);
        tab.rollback(chamber_snapshot, tick)?;
        collect_facets(&mut pending, &mut tab, space, facet.is_none(), tick)?;
        facet = pending.pop();
        if facet.is_none() {
            break;
        }
    }
    chambers.reverse();
    Ok(chambers)
}

pub(crate) fn interior_point(domain: &BasicSet, tick: &mut Tick<'_>) -> IslResult<Vec<Int>> {
    let data = domain.core.data();
    let dim = data.layout().variable_width() + 1;
    let mut tab = Tab::alloc(data.eq.rows() + data.ineq.rows() + 1, dim, false);
    tab.mark_rational();
    let mut row = vec![Int::zero(); dim + 1];
    for i in 0..data.eq.rows() {
        tick()?;
        row[1..].clone_from_slice(data.eq.row(i));
        tab.tab_add_eq(&row, tick)?;
    }
    row[0] = Int::from(-1);
    for i in 0..data.ineq.rows() {
        tick()?;
        row[1..].clone_from_slice(data.ineq.row(i));
        tab.add_ineq(&row, tick)?;
    }
    seq::clr(&mut row);
    row[1] = Int::one();
    tab.add_ineq(&row, tick)?;
    if tab.empty {
        return Err(IslError::Internal("cannot find chamber interior".into()));
    }
    Ok(tab.get_sample_value().into_iter().skip(1).collect())
}

pub(crate) fn tighten_outward(
    domain: BasicSet,
    interior: &[Int],
    tick: &mut Tick<'_>,
) -> IslResult<BasicSet> {
    let mut domain = domain.set_rational(false);
    let data = RelationCore::make_mut(&mut domain.core).data_mut();
    for i in 0..data.ineq.rows() {
        tick()?;
        let row = data.ineq.row_mut(i);
        let value = seq::inner_product(row, interior);
        if value < 0
            || (value.is_zero()
                && row[1..]
                    .iter()
                    .find(|v| !v.is_zero())
                    .is_some_and(|v| v < &Int::zero()))
        {
            row[0] -= &Int::one();
        }
    }
    simplify::simplify(data, &mut *tick)?;
    simplify::finalize(data, &mut *tick)?;
    Ok(domain)
}

fn vertex_on_facet(vertex: &BasicSet, facet: &[Int], tick: &mut Tick<'_>) -> IslResult<bool> {
    let mut row = facet.to_vec();
    let equalities = &vertex.core.data().eq;
    for i in 0..equalities.rows() {
        tick()?;
        let equality = equalities.row(i);
        if let Some(pivot) = seq::last_non_zero(equality) {
            seq::elim(&mut row, equality, pivot, None);
        }
    }
    Ok(!seq::any_non_zero(&row))
}

pub(crate) fn triangulate(
    cell: &Cell,
    vertices: &Vertices,
    dimension: usize,
    f: &mut dyn FnMut(Cell) -> IslResult<()>,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    let ids = cell.vertex_ids();
    if ids.len() == dimension + 1 {
        tick()?;
        return f(cell.clone());
    }
    let source = vertices.source();
    let data = source.core.data();
    let first = 1 + source.space().n_param();
    let end = 1 + source.space().total_dim();
    let mut facets = Vec::new();
    for i in 0..data.ineq.rows() {
        tick()?;
        let row = data.ineq.row(i);
        if !seq::any_non_zero(&row[first..end]) {
            continue;
        }
        let incident = ids
            .iter()
            .map(|&id| {
                tick()?;
                vertex_on_facet(vertices.vertex(id).set(), row, tick)
            })
            .collect::<IslResult<Vec<_>>>()?;
        if incident.iter().any(|&on_facet| !on_facet) {
            facets.push(incident);
        }
    }
    let mut picked = Vec::with_capacity(dimension + 1);
    let remaining: Vec<_> = (0..ids.len()).collect();
    Triangulation {
        cell,
        vertices,
        dimension,
        facets: &facets,
        f,
    }
    .visit(&mut picked, &remaining, tick)
}

struct Triangulation<'a> {
    cell: &'a Cell,
    vertices: &'a Vertices,
    dimension: usize,
    facets: &'a [Vec<bool>],
    f: &'a mut dyn FnMut(Cell) -> IslResult<()>,
}

impl Triangulation<'_> {
    fn visit(
        &mut self,
        picked: &mut Vec<usize>,
        remaining: &[usize],
        tick: &mut Tick<'_>,
    ) -> IslResult<()> {
        tick()?;
        let total = picked.len() + remaining.len();
        if total == self.dimension + 1 {
            let ids = picked
                .iter()
                .chain(remaining)
                .map(|&i| self.cell.vertex_ids()[i])
                .collect();
            return (self.f)(Cell::from_parts(
                self.vertices,
                self.cell.domain().clone(),
                ids,
            ));
        }
        if total < self.dimension + 1 {
            return Ok(());
        }
        let (&first, rest) = remaining
            .split_first()
            .expect("nonsimplex needs another vertex");
        picked.push(first);
        let mut faces = Vec::new();
        for facet in self.facets {
            tick()?;
            if facet[first] {
                continue;
            }
            let mut face = Vec::new();
            for &i in rest {
                tick()?;
                if facet[i] {
                    face.push(i);
                }
            }
            if !face.is_empty() && !faces.contains(&face) {
                self.visit(picked, &face, tick)?;
                faces.push(face);
            }
        }
        picked.pop();
        Ok(())
    }
}
