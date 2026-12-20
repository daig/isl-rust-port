use crate::SpaceTuple;
use crate::aff::{multi_result_tuple, parameters_match, tuples_match};
use crate::relation::{interior_point, tighten_outward, triangulate};
use crate::{Aff, BasicSet, Context, IslResult, MultiAff, MultiVal, Space, SpaceDim, Val};
use core::fmt;
use std::rc::Rc;

struct FixedBoxInner {
    offset: MultiAff,
    size: MultiVal,
}

impl Clone for FixedBoxInner {
    fn clone(&self) -> Self {
        Self {
            offset: self.offset.clone(),
            size: self.size.clone(),
        }
    }
}

/// A half-open box `[offset, offset + size)`.
///
/// NaN offsets represent failure to find a fixed-size box.
pub struct FixedBox(Rc<FixedBoxInner>);

impl Clone for FixedBox {
    fn clone(&self) -> Self {
        Self(Rc::clone(&self.0))
    }
}

impl FixedBox {
    #[must_use]
    #[track_caller]
    pub(crate) fn new(offset: MultiAff, size: MultiVal) -> Self {
        offset.ctx().assert_same(size.ctx());
        assert_eq!(offset.len(), size.len(), "fixed-box arity mismatch");
        assert!(
            size.space().is_set()
                && size.space().n_param() == 0
                && tuples_match(
                    offset.space(),
                    multi_result_tuple(offset.space()),
                    size.space(),
                    SpaceTuple::Set,
                ),
            "fixed-box offset and size spaces disagree"
        );
        Self(crate::cow::new(FixedBoxInner { offset, size }))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.0.offset.ctx()
    }

    #[must_use]
    pub fn offset(&self) -> &MultiAff {
        &self.0.offset
    }

    #[must_use]
    pub fn size(&self) -> &MultiVal {
        &self.0.size
    }

    /// The space of the offset mapping.
    #[must_use]
    pub fn space(&self) -> &Space {
        self.offset().space()
    }

    /// Compare the sizes and the affine offsets structurally.
    ///
    /// # Panics
    ///
    /// Panics if the boxes belong to different contexts.
    #[must_use]
    #[track_caller]
    pub fn plain_is_equal(&self, other: &Self) -> bool {
        self.ctx().assert_same(other.ctx());
        self.size().plain_is_equal(other.size()) && self.offset().plain_is_equal(other.offset())
    }

    /// Whether the offsets contain valid information.
    #[must_use]
    pub fn is_valid(&self) -> bool {
        self.offset().iter().all(|value| !value.is_nan())
    }
}

impl fmt::Debug for FixedBox {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FixedBox")
            .field("offset", &self.0.offset)
            .field("size", &self.0.size)
            .finish()
    }
}

struct StrideInfoInner {
    stride: Val,
    offset: Aff,
}

impl Clone for StrideInfoInner {
    fn clone(&self) -> Self {
        Self {
            stride: self.stride.clone(),
            offset: self.offset.clone(),
        }
    }
}

/// Exact stride data representing `offset + stride * k`.
pub struct StrideInfo(Rc<StrideInfoInner>);

impl Clone for StrideInfo {
    fn clone(&self) -> Self {
        Self(Rc::clone(&self.0))
    }
}

impl StrideInfo {
    #[must_use]
    #[track_caller]
    pub(crate) fn new(stride: Val, offset: Aff) -> Self {
        stride.ctx().assert_same(offset.ctx());
        assert!(
            stride.is_integer() && stride.is_positive(),
            "stride must be a positive integer"
        );
        assert!(!offset.is_nan(), "stride offset cannot be NaN");
        Self(crate::cow::new(StrideInfoInner { stride, offset }))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.0.stride.ctx()
    }

    #[must_use]
    pub fn stride(&self) -> Val {
        self.0.stride.clone()
    }

    #[must_use]
    pub fn offset(&self) -> &Aff {
        &self.0.offset
    }
}

impl fmt::Debug for StrideInfo {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StrideInfo")
            .field("stride", &self.0.stride)
            .field("offset", &self.0.offset)
            .finish()
    }
}

struct ParametricVertex {
    vertex: BasicSet,
    activity_domain: Option<BasicSet>,
}

impl Clone for ParametricVertex {
    fn clone(&self) -> Self {
        Self {
            vertex: self.vertex.clone(),
            activity_domain: self.activity_domain.clone(),
        }
    }
}

#[derive(Clone)]
struct Chamber {
    domain: BasicSet,
    vertex_ids: Vec<usize>,
}

struct VerticesInner {
    source: BasicSet,
    vertices: Vec<ParametricVertex>,
    chambers: Vec<Chamber>,
    dimension: usize,
}

impl Clone for VerticesInner {
    fn clone(&self) -> Self {
        Self {
            source: self.source.clone(),
            vertices: self.vertices.clone(),
            chambers: self.chambers.clone(),
            dimension: self.dimension,
        }
    }
}

/// Validated parametric vertices and chamber decomposition for one rational basic set.
pub struct Vertices(Rc<VerticesInner>);

impl Clone for Vertices {
    fn clone(&self) -> Self {
        Self(Rc::clone(&self.0))
    }
}

macro_rules! visit {
    ($name:ident, $try_name:ident, $item:ty, $doc:literal) => {
        #[doc = $doc]
        ///
        /// # Panics
        ///
        /// Panics if computation is interrupted or fails.
        #[track_caller]
        pub fn $name(&self, mut f: impl FnMut($item)) {
            self.$try_name(|item| {
                f(item);
                Ok(())
            })
            .expect(concat!(stringify!($name), " failed"));
        }
    };
}

impl Vertices {
    #[must_use]
    #[track_caller]
    pub(crate) fn from_parts(
        source: BasicSet,
        vertices: Vec<(BasicSet, Option<BasicSet>)>,
        chambers: Vec<(BasicSet, Vec<usize>)>,
    ) -> Self {
        for (vertex, activity) in &vertices {
            source.ctx().assert_same(vertex.ctx());
            if let Some(activity) = activity {
                source.ctx().assert_same(activity.ctx());
            }
        }
        for (domain, _) in &chambers {
            source.ctx().assert_same(domain.ctx());
        }
        assert!(source.is_rational(), "vertices source must be rational");
        for (vertex, activity) in &vertices {
            assert_eq!(source.space(), vertex.space(), "vertex space mismatch");
            assert!(vertex.is_rational(), "vertex set must be rational");
            if let Some(activity) = activity {
                validate_activity_domain(source.space(), activity.space());
            }
        }
        for (domain, ids) in &chambers {
            validate_activity_domain(source.space(), domain.space());
            assert!(
                ids.iter().all(|id| *id < vertices.len()),
                "chamber references an unknown vertex"
            );
        }
        let dimension = source.space().dim(SpaceDim::Set).unwrap_or(0);
        Self(crate::cow::new(VerticesInner {
            source,
            dimension,
            vertices: vertices
                .into_iter()
                .map(|(vertex, activity_domain)| ParametricVertex {
                    vertex,
                    activity_domain,
                })
                .collect(),
            chambers: chambers
                .into_iter()
                .map(|(domain, vertex_ids)| Chamber { domain, vertex_ids })
                .collect(),
        }))
    }

    pub(crate) fn from_parts_with_dimension(
        source: BasicSet,
        vertices: Vec<(BasicSet, Option<BasicSet>)>,
        chambers: Vec<(BasicSet, Vec<usize>)>,
        dimension: usize,
    ) -> Self {
        let mut result = Self::from_parts(source, vertices, chambers);
        crate::cow::make_mut(&mut result.0).dimension = dimension;
        result
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.0.source.ctx()
    }

    #[must_use]
    pub fn source(&self) -> &BasicSet {
        &self.0.source
    }

    #[must_use]
    pub fn n_vertex(&self) -> usize {
        self.0.vertices.len()
    }

    #[must_use]
    pub fn n_cell(&self) -> usize {
        self.0.chambers.len()
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `id` is not a vertex in this collection.
    pub fn vertex(&self, id: usize) -> Vertex {
        assert!(id < self.n_vertex(), "vertex ID out of bounds");
        Vertex {
            vertices: Rc::clone(&self.0),
            id,
        }
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside the cell collection.
    pub fn cell(&self, position: usize) -> Cell {
        let chamber = self
            .0
            .chambers
            .get(position)
            .expect("cell position out of bounds");
        Cell::from_parts(self, chamber.domain.clone(), chamber.vertex_ids.clone())
    }

    visit!(
        foreach_vertex,
        try_foreach_vertex,
        Vertex,
        "Visit each parametric vertex."
    );

    /// Visit each parametric vertex.
    ///
    /// # Errors
    ///
    /// Returns an error on interruption or callback failure.
    pub fn try_foreach_vertex(&self, mut f: impl FnMut(Vertex) -> IslResult<()>) -> IslResult<()> {
        self.ctx().check_tick()?;
        for id in 0..self.n_vertex() {
            self.ctx().check_tick()?;
            f(self.vertex(id))?;
        }
        Ok(())
    }

    visit!(
        foreach_cell,
        try_foreach_cell,
        Cell,
        "Visit each rational chamber."
    );

    /// Visit each rational chamber.
    ///
    /// # Errors
    ///
    /// Returns an error on interruption or callback failure.
    pub fn try_foreach_cell(&self, mut f: impl FnMut(Cell) -> IslResult<()>) -> IslResult<()> {
        self.ctx().check_tick()?;
        for position in 0..self.n_cell() {
            self.ctx().check_tick()?;
            f(self.cell(position))?;
        }
        Ok(())
    }

    visit!(
        foreach_disjoint_cell,
        try_foreach_disjoint_cell,
        Cell,
        "Visit the integer chambers with shared boundaries assigned to one chamber."
    );

    /// Visit the integer chambers with shared boundaries assigned to one chamber.
    ///
    /// # Errors
    ///
    /// Returns an error on interruption or callback failure.
    pub fn try_foreach_disjoint_cell(
        &self,
        mut f: impl FnMut(Cell) -> IslResult<()>,
    ) -> IslResult<()> {
        let tick = &mut || self.ctx().check_tick();
        tick()?;
        let Some((first, rest)) = self.0.chambers.split_first() else {
            return Ok(());
        };
        let interior = if rest.is_empty() {
            Vec::new()
        } else {
            interior_point(&first.domain, tick)?
        };
        f(Cell::from_parts(
            self,
            first.domain.clone().set_rational(false),
            first.vertex_ids.clone(),
        ))?;
        for chamber in rest {
            tick()?;
            let domain = tighten_outward(chamber.domain.clone(), &interior, tick)?;
            f(Cell::from_parts(self, domain, chamber.vertex_ids.clone()))?;
        }
        Ok(())
    }
}

impl fmt::Debug for Vertices {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Vertices")
            .field("source", &self.0.source)
            .field("vertex_count", &self.0.vertices.len())
            .field("cell_count", &self.0.chambers.len())
            .finish()
    }
}

/// A shared view of one indexed parametric vertex (`isl_vertex` in C).
pub struct Vertex {
    vertices: Rc<VerticesInner>,
    id: usize,
}

impl Clone for Vertex {
    fn clone(&self) -> Self {
        Self {
            vertices: Rc::clone(&self.vertices),
            id: self.id,
        }
    }
}

impl Vertex {
    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.vertices.source.ctx()
    }

    #[must_use]
    pub fn id(&self) -> usize {
        self.id
    }

    #[must_use]
    pub fn set(&self) -> &BasicSet {
        &self.vertices.vertices[self.id].vertex
    }

    /// Return the materialized parameter activity domain, if available.
    ///
    /// It may be absent until the projection of the vertex set onto the
    /// parameter space has been computed.
    #[must_use]
    pub fn activity_domain(&self) -> Option<&BasicSet> {
        self.vertices.vertices[self.id].activity_domain.as_ref()
    }

    /// Return the integer parameter domain where this vertex is active.
    ///
    /// # Panics
    ///
    /// Panics if computation fails or is interrupted.
    #[must_use]
    #[track_caller]
    pub fn domain(&self) -> BasicSet {
        self.try_domain().expect("vertex domain computation failed")
    }

    /// Return the integer parameter domain where this vertex is active.
    ///
    /// # Errors
    ///
    /// Returns an error on interruption.
    pub fn try_domain(&self) -> IslResult<BasicSet> {
        self.ctx().check_tick()?;
        if let Some(domain) = self.activity_domain() {
            return Ok(domain.clone());
        }
        Ok(self.set().clone().try_params()?.set_rational(false))
    }

    /// Return the vertex coordinates as affine expressions in the parameters.
    ///
    /// # Panics
    ///
    /// Panics if computation fails or is interrupted.
    #[must_use]
    #[track_caller]
    pub fn expr(&self) -> MultiAff {
        self.try_expr()
            .expect("vertex expression computation failed")
    }

    /// Return the vertex coordinates as affine expressions in the parameters.
    ///
    /// # Errors
    ///
    /// Returns an error if the coordinates cannot be extracted or on interruption.
    pub fn try_expr(&self) -> IslResult<MultiAff> {
        let set = self.set();
        if set.space().is_params() {
            self.ctx().check_tick()?;
            return Ok(MultiAff::zero(set.space().clone()));
        }
        MultiAff::try_from_basic_set_equalities(set.clone())
    }
}

impl fmt::Debug for Vertex {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Vertex")
            .field("id", &self.id)
            .finish_non_exhaustive()
    }
}

/// A parameter domain and its active vertex IDs, sharing the vertex collection.
pub struct Cell {
    vertices: Rc<VerticesInner>,
    domain: BasicSet,
    vertex_ids: Vec<usize>,
}

impl Clone for Cell {
    fn clone(&self) -> Self {
        Self {
            vertices: Rc::clone(&self.vertices),
            domain: self.domain.clone(),
            vertex_ids: self.vertex_ids.clone(),
        }
    }
}

impl Cell {
    /// Construct a cell, including one with a tightened domain or a subset of
    /// the vertices of the original chamber.
    #[must_use]
    #[track_caller]
    pub(crate) fn from_parts(
        vertices: &Vertices,
        domain: BasicSet,
        vertex_ids: Vec<usize>,
    ) -> Self {
        validate_activity_domain(vertices.source().space(), domain.space());
        assert!(
            vertex_ids.iter().all(|id| *id < vertices.n_vertex()),
            "cell references an unknown vertex"
        );
        Self {
            vertices: Rc::clone(&vertices.0),
            domain,
            vertex_ids,
        }
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.domain.ctx()
    }

    #[must_use]
    pub fn domain(&self) -> &BasicSet {
        &self.domain
    }

    #[must_use]
    pub fn vertex_ids(&self) -> &[usize] {
        &self.vertex_ids
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside this cell's vertex list.
    pub fn vertex(&self, position: usize) -> Vertex {
        let id = *self
            .vertex_ids
            .get(position)
            .expect("cell vertex position out of bounds");
        Vertex {
            vertices: Rc::clone(&self.vertices),
            id,
        }
    }

    visit!(
        foreach_vertex,
        try_foreach_vertex,
        Vertex,
        "Visit the vertices active in this chamber."
    );

    /// Visit the vertices active in this chamber.
    ///
    /// # Errors
    ///
    /// Returns an error on interruption or callback failure.
    pub fn try_foreach_vertex(&self, mut f: impl FnMut(Vertex) -> IslResult<()>) -> IslResult<()> {
        self.ctx().check_tick()?;
        for position in 0..self.vertex_ids.len() {
            self.ctx().check_tick()?;
            f(self.vertex(position))?;
        }
        Ok(())
    }

    visit!(
        foreach_simplex,
        try_foreach_simplex,
        Cell,
        "Triangulate the chamber and visit each simplex."
    );

    /// Triangulate the chamber and visit each simplex.
    ///
    /// # Errors
    ///
    /// Returns an error on interruption or callback failure.
    pub fn try_foreach_simplex(&self, mut f: impl FnMut(Cell) -> IslResult<()>) -> IslResult<()> {
        triangulate(
            self,
            &Vertices(Rc::clone(&self.vertices)),
            self.vertices.dimension,
            &mut f,
            &mut || self.ctx().check_tick(),
        )
    }
}

impl fmt::Debug for Cell {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Cell")
            .field("domain", &self.domain)
            .field("vertex_ids", &self.vertex_ids)
            .finish_non_exhaustive()
    }
}

fn validate_activity_domain(source: &Space, domain: &Space) {
    source.ctx().assert_same(domain.ctx());
    assert!(
        domain.is_params(),
        "activity domain must be a parameter set"
    );
    assert!(
        parameters_match(source, domain),
        "activity domain has a different parameter space"
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_support::assert_panics;
    use crate::{Constraint, IntoVal, LocalSpace, MapSpace, SetSpace, SpaceDim};
    use std::fmt::Write;
    use std::panic::{AssertUnwindSafe, catch_unwind};

    fn set_space(ctx: &Context, dimensions: usize) -> SetSpace {
        SetSpace::try_from_space(ctx.set_space(0, dimensions)).expect("set space")
    }

    #[test]
    fn fixed_box_accepts_parameter_free_sizes_and_nan_offsets() {
        Context::with(|ctx| {
            let domain = crate::LocalSpace::from(ctx.set_space(1, 1));
            let space = ctx.map_space(1, 1, 1);
            let offset =
                MultiAff::new_in_space(space.clone(), vec![Aff::zero_on_domain(domain.clone())]);
            let size = MultiVal::zero(set_space(&ctx, 1));
            let initialized = FixedBox::new(offset, size);
            assert!(initialized.size().at(0).is_zero());
            assert!(initialized.is_valid());

            let offset = MultiAff::new_in_space(space, vec![Aff::nan_on_domain(domain)]);
            let size = MultiVal::new(set_space(&ctx, 1), vec![ctx.val_infty()]);
            let invalidated = FixedBox::new(offset, size);
            assert!(invalidated.offset().at(0).is_nan());
            assert!(invalidated.size().at(0).is_pos_infinity());
            assert!(!invalidated.is_valid());
        });
    }

    #[test]
    fn stride_info_rejects_fractional_stride() {
        Context::with(|ctx| {
            let offset = Aff::zero_on_domain(crate::LocalSpace::from(ctx.set_space(0, 1)));
            assert!(
                catch_unwind(AssertUnwindSafe(|| {
                    StrideInfo::new(ctx.val_fraction(3, 2), offset)
                }))
                .is_err()
            );
        });
    }

    fn describe_box(result: &mut String, fixed_box: &FixedBox) {
        let offset_space = fixed_box.offset().space();
        let size_space = fixed_box.size().space();
        let range = if offset_space.is_map() {
            offset_space.clone().range_raw()
        } else {
            offset_space.clone()
        };
        let expected = range.clone().drop_dims(SpaceDim::Param, 0, range.n_param());
        let extent = fixed_box.size().at(0);
        let extent = if extent.is_pos_infinity() {
            String::from("+inf")
        } else {
            extent.to_i64().unwrap().to_string()
        };
        writeln!(
            result,
            "BOX|{},{},{},{},{},{}",
            u8::from(fixed_box.is_valid()),
            u8::from(offset_space.is_map()),
            offset_space.n_param(),
            size_space.n_param(),
            u8::from(size_space == &expected),
            extent,
        )
        .unwrap();
    }

    fn describe_cell(result: &mut String, label: &str, cell: &Cell) {
        let valid_ids = cell.vertex_ids().iter().enumerate().all(|(position, id)| {
            !cell.vertex_ids()[..position].contains(id) && cell.vertex(position).id() == *id
        });
        writeln!(
            result,
            "{label}|{},{},{},{}",
            u8::from(cell.domain().space().is_params()),
            u8::from(cell.domain().is_rational()),
            cell.vertex_ids().len(),
            u8::from(valid_ids),
        )
        .unwrap();
    }

    fn describe_box_and_stride_fixtures(ctx: &Context, result: &mut String) {
        let space = ctx
            .map_space(1, 1, 1)
            .set_dim_name(SpaceDim::Param, 0, "p")
            .set_tuple_name(SpaceTuple::In, "D")
            .set_tuple_name(SpaceTuple::Out, "R");
        let local = LocalSpace::from(space.clone().domain_raw());
        let size_space =
            SetSpace::try_from_space(ctx.set_space(0, 1).set_tuple_name(SpaceTuple::Set, "R"))
                .unwrap();
        let bounded = FixedBox::new(
            MultiAff::new_in_space(
                space.clone(),
                vec![Aff::from_coefficients(
                    local.clone(),
                    1,
                    ctx.int_vec([0, 1, 1]),
                )],
            ),
            MultiVal::new(size_space.clone(), vec![ctx.val(4)]),
        );
        describe_box(result, &bounded);
        let initialized = FixedBox::new(
            MultiAff::new_in_space(space.clone(), vec![Aff::zero_on_domain(local.clone())]),
            MultiVal::zero(size_space.clone()),
        );
        describe_box(result, &initialized);
        let invalidated = FixedBox::new(
            MultiAff::new_in_space(space.clone(), vec![Aff::nan_on_domain(local)]),
            MultiVal::new(size_space.clone(), vec![ctx.val_infty()]),
        );
        describe_box(result, &invalidated);
        let parameters = LocalSpace::from(space.clone().params());
        let set = FixedBox::new(
            MultiAff::new_in_space(
                space.range_raw(),
                vec![Aff::from_coefficients(parameters, 1, ctx.int_vec([0, 1]))],
            ),
            MultiVal::new(size_space, vec![ctx.val(4)]),
        );
        describe_box(result, &set);

        let stride = StrideInfo::new(
            ctx.val(3),
            Aff::zero_on_domain(LocalSpace::from(ctx.set_space(0, 1))),
        );
        writeln!(
            result,
            "STRIDE|{},{},{}",
            u8::from(stride.stride().is_integer()),
            u8::from(stride.offset().is_nan()),
            stride.stride().to_i64().unwrap(),
        )
        .unwrap();
    }

    #[test]
    fn derived_geometry_matches_c_fixture() {
        Context::with(|ctx| {
            let mut result = String::new();
            describe_box_and_stride_fixtures(&ctx, &mut result);
            let square = ctx.set_space(1, 2).set_dim_name(SpaceDim::Param, 0, "p");
            let local = LocalSpace::from(square.clone());
            let source = BasicSet::from_constraints(
                local.clone(),
                [[0, 0, 1, 0], [0, 1, -1, 0], [0, 0, 0, 1], [0, 1, 0, -1]]
                    .into_iter()
                    .map(|row| Constraint::inequality(local.clone(), ctx.int_vec(row)))
                    .collect(),
            )
            .set_rational(true);
            let vertices = [(0, 0), (1, 0), (0, 1), (1, 1)]
                .into_iter()
                .map(|(x, y)| {
                    let vertex = BasicSet::from_constraints(
                        local.clone(),
                        vec![
                            Constraint::equality(local.clone(), ctx.int_vec([0, -x, 1, 0])),
                            Constraint::equality(local.clone(), ctx.int_vec([0, -y, 0, 1])),
                            Constraint::inequality(local.clone(), ctx.int_vec([0, 1, 0, 0])),
                        ],
                    )
                    .set_rational(true);
                    (vertex, None)
                })
                .collect();
            let params = LocalSpace::from(square.params());
            let domain = BasicSet::from_constraints(
                params.clone(),
                vec![Constraint::inequality(params.clone(), ctx.int_vec([0, 1]))],
            )
            .set_rational(true);
            let vertices =
                Vertices::from_parts(source, vertices, vec![(domain.clone(), vec![0, 1, 2, 3])]);
            let absent = (0..vertices.n_vertex())
                .filter(|id| vertices.vertex(*id).activity_domain().is_none())
                .count();
            writeln!(
                result,
                "VERTICES|{},{},{}",
                vertices.n_vertex(),
                vertices.n_cell(),
                absent,
            )
            .unwrap();
            let chamber = vertices.cell(0);
            describe_cell(&mut result, "CELL", &chamber);
            let integral = domain.set_rational(false);
            let disjoint = Cell::from_parts(&vertices, integral.clone(), vec![0, 1, 2, 3]);
            describe_cell(&mut result, "DISJOINT", &disjoint);
            let simplices = [
                Cell::from_parts(&vertices, integral.clone(), vec![0, 1, 3]),
                Cell::from_parts(&vertices, integral, vec![0, 2, 3]),
            ];
            for simplex in &simplices {
                describe_cell(&mut result, "SIMPLEX", simplex);
            }
            assert_eq!(
                result.trim_end(),
                include_str!("../tests/fixtures/derived_geometry.txt").trim_end()
            );

            let tightened = BasicSet::from_constraints(
                params.clone(),
                vec![Constraint::inequality(params, ctx.int_vec([-1, 1]))],
            );
            let derived_cell = Cell::from_parts(&vertices, tightened.clone(), vec![3, 1]);
            assert!(
                catch_unwind(AssertUnwindSafe(|| {
                    Cell::from_parts(&vertices, tightened.clone(), vec![4])
                }))
                .is_err()
            );
            drop(vertices);
            drop(chamber);
            drop(disjoint);
            drop(simplices);
            assert!(derived_cell.domain().plain_is_equal(&tightened));
            assert_eq!(derived_cell.vertex_ids(), &[3, 1]);
            assert_eq!(derived_cell.vertex(0).id(), 3);
            let retained = derived_cell.clone();
            drop(derived_cell);
            assert_eq!(retained.vertex(1).id(), 1);
        });
    }

    #[test]
    fn result_fixtures_validate_and_views_keep_backing_alive() {
        Context::with(|ctx| {
            let domain_local = crate::LocalSpace::from(ctx.set_space(0, 1));
            let offset_element = Aff::zero_on_domain(domain_local.clone());
            let offset_space = MapSpace::try_from_space(ctx.map_space(0, 1, 1)).expect("map space");
            let offset = MultiAff::new(offset_space, vec![offset_element.clone()]);
            let size = MultiVal::new(set_space(&ctx, 1), vec![ctx.val(4)]);
            let fixed_box = FixedBox::new(offset, size);
            assert_eq!(fixed_box.offset().len(), 1);
            assert_eq!(fixed_box.size().at(0).to_i64(), Some(4));

            let stride = StrideInfo::new(3_i64.into_val(&ctx), offset_element);
            assert_eq!(stride.stride().to_i64(), Some(3));
            assert!(!stride.offset().is_nan());

            let source = BasicSet::universe(set_space(&ctx, 1)).set_rational(true);
            let vertex = BasicSet::from_constraints(
                domain_local,
                vec![Constraint::equality(
                    crate::LocalSpace::from(ctx.set_space(0, 1)),
                    ctx.int_vec([0, 1]),
                )],
            )
            .set_rational(true);
            let activity = BasicSet::universe(
                SetSpace::try_from_space(ctx.params_space(0)).expect("parameter set space"),
            );
            let vertices = Vertices::from_parts(
                source,
                vec![(vertex, Some(activity.clone()))],
                vec![(activity, vec![0])],
            );
            let vertex_view = vertices.vertex(0);
            let cell_view = vertices.cell(0);
            let external = vertex_view.clone();
            drop(vertices);

            assert_eq!(vertex_view.id(), 0);
            assert_eq!(vertex_view.set().n_equality(), 1);
            assert_eq!(cell_view.vertex_ids(), &[0]);
            assert_eq!(cell_view.vertex(0).id(), 0);
            assert_eq!(external.id(), 0);
        });
    }

    #[test]
    fn result_fixtures_reject_invalid_states() {
        Context::with(|ctx| {
            let local = crate::LocalSpace::from(ctx.set_space(1, 1));
            let offset = MultiAff::new(
                MapSpace::try_from_space(ctx.map_space(1, 1, 1)).expect("map space"),
                vec![Aff::zero_on_domain(local.clone())],
            );
            let wrongly_parameterized =
                MultiVal::zero(SetSpace::try_from_space(ctx.set_space(1, 1)).unwrap());
            assert!(
                catch_unwind(AssertUnwindSafe(|| {
                    let _ = FixedBox::new(offset.clone(), wrongly_parameterized);
                }))
                .is_err()
            );
            let wrong_range = MultiVal::zero(
                SetSpace::try_from_space(
                    ctx.set_space(0, 1).set_tuple_name(SpaceTuple::Set, "Other"),
                )
                .unwrap(),
            );
            assert!(
                catch_unwind(AssertUnwindSafe(|| {
                    let _ = FixedBox::new(offset, wrong_range);
                }))
                .is_err()
            );

            assert_panics(|| {
                let _ = StrideInfo::new(ctx.val(0), Aff::zero_on_domain(local));
            });
        });
    }

    #[test]
    fn vertex_and_cell_activity_domains_require_parameter_space() {
        Context::with(|ctx| {
            let source_space = ctx
                .set_space(1, 1)
                .set_dim_name(crate::SpaceDim::Param, 0, "p");
            let source_local = crate::LocalSpace::from(source_space.clone());
            let vertex = BasicSet::from_constraints(
                source_local.clone(),
                vec![Constraint::equality(source_local, ctx.int_vec([0, 1, -1]))],
            )
            .set_rational(true);
            let activity = BasicSet::universe(
                SetSpace::try_from_space(source_space.clone().params()).unwrap(),
            );
            let source = vertex.clone();
            let vertices = Vertices::from_parts(
                source.clone(),
                vec![(vertex.clone(), Some(activity.clone()))],
                vec![(activity.clone(), vec![0])],
            );
            assert!(
                vertices
                    .vertex(0)
                    .activity_domain()
                    .unwrap()
                    .space()
                    .is_params()
            );
            assert!(vertices.cell(0).domain().space().is_params());

            let proper = BasicSet::universe(SetSpace::set_from_params(source_space.params()));
            assert!(
                catch_unwind(AssertUnwindSafe(|| {
                    Vertices::from_parts(
                        source.clone(),
                        vec![(vertex.clone(), Some(proper.clone()))],
                        vec![],
                    )
                }))
                .is_err()
            );
            assert!(
                catch_unwind(AssertUnwindSafe(|| {
                    Vertices::from_parts(
                        source,
                        vec![(vertex, Some(activity))],
                        vec![(proper, vec![0])],
                    )
                }))
                .is_err()
            );
        });
    }
}
