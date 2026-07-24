#[cfg(test)]
use crate::aff::{parameters_match, tuples_match};
use crate::{Aff, BasicSet, Context, Dyn, MultiAff, MultiVal, TupleSpec, Val};
#[cfg(test)]
use crate::{Space, SpaceTuple};
use core::fmt;
use std::rc::Rc;

struct FixedBoxInner<D, R> {
    offset: MultiAff<D, R>,
    size: MultiVal<R>,
}

impl<D, R> Clone for FixedBoxInner<D, R> {
    fn clone(&self) -> Self {
        Self {
            offset: self.offset.clone(),
            size: self.size.clone(),
        }
    }
}

/// A validated half-open box `[offset, offset + size)`.
pub struct FixedBox<D = Dyn, R = Dyn>(Rc<FixedBoxInner<D, R>>);

impl<D, R> Clone for FixedBox<D, R> {
    fn clone(&self) -> Self {
        Self(Rc::clone(&self.0))
    }
}

impl<D: TupleSpec, R: TupleSpec> FixedBox<D, R> {
    #[must_use]
    #[cfg(test)]
    #[track_caller]
    pub(crate) fn new(offset: MultiAff<D, R>, size: MultiVal<R>) -> Self {
        offset.ctx().assert_same(size.ctx());
        assert_eq!(offset.len(), size.len(), "fixed-box arity mismatch");
        assert!(
            tuples_match(
                offset.space(),
                SpaceTuple::Out,
                size.space(),
                SpaceTuple::Set,
            ) && parameters_match(offset.space(), size.space()),
            "fixed-box offset and size spaces disagree"
        );
        assert!(
            offset.iter().all(|value| !value.is_nan()),
            "fixed-box offset cannot contain NaN"
        );
        assert!(
            size.iter().all(|value| {
                value
                    .finite_parts()
                    .is_some_and(|(numerator, _)| numerator > &0)
            }),
            "fixed-box sizes must be positive finite values"
        );
        Self(crate::cow::new(FixedBoxInner { offset, size }))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.0.offset.ctx()
    }

    #[must_use]
    pub fn offset(&self) -> &MultiAff<D, R> {
        &self.0.offset
    }

    #[must_use]
    pub fn size(&self) -> &MultiVal<R> {
        &self.0.size
    }
}

impl<D, R> fmt::Debug for FixedBox<D, R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FixedBox")
            .field("offset", &self.0.offset)
            .field("size", &self.0.size)
            .finish()
    }
}

struct StrideInfoInner<D> {
    stride: Val,
    offset: Aff<D>,
}

impl<D> Clone for StrideInfoInner<D> {
    fn clone(&self) -> Self {
        Self {
            stride: self.stride.clone(),
            offset: self.offset.clone(),
        }
    }
}

/// Exact stride data representing `offset + stride * k`.
pub struct StrideInfo<D = Dyn>(Rc<StrideInfoInner<D>>);

impl<D> Clone for StrideInfo<D> {
    fn clone(&self) -> Self {
        Self(Rc::clone(&self.0))
    }
}

impl<D: TupleSpec> StrideInfo<D> {
    #[must_use]
    #[cfg(test)]
    #[track_caller]
    pub(crate) fn new(stride: Val, offset: Aff<D>) -> Self {
        stride.ctx().assert_same(offset.ctx());
        assert!(
            stride
                .finite_parts()
                .is_some_and(|(numerator, _)| numerator > &0),
            "stride must be a positive finite value"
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
    pub fn offset(&self) -> &Aff<D> {
        &self.0.offset
    }
}

impl<D> fmt::Debug for StrideInfo<D> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StrideInfo")
            .field("stride", &self.0.stride)
            .field("offset", &self.0.offset)
            .finish()
    }
}

struct ParametricVertex<S> {
    vertex: BasicSet<S>,
    activity_domain: BasicSet<Dyn>,
}

impl<S> Clone for ParametricVertex<S> {
    fn clone(&self) -> Self {
        Self {
            vertex: self.vertex.clone(),
            activity_domain: self.activity_domain.clone(),
        }
    }
}

#[derive(Clone)]
struct Chamber {
    domain: BasicSet<Dyn>,
    vertex_ids: Vec<usize>,
}

struct VerticesInner<S> {
    source: BasicSet<S>,
    vertices: Vec<ParametricVertex<S>>,
    chambers: Vec<Chamber>,
}

impl<S> Clone for VerticesInner<S> {
    fn clone(&self) -> Self {
        Self {
            source: self.source.clone(),
            vertices: self.vertices.clone(),
            chambers: self.chambers.clone(),
        }
    }
}

/// Validated parametric vertices and chamber decomposition for one rational basic set.
pub struct Vertices<S = Dyn>(Rc<VerticesInner<S>>);

impl<S> Clone for Vertices<S> {
    fn clone(&self) -> Self {
        Self(Rc::clone(&self.0))
    }
}

impl<S: TupleSpec> Vertices<S> {
    #[must_use]
    #[cfg(test)]
    #[track_caller]
    pub(crate) fn from_parts(
        source: BasicSet<S>,
        vertices: Vec<(BasicSet<S>, BasicSet<Dyn>)>,
        chambers: Vec<(BasicSet<Dyn>, Vec<usize>)>,
    ) -> Self {
        assert!(source.is_rational(), "vertices source must be rational");
        for (vertex, activity) in &vertices {
            assert_eq!(source.space(), vertex.space(), "vertex space mismatch");
            validate_activity_domain(source.space(), activity.space());
        }
        for (domain, ids) in &chambers {
            validate_activity_domain(source.space(), domain.space());
            assert!(
                ids.iter().all(|id| *id < vertices.len()),
                "chamber references an unknown vertex"
            );
        }
        Self(crate::cow::new(VerticesInner {
            source,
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

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.0.source.ctx()
    }

    #[must_use]
    pub fn source(&self) -> &BasicSet<S> {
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
    pub fn vertex(&self, id: usize) -> Vertex<S> {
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
    pub fn cell(&self, position: usize) -> Cell<S> {
        assert!(position < self.n_cell(), "cell position out of bounds");
        Cell {
            vertices: Rc::clone(&self.0),
            position,
        }
    }
}

impl<S> fmt::Debug for Vertices<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Vertices")
            .field("source", &self.0.source)
            .field("vertex_count", &self.0.vertices.len())
            .field("cell_count", &self.0.chambers.len())
            .finish()
    }
}

/// A shared view of one indexed parametric vertex.
pub struct Vertex<S = Dyn> {
    vertices: Rc<VerticesInner<S>>,
    id: usize,
}

impl<S> Clone for Vertex<S> {
    fn clone(&self) -> Self {
        Self {
            vertices: Rc::clone(&self.vertices),
            id: self.id,
        }
    }
}

impl<S: TupleSpec> Vertex<S> {
    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.vertices.source.ctx()
    }

    #[must_use]
    pub fn id(&self) -> usize {
        self.id
    }

    #[must_use]
    pub fn set(&self) -> &BasicSet<S> {
        &self.vertices.vertices[self.id].vertex
    }

    #[must_use]
    pub fn activity_domain(&self) -> &BasicSet<Dyn> {
        &self.vertices.vertices[self.id].activity_domain
    }
}

impl<S> fmt::Debug for Vertex<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Vertex")
            .field("id", &self.id)
            .finish_non_exhaustive()
    }
}

/// A shared view of one chamber/cell and its active vertex IDs.
pub struct Cell<S = Dyn> {
    vertices: Rc<VerticesInner<S>>,
    position: usize,
}

impl<S> Clone for Cell<S> {
    fn clone(&self) -> Self {
        Self {
            vertices: Rc::clone(&self.vertices),
            position: self.position,
        }
    }
}

impl<S: TupleSpec> Cell<S> {
    fn chamber(&self) -> &Chamber {
        &self.vertices.chambers[self.position]
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.vertices.source.ctx()
    }

    #[must_use]
    pub fn domain(&self) -> &BasicSet<Dyn> {
        &self.chamber().domain
    }

    #[must_use]
    pub fn vertex_ids(&self) -> &[usize] {
        &self.chamber().vertex_ids
    }

    #[must_use]
    #[track_caller]
    /// # Panics
    ///
    /// Panics if `position` is outside this cell's vertex list.
    pub fn vertex(&self, position: usize) -> Vertex<S> {
        let id = *self
            .chamber()
            .vertex_ids
            .get(position)
            .expect("cell vertex position out of bounds");
        Vertex {
            vertices: Rc::clone(&self.vertices),
            id,
        }
    }
}

impl<S> fmt::Debug for Cell<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Cell")
            .field("position", &self.position)
            .finish_non_exhaustive()
    }
}

#[derive(Clone)]
pub struct ExternalVertex<S = Dyn>(Vertex<S>);

impl<S: TupleSpec> ExternalVertex<S> {
    #[cfg(test)]
    #[must_use]
    pub(crate) fn new(vertex: Vertex<S>) -> Self {
        Self(vertex)
    }

    #[must_use]
    pub fn vertex(&self) -> &Vertex<S> {
        &self.0
    }
}

impl<S> fmt::Debug for ExternalVertex<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("ExternalVertex").field(&self.0).finish()
    }
}

#[cfg(test)]
fn validate_activity_domain(source: &Space, domain: &Space) {
    assert!(domain.is_set(), "activity domain must be set-shaped");
    assert_eq!(
        domain.tuple_dim(SpaceTuple::Set),
        Some(0),
        "activity domain must have zero set dimensions"
    );
    assert!(
        parameters_match(source, domain),
        "activity domain has a different parameter space"
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Constraint, IntVec, IntoVal, MapSpace, SetSpace};
    use std::panic::{AssertUnwindSafe, catch_unwind};

    fn set_space(ctx: &Context, dimensions: usize) -> SetSpace<Dyn> {
        SetSpace::try_from_space(Space::set(ctx, 0, dimensions)).expect("set space")
    }

    #[test]
    fn result_fixtures_validate_and_views_keep_backing_alive() {
        let ctx = Context::new();
        let domain_local = crate::LocalSpace::from_space(Space::set(&ctx, 0, 1));
        let offset_element = Aff::<Dyn>::zero_on_domain(domain_local.clone());
        let offset_space = MapSpace::try_from_space(Space::map(&ctx, 0, 1, 1)).expect("map space");
        let offset = MultiAff::new(offset_space, vec![offset_element.clone()]);
        let size = MultiVal::new(set_space(&ctx, 1), vec![Val::from_i64(&ctx, 4)]);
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
                crate::LocalSpace::from_space(Space::set(&ctx, 0, 1)),
                IntVec::from_i64(&ctx, [0, 1]),
            )],
        )
        .set_rational(true);
        let activity = BasicSet::universe(set_space(&ctx, 0));
        let vertices = Vertices::from_parts(
            source,
            vec![(vertex, activity.clone())],
            vec![(activity, vec![0])],
        );
        let vertex_view = vertices.vertex(0);
        let cell_view = vertices.cell(0);
        let external = ExternalVertex::new(vertex_view.clone());
        drop(vertices);

        assert_eq!(vertex_view.id(), 0);
        assert_eq!(vertex_view.set().n_equality(), 1);
        assert_eq!(cell_view.vertex_ids(), &[0]);
        assert_eq!(cell_view.vertex(0).id(), 0);
        assert_eq!(external.vertex().id(), 0);
    }

    #[test]
    fn result_fixtures_reject_invalid_states() {
        let ctx = Context::new();
        let local = crate::LocalSpace::from_space(Space::set(&ctx, 0, 1));
        let offset = MultiAff::new(
            MapSpace::<Dyn, Dyn>::try_from_space(Space::map(&ctx, 0, 1, 1)).expect("map space"),
            vec![Aff::zero_on_domain(local.clone())],
        );
        let non_positive = MultiVal::new(set_space(&ctx, 1), vec![Val::zero(&ctx)]);
        assert!(
            catch_unwind(AssertUnwindSafe(|| {
                let _ = FixedBox::new(offset, non_positive);
            }))
            .is_err()
        );

        assert!(
            catch_unwind(AssertUnwindSafe(|| {
                let _ = StrideInfo::new(Val::zero(&ctx), Aff::<Dyn>::zero_on_domain(local));
            }))
            .is_err()
        );
    }
}
