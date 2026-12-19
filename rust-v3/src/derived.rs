#[cfg(test)]
use crate::aff::{parameters_match, tuples_match};
use crate::{Aff, BasicSet, Context, MultiAff, MultiVal, Val};
#[cfg(test)]
use crate::{Space, SpaceTuple};
use core::fmt;
use std::rc::Rc;

struct FixedBoxInner<'id> {
    offset: MultiAff<'id>,
    size: MultiVal<'id>,
}

impl<'id> Clone for FixedBoxInner<'id> {
    fn clone(&self) -> Self {
        Self {
            offset: self.offset.clone(),
            size: self.size.clone(),
        }
    }
}

/// A validated half-open box `[offset, offset + size)`.
pub struct FixedBox<'id>(Rc<FixedBoxInner<'id>>);

impl<'id> Clone for FixedBox<'id> {
    fn clone(&self) -> Self {
        Self(Rc::clone(&self.0))
    }
}

impl<'id> FixedBox<'id> {
    #[must_use]
    #[cfg(test)]
    #[track_caller]
    pub(crate) fn new(offset: MultiAff<'id>, size: MultiVal<'id>) -> Self {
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
    pub fn ctx(&self) -> &Context<'id> {
        self.0.offset.ctx()
    }

    #[must_use]
    pub fn offset(&self) -> &MultiAff<'id> {
        &self.0.offset
    }

    #[must_use]
    pub fn size(&self) -> &MultiVal<'id> {
        &self.0.size
    }
}

impl fmt::Debug for FixedBox<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FixedBox")
            .field("offset", &self.0.offset)
            .field("size", &self.0.size)
            .finish()
    }
}

struct StrideInfoInner<'id> {
    stride: Val<'id>,
    offset: Aff<'id>,
}

impl<'id> Clone for StrideInfoInner<'id> {
    fn clone(&self) -> Self {
        Self {
            stride: self.stride.clone(),
            offset: self.offset.clone(),
        }
    }
}

/// Exact stride data representing `offset + stride * k`.
pub struct StrideInfo<'id>(Rc<StrideInfoInner<'id>>);

impl<'id> Clone for StrideInfo<'id> {
    fn clone(&self) -> Self {
        Self(Rc::clone(&self.0))
    }
}

impl<'id> StrideInfo<'id> {
    #[must_use]
    #[cfg(test)]
    #[track_caller]
    pub(crate) fn new(stride: Val<'id>, offset: Aff<'id>) -> Self {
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
    pub fn ctx(&self) -> &Context<'id> {
        self.0.stride.ctx()
    }

    #[must_use]
    pub fn stride(&self) -> Val<'id> {
        self.0.stride.clone()
    }

    #[must_use]
    pub fn offset(&self) -> &Aff<'id> {
        &self.0.offset
    }
}

impl fmt::Debug for StrideInfo<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StrideInfo")
            .field("stride", &self.0.stride)
            .field("offset", &self.0.offset)
            .finish()
    }
}

struct ParametricVertex<'id> {
    vertex: BasicSet<'id>,
    activity_domain: BasicSet<'id>,
}

impl<'id> Clone for ParametricVertex<'id> {
    fn clone(&self) -> Self {
        Self {
            vertex: self.vertex.clone(),
            activity_domain: self.activity_domain.clone(),
        }
    }
}

#[derive(Clone)]
struct Chamber<'id> {
    domain: BasicSet<'id>,
    vertex_ids: Vec<usize>,
}

struct VerticesInner<'id> {
    source: BasicSet<'id>,
    vertices: Vec<ParametricVertex<'id>>,
    chambers: Vec<Chamber<'id>>,
}

impl<'id> Clone for VerticesInner<'id> {
    fn clone(&self) -> Self {
        Self {
            source: self.source.clone(),
            vertices: self.vertices.clone(),
            chambers: self.chambers.clone(),
        }
    }
}

/// Validated parametric vertices and chamber decomposition for one rational basic set.
pub struct Vertices<'id>(Rc<VerticesInner<'id>>);

impl<'id> Clone for Vertices<'id> {
    fn clone(&self) -> Self {
        Self(Rc::clone(&self.0))
    }
}

impl<'id> Vertices<'id> {
    #[must_use]
    #[cfg(test)]
    #[track_caller]
    pub(crate) fn from_parts(
        source: BasicSet<'id>,
        vertices: Vec<(BasicSet<'id>, BasicSet<'id>)>,
        chambers: Vec<(BasicSet<'id>, Vec<usize>)>,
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
    pub fn ctx(&self) -> &Context<'id> {
        self.0.source.ctx()
    }

    #[must_use]
    pub fn source(&self) -> &BasicSet<'id> {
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
    pub fn vertex(&self, id: usize) -> Vertex<'id> {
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
    pub fn cell(&self, position: usize) -> Cell<'id> {
        assert!(position < self.n_cell(), "cell position out of bounds");
        Cell {
            vertices: Rc::clone(&self.0),
            position,
        }
    }
}

impl fmt::Debug for Vertices<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Vertices")
            .field("source", &self.0.source)
            .field("vertex_count", &self.0.vertices.len())
            .field("cell_count", &self.0.chambers.len())
            .finish()
    }
}

/// A shared view of one indexed parametric vertex.
pub struct Vertex<'id> {
    vertices: Rc<VerticesInner<'id>>,
    id: usize,
}

impl<'id> Clone for Vertex<'id> {
    fn clone(&self) -> Self {
        Self {
            vertices: Rc::clone(&self.vertices),
            id: self.id,
        }
    }
}

impl<'id> Vertex<'id> {
    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        self.vertices.source.ctx()
    }

    #[must_use]
    pub fn id(&self) -> usize {
        self.id
    }

    #[must_use]
    pub fn set(&self) -> &BasicSet<'id> {
        &self.vertices.vertices[self.id].vertex
    }

    #[must_use]
    pub fn activity_domain(&self) -> &BasicSet<'id> {
        &self.vertices.vertices[self.id].activity_domain
    }
}

impl fmt::Debug for Vertex<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Vertex")
            .field("id", &self.id)
            .finish_non_exhaustive()
    }
}

/// A shared view of one chamber/cell and its active vertex IDs.
pub struct Cell<'id> {
    vertices: Rc<VerticesInner<'id>>,
    position: usize,
}

impl<'id> Clone for Cell<'id> {
    fn clone(&self) -> Self {
        Self {
            vertices: Rc::clone(&self.vertices),
            position: self.position,
        }
    }
}

impl<'id> Cell<'id> {
    fn chamber(&self) -> &Chamber<'id> {
        &self.vertices.chambers[self.position]
    }

    #[must_use]
    pub fn ctx(&self) -> &Context<'id> {
        self.vertices.source.ctx()
    }

    #[must_use]
    pub fn domain(&self) -> &BasicSet<'id> {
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
    pub fn vertex(&self, position: usize) -> Vertex<'id> {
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

impl fmt::Debug for Cell<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Cell")
            .field("position", &self.position)
            .finish_non_exhaustive()
    }
}

#[derive(Clone)]
pub struct ExternalVertex<'id>(Vertex<'id>);

impl<'id> ExternalVertex<'id> {
    #[cfg(test)]
    #[must_use]
    pub(crate) fn new(vertex: Vertex<'id>) -> Self {
        Self(vertex)
    }

    #[must_use]
    pub fn vertex(&self) -> &Vertex<'id> {
        &self.0
    }
}

impl fmt::Debug for ExternalVertex<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("ExternalVertex").field(&self.0).finish()
    }
}

#[cfg(test)]
fn validate_activity_domain<'id>(source: &Space<'id>, domain: &Space<'id>) {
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
    use crate::{Constraint, IntoVal, MapSpace, SetSpace};
    use std::panic::{AssertUnwindSafe, catch_unwind};

    fn set_space<'id>(ctx: &Context<'id>, dimensions: usize) -> SetSpace<'id> {
        SetSpace::try_from_space(ctx.set_space(0, dimensions)).expect("set space")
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
        });
    }

    #[test]
    fn result_fixtures_reject_invalid_states() {
        Context::with(|ctx| {
            let local = crate::LocalSpace::from(ctx.set_space(0, 1));
            let offset = MultiAff::new(
                MapSpace::try_from_space(ctx.map_space(0, 1, 1)).expect("map space"),
                vec![Aff::zero_on_domain(local.clone())],
            );
            let non_positive = MultiVal::new(set_space(&ctx, 1), vec![ctx.val(0)]);
            assert!(
                catch_unwind(AssertUnwindSafe(|| {
                    let _ = FixedBox::new(offset, non_positive);
                }))
                .is_err()
            );

            assert!(
                catch_unwind(AssertUnwindSafe(|| {
                    let _ = StrideInfo::new(ctx.val(0), Aff::zero_on_domain(local));
                }))
                .is_err()
            );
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
                vec![(vertex.clone(), activity.clone())],
                vec![(activity.clone(), vec![0])],
            );
            assert!(vertices.vertex(0).activity_domain().space().is_params());
            assert!(vertices.cell(0).domain().space().is_params());

            let proper = BasicSet::universe(SetSpace::set_from_params(source_space.params()));
            assert!(
                catch_unwind(AssertUnwindSafe(|| {
                    Vertices::from_parts(
                        source.clone(),
                        vec![(vertex.clone(), proper.clone())],
                        vec![],
                    )
                }))
                .is_err()
            );
            assert!(
                catch_unwind(AssertUnwindSafe(|| {
                    Vertices::from_parts(source, vec![(vertex, activity)], vec![(proper, vec![0])])
                }))
                .is_err()
            );
        });
    }
}
