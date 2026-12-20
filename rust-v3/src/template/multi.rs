use crate::aff::{expression_domain_space, multi_result_dim, multi_result_tuple};
use crate::space::normalize_range;
use crate::template::pw::expression_dim;
use crate::{Context, Id, MapSpace, SetSpace, Space, SpaceDim, SpaceTuple};
use core::ops::RangeBounds;
use std::rc::Rc;

pub(crate) trait MultiElement: Clone {
    const RECORD_ITERATOR_ITEMS: bool = false;
    const HAS_DOMAIN: bool = false;
    const RANGE_ERROR: &'static str = "multi value must have a range tuple";

    fn involves_nan(&self) -> bool {
        false
    }
    fn plain_is_equal(&self, other: &Self) -> bool;
    fn align_space_and_elements(space: &mut Space, elements: &mut [Self], model: &Space) {
        space.align_params_to_mut(model);
        for element in elements {
            element.align_params_to_mut(model);
        }
    }

    fn align_params_to_mut(&mut self, _: &Space) {}
    fn drop_params_mut(&mut self, _: usize, _: usize) {}
    fn reset_domain_space(&mut self, _: &Space) {}
}

pub(crate) trait MultiExplicitDomain: Clone {
    fn init_zero_result_domain(space: &Space) -> Self;
    fn explicit_domain_plain_is_equal(&self, other: &Self) -> bool;
    fn align_params_to_mut(&mut self, _: &Space) {}
    fn drop_params_mut(&mut self, _: usize, _: usize) {}
    fn reset_domain_space(&mut self, _: &Space) {}
}

impl MultiExplicitDomain for () {
    fn init_zero_result_domain(_: &Space) -> Self {}
    fn explicit_domain_plain_is_equal(&self, (): &Self) -> bool {
        true
    }
}

pub(crate) trait MultiNoDomainElement: MultiElement {
    const FROM_RANGE_ERROR: &'static str;
}

// Domain dimensions here are set dimensions in each scalar element.
pub(crate) trait MultiDomainElement: MultiElement {
    fn insert_dims_mut(&mut self, dim: SpaceDim, position: usize, count: usize);
    fn drop_domain_dims_mut(&mut self, position: usize, count: usize);
    fn move_dims_mut(
        &mut self,
        dst: SpaceDim,
        dst_pos: usize,
        src: SpaceDim,
        src_pos: usize,
        count: usize,
    );
}

pub(crate) trait MultiLocalExplicitDomain: MultiExplicitDomain {
    fn insert_dims_mut(&mut self, dim: SpaceDim, position: usize, count: usize);
    fn drop_domain_dims_mut(&mut self, position: usize, count: usize);
    fn move_dims_mut(
        &mut self,
        dst: SpaceDim,
        dst_pos: usize,
        src: SpaceDim,
        src_pos: usize,
        count: usize,
    );
}

impl MultiLocalExplicitDomain for () {
    fn insert_dims_mut(&mut self, _: SpaceDim, _: usize, _: usize) {}
    fn drop_domain_dims_mut(&mut self, _: usize, _: usize) {}
    fn move_dims_mut(&mut self, _: SpaceDim, _: usize, _: SpaceDim, _: usize, _: usize) {}
}

pub(crate) struct MultiInner<E, D> {
    pub(crate) space: Space,
    pub(crate) elements: Vec<E>,
    pub(crate) explicit_domain: D,
}

impl<E: Clone, D: Clone> Clone for MultiInner<E, D> {
    fn clone(&self) -> Self {
        #[cfg(test)]
        record_multi_element_array_clone();
        Self {
            space: self.space.clone(),
            elements: self.elements.clone(),
            explicit_domain: self.explicit_domain.clone(),
        }
    }
}

#[derive(Clone)]
pub(crate) struct MultiCore<E, D = ()>(Rc<MultiInner<E, D>>);

impl<E: MultiElement, D: MultiExplicitDomain> MultiCore<E, D> {
    pub(crate) fn from_parts(space: Space, elements: Vec<E>, explicit_domain: D) -> Self {
        Self(crate::cow::new(MultiInner {
            space,
            elements,
            explicit_domain,
        }))
    }

    pub(crate) fn into_parts(self) -> (Space, Vec<E>, D) {
        let inner = Rc::unwrap_or_clone(self.0);
        (inner.space, inner.elements, inner.explicit_domain)
    }

    #[cfg(test)]
    pub(crate) fn allocation_ptr(&self) -> *const MultiInner<E, D> {
        Rc::as_ptr(&self.0)
    }

    pub(crate) fn inner_mut(&mut self) -> &mut MultiInner<E, D> {
        crate::cow::make_mut(&mut self.0)
    }
    pub(crate) fn ctx(&self) -> &Context {
        self.space().ctx()
    }
    pub(crate) fn space(&self) -> &Space {
        &self.0.space
    }
    pub(crate) fn elements(&self) -> &[E] {
        &self.0.elements
    }
    pub(crate) fn explicit_domain(&self) -> &D {
        &self.0.explicit_domain
    }
    pub(crate) fn len(&self) -> usize {
        self.elements().len()
    }
    pub(crate) fn is_empty(&self) -> bool {
        self.elements().is_empty()
    }

    pub(crate) fn get_ref(&self, pos: usize) -> Option<&E> {
        self.elements().get(pos)
    }
    pub(crate) fn iter_ref(&self) -> impl ExactSizeIterator<Item = &E> {
        self.elements().iter()
    }
    pub(crate) fn get_cloned(&self, pos: usize) -> Option<E> {
        self.get_ref(pos).cloned()
    }
    pub(crate) fn iter_cloned(&self) -> impl ExactSizeIterator<Item = E> + '_ {
        self.iter_ref().cloned().inspect(|_| {
            if E::RECORD_ITERATOR_ITEMS {
                crate::cow::record_iterator_item();
            }
        })
    }

    #[track_caller]
    pub(crate) fn align_params_to(mut self, model: &Space) -> Self {
        self.align_params_to_mut(model);
        self
    }

    #[track_caller]
    pub(crate) fn align_params_to_mut(&mut self, model: &Space) {
        self.ctx().assert_same(model.ctx());
        if self.space().has_equal_params(model) {
            return;
        }
        let inner = self.inner_mut();
        E::align_space_and_elements(&mut inner.space, &mut inner.elements, model);
        inner.explicit_domain.align_params_to_mut(model);
    }

    pub(crate) fn drop_params(mut self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.space().n_param(), range);
        self.drop_params_mut(position, count);
        self
    }

    pub(crate) fn drop_params_mut(&mut self, position: usize, count: usize) {
        let inner = self.inner_mut();
        inner.space.drop_dims_mut(SpaceDim::Param, position, count);
        for element in &mut inner.elements {
            element.drop_params_mut(position, count);
        }
        inner.explicit_domain.drop_params_mut(position, count);
    }

    pub(crate) fn drop_range_dims(mut self, range: impl RangeBounds<usize>) -> Self {
        let size = self
            .space()
            .dim(multi_result_dim(self.space()))
            .expect(E::RANGE_ERROR);
        let (position, count) = normalize_range(size, range);
        self.drop_range_dims_mut(position, count);
        self
    }

    pub(crate) fn drop_range_dims_mut(&mut self, position: usize, count: usize) {
        let size = self.len();
        let inner = self.inner_mut();
        let dim = multi_result_dim(&inner.space);
        inner.space.drop_dims_mut(dim, position, count);
        drop(inner.elements.drain(position..position + count));
        if count != 0 && size == count {
            inner.explicit_domain = D::init_zero_result_domain(&inner.space);
        }
    }

    pub(crate) fn involves_nan(&self) -> bool {
        self.elements().iter().any(E::involves_nan)
    }

    #[track_caller]
    pub(crate) fn plain_is_equal(&self, other: &Self) -> bool {
        self.ctx().assert_same(other.ctx());
        if self.involves_nan() || other.involves_nan() {
            return false;
        }
        Rc::ptr_eq(&self.0, &other.0)
            || (self.space() == other.space()
                && self.len() == other.len()
                && self
                    .explicit_domain()
                    .explicit_domain_plain_is_equal(other.explicit_domain())
                && self
                    .elements()
                    .iter()
                    .zip(other.elements())
                    .all(|(a, b)| a.plain_is_equal(b)))
    }

    fn replace_space(&mut self, space: Space) {
        let inner = self.inner_mut();
        if E::HAS_DOMAIN {
            let domain = expression_domain_space(&space);
            for element in &mut inner.elements {
                element.reset_domain_space(&domain);
            }
            inner.explicit_domain.reset_domain_space(&domain);
        }
        inner.space = space;
    }

    pub(crate) fn flatten_range(self) -> Self {
        let (space, elements, domain) = self.into_parts();
        Self::from_parts(multi_flatten_range_space(space), elements, domain)
    }

    pub(crate) fn range_is_wrapping(&self) -> bool {
        multi_range_is_wrapping(&self.0.space)
    }

    pub(crate) fn tuple_id(&self, tuple: SpaceTuple) -> Option<&Id> {
        self.0
            .space
            .tuple_id(multi_normalize_tuple(&self.0.space, tuple))
    }

    pub(crate) fn tuple_name(&self, tuple: SpaceTuple) -> Option<&str> {
        self.0
            .space
            .tuple_name(multi_normalize_tuple(&self.0.space, tuple))
    }

    pub(crate) fn has_tuple_id(&self, tuple: SpaceTuple) -> bool {
        self.tuple_id(tuple).is_some()
    }

    pub(crate) fn range_tuple_id(&self) -> Option<&Id> {
        self.0.space.tuple_id(multi_result_tuple(&self.0.space))
    }

    pub(crate) fn has_range_tuple_id(&self) -> bool {
        self.range_tuple_id().is_some()
    }

    #[track_caller]
    pub(crate) fn set_tuple_id<'n>(
        mut self,
        tuple: SpaceTuple,
        id: impl crate::IntoIdArg<'n>,
    ) -> Self {
        let tuple = multi_normalize_tuple(&self.0.space, tuple);
        let space = self.0.space.clone().set_tuple_id(tuple, id);
        self.replace_space(space);
        self
    }

    #[track_caller]
    pub(crate) fn set_range_tuple_id<'n>(mut self, id: impl crate::IntoIdArg<'n>) -> Self {
        let tuple = multi_result_tuple(&self.0.space);
        let space = self.0.space.clone().set_tuple_id(tuple, id);
        self.replace_space(space);
        self
    }

    pub(crate) fn reset_tuple_id(mut self, tuple: SpaceTuple) -> Self {
        let tuple = multi_normalize_tuple(&self.0.space, tuple);
        let space = self.0.space.clone().reset_tuple_id(tuple);
        self.replace_space(space);
        self
    }

    pub(crate) fn reset_range_tuple_id(mut self) -> Self {
        let tuple = multi_result_tuple(&self.0.space);
        let space = self.0.space.clone().reset_tuple_id(tuple);
        self.replace_space(space);
        self
    }

    #[track_caller]
    pub(crate) fn set_tuple_name<'a>(
        mut self,
        tuple: SpaceTuple,
        name: impl crate::IntoName<'a>,
    ) -> Self {
        let tuple = multi_normalize_tuple(&self.0.space, tuple);
        let space = self.0.space.clone().set_tuple_name(tuple, name);
        self.replace_space(space);
        self
    }

    #[track_caller]
    pub(crate) fn set_dim_id<'n>(
        mut self,
        dim: SpaceDim,
        position: usize,
        id: impl crate::IntoIdArg<'n>,
    ) -> Self {
        let dim = multi_normalize_dim(&self.0.space, dim);
        let space = self.0.space.clone().set_dim_id(dim, position, id);
        self.replace_space(space);
        self
    }

    #[track_caller]
    pub(crate) fn set_dim_name<'a>(
        mut self,
        dim: SpaceDim,
        position: usize,
        name: impl crate::IntoName<'a>,
    ) -> Self {
        let dim = multi_normalize_dim(&self.0.space, dim);
        let space = self.0.space.clone().set_dim_name(dim, position, name);
        self.replace_space(space);
        self
    }

    pub(crate) fn dim_id(&self, dim: SpaceDim, position: usize) -> Option<&Id> {
        self.0
            .space
            .dim_id(multi_normalize_dim(&self.0.space, dim), position)
    }

    pub(crate) fn find_dim_by_id(&self, dim: SpaceDim, id: &Id) -> Option<usize> {
        self.0
            .space
            .find_dim_by_id(multi_normalize_dim(&self.0.space, dim), id)
    }

    pub(crate) fn find_dim_by_name(&self, dim: SpaceDim, name: &str) -> Option<usize> {
        self.0
            .space
            .find_dim_by_name(multi_normalize_dim(&self.0.space, dim), name)
    }

    pub(crate) fn dim(&self, dim: SpaceDim) -> usize {
        multi_dim(&self.0.space, dim)
    }

    pub(crate) fn total_dim(&self) -> usize {
        self.0.space.total_dim()
    }
}

impl<E: MultiElement> MultiCore<E> {
    #[track_caller]
    pub(crate) fn range_product(self, other: Self) -> Self {
        let left = self.align_params_to(other.space());
        let right = other.align_params_to(left.space());
        let space = multi_range_product_space(left.space().clone(), right.space().clone());
        let (_, mut elements, ()) = left.into_parts();
        let (_, right_elements, ()) = right.into_parts();
        elements.extend(right_elements);
        Self::from_parts(space, elements, ())
    }

    #[track_caller]
    pub(crate) fn flat_range_product(self, other: Self) -> Self {
        self.range_product(other).flatten_range()
    }

    pub(crate) fn factor_range(self) -> Self {
        let (space, mut elements, ()) = self.into_parts();
        let space = multi_factor_range_space(space);
        let keep = multi_result_len(&space);
        let start = elements.len() - keep;
        drop(elements.drain(..start));
        Self::from_parts(space, elements, ())
    }

    pub(crate) fn range_factor_domain(self) -> Self {
        let (space, mut elements, ()) = self.into_parts();
        let space = multi_range_factor_domain_space(space);
        let keep = multi_result_len(&space);
        elements.truncate(keep);
        Self::from_parts(space, elements, ())
    }

    pub(crate) fn range_factor_range(self) -> Self {
        let (space, mut elements, ()) = self.into_parts();
        let space = multi_range_factor_range_space(space);
        let keep = multi_result_len(&space);
        let start = elements.len() - keep;
        drop(elements.drain(..start));
        Self::from_parts(space, elements, ())
    }

    #[track_caller]
    pub(crate) fn range_splice(self, position: usize, other: Self) -> Self {
        self.ctx().assert_same(other.ctx());
        assert!(
            position <= self.len(),
            "range splice position out of bounds"
        );
        let (space, mut prefix_elements, ()) = self.into_parts();
        let result_dim = multi_result_dim(&space);
        let len = prefix_elements.len();
        let prefix_space = space
            .clone()
            .drop_dims(result_dim, position, len - position);
        let suffix_space = space.drop_dims(result_dim, 0, position);
        let suffix_elements = prefix_elements.split_off(position);
        Self::from_parts(prefix_space, prefix_elements, ())
            .flat_range_product(other)
            .flat_range_product(Self::from_parts(suffix_space, suffix_elements, ()))
    }
}

impl<E: MultiNoDomainElement> MultiCore<E> {
    pub(crate) fn into_map_from_range(mut self) -> Self {
        assert!(self.0.space.is_set(), "{}", E::FROM_RANGE_ERROR);
        let space = self.0.space.clone().into_range_map_raw();
        self.inner_mut().space = space;
        self
    }

    pub(crate) fn domain_space(&self) -> Space {
        multi_domain_space(&self.0.space)
    }

    #[track_caller]
    pub(crate) fn product(self, other: Self) -> Self {
        let left = self.align_params_to(other.space());
        let right = other.align_params_to(left.space());
        let space = multi_product_space(left.space().clone(), right.space().clone());
        let (_, mut elements, ()) = left.into_parts();
        let (_, right_elements, ()) = right.into_parts();
        elements.extend(right_elements);
        Self::from_parts(space, elements, ())
    }

    #[track_caller]
    pub(crate) fn splice(self, domain_position: usize, range_position: usize, other: Self) -> Self {
        self.ctx().assert_same(other.ctx());
        let left_domain = multi_dim(self.space(), SpaceDim::In);
        let right_domain = multi_dim(other.space(), SpaceDim::In);
        assert!(
            domain_position <= left_domain,
            "domain splice position out of bounds"
        );
        assert!(
            range_position <= self.len(),
            "range splice position out of bounds"
        );
        let left_space =
            multi_insert_domain_space(self.space().clone(), domain_position, right_domain);
        let right_space = multi_insert_domain_space(
            other.space().clone(),
            right_domain,
            left_domain - domain_position,
        );
        let right_space = multi_insert_domain_space(right_space, 0, domain_position);
        let (_, left_elements, ()) = self.into_parts();
        let (_, right_elements, ()) = other.into_parts();
        Self::from_parts(left_space, left_elements, ()).range_splice(
            range_position,
            Self::from_parts(right_space, right_elements, ()),
        )
    }

    pub(crate) fn add_params_domainless(self, count: usize) -> Self {
        let position = self.0.space.n_param();
        self.insert_params_domainless(position, count)
    }

    pub(crate) fn insert_params_domainless(mut self, position: usize, count: usize) -> Self {
        let space = self
            .0
            .space
            .clone()
            .insert_dims(SpaceDim::Param, position, count);
        self.inner_mut().space = space;
        self
    }

    pub(crate) fn add_domain_dims_domainless(self, count: usize) -> Self {
        let position = multi_dim(&self.0.space, SpaceDim::In);
        self.insert_domain_dims_domainless(position, count)
    }

    pub(crate) fn insert_domain_dims_domainless(mut self, position: usize, count: usize) -> Self {
        let space = multi_insert_domain_space(self.0.space.clone(), position, count);
        self.inner_mut().space = space;
        self
    }

    pub(crate) fn project_out_params(mut self, range: impl RangeBounds<usize>) -> Self {
        let (position, count) = normalize_range(self.0.space.n_param(), range);
        let space = self
            .0
            .space
            .clone()
            .drop_dims(SpaceDim::Param, position, count);
        self.inner_mut().space = space;
        self
    }

    pub(crate) fn project_out_domain(mut self, range: impl RangeBounds<usize>) -> Self {
        let size = multi_dim(&self.0.space, SpaceDim::In);
        let (position, count) = normalize_range(size, range);
        if self.0.space.is_set() {
            return self;
        }
        let space = self
            .0
            .space
            .clone()
            .drop_dims(SpaceDim::In, position, count);
        self.inner_mut().space = space;
        self
    }

    pub(crate) fn project_out_range(self, range: impl RangeBounds<usize>) -> Self {
        self.drop_range_dims(range)
    }

    pub(crate) fn project_domain_on_params(mut self) -> Self {
        if self.0.space.is_set() {
            return self;
        }
        let space = self
            .0
            .space
            .clone()
            .range_raw()
            .reset_dim_ids(SpaceDim::Set);
        self.inner_mut().space = space;
        self
    }

    pub(crate) fn involves_dims(&self, dim: SpaceDim, range: impl RangeBounds<usize>) -> bool {
        let _ = normalize_range(multi_dim(&self.0.space, dim), range);
        false
    }
}

fn multi_normalize_tuple(space: &crate::Space, tuple: SpaceTuple) -> SpaceTuple {
    match (space.is_set(), tuple) {
        (true, SpaceTuple::Out) => SpaceTuple::Set,
        (false, SpaceTuple::Set) if space.is_map() => SpaceTuple::Out,
        _ => tuple,
    }
}

fn multi_normalize_dim(space: &crate::Space, dim: SpaceDim) -> SpaceDim {
    match (space.is_set(), dim) {
        (true, SpaceDim::Out) => SpaceDim::Set,
        (false, SpaceDim::Set) if space.is_map() => SpaceDim::Out,
        _ => dim,
    }
}

fn multi_dim(space: &crate::Space, dim: SpaceDim) -> usize {
    let dim = multi_normalize_dim(space, dim);
    if space.is_set() && dim == SpaceDim::In {
        0
    } else {
        space
            .dim(dim)
            .expect("dimension category is invalid for this multi space")
    }
}

pub(crate) fn multi_result_len(space: &crate::Space) -> usize {
    multi_dim(space, multi_result_dim(space))
}

fn multi_domain_space(space: &crate::Space) -> crate::Space {
    if space.is_map() {
        space.clone().domain_raw()
    } else {
        assert!(
            space.is_set(),
            "multi space must be set-shaped or map-shaped"
        );
        space.clone().params()
    }
}

fn multi_range_product_space(left: crate::Space, right: crate::Space) -> crate::Space {
    assert_eq!(
        left.is_set(),
        right.is_set(),
        "range product requires two set spaces or two map spaces"
    );
    if left.is_set() {
        SetSpace::try_from_space(left)
            .expect("set space")
            .product(SetSpace::try_from_space(right).expect("set space"))
            .into_space()
    } else {
        MapSpace::try_from_space(left)
            .expect("map space")
            .range_product(MapSpace::try_from_space(right).expect("map space"))
            .into_space()
    }
}

fn multi_product_space(left: crate::Space, right: crate::Space) -> crate::Space {
    assert_eq!(
        left.is_set(),
        right.is_set(),
        "product requires two set spaces or two map spaces"
    );
    if left.is_set() {
        SetSpace::try_from_space(left)
            .expect("set space")
            .product(SetSpace::try_from_space(right).expect("set space"))
            .into_space()
    } else {
        MapSpace::try_from_space(left)
            .expect("map space")
            .product(MapSpace::try_from_space(right).expect("map space"))
            .into_space()
    }
}

fn multi_flatten_range_space(space: crate::Space) -> crate::Space {
    if space.is_set() {
        SetSpace::try_from_space(space)
            .expect("set space")
            .flatten()
            .into_space()
    } else {
        MapSpace::try_from_space(space)
            .expect("map space")
            .flatten_range()
            .into_space()
    }
}

fn multi_factor_range_space(space: crate::Space) -> crate::Space {
    assert!(
        space.is_set(),
        "factor_range requires a wrapped set result space"
    );
    SetSpace::try_from_space(space)
        .expect("set space")
        .factor_range()
        .into_space()
}

fn multi_range_factor_domain_space(space: crate::Space) -> crate::Space {
    assert!(
        space.is_map(),
        "range_factor_domain requires a map result space"
    );
    MapSpace::try_from_space(space)
        .expect("map space")
        .range_factor_domain()
        .into_space()
}

fn multi_range_factor_range_space(space: crate::Space) -> crate::Space {
    assert!(
        space.is_map(),
        "range_factor_range requires a map result space"
    );
    MapSpace::try_from_space(space)
        .expect("map space")
        .range_factor_range()
        .into_space()
}

fn multi_range_is_wrapping(space: &crate::Space) -> bool {
    space.is_map() && space.range_is_wrapping()
}

fn multi_insert_domain_space(
    mut space: crate::Space,
    position: usize,
    count: usize,
) -> crate::Space {
    if count == 0 {
        if space.is_map()
            && !space.has_tuple_id(SpaceTuple::In)
            && space.nested(SpaceTuple::In).is_none()
        {
            return space;
        }
    } else {
        let current = multi_dim(&space, SpaceDim::In);
        assert!(position <= current, "dimension position out of bounds");
    }
    if space.is_set() {
        space = space.into_range_map_raw();
    }
    space.insert_dims(SpaceDim::In, position, count)
}

// Domainless reordering resets output dimension IDs, unlike local-domain
// realignment, which leaves the result tuple metadata intact.
pub(crate) fn align_domainless_space(space: &mut Space, model: &Space) {
    let result_dim = multi_result_dim(space);
    *space = space.clone().align_params(model).reset_dim_ids(result_dim);
}

impl<E: MultiDomainElement, D: MultiLocalExplicitDomain> MultiCore<E, D> {
    pub(crate) fn add_params(self, count: usize) -> Self {
        let position = self.space().n_param();
        self.insert_params(position, count)
    }

    pub(crate) fn add_domain_dims(self, count: usize) -> Self {
        let position = self.space().dim(SpaceDim::In).unwrap_or(0);
        self.insert_domain_dims(position, count)
    }

    pub(crate) fn insert_params(mut self, position: usize, count: usize) -> Self {
        self.insert_dims_mut(SpaceDim::Param, position, count);
        self
    }

    pub(crate) fn insert_domain_dims(mut self, position: usize, count: usize) -> Self {
        self.insert_dims_mut(SpaceDim::Set, position, count);
        self
    }

    pub(crate) fn insert_dims_mut(&mut self, dim: SpaceDim, position: usize, count: usize) {
        let inner = self.inner_mut();
        let full_dim = expression_dim(&mut inner.space, dim);
        inner.space.insert_dims_mut(full_dim, position, count);
        for element in &mut inner.elements {
            element.insert_dims_mut(dim, position, count);
        }
        inner.explicit_domain.insert_dims_mut(dim, position, count);
    }

    pub(crate) fn drop_domain_dims(mut self, range: impl RangeBounds<usize>) -> Self {
        let size = self.space().dim(SpaceDim::In).unwrap_or(0);
        let (position, count) = normalize_range(size, range);
        self.drop_domain_dims_mut(position, count);
        self
    }

    pub(crate) fn drop_domain_dims_mut(&mut self, position: usize, count: usize) {
        let inner = self.inner_mut();
        let full_dim = expression_dim(&mut inner.space, SpaceDim::Set);
        inner.space.drop_dims_mut(full_dim, position, count);
        for element in &mut inner.elements {
            element.drop_domain_dims_mut(position, count);
        }
        inner.explicit_domain.drop_domain_dims_mut(position, count);
    }

    pub(crate) fn move_params_to_domain(
        mut self,
        destination: usize,
        source: impl RangeBounds<usize>,
    ) -> Self {
        let (position, count) = normalize_range(self.space().n_param(), source);
        self.move_dims_mut(SpaceDim::Set, destination, SpaceDim::Param, position, count);
        self
    }

    pub(crate) fn move_domain_to_params(
        mut self,
        destination: usize,
        source: impl RangeBounds<usize>,
    ) -> Self {
        let size = self.space().dim(SpaceDim::In).unwrap_or(0);
        let (position, count) = normalize_range(size, source);
        self.move_dims_mut(SpaceDim::Param, destination, SpaceDim::Set, position, count);
        self
    }

    pub(crate) fn move_dims_mut(
        &mut self,
        dst: SpaceDim,
        dst_pos: usize,
        src: SpaceDim,
        src_pos: usize,
        count: usize,
    ) {
        let inner = self.inner_mut();
        let full_dst = expression_dim(&mut inner.space, dst);
        let full_src = expression_dim(&mut inner.space, src);
        inner
            .space
            .move_dims_mut(full_dst, dst_pos, full_src, src_pos, count);
        for element in &mut inner.elements {
            element.move_dims_mut(dst, dst_pos, src, src_pos, count);
        }
        inner
            .explicit_domain
            .move_dims_mut(dst, dst_pos, src, src_pos, count);
    }
}

#[cfg(test)]
thread_local! {
    static MULTI_ELEMENT_ARRAY_CLONES: std::cell::Cell<usize> =
        const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn record_multi_element_array_clone() {
    MULTI_ELEMENT_ARRAY_CLONES.with(|clones| clones.set(clones.get() + 1));
}

#[cfg(test)]
pub(crate) fn reset_multi_element_array_clones() {
    MULTI_ELEMENT_ARRAY_CLONES.with(|clones| clones.set(0));
}

#[cfg(test)]
pub(crate) fn multi_element_array_clones() -> usize {
    MULTI_ELEMENT_ARRAY_CLONES.with(std::cell::Cell::get)
}

macro_rules! multi_methods {
    () => {
        $crate::template::forward_methods! {
            fn ctx(&self) -> &crate::Context => self.core.ctx();

            fn space(&self) -> &crate::Space => self.core.space();

            fn len(&self) -> usize => self.core.len();

            fn is_empty(&self) -> bool => self.core.is_empty();

            /// # Panics
            ///
            /// Panics if the operands belong to different contexts.
            #[track_caller]
            fn plain_is_equal(&self, other: &Self) -> bool => self.core.plain_is_equal(&other.core);

            #[track_caller]
            fn align_params(self, model: &crate::Space) -> Self => Self { core: self.core.align_params_to(model) };

            fn flatten_range(self) -> Self => Self { core: self.core.flatten_range() };

            fn range_is_wrapping(&self) -> bool => self.core.range_is_wrapping();

            #[track_caller]
            fn drop_params(self, range: impl RangeBounds<usize>) -> Self =>
                Self { core: self.core.drop_params(range) };

            #[track_caller]
            /// # Panics
            ///
            /// Panics if `range` is outside its range tuple.
            fn drop_range_dims(self, range: impl RangeBounds<usize>) -> Self =>
                Self { core: self.core.drop_range_dims(range) };
        }
    };
}
pub(crate) use multi_methods;

macro_rules! multi_local_domain_methods {
    () => {
        $crate::template::forward_methods! {
            #[track_caller]
            fn add_params(self, count: usize) -> Self => Self { core: self.core.add_params(count) };

            #[track_caller]
            /// # Panics
            ///
            /// Panics if the resulting dimension count overflows.
            fn add_domain_dims(self, count: usize) -> Self => Self { core: self.core.add_domain_dims(count) };

            #[track_caller]
            fn insert_params(self, position: usize, count: usize) -> Self =>
                Self { core: self.core.insert_params(position, count) };

            #[track_caller]
            fn insert_domain_dims(self, position: usize, count: usize) -> Self =>
                Self { core: self.core.insert_domain_dims(position, count) };

            #[track_caller]
            /// # Panics
            ///
            /// Panics if `range` is outside its domain tuple.
            fn drop_domain_dims(self, range: impl RangeBounds<usize>) -> Self =>
                Self { core: self.core.drop_domain_dims(range) };

            #[track_caller]
            fn move_params_to_domain(self, destination: usize, source: impl RangeBounds<usize>) -> Self =>
                Self { core: self.core.move_params_to_domain(destination, source) };

            #[track_caller]
            /// # Panics
            ///
            /// Panics if either source or destination is out of bounds.
            fn move_domain_to_params(self, destination: usize, source: impl RangeBounds<usize>) -> Self =>
                Self { core: self.core.move_domain_to_params(destination, source) };
        }
    };
}
pub(crate) use multi_local_domain_methods;

macro_rules! multi_metadata_methods {
    () => {
        $crate::template::forward_methods! {
            fn tuple_id(&self, tuple: crate::SpaceTuple) -> Option<&crate::Id> => self.core.tuple_id(tuple);

            fn tuple_name(&self, tuple: crate::SpaceTuple) -> Option<&str> => self.core.tuple_name(tuple);

            fn has_tuple_id(&self, tuple: crate::SpaceTuple) -> bool => self.core.has_tuple_id(tuple);

            fn range_tuple_id(&self) -> Option<&crate::Id> => self.core.range_tuple_id();

            fn has_range_tuple_id(&self) -> bool => self.core.has_range_tuple_id();

            #[track_caller]
            fn set_tuple_id<'n>(self, tuple: crate::SpaceTuple, id: impl crate::IntoIdArg<'n>) -> Self =>
                Self { core: self.core.set_tuple_id(tuple, id) };

            #[track_caller]
            fn set_range_tuple_id<'n>(self, id: impl crate::IntoIdArg<'n>) -> Self =>
                Self { core: self.core.set_range_tuple_id(id) };

            #[track_caller]
            fn reset_tuple_id(self, tuple: crate::SpaceTuple) -> Self =>
                Self { core: self.core.reset_tuple_id(tuple) };

            fn reset_range_tuple_id(self) -> Self => Self { core: self.core.reset_range_tuple_id() };

            #[track_caller]
            fn set_tuple_name<'a>(self, tuple: crate::SpaceTuple, name: impl crate::IntoName<'a>) -> Self =>
                Self { core: self.core.set_tuple_name(tuple, name) };

            #[track_caller]
            fn set_dim_id<'n>(self, dim: crate::SpaceDim, position: usize, id: impl crate::IntoIdArg<'n>) -> Self =>
                Self { core: self.core.set_dim_id(dim, position, id) };

            #[track_caller]
            fn set_dim_name<'a>(self, dim: crate::SpaceDim, position: usize, name: impl crate::IntoName<'a>) -> Self =>
                Self { core: self.core.set_dim_name(dim, position, name) };

            fn dim_id(&self, dim: crate::SpaceDim, position: usize) -> Option<&crate::Id> =>
                self.core.dim_id(dim, position);

            fn find_dim_by_id(&self, dim: crate::SpaceDim, id: &crate::Id) -> Option<usize> =>
                self.core.find_dim_by_id(dim, id);

            fn find_dim_by_name(&self, dim: crate::SpaceDim, name: &str) -> Option<usize> =>
                self.core.find_dim_by_name(dim, name);

            fn dim(&self, dim: crate::SpaceDim) -> usize => self.core.dim(dim);

            fn total_dim(&self) -> usize => self.core.total_dim();
        }
    };
}
pub(crate) use multi_metadata_methods;

macro_rules! multi_range_methods {
    () => {
        $crate::template::forward_methods! {
            #[track_caller]
            fn range_product(self, other: Self) -> Self => Self { core: self.core.range_product(other.core) };

            #[track_caller]
            fn flat_range_product(self, other: Self) -> Self =>
                Self { core: self.core.flat_range_product(other.core) };

            #[track_caller]
            fn factor_range(self) -> Self => Self { core: self.core.factor_range() };

            #[track_caller]
            fn range_factor_domain(self) -> Self => Self { core: self.core.range_factor_domain() };

            #[track_caller]
            fn range_factor_range(self) -> Self => Self { core: self.core.range_factor_range() };

            #[track_caller]
            fn range_splice(self, position: usize, other: Self) -> Self =>
                Self { core: self.core.range_splice(position, other.core) };
        }
    };
}
pub(crate) use multi_range_methods;

macro_rules! multi_no_domain_methods {
    () => {
        $crate::template::forward_methods! {
            #[track_caller]
            fn from_range(self) -> Self => Self { core: self.core.into_map_from_range() };

            fn domain_space(&self) -> crate::Space => self.core.domain_space();

            #[track_caller]
            fn product(self, other: Self) -> Self => Self { core: self.core.product(other.core) };

            #[track_caller]
            fn splice(self, domain_position: usize, range_position: usize, other: Self) -> Self =>
                Self { core: self.core.splice(domain_position, range_position, other.core) };

            #[track_caller]
            fn add_params(self, count: usize) -> Self => Self { core: self.core.add_params_domainless(count) };

            #[track_caller]
            fn insert_params(self, position: usize, count: usize) -> Self =>
                Self { core: self.core.insert_params_domainless(position, count) };

            #[track_caller]
            fn add_domain_dims(self, count: usize) -> Self =>
                Self { core: self.core.add_domain_dims_domainless(count) };

            #[track_caller]
            fn insert_domain_dims(self, position: usize, count: usize) -> Self =>
                Self { core: self.core.insert_domain_dims_domainless(position, count) };

            #[track_caller]
            fn project_out_params(self, range: impl RangeBounds<usize>) -> Self =>
                Self { core: self.core.project_out_params(range) };

            #[track_caller]
            fn project_out_domain(self, range: impl RangeBounds<usize>) -> Self =>
                Self { core: self.core.project_out_domain(range) };

            #[track_caller]
            fn project_out_range(self, range: impl RangeBounds<usize>) -> Self =>
                Self { core: self.core.project_out_range(range) };

            fn project_domain_on_params(self) -> Self => Self { core: self.core.project_domain_on_params() };

            #[track_caller]
            fn involves_dims(&self, dim: SpaceDim, range: impl RangeBounds<usize>) -> bool =>
                self.core.involves_dims(dim, range);
        }
    };
}
pub(crate) use multi_no_domain_methods;
