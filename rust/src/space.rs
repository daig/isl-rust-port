use crate::Context;
use crate::ctx::{Parse, ParseError};
use crate::formula::{ParsedExpr, ParsedFormula, ParsedTuple};
use crate::id::{Id, IntoIdArg};
use crate::int::{IntMatrix, IntVec, merge_div_matrices};
use crate::tuple::{Dyn, TupleSpec};
use std::fmt;
use std::marker::PhantomData;
use std::ops::{Bound, RangeBounds};
use std::rc::Rc;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SetDim {
    Param,
    Set,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MapDim {
    Param,
    In,
    Out,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SpaceDim {
    Param,
    Set,
    In,
    Out,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SpaceTuple {
    Set,
    In,
    Out,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AffCoeffDim {
    Param,
    In,
    Div,
}

#[derive(Clone)]
#[must_use]
pub struct Space {
    ctx: Context,
    data: Rc<SpaceData>,
}

#[derive(Clone, Debug)]
struct SpaceData {
    params: Vec<Option<Id>>,
    shape: SpaceShape,
}

#[derive(Clone, Debug)]
enum SpaceShape {
    Params,
    Set(TupleData),
    Map { domain: TupleData, range: TupleData },
}

#[derive(Clone, Debug)]
struct TupleData {
    id: Option<Id>,
    dims: Vec<Option<Id>>,
    nested: Option<Box<(TupleData, TupleData)>>,
}

impl TupleData {
    fn anonymous(arity: usize) -> Self {
        Self {
            id: None,
            dims: vec![None; arity],
            nested: None,
        }
    }

    fn pair(left: TupleData, right: TupleData) -> Self {
        let mut dims = left.dims.clone();
        dims.extend(right.dims.iter().cloned());
        Self {
            id: None,
            dims,
            nested: Some(Box::new((left, right))),
        }
    }

    fn flatten(mut self) -> Self {
        self.id = None;
        self.nested = None;
        self
    }

    fn reverse_pair(mut self) -> Self {
        let (left, right) = self
            .nested
            .take()
            .map(|pair| *pair)
            .expect("tuple is not wrapping a map space");
        let preserve_id = left.equal_for_space(&right);
        let mut reversed = Self::pair(right, left);
        if preserve_id {
            reversed.id = self.id;
        }
        reversed
    }

    fn arity(&self) -> usize {
        self.dims.len()
    }

    fn format_bindings(&self, prefix: &str, offset: &mut usize) -> String {
        if let Some(pair) = self.nested.as_deref() {
            return format!(
                "{}[{} -> {}]",
                self.id.as_ref().map_or("", |id| id.name()),
                pair.0.format_bindings(prefix, offset),
                pair.1.format_bindings(prefix, offset)
            );
        }
        let elements = (0..self.arity())
            .map(|_| {
                let name = format!("{prefix}{offset}");
                *offset += 1;
                name
            })
            .collect::<Vec<_>>()
            .join(", ");
        format!(
            "{}[{elements}]",
            self.id.as_ref().map_or("", |id| id.name())
        )
    }

    fn format_expressions(&self, expressions: &[String], offset: &mut usize) -> String {
        if let Some(pair) = self.nested.as_deref() {
            return format!(
                "{}[{} -> {}]",
                self.id.as_ref().map_or("", |id| id.name()),
                pair.0.format_expressions(expressions, offset),
                pair.1.format_expressions(expressions, offset)
            );
        }
        let end = offset
            .checked_add(self.arity())
            .expect("expression position overflow");
        let elements = expressions
            .get(*offset..end)
            .expect("expression count does not match range arity")
            .join(", ");
        *offset = end;
        format!(
            "{}[{elements}]",
            self.id.as_ref().map_or("", |id| id.name())
        )
    }

    fn equal_for_space(&self, other: &Self) -> bool {
        self.arity() == other.arity()
            && self.id == other.id
            && match (&self.nested, &other.nested) {
                (None, None) => true,
                (Some(left), Some(right)) => {
                    left.0.equal_for_space(&right.0) && left.1.equal_for_space(&right.1)
                }
                _ => false,
            }
    }
}

fn tuple_data_from_shape(ctx: &Context, shape: &crate::relation::TupleShape) -> TupleData {
    match shape {
        crate::relation::TupleShape::Flat { name, arity } => TupleData {
            id: name.as_ref().map(|name| Id::new(ctx, name.clone())),
            dims: vec![None; *arity],
            nested: None,
        },
        crate::relation::TupleShape::Pair(left, right) => TupleData::pair(
            tuple_data_from_shape(ctx, left),
            tuple_data_from_shape(ctx, right),
        ),
    }
}

impl Space {
    #[must_use]
    pub fn params(ctx: &Context, n_params: usize) -> Self {
        Self {
            ctx: ctx.clone(),
            data: Rc::new(SpaceData {
                params: vec![None; n_params],
                shape: SpaceShape::Params,
            }),
        }
    }

    #[must_use]
    pub fn set(ctx: &Context, n_params: usize, n_set: usize) -> Self {
        Self {
            ctx: ctx.clone(),
            data: Rc::new(SpaceData {
                params: vec![None; n_params],
                shape: SpaceShape::Set(TupleData::anonymous(n_set)),
            }),
        }
    }

    #[must_use]
    pub fn map(ctx: &Context, n_params: usize, n_in: usize, n_out: usize) -> Self {
        Self {
            ctx: ctx.clone(),
            data: Rc::new(SpaceData {
                params: vec![None; n_params],
                shape: SpaceShape::Map {
                    domain: TupleData::anonymous(n_in),
                    range: TupleData::anonymous(n_out),
                },
            }),
        }
    }

    pub(crate) fn set_from_shape(
        ctx: &Context,
        n_params: usize,
        tuple: &crate::relation::TupleShape,
    ) -> Self {
        Self {
            ctx: ctx.clone(),
            data: Rc::new(SpaceData {
                params: vec![None; n_params],
                shape: SpaceShape::Set(tuple_data_from_shape(ctx, tuple)),
            }),
        }
    }

    pub(crate) fn map_from_shapes(
        ctx: &Context,
        n_params: usize,
        domain: &crate::relation::TupleShape,
        range: &crate::relation::TupleShape,
    ) -> Self {
        Self {
            ctx: ctx.clone(),
            data: Rc::new(SpaceData {
                params: vec![None; n_params],
                shape: SpaceShape::Map {
                    domain: tuple_data_from_shape(ctx, domain),
                    range: tuple_data_from_shape(ctx, range),
                },
            }),
        }
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        &self.ctx
    }

    #[must_use]
    pub fn is_params(&self) -> bool {
        matches!(self.data.shape, SpaceShape::Params)
    }

    #[must_use]
    pub fn is_set(&self) -> bool {
        matches!(self.data.shape, SpaceShape::Set(_))
    }

    #[must_use]
    pub fn is_map(&self) -> bool {
        matches!(self.data.shape, SpaceShape::Map { .. })
    }

    #[must_use]
    pub fn dim(&self, dim: SpaceDim) -> usize {
        match (dim, &self.data.shape) {
            (SpaceDim::Param, _) => self.data.params.len(),
            (SpaceDim::Set, SpaceShape::Set(tuple)) => tuple.arity(),
            (SpaceDim::In, SpaceShape::Map { domain, .. }) => domain.arity(),
            (SpaceDim::Out, SpaceShape::Map { range, .. }) => range.arity(),
            _ => panic!("dimension kind {dim:?} does not apply to this space"),
        }
    }

    #[must_use]
    pub fn total_dim(&self) -> usize {
        self.data.params.len()
            + match &self.data.shape {
                SpaceShape::Params => 0,
                SpaceShape::Set(tuple) => tuple.arity(),
                SpaceShape::Map { domain, range } => domain.arity() + range.arity(),
            }
    }

    fn tuple(&self, tuple: SpaceTuple) -> &TupleData {
        match (tuple, &self.data.shape) {
            (SpaceTuple::Set, SpaceShape::Set(data)) => data,
            (SpaceTuple::In, SpaceShape::Map { domain, .. }) => domain,
            (SpaceTuple::Out, SpaceShape::Map { range, .. }) => range,
            _ => panic!("tuple {tuple:?} does not apply to this space"),
        }
    }

    fn tuple_mut(data: &mut SpaceData, tuple: SpaceTuple) -> &mut TupleData {
        match (tuple, &mut data.shape) {
            (SpaceTuple::Set, SpaceShape::Set(data)) => data,
            (SpaceTuple::In, SpaceShape::Map { domain, .. }) => domain,
            (SpaceTuple::Out, SpaceShape::Map { range, .. }) => range,
            _ => panic!("tuple {tuple:?} does not apply to this space"),
        }
    }

    #[must_use]
    pub fn tuple_dim(&self, tuple: SpaceTuple) -> usize {
        self.tuple(tuple).arity()
    }

    #[must_use]
    pub fn tuple_id(&self, tuple: SpaceTuple) -> Option<&Id> {
        self.tuple(tuple).id.as_ref()
    }

    #[must_use]
    pub fn tuple_name(&self, tuple: SpaceTuple) -> Option<&str> {
        self.tuple_id(tuple).map(Id::name)
    }

    #[must_use]
    pub fn tuple_is_anonymous(&self, tuple: SpaceTuple) -> bool {
        let tuple = self.tuple(tuple);
        tuple.id.is_none() && tuple.nested.is_none()
    }

    #[must_use]
    pub fn tuple_pair(&self, tuple: SpaceTuple) -> Option<(Space, Space)> {
        let tuple = self.tuple(tuple);
        let (left, right) = tuple.nested.as_deref()?;
        let make = |tuple: &TupleData| Space {
            ctx: self.ctx.clone(),
            data: Rc::new(SpaceData {
                params: self.data.params.clone(),
                shape: SpaceShape::Set(tuple.clone()),
            }),
        };
        Some((make(left), make(right)))
    }

    #[must_use]
    pub fn set_tuple_id(mut self, tuple: SpaceTuple, id: impl IntoIdArg) -> Self {
        let id = id.into_id(&self.ctx);
        Self::tuple_mut(Rc::make_mut(&mut self.data), tuple).id = id;
        self
    }

    #[must_use]
    pub fn reset_tuple_id(mut self, tuple: SpaceTuple) -> Self {
        Self::tuple_mut(Rc::make_mut(&mut self.data), tuple).id = None;
        self
    }

    #[must_use]
    pub fn dim_id(&self, dim: SpaceDim, position: usize) -> Option<&Id> {
        let dimensions = match (dim, &self.data.shape) {
            (SpaceDim::Param, _) => &self.data.params,
            (SpaceDim::Set, SpaceShape::Set(tuple)) => &tuple.dims,
            (SpaceDim::In, SpaceShape::Map { domain, .. }) => &domain.dims,
            (SpaceDim::Out, SpaceShape::Map { range, .. }) => &range.dims,
            _ => panic!("dimension kind {dim:?} does not apply to this space"),
        };
        dimensions
            .get(position)
            .unwrap_or_else(|| panic!("dimension position {position} is out of bounds"))
            .as_ref()
    }

    #[must_use]
    pub fn dim_name(&self, dim: SpaceDim, position: usize) -> Option<&str> {
        self.dim_id(dim, position).map(Id::name)
    }

    #[must_use]
    pub fn set_dim_id(mut self, dim: SpaceDim, position: usize, id: impl IntoIdArg) -> Self {
        let id = id.into_id(&self.ctx);
        let data = Rc::make_mut(&mut self.data);
        let dimensions = match (dim, &mut data.shape) {
            (SpaceDim::Param, _) => &mut data.params,
            (SpaceDim::Set, SpaceShape::Set(tuple)) => &mut tuple.dims,
            (SpaceDim::In, SpaceShape::Map { domain, .. }) => &mut domain.dims,
            (SpaceDim::Out, SpaceShape::Map { range, .. }) => &mut range.dims,
            _ => panic!("dimension kind {dim:?} does not apply to this space"),
        };
        *dimensions
            .get_mut(position)
            .unwrap_or_else(|| panic!("dimension position {position} is out of bounds")) = id;
        self
    }

    #[must_use]
    pub fn has_equal_params(&self, other: &Space) -> bool {
        self.data.params == other.data.params
    }

    #[must_use]
    pub fn tuple_is_equal(
        &self,
        tuple: SpaceTuple,
        other: &Space,
        other_tuple: SpaceTuple,
    ) -> bool {
        self.tuple(tuple).equal_for_space(other.tuple(other_tuple))
    }

    #[must_use]
    pub fn has_equal_tuples(&self, other: &Space) -> bool {
        match (&self.data.shape, &other.data.shape) {
            (SpaceShape::Params, SpaceShape::Params) => true,
            (SpaceShape::Set(left), SpaceShape::Set(right)) => left.equal_for_space(right),
            (
                SpaceShape::Map {
                    domain: left_domain,
                    range: left_range,
                },
                SpaceShape::Map {
                    domain: right_domain,
                    range: right_range,
                },
            ) => {
                left_domain.equal_for_space(right_domain) && left_range.equal_for_space(right_range)
            }
            _ => false,
        }
    }

    #[must_use]
    pub fn is_domain_of(&self, other: &Space) -> bool {
        self.is_set()
            && other.is_map()
            && self.has_equal_params(other)
            && self.tuple_is_equal(SpaceTuple::Set, other, SpaceTuple::In)
    }

    #[must_use]
    pub fn is_range_of(&self, other: &Space) -> bool {
        self.is_set()
            && other.is_map()
            && self.has_equal_params(other)
            && self.tuple_is_equal(SpaceTuple::Set, other, SpaceTuple::Out)
    }

    #[must_use]
    pub fn domain(&self) -> Space {
        let SpaceShape::Map { domain, .. } = &self.data.shape else {
            panic!("domain requires a map space")
        };
        Space {
            ctx: self.ctx.clone(),
            data: Rc::new(SpaceData {
                params: self.data.params.clone(),
                shape: SpaceShape::Set(domain.clone()),
            }),
        }
    }

    #[must_use]
    pub fn range(&self) -> Space {
        let SpaceShape::Map { range, .. } = &self.data.shape else {
            panic!("range requires a map space")
        };
        Space {
            ctx: self.ctx.clone(),
            data: Rc::new(SpaceData {
                params: self.data.params.clone(),
                shape: SpaceShape::Set(range.clone()),
            }),
        }
    }

    #[must_use]
    pub fn from_domain_and_range(domain: Space, range: Space) -> Space {
        domain.ctx.assert_same(&range.ctx);
        assert!(domain.has_equal_params(&range), "parameters do not match");
        let SpaceShape::Set(domain_tuple) = &domain.data.shape else {
            panic!("domain must be a set space")
        };
        let SpaceShape::Set(range_tuple) = &range.data.shape else {
            panic!("range must be a set space")
        };
        Space {
            ctx: domain.ctx.clone(),
            data: Rc::new(SpaceData {
                params: domain.data.params.clone(),
                shape: SpaceShape::Map {
                    domain: domain_tuple.clone(),
                    range: range_tuple.clone(),
                },
            }),
        }
    }

    #[must_use]
    pub fn reverse(self) -> Space {
        let SpaceShape::Map { domain, range } = &self.data.shape else {
            panic!("reverse requires a map space")
        };
        Space {
            ctx: self.ctx.clone(),
            data: Rc::new(SpaceData {
                params: self.data.params.clone(),
                shape: SpaceShape::Map {
                    domain: range.clone(),
                    range: domain.clone(),
                },
            }),
        }
    }

    #[must_use]
    pub fn add_dims(mut self, dim: SpaceDim, count: usize) -> Space {
        if count == 0 {
            return self;
        }
        let data = Rc::make_mut(&mut self.data);
        let dimensions = match (dim, &mut data.shape) {
            (SpaceDim::Param, _) => &mut data.params,
            (SpaceDim::Set, SpaceShape::Set(tuple)) => &mut tuple.dims,
            (SpaceDim::In, SpaceShape::Map { domain, .. }) => &mut domain.dims,
            (SpaceDim::Out, SpaceShape::Map { range, .. }) => &mut range.dims,
            _ => panic!("dimension kind {dim:?} does not apply to this space"),
        };
        dimensions.resize(
            dimensions
                .len()
                .checked_add(count)
                .expect("dimension overflow"),
            None,
        );
        self
    }

    #[must_use]
    pub fn insert_dims(mut self, dim: SpaceDim, position: usize, count: usize) -> Space {
        let length = self.dim(dim);
        assert!(
            position <= length,
            "dimension position {position} is out of bounds"
        );
        if count == 0 {
            return self;
        }
        let data = Rc::make_mut(&mut self.data);
        let dimensions = match (dim, &mut data.shape) {
            (SpaceDim::Param, _) => &mut data.params,
            (SpaceDim::Set, SpaceShape::Set(tuple)) => {
                *tuple = tuple.clone().flatten();
                &mut tuple.dims
            }
            (SpaceDim::In, SpaceShape::Map { domain, .. }) => {
                *domain = domain.clone().flatten();
                &mut domain.dims
            }
            (SpaceDim::Out, SpaceShape::Map { range, .. }) => {
                *range = range.clone().flatten();
                &mut range.dims
            }
            _ => panic!("dimension kind {dim:?} does not apply to this space"),
        };
        dimensions.splice(position..position, std::iter::repeat_n(None, count));
        self
    }

    #[must_use]
    pub fn drop_dims(mut self, dim: SpaceDim, range: impl RangeBounds<usize>) -> Space {
        let count = self.dim(dim);
        let range = normalize_range(range, count);
        if range.start == range.end {
            return self;
        }
        let data = Rc::make_mut(&mut self.data);
        let dimensions = match (dim, &mut data.shape) {
            (SpaceDim::Param, _) => &mut data.params,
            (SpaceDim::Set, SpaceShape::Set(tuple)) => {
                *tuple = tuple.clone().flatten();
                &mut tuple.dims
            }
            (SpaceDim::In, SpaceShape::Map { domain, .. }) => {
                *domain = domain.clone().flatten();
                &mut domain.dims
            }
            (SpaceDim::Out, SpaceShape::Map { range, .. }) => {
                *range = range.clone().flatten();
                &mut range.dims
            }
            _ => panic!("dimension kind {dim:?} does not apply to this space"),
        };
        dimensions.drain(range);
        self
    }

    #[must_use]
    pub fn unit(ctx: &Context) -> Self {
        Self::params(ctx, 0)
    }

    #[must_use]
    pub fn set_domain_tuple_id(self, id: impl IntoIdArg) -> Self {
        self.set_tuple_id(SpaceTuple::In, id)
    }

    #[must_use]
    pub fn set_range_tuple_id(self, id: impl IntoIdArg) -> Self {
        let tuple = if self.is_set() {
            SpaceTuple::Set
        } else {
            SpaceTuple::Out
        };
        self.set_tuple_id(tuple, id)
    }

    #[must_use]
    pub fn find_dim_by_id(&self, dim: SpaceDim, id: &Id) -> Option<usize> {
        self.ctx.assert_same(id.ctx());
        (0..self.dim(dim)).find(|&position| self.dim_id(dim, position) == Some(id))
    }

    #[must_use]
    pub fn find_dim_by_name(&self, dim: SpaceDim, name: &str) -> Option<usize> {
        (0..self.dim(dim)).find(|&position| self.dim_name(dim, position) == Some(name))
    }

    #[must_use]
    pub fn add_param_id(mut self, id: impl IntoIdArg) -> Self {
        let Some(id) = id.into_id(&self.ctx) else {
            panic!("parameter identifier cannot be absent")
        };
        if self.find_dim_by_id(SpaceDim::Param, &id).is_some() {
            return self;
        }
        Rc::make_mut(&mut self.data).params.push(Some(id));
        self
    }

    #[must_use]
    pub fn drop_all_params(mut self) -> Self {
        Rc::make_mut(&mut self.data).params.clear();
        self
    }

    #[must_use]
    pub fn parameter_space(mut self) -> Self {
        Rc::make_mut(&mut self.data).shape = SpaceShape::Params;
        self
    }

    #[must_use]
    pub fn add_unnamed_tuple(mut self, arity: usize) -> Self {
        let data = Rc::make_mut(&mut self.data);
        data.shape = match &data.shape {
            SpaceShape::Params => SpaceShape::Set(TupleData::anonymous(arity)),
            SpaceShape::Set(domain) => SpaceShape::Map {
                domain: domain.clone(),
                range: TupleData::anonymous(arity),
            },
            SpaceShape::Map { .. } => panic!("cannot add a tuple to a map space"),
        };
        self
    }

    #[must_use]
    pub fn add_named_tuple(self, id: impl IntoIdArg, arity: usize) -> Self {
        let mut space = self.add_unnamed_tuple(arity);
        let tuple = if space.is_set() {
            SpaceTuple::Set
        } else {
            SpaceTuple::Out
        };
        space = space.set_tuple_id(tuple, id);
        space
    }

    #[must_use]
    pub fn set_from_params(mut self) -> Self {
        let data = Rc::make_mut(&mut self.data);
        assert!(
            matches!(data.shape, SpaceShape::Params),
            "set_from_params requires a parameter space"
        );
        data.shape = SpaceShape::Set(TupleData::anonymous(0));
        self
    }

    #[must_use]
    pub fn from_domain(mut self) -> Self {
        let data = Rc::make_mut(&mut self.data);
        let SpaceShape::Set(domain) = &data.shape else {
            panic!("from_domain requires a set space")
        };
        data.shape = SpaceShape::Map {
            domain: domain.clone(),
            range: TupleData::anonymous(0),
        };
        self
    }

    #[must_use]
    pub fn from_range(mut self) -> Self {
        let data = Rc::make_mut(&mut self.data);
        let SpaceShape::Set(range) = &data.shape else {
            panic!("from_range requires a set space")
        };
        data.shape = SpaceShape::Map {
            domain: TupleData::anonymous(0),
            range: range.clone(),
        };
        self
    }

    #[must_use]
    pub fn is_wrapping(&self) -> bool {
        matches!(&self.data.shape, SpaceShape::Set(tuple) if tuple.nested.is_some())
    }

    #[must_use]
    pub fn domain_is_wrapping(&self) -> bool {
        matches!(&self.data.shape, SpaceShape::Map { domain, .. } if domain.nested.is_some())
    }

    #[must_use]
    pub fn range_is_wrapping(&self) -> bool {
        matches!(&self.data.shape, SpaceShape::Map { range, .. } if range.nested.is_some())
    }

    #[must_use]
    pub fn is_product(&self) -> bool {
        self.is_wrapping()
            || matches!(&self.data.shape, SpaceShape::Map { domain, range }
                if domain.nested.is_some() && range.nested.is_some())
    }

    #[must_use]
    pub fn wrap(mut self) -> Self {
        let data = Rc::make_mut(&mut self.data);
        let SpaceShape::Map { domain, range } = &data.shape else {
            panic!("wrap requires a map space")
        };
        data.shape = SpaceShape::Set(TupleData::pair(domain.clone(), range.clone()));
        self
    }

    #[must_use]
    pub fn unwrap(mut self) -> Self {
        let data = Rc::make_mut(&mut self.data);
        let SpaceShape::Set(tuple) = &data.shape else {
            panic!("unwrap requires a wrapping set space")
        };
        let (domain, range) = tuple
            .nested
            .as_deref()
            .cloned()
            .expect("unwrap requires a wrapping set space");
        data.shape = SpaceShape::Map { domain, range };
        self
    }

    #[must_use]
    pub fn map_from_set(mut self) -> Self {
        let data = Rc::make_mut(&mut self.data);
        let SpaceShape::Set(tuple) = &data.shape else {
            panic!("map_from_set requires a set space")
        };
        data.shape = SpaceShape::Map {
            domain: tuple.clone(),
            range: tuple.clone(),
        };
        self
    }

    #[must_use]
    pub fn product(self, other: Space) -> Self {
        self.ctx.assert_same(&other.ctx);
        assert!(self.has_equal_params(&other), "parameters do not match");
        let shape = match (&self.data.shape, &other.data.shape) {
            (SpaceShape::Set(left), SpaceShape::Set(right)) => {
                SpaceShape::Set(TupleData::pair(left.clone(), right.clone()))
            }
            (
                SpaceShape::Map {
                    domain: left_domain,
                    range: left_range,
                },
                SpaceShape::Map {
                    domain: right_domain,
                    range: right_range,
                },
            ) => SpaceShape::Map {
                domain: TupleData::pair(left_domain.clone(), right_domain.clone()),
                range: TupleData::pair(left_range.clone(), right_range.clone()),
            },
            _ => panic!("product requires either two set spaces or two map spaces"),
        };
        Self {
            ctx: self.ctx.clone(),
            data: Rc::new(SpaceData {
                params: self.data.params.clone(),
                shape,
            }),
        }
    }

    #[must_use]
    pub fn join(self, other: Space) -> Self {
        self.ctx.assert_same(&other.ctx);
        assert!(self.has_equal_params(&other), "parameters do not match");
        let (
            SpaceShape::Map {
                domain,
                range: middle,
            },
            SpaceShape::Map {
                domain: other_middle,
                range,
            },
        ) = (&self.data.shape, &other.data.shape)
        else {
            panic!("join requires two map spaces")
        };
        assert!(
            middle.equal_for_space(other_middle),
            "range of the first space does not match domain of the second"
        );
        Self::map_with_tuples(
            &self.ctx,
            self.data.params.clone(),
            domain.clone(),
            range.clone(),
        )
    }

    #[must_use]
    pub fn domain_product(self, other: Space) -> Self {
        self.ctx.assert_same(&other.ctx);
        assert!(self.has_equal_params(&other), "parameters do not match");
        let (
            SpaceShape::Map {
                domain: left_domain,
                range: left_range,
            },
            SpaceShape::Map {
                domain: right_domain,
                range: right_range,
            },
        ) = (&self.data.shape, &other.data.shape)
        else {
            panic!("domain_product requires two map spaces")
        };
        assert!(
            left_range.equal_for_space(right_range),
            "ranges do not match"
        );
        Self::map_with_tuples(
            &self.ctx,
            self.data.params.clone(),
            TupleData::pair(left_domain.clone(), right_domain.clone()),
            left_range.clone(),
        )
    }

    #[must_use]
    pub fn range_product(self, other: Space) -> Self {
        self.ctx.assert_same(&other.ctx);
        assert!(self.has_equal_params(&other), "parameters do not match");
        let (
            SpaceShape::Map {
                domain: left_domain,
                range: left_range,
            },
            SpaceShape::Map {
                domain: right_domain,
                range: right_range,
            },
        ) = (&self.data.shape, &other.data.shape)
        else {
            panic!("range_product requires two map spaces")
        };
        assert!(
            left_domain.equal_for_space(right_domain),
            "domains do not match"
        );
        Self::map_with_tuples(
            &self.ctx,
            self.data.params.clone(),
            left_domain.clone(),
            TupleData::pair(left_range.clone(), right_range.clone()),
        )
    }

    #[must_use]
    pub fn domain_reverse(mut self) -> Self {
        let data = Rc::make_mut(&mut self.data);
        let SpaceShape::Map { domain, .. } = &mut data.shape else {
            panic!("domain_reverse requires a map space")
        };
        *domain = domain.clone().reverse_pair();
        self
    }

    #[must_use]
    pub fn range_reverse(mut self) -> Self {
        let data = Rc::make_mut(&mut self.data);
        let SpaceShape::Map { range, .. } = &mut data.shape else {
            panic!("range_reverse requires a map space")
        };
        *range = range.clone().reverse_pair();
        self
    }

    #[must_use]
    pub fn wrapped_reverse(mut self) -> Self {
        let data = Rc::make_mut(&mut self.data);
        let SpaceShape::Set(tuple) = &mut data.shape else {
            panic!("wrapped_reverse requires a wrapping set space")
        };
        *tuple = tuple.clone().reverse_pair();
        self
    }

    #[must_use]
    pub fn flatten_domain(mut self) -> Self {
        let needs_flattening =
            matches!(&self.data.shape, SpaceShape::Map { domain, .. } if domain.nested.is_some());
        if !needs_flattening {
            return self;
        }
        let SpaceShape::Map { domain, .. } = &mut Rc::make_mut(&mut self.data).shape else {
            unreachable!("flattening requirement was checked")
        };
        *domain = domain.clone().flatten();
        self
    }

    #[must_use]
    pub fn flatten_range(mut self) -> Self {
        let needs_flattening = match &self.data.shape {
            SpaceShape::Set(tuple) | SpaceShape::Map { range: tuple, .. } => tuple.nested.is_some(),
            SpaceShape::Params => false,
        };
        if !needs_flattening {
            return self;
        }
        match &mut Rc::make_mut(&mut self.data).shape {
            SpaceShape::Set(tuple) | SpaceShape::Map { range: tuple, .. } => {
                *tuple = tuple.clone().flatten()
            }
            SpaceShape::Params => unreachable!("flattening requirement was checked"),
        }
        self
    }

    #[must_use]
    pub fn factor_domain(self) -> Self {
        match &self.data.shape {
            SpaceShape::Set(tuple) => {
                let (left, _) = tuple
                    .nested
                    .as_deref()
                    .expect("factor_domain requires a product space");
                Self::set_with_tuple(&self.ctx, self.data.params.clone(), left.clone())
            }
            SpaceShape::Map { domain, range } => {
                let (domain, _) = domain
                    .nested
                    .as_deref()
                    .expect("factor_domain requires a product domain");
                let (range, _) = range
                    .nested
                    .as_deref()
                    .expect("factor_domain requires a product range");
                Self::map_with_tuples(
                    &self.ctx,
                    self.data.params.clone(),
                    domain.clone(),
                    range.clone(),
                )
            }
            SpaceShape::Params => panic!("factor_domain requires a product space"),
        }
    }

    #[must_use]
    pub fn factor_range(self) -> Self {
        match &self.data.shape {
            SpaceShape::Set(tuple) => {
                let (_, right) = tuple
                    .nested
                    .as_deref()
                    .expect("factor_range requires a product space");
                Self::set_with_tuple(&self.ctx, self.data.params.clone(), right.clone())
            }
            SpaceShape::Map { domain, range } => {
                let (_, domain) = domain
                    .nested
                    .as_deref()
                    .expect("factor_range requires a product domain");
                let (_, range) = range
                    .nested
                    .as_deref()
                    .expect("factor_range requires a product range");
                Self::map_with_tuples(
                    &self.ctx,
                    self.data.params.clone(),
                    domain.clone(),
                    range.clone(),
                )
            }
            SpaceShape::Params => panic!("factor_range requires a product space"),
        }
    }

    #[must_use]
    pub fn domain_factor_domain(self) -> Self {
        let SpaceShape::Map { domain, range } = &self.data.shape else {
            panic!("domain_factor_domain requires a map space")
        };
        let (domain, _) = domain
            .nested
            .as_deref()
            .expect("domain_factor_domain requires a wrapping domain");
        Self::map_with_tuples(
            &self.ctx,
            self.data.params.clone(),
            domain.clone(),
            range.clone(),
        )
    }

    #[must_use]
    pub fn domain_factor_range(self) -> Self {
        let SpaceShape::Map { domain, range } = &self.data.shape else {
            panic!("domain_factor_range requires a map space")
        };
        let (_, domain) = domain
            .nested
            .as_deref()
            .expect("domain_factor_range requires a wrapping domain");
        Self::map_with_tuples(
            &self.ctx,
            self.data.params.clone(),
            domain.clone(),
            range.clone(),
        )
    }

    #[must_use]
    pub fn range_factor_domain(self) -> Self {
        let SpaceShape::Map { domain, range } = &self.data.shape else {
            panic!("range_factor_domain requires a map space")
        };
        let (range, _) = range
            .nested
            .as_deref()
            .expect("range_factor_domain requires a wrapping range");
        Self::map_with_tuples(
            &self.ctx,
            self.data.params.clone(),
            domain.clone(),
            range.clone(),
        )
    }

    #[must_use]
    pub fn range_factor_range(self) -> Self {
        let SpaceShape::Map { domain, range } = &self.data.shape else {
            panic!("range_factor_range requires a map space")
        };
        let (_, range) = range
            .nested
            .as_deref()
            .expect("range_factor_range requires a wrapping range");
        Self::map_with_tuples(
            &self.ctx,
            self.data.params.clone(),
            domain.clone(),
            range.clone(),
        )
    }

    #[must_use]
    pub fn domain_wrapped_domain(self) -> Self {
        self.domain().factor_domain()
    }

    #[must_use]
    pub fn domain_wrapped_range(self) -> Self {
        self.domain().factor_range()
    }

    #[must_use]
    pub fn range_wrapped_domain(self) -> Self {
        self.range().factor_domain()
    }

    #[must_use]
    pub fn range_wrapped_range(self) -> Self {
        self.range().factor_range()
    }

    #[must_use]
    pub fn can_zip(&self) -> bool {
        matches!(&self.data.shape, SpaceShape::Map { domain, range }
            if domain.nested.is_some() && range.nested.is_some())
    }

    #[must_use]
    pub fn can_curry(&self) -> bool {
        self.domain_is_wrapping()
    }

    #[must_use]
    pub fn can_uncurry(&self) -> bool {
        self.range_is_wrapping()
    }

    #[must_use]
    pub fn zip(self) -> Self {
        let SpaceShape::Map { domain, range } = &self.data.shape else {
            panic!("zip requires a map product space")
        };
        let (a, b) = domain
            .nested
            .as_deref()
            .expect("zip requires a wrapping domain");
        let (c, d) = range
            .nested
            .as_deref()
            .expect("zip requires a wrapping range");
        Self::map_with_tuples(
            &self.ctx,
            self.data.params.clone(),
            TupleData::pair(a.clone(), c.clone()),
            TupleData::pair(b.clone(), d.clone()),
        )
    }

    #[must_use]
    pub fn curry(self) -> Self {
        let SpaceShape::Map { domain, range } = &self.data.shape else {
            panic!("curry requires a map space")
        };
        let (a, b) = domain
            .nested
            .as_deref()
            .expect("curry requires a wrapping domain");
        Self::map_with_tuples(
            &self.ctx,
            self.data.params.clone(),
            a.clone(),
            TupleData::pair(b.clone(), range.clone()),
        )
    }

    #[must_use]
    pub fn can_range_curry(&self) -> bool {
        let SpaceShape::Map { range, .. } = &self.data.shape else {
            return false;
        };
        matches!(range.nested.as_deref(), Some((domain, _)) if domain.nested.is_some())
    }

    #[must_use]
    pub fn range_curry(self) -> Self {
        let SpaceShape::Map { domain, range } = &self.data.shape else {
            panic!("range_curry requires a map space")
        };
        let (nested_domain, d) = range
            .nested
            .as_deref()
            .expect("range_curry requires a wrapping range");
        let (b, c) = nested_domain
            .nested
            .as_deref()
            .expect("range_curry requires a curriable nested range");
        Self::map_with_tuples(
            &self.ctx,
            self.data.params.clone(),
            domain.clone(),
            TupleData::pair(b.clone(), TupleData::pair(c.clone(), d.clone())),
        )
    }

    #[must_use]
    pub fn uncurry(self) -> Self {
        let SpaceShape::Map { domain, range } = &self.data.shape else {
            panic!("uncurry requires a map space")
        };
        let (b, c) = range
            .nested
            .as_deref()
            .expect("uncurry requires a wrapping range");
        Self::map_with_tuples(
            &self.ctx,
            self.data.params.clone(),
            TupleData::pair(domain.clone(), b.clone()),
            c.clone(),
        )
    }

    #[must_use]
    pub fn domain_map(self) -> Self {
        let SpaceShape::Map { domain, range } = &self.data.shape else {
            panic!("domain_map requires a map space")
        };
        Self::map_with_tuples(
            &self.ctx,
            self.data.params.clone(),
            TupleData::pair(domain.clone(), range.clone()),
            domain.clone(),
        )
    }

    #[must_use]
    pub fn range_map(self) -> Self {
        let SpaceShape::Map { domain, range } = &self.data.shape else {
            panic!("range_map requires a map space")
        };
        Self::map_with_tuples(
            &self.ctx,
            self.data.params.clone(),
            TupleData::pair(domain.clone(), range.clone()),
            range.clone(),
        )
    }

    #[must_use]
    pub fn identity_multi_aff_on_domain(&self) -> crate::MultiAff {
        let SpaceShape::Set(tuple) = &self.data.shape else {
            panic!("identity_multi_aff_on_domain requires a set space")
        };
        let expressions = (0..tuple.arity())
            .map(|position| format!("i{position}"))
            .collect::<Vec<_>>();
        crate::MultiAff::parse(&self.ctx, &self.affine_source(tuple, tuple, &expressions))
            .expect("internally generated identity multi-affine expression must parse")
    }

    #[must_use]
    pub fn identity_multi_pw_aff_on_domain(&self) -> crate::MultiPwAff {
        let SpaceShape::Set(tuple) = &self.data.shape else {
            panic!("identity_multi_pw_aff_on_domain requires a set space")
        };
        let expressions = (0..tuple.arity())
            .map(|position| format!("i{position}"))
            .collect::<Vec<_>>();
        crate::MultiPwAff::parse(&self.ctx, &self.affine_source(tuple, tuple, &expressions))
            .expect("internally generated identity multiple piecewise expression must parse")
    }

    #[must_use]
    pub fn identity_pw_multi_aff_on_domain(&self) -> crate::PwMultiAff {
        let SpaceShape::Set(tuple) = &self.data.shape else {
            panic!("identity_pw_multi_aff_on_domain requires a set space")
        };
        let expressions = (0..tuple.arity())
            .map(|position| format!("i{position}"))
            .collect::<Vec<_>>();
        crate::PwMultiAff::parse(&self.ctx, &self.affine_source(tuple, tuple, &expressions))
            .expect("internally generated identity piecewise multi-affine expression must parse")
    }

    #[must_use]
    pub fn domain_map_multi_aff(&self) -> crate::MultiAff {
        let SpaceShape::Map { domain, range } = &self.data.shape else {
            panic!("domain_map_multi_aff requires a map space")
        };
        let wrapped = TupleData::pair(domain.clone(), range.clone());
        let expressions = (0..domain.arity())
            .map(|position| format!("i{position}"))
            .collect::<Vec<_>>();
        crate::MultiAff::parse(
            &self.ctx,
            &self.affine_source(&wrapped, domain, &expressions),
        )
        .expect("internally generated domain projection must parse")
    }

    #[must_use]
    pub fn range_map_multi_aff(&self) -> crate::MultiAff {
        let SpaceShape::Map { domain, range } = &self.data.shape else {
            panic!("range_map_multi_aff requires a map space")
        };
        let wrapped = TupleData::pair(domain.clone(), range.clone());
        let expressions = (0..range.arity())
            .map(|position| format!("i{}", domain.arity() + position))
            .collect::<Vec<_>>();
        crate::MultiAff::parse(
            &self.ctx,
            &self.affine_source(&wrapped, range, &expressions),
        )
        .expect("internally generated range projection must parse")
    }

    #[must_use]
    pub fn domain_map_pw_multi_aff(&self) -> crate::PwMultiAff {
        let source = self.domain_map_multi_aff().to_string();
        crate::PwMultiAff::parse(&self.ctx, &source)
            .expect("multi-affine domain projection must be piecewise representable")
    }

    #[must_use]
    pub fn range_map_pw_multi_aff(&self) -> crate::PwMultiAff {
        let source = self.range_map_multi_aff().to_string();
        crate::PwMultiAff::parse(&self.ctx, &source)
            .expect("multi-affine range projection must be piecewise representable")
    }

    #[must_use]
    pub fn zero_aff_on_domain(self) -> crate::Aff {
        assert!(self.is_set(), "zero_aff_on_domain requires a set space");
        crate::Aff::zero_on_domain(LocalSpace::new(self))
    }

    #[must_use]
    pub fn param_aff_on_domain_id(self, id: &Id) -> crate::Aff {
        let position = self
            .find_dim_by_id(SpaceDim::Param, id)
            .expect("identifier is not a parameter of this space");
        crate::Aff::var_on_domain(LocalSpace::new(self), AffCoeffDim::Param, position)
    }

    #[must_use]
    pub fn zero_multi_aff(&self) -> crate::MultiAff {
        let SpaceShape::Map { domain, range } = &self.data.shape else {
            panic!("zero_multi_aff requires a map space")
        };
        let expressions = vec![String::from("0"); range.arity()];
        crate::MultiAff::parse(&self.ctx, &self.affine_source(domain, range, &expressions))
            .expect("internally generated zero multi-affine expression must parse")
    }

    #[must_use]
    pub fn zero_multi_pw_aff(&self) -> crate::MultiPwAff {
        let source = self.zero_multi_aff().to_string();
        crate::MultiPwAff::parse(&self.ctx, &source)
            .expect("zero multi-affine expression must be piecewise representable")
    }

    #[must_use]
    pub fn zero_multi_union_pw_aff(&self) -> crate::MultiUnionPwAff {
        let SpaceShape::Set(tuple) = &self.data.shape else {
            panic!("zero_multi_union_pw_aff requires a set space")
        };
        assert_eq!(
            tuple.arity(),
            0,
            "a zero multi-union piecewise affine space must be zero-dimensional"
        );
        crate::MultiUnionPwAff::zero(&self.ctx)
    }

    #[must_use]
    pub fn multi_union_pw_aff(&self, components: Vec<crate::UnionPwAff>) -> crate::MultiUnionPwAff {
        let SpaceShape::Set(tuple) = &self.data.shape else {
            panic!("multi_union_pw_aff requires a set space")
        };
        assert_eq!(
            components.len(),
            tuple.arity(),
            "component count does not match space arity"
        );
        if components.is_empty() {
            return crate::MultiUnionPwAff::zero(&self.ctx);
        }
        for component in &components {
            self.ctx.assert_same(component.ctx());
        }
        crate::MultiUnionPwAff::from_components(components)
    }

    #[must_use]
    pub fn multi_aff_on_domain_multi_val(&self, values: crate::MultiVal) -> crate::MultiAff {
        self.ctx.assert_same(values.ctx());
        let SpaceShape::Set(domain) = &self.data.shape else {
            panic!("multi_aff_on_domain_multi_val requires a set domain space")
        };
        let range = TupleData::anonymous(values.len());
        let expressions = values.iter().map(ToString::to_string).collect::<Vec<_>>();
        crate::MultiAff::parse(&self.ctx, &self.affine_source(domain, &range, &expressions))
            .expect("internally generated constant multi-affine expression must parse")
    }

    #[must_use]
    pub fn multi_val(
        &self,
        values: impl IntoIterator<Item = impl crate::IntoVal>,
    ) -> crate::MultiVal {
        let SpaceShape::Set(tuple) = &self.data.shape else {
            panic!("multi_val requires a set space")
        };
        let values = crate::MultiVal::from_values(&self.ctx, values);
        assert_eq!(
            values.len(),
            tuple.arity(),
            "value count does not match space arity"
        );
        values
    }

    #[must_use]
    pub fn zero_multi_val(&self) -> crate::MultiVal {
        let SpaceShape::Set(tuple) = &self.data.shape else {
            panic!("zero_multi_val requires a set space")
        };
        crate::MultiVal::from_values(&self.ctx, std::iter::repeat_n(0, tuple.arity()))
    }

    #[must_use]
    pub fn multi_id(&self, ids: Vec<Option<Id>>) -> crate::MultiId {
        let SpaceShape::Set(tuple) = &self.data.shape else {
            panic!("multi_id requires a set space")
        };
        assert_eq!(
            ids.len(),
            tuple.arity(),
            "identifier count does not match space arity"
        );
        crate::MultiId::new(&self.ctx, ids)
    }

    #[must_use]
    pub fn universe_set(self) -> crate::Set {
        assert!(self.is_set(), "universe_set requires a set space");
        crate::Set::universe(SetSpace {
            space: self,
            _spec: PhantomData,
        })
    }

    #[must_use]
    pub fn universe_map(self) -> crate::Map {
        assert!(self.is_map(), "universe_map requires a map space");
        crate::Map::universe(MapSpace {
            space: self,
            _spec: PhantomData,
        })
    }

    fn affine_source(
        &self,
        domain: &TupleData,
        range: &TupleData,
        expressions: &[String],
    ) -> String {
        assert_eq!(
            range.arity(),
            expressions.len(),
            "expression count does not match range arity"
        );
        let params = self
            .data
            .params
            .iter()
            .enumerate()
            .map(|(position, id)| {
                id.as_ref()
                    .map_or_else(|| format!("p{position}"), |id| id.name().to_owned())
            })
            .collect::<Vec<_>>();
        let mut domain_offset = 0;
        let domain = domain.format_bindings("i", &mut domain_offset);
        let mut range_offset = 0;
        let range = range.format_expressions(expressions, &mut range_offset);
        let body = format!("{{ {domain} -> {range} }}");
        if params.is_empty() {
            body
        } else {
            format!("[{}] -> {body}", params.join(", "))
        }
    }

    fn set_with_tuple(ctx: &Context, params: Vec<Option<Id>>, tuple: TupleData) -> Self {
        Self {
            ctx: ctx.clone(),
            data: Rc::new(SpaceData {
                params,
                shape: SpaceShape::Set(tuple),
            }),
        }
    }

    fn map_with_tuples(
        ctx: &Context,
        params: Vec<Option<Id>>,
        domain: TupleData,
        range: TupleData,
    ) -> Self {
        Self {
            ctx: ctx.clone(),
            data: Rc::new(SpaceData {
                params,
                shape: SpaceShape::Map { domain, range },
            }),
        }
    }
}

impl PartialEq for Space {
    fn eq(&self, other: &Self) -> bool {
        self.data.params == other.data.params && self.has_equal_tuples(other)
    }
}

impl Eq for Space {}

fn tuple_data_from_parsed(ctx: &Context, tuple: &ParsedTuple) -> Result<TupleData, ParseError> {
    if let Some(pair) = &tuple.nested {
        let mut data = TupleData::pair(
            tuple_data_from_parsed(ctx, &pair.0)?,
            tuple_data_from_parsed(ctx, &pair.1)?,
        );
        data.id = tuple.name.as_ref().map(|name| Id::new(ctx, name.clone()));
        return Ok(data);
    }
    let dims = tuple
        .elements
        .iter()
        .map(|element| {
            let name = match (&element.binding, &element.expression) {
                (Some(binding), ParsedExpr::Var(variable)) if binding == variable => binding,
                (None, ParsedExpr::Var(variable)) => variable,
                _ => {
                    return Err(ParseError::new(0, "space dimensions must be identifiers"));
                }
            };
            Ok(Some(Id::new(ctx, name.clone())))
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(TupleData {
        id: tuple.name.as_ref().map(|name| Id::new(ctx, name.clone())),
        dims,
        nested: None,
    })
}

impl Parse for Space {
    fn parse(ctx: &Context, source: &str) -> Result<Self, ParseError> {
        let document = crate::formula::parse_document(source)?;
        if document.pieces.len() != 1 {
            return Err(ParseError::new(0, "expected exactly one space"));
        }
        let mut pieces = document.pieces;
        let piece = pieces.pop().expect("space piece count was checked");
        if piece.condition != ParsedFormula::True {
            return Err(ParseError::new(0, "a space cannot contain constraints"));
        }
        let params = document
            .params
            .into_iter()
            .map(|name| Some(Id::new(ctx, name)))
            .collect();
        let explicit_parameter_space = source
            .split_once('{')
            .is_some_and(|(_, body)| body.trim_start().starts_with(':'));
        let domain = tuple_data_from_parsed(ctx, &piece.domain)?;
        let shape = if explicit_parameter_space {
            if piece.range.is_some() {
                return Err(ParseError::new(0, "parameter space cannot have a range"));
            }
            SpaceShape::Params
        } else {
            match piece.range {
                Some(range) => SpaceShape::Map {
                    domain,
                    range: tuple_data_from_parsed(ctx, &range)?,
                },
                None => SpaceShape::Set(domain),
            }
        };
        Ok(Self {
            ctx: ctx.clone(),
            data: Rc::new(SpaceData { params, shape }),
        })
    }
}

impl fmt::Debug for Space {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("Space")
            .field("params", &self.data.params.len())
            .field("shape", &self.data.shape)
            .finish()
    }
}

#[derive(Clone)]
#[must_use]
pub struct SetSpace<S: TupleSpec = Dyn> {
    space: Space,
    _spec: PhantomData<S>,
}

impl SetSpace<Dyn> {
    #[must_use]
    pub fn new(ctx: &Context, n_params: usize, n_set: usize) -> Self {
        Self {
            space: Space::set(ctx, n_params, n_set),
            _spec: PhantomData,
        }
    }

    pub fn assume_role<R: 'static>(self) -> SetSpace<crate::Role<R>> {
        SetSpace {
            space: self.space,
            _spec: PhantomData,
        }
    }

    pub fn try_exact<T: crate::TupleSchema>(
        self,
    ) -> Result<SetSpace<crate::Exact<T>>, crate::TupleCheckError<Self>> {
        if T::matches(&self.space, SpaceTuple::Set) {
            Ok(SetSpace {
                space: self.space,
                _spec: PhantomData,
            })
        } else {
            let actual_name = self
                .space
                .tuple_name(SpaceTuple::Set)
                .map(ToOwned::to_owned);
            let actual_arity = self.space.tuple_dim(SpaceTuple::Set);
            Err(crate::TupleCheckError {
                value: self,
                expected: crate::TupleExpectation::ExactSchema(std::any::type_name::<T>()),
                actual_name,
                actual_arity,
            })
        }
    }
}

impl<S: TupleSpec> SetSpace<S> {
    #[must_use]
    pub fn as_space(&self) -> &Space {
        &self.space
    }

    #[must_use]
    pub fn into_space(self) -> Space {
        self.space
    }

    #[must_use]
    pub fn dim(&self, dim: SetDim) -> usize {
        self.space.dim(match dim {
            SetDim::Param => SpaceDim::Param,
            SetDim::Set => SpaceDim::Set,
        })
    }

    pub fn widen_roles(self) -> SetSpace<S::Weakened> {
        SetSpace {
            space: self.space,
            _spec: PhantomData,
        }
    }
}

impl<R: 'static> SetSpace<crate::Role<R>> {
    pub fn try_fix_arity<const N: usize>(
        self,
    ) -> Result<SetSpace<crate::Fixed<R, N>>, crate::TupleCheckError<Self>> {
        if self.space.tuple_dim(SpaceTuple::Set) == N {
            Ok(SetSpace {
                space: self.space,
                _spec: PhantomData,
            })
        } else {
            let actual_name = self
                .space
                .tuple_name(SpaceTuple::Set)
                .map(ToOwned::to_owned);
            let actual_arity = self.space.tuple_dim(SpaceTuple::Set);
            Err(crate::TupleCheckError {
                value: self,
                expected: crate::TupleExpectation::FixedArity(N),
                actual_name,
                actual_arity,
            })
        }
    }
}

#[derive(Clone)]
#[must_use]
pub struct MapSpace<D: TupleSpec = Dyn, R: TupleSpec = Dyn> {
    space: Space,
    _spec: PhantomData<(D, R)>,
}

impl MapSpace<Dyn, Dyn> {
    #[must_use]
    pub fn new(ctx: &Context, n_params: usize, n_in: usize, n_out: usize) -> Self {
        Self {
            space: Space::map(ctx, n_params, n_in, n_out),
            _spec: PhantomData,
        }
    }

    pub fn assume_roles<D2: 'static, R2: 'static>(
        self,
    ) -> MapSpace<crate::Role<D2>, crate::Role<R2>> {
        MapSpace {
            space: self.space,
            _spec: PhantomData,
        }
    }

    pub fn try_exact<D2: crate::TupleSchema, R2: crate::TupleSchema>(
        self,
    ) -> Result<MapSpace<crate::Exact<D2>, crate::Exact<R2>>, crate::TupleCheckError<Self>> {
        let domain_matches = D2::matches(&self.space, SpaceTuple::In);
        let range_matches = R2::matches(&self.space, SpaceTuple::Out);
        if domain_matches && range_matches {
            Ok(MapSpace {
                space: self.space,
                _spec: PhantomData,
            })
        } else {
            let tuple = if !domain_matches {
                SpaceTuple::In
            } else {
                SpaceTuple::Out
            };
            let actual_name = self.space.tuple_name(tuple).map(ToOwned::to_owned);
            let actual_arity = self.space.tuple_dim(tuple);
            Err(crate::TupleCheckError {
                value: self,
                expected: crate::TupleExpectation::ExactSchema(if !domain_matches {
                    std::any::type_name::<D2>()
                } else {
                    std::any::type_name::<R2>()
                }),
                actual_name,
                actual_arity,
            })
        }
    }
}

impl<D: TupleSpec, R: TupleSpec> MapSpace<D, R> {
    #[must_use]
    pub fn as_space(&self) -> &Space {
        &self.space
    }

    #[must_use]
    pub fn into_space(self) -> Space {
        self.space
    }

    #[must_use]
    pub fn dim(&self, dim: MapDim) -> usize {
        self.space.dim(match dim {
            MapDim::Param => SpaceDim::Param,
            MapDim::In => SpaceDim::In,
            MapDim::Out => SpaceDim::Out,
        })
    }

    pub fn widen_roles(self) -> MapSpace<D::Weakened, R::Weakened> {
        MapSpace {
            space: self.space,
            _spec: PhantomData,
        }
    }
}

impl<D: 'static, R: 'static> MapSpace<crate::Role<D>, crate::Role<R>> {
    pub fn try_fix_arities<const ND: usize, const NR: usize>(
        self,
    ) -> Result<MapSpace<crate::Fixed<D, ND>, crate::Fixed<R, NR>>, crate::TupleCheckError<Self>>
    {
        let domain_arity = self.space.tuple_dim(SpaceTuple::In);
        let range_arity = self.space.tuple_dim(SpaceTuple::Out);
        if domain_arity == ND && range_arity == NR {
            Ok(MapSpace {
                space: self.space,
                _spec: PhantomData,
            })
        } else {
            let (tuple, expected) = if domain_arity != ND {
                (SpaceTuple::In, ND)
            } else {
                (SpaceTuple::Out, NR)
            };
            let actual_name = self.space.tuple_name(tuple).map(ToOwned::to_owned);
            let actual_arity = self.space.tuple_dim(tuple);
            Err(crate::TupleCheckError {
                value: self,
                expected: crate::TupleExpectation::FixedArity(expected),
                actual_name,
                actual_arity,
            })
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
#[must_use]
pub struct LocalSpace {
    space: Space,
    divs: IntMatrix,
}

impl LocalSpace {
    #[must_use]
    pub fn new(space: Space) -> Self {
        let columns = 2usize
            .checked_add(space.total_dim())
            .expect("dimension overflow");
        Self {
            space,
            divs: IntMatrix::zero(0, columns),
        }
    }

    pub(crate) fn from_divs(space: Space, divs: IntMatrix) -> Self {
        assert_eq!(
            divs.columns(),
            2 + space.total_dim() + divs.rows(),
            "local division matrix has incompatible dimensions"
        );
        Self { space, divs }
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        self.space.ctx()
    }

    #[must_use]
    pub fn into_space(self) -> Space {
        self.space
    }

    #[must_use]
    pub fn is_params(&self) -> bool {
        self.space.is_params()
    }

    #[must_use]
    pub fn is_set(&self) -> bool {
        self.space.is_set()
    }

    #[must_use]
    pub fn is_map(&self) -> bool {
        self.space.is_map()
    }

    #[must_use]
    pub fn set_tuple_id(mut self, tuple: SpaceTuple, id: impl IntoIdArg) -> Self {
        self.space = self.space.set_tuple_id(tuple, id);
        self
    }

    #[must_use]
    pub fn space_dim(&self, dim: SpaceDim) -> usize {
        self.space.dim(dim)
    }

    #[must_use]
    pub fn dim_id(&self, dim: SpaceDim, position: usize) -> Option<&Id> {
        self.space.dim_id(dim, position)
    }

    #[must_use]
    pub fn dim_name(&self, dim: SpaceDim, position: usize) -> Option<&str> {
        self.space.dim_name(dim, position)
    }

    #[must_use]
    pub fn find_dim_by_name(&self, dim: SpaceDim, name: &str) -> Option<usize> {
        self.space.find_dim_by_name(dim, name)
    }

    #[must_use]
    pub fn set_dim_id(mut self, dim: SpaceDim, position: usize, id: impl IntoIdArg) -> Self {
        self.space = self.space.set_dim_id(dim, position, id);
        self
    }

    fn space_dim_count(&self, dim: SpaceDim) -> usize {
        match dim {
            SpaceDim::Param => self.space.dim(SpaceDim::Param),
            SpaceDim::Set => {
                assert!(self.space.is_set(), "set dimensions require a set space");
                self.space.dim(SpaceDim::Set)
            }
            SpaceDim::In => {
                assert!(self.space.is_map(), "input dimensions require a map space");
                self.space.dim(SpaceDim::In)
            }
            SpaceDim::Out => {
                assert!(self.space.is_map(), "output dimensions require a map space");
                self.space.dim(SpaceDim::Out)
            }
        }
    }

    fn space_variable_offset(&self, dim: SpaceDim) -> usize {
        match dim {
            SpaceDim::Param => 0,
            SpaceDim::Set => {
                assert!(self.space.is_set(), "set dimensions require a set space");
                self.space.dim(SpaceDim::Param)
            }
            SpaceDim::In => {
                assert!(self.space.is_map(), "input dimensions require a map space");
                self.space.dim(SpaceDim::Param)
            }
            SpaceDim::Out => {
                assert!(self.space.is_map(), "output dimensions require a map space");
                self.space.dim(SpaceDim::Param) + self.space.dim(SpaceDim::In)
            }
        }
    }

    fn insert_space_dims_internal(&mut self, dim: SpaceDim, position: usize, count: usize) {
        assert!(
            position <= self.space_dim_count(dim),
            "dimension position is out of bounds"
        );
        let coefficient_position = 2 + self.space_variable_offset(dim) + position;
        self.space = self.space.clone().insert_dims(dim, position, count);
        self.divs.insert_zero_columns(coefficient_position, count);
    }

    fn drop_space_dims_internal(&mut self, dim: SpaceDim, range: std::ops::Range<usize>) {
        assert!(
            range.end <= self.space_dim_count(dim),
            "dimension range is out of bounds"
        );
        let coefficient_position = 2 + self.space_variable_offset(dim) + range.start;
        self.space = self.space.clone().drop_dims(dim, range.clone());
        self.divs.drop_columns(coefficient_position, range.len());
    }

    #[must_use]
    pub fn domain(mut self) -> Self {
        assert!(self.space.is_map(), "domain requires a map local space");
        let count = self.space.dim(SpaceDim::Out);
        self.drop_space_dims_internal(SpaceDim::Out, 0..count);
        self.space = self.space.domain();
        self
    }

    #[must_use]
    pub fn range(mut self) -> Self {
        assert!(self.space.is_map(), "range requires a map local space");
        let count = self.space.dim(SpaceDim::In);
        self.drop_space_dims_internal(SpaceDim::In, 0..count);
        self.space = self.space.range();
        self
    }

    #[must_use]
    pub fn from_domain(mut self) -> Self {
        self.space = self.space.from_domain();
        self
    }

    #[must_use]
    pub fn set_from_params(mut self) -> Self {
        self.space = self.space.set_from_params();
        self
    }

    #[must_use]
    pub fn add_space_dims(self, dim: SpaceDim, count: usize) -> Self {
        let position = self.space_dim_count(dim);
        self.insert_space_dims(dim, position, count)
    }

    #[must_use]
    pub fn insert_space_dims(mut self, dim: SpaceDim, position: usize, count: usize) -> Self {
        self.insert_space_dims_internal(dim, position, count);
        self
    }

    #[must_use]
    pub fn drop_space_dims(mut self, dim: SpaceDim, range: impl RangeBounds<usize>) -> Self {
        let range = normalize_range(range, self.space_dim_count(dim));
        self.drop_space_dims_internal(dim, range);
        self
    }

    #[must_use]
    pub fn add_dims(self, dim: AffCoeffDim, count: usize) -> Self {
        let position = self.dim(dim);
        self.insert_dims(dim, position, count)
    }

    #[must_use]
    pub fn insert_dims(mut self, dim: AffCoeffDim, position: usize, count: usize) -> Self {
        match dim {
            AffCoeffDim::Param => self.insert_space_dims_internal(SpaceDim::Param, position, count),
            AffCoeffDim::In if self.space.is_set() => {
                self.insert_space_dims_internal(SpaceDim::Set, position, count)
            }
            AffCoeffDim::In => self.insert_space_dims_internal(SpaceDim::In, position, count),
            AffCoeffDim::Div => {
                assert!(
                    position <= self.n_div(),
                    "division position is out of bounds"
                );
                let coefficient_position = 2 + self.space.total_dim() + position;
                self.divs.insert_zero_rows(position, count);
                self.divs.insert_zero_columns(coefficient_position, count);
            }
        }
        self
    }

    #[must_use]
    pub fn drop_dims(mut self, dim: AffCoeffDim, range: impl RangeBounds<usize>) -> Self {
        match dim {
            AffCoeffDim::Param => {
                let range = normalize_range(range, self.space.dim(SpaceDim::Param));
                self.drop_space_dims_internal(SpaceDim::Param, range);
            }
            AffCoeffDim::In if self.space.is_set() => {
                let range = normalize_range(range, self.space.dim(SpaceDim::Set));
                self.drop_space_dims_internal(SpaceDim::Set, range);
            }
            AffCoeffDim::In => {
                let range = normalize_range(range, self.space.dim(SpaceDim::In));
                self.drop_space_dims_internal(SpaceDim::In, range);
            }
            AffCoeffDim::Div => {
                let range = normalize_range(range, self.n_div());
                let coefficient_position = 2 + self.space.total_dim() + range.start;
                self.divs.drop_rows(range.start, range.len());
                self.divs.drop_columns(coefficient_position, range.len());
            }
        }
        self
    }

    #[must_use]
    pub fn wrap(mut self) -> Self {
        self.space = self.space.wrap();
        self
    }

    #[must_use]
    pub fn flatten_domain(mut self) -> Self {
        self.space = self.space.flatten_domain();
        self
    }

    #[must_use]
    pub fn flatten_range(mut self) -> Self {
        self.space = self.space.flatten_range();
        self
    }

    #[must_use]
    pub fn intersect(mut self, other: Self) -> Self {
        self.ctx().assert_same(other.ctx());
        assert!(
            self.space == other.space,
            "local spaces do not have the same space"
        );
        if self.divs == other.divs || other.n_div() == 0 {
            return self;
        }
        if self.n_div() == 0 {
            return other;
        }
        let (merged, _, _) = merge_div_matrices(&self.divs, &other.divs);
        self.divs = merged;
        self
    }

    pub(crate) fn merge_divs(self, other: Self) -> (Self, Vec<usize>, Vec<usize>) {
        self.ctx().assert_same(other.ctx());
        assert_eq!(
            self.space, other.space,
            "local spaces do not have the same space"
        );
        let (divs, left, right) = merge_div_matrices(&self.divs, &other.divs);
        (
            Self {
                space: self.space,
                divs,
            },
            left,
            right,
        )
    }

    pub(crate) fn remap_visible(self, space: Space, visible_map: &[usize]) -> Self {
        self.ctx().assert_same(space.ctx());
        assert_eq!(
            visible_map.len(),
            self.space.total_dim(),
            "visible local-space map has incompatible dimensions"
        );
        assert!(
            visible_map
                .iter()
                .all(|&position| position < space.total_dim()),
            "visible local-space map target is out of bounds"
        );
        let divisions = self.n_div();
        let mut divs = IntMatrix::zero(divisions, 2 + space.total_dim() + divisions);
        for row in 0..divisions {
            divs[(row, 0)] = self.divs[(row, 0)].clone();
            divs[(row, 1)] = self.divs[(row, 1)].clone();
            for (source, &target) in visible_map.iter().enumerate() {
                divs[(row, 2 + target)] += self.divs[(row, 2 + source)].clone();
            }
            for division in 0..divisions {
                divs[(row, 2 + space.total_dim() + division)] =
                    self.divs[(row, 2 + self.space.total_dim() + division)].clone();
            }
        }
        Self { space, divs }
    }

    #[must_use]
    pub fn is_equal(&self, other: &Self) -> bool {
        self.space == other.space
            && self.divs_known()
            && other.divs_known()
            && self.divs == other.divs
    }

    #[must_use]
    pub fn space(&self) -> &Space {
        &self.space
    }

    pub(crate) fn div_matrix(&self) -> &IntMatrix {
        &self.divs
    }

    pub(crate) fn div_row(&self, position: usize) -> &[rug::Integer] {
        assert!(
            position < self.n_div(),
            "division position is out of bounds"
        );
        self.divs.row(position)
    }

    pub(crate) fn add_div(mut self, definition: IntVec) -> Self {
        assert_eq!(
            definition.len(),
            self.divs.columns(),
            "division definition has incompatible dimensions"
        );
        let row = self.n_div();
        let old_columns = self.divs.columns();
        self.divs.insert_zero_columns(old_columns, 1);
        self.divs.insert_zero_rows(row, 1);
        for column in 0..old_columns {
            self.divs[(row, column)] = definition[column].clone();
        }
        self
    }

    pub(crate) fn div_is_marked_unknown(&self, position: usize) -> bool {
        assert!(
            position < self.n_div(),
            "division position is out of bounds"
        );
        self.divs[(position, 0)] == 0
    }
    pub(crate) fn div_is_known(&self, position: usize) -> bool {
        fn known(space: &LocalSpace, position: usize, visiting: &mut [bool]) -> bool {
            if space.div_is_marked_unknown(position) || visiting[position] {
                return false;
            }
            visiting[position] = true;
            let offset = space.divs.columns() - space.n_div();
            let result = (0..space.n_div()).all(|dependency| {
                space.divs[(position, offset + dependency)] == 0
                    || known(space, dependency, visiting)
            });
            visiting[position] = false;
            result
        }

        assert!(
            position < self.n_div(),
            "division position is out of bounds"
        );
        known(self, position, &mut vec![false; self.n_div()])
    }

    pub(crate) fn divs_known(&self) -> bool {
        (0..self.n_div()).all(|position| self.div_is_known(position))
    }

    #[must_use]
    pub fn n_div(&self) -> usize {
        self.divs.rows()
    }

    #[must_use]
    pub fn dim(&self, dim: AffCoeffDim) -> usize {
        match dim {
            AffCoeffDim::Param => self.space.dim(SpaceDim::Param),
            AffCoeffDim::In if self.space.is_set() => self.space.dim(SpaceDim::Set),
            AffCoeffDim::In => self.space.dim(SpaceDim::In),
            AffCoeffDim::Div => self.n_div(),
        }
    }
}

pub(crate) fn normalize_range(
    range: impl RangeBounds<usize>,
    length: usize,
) -> std::ops::Range<usize> {
    let start = match range.start_bound() {
        Bound::Included(&start) => start,
        Bound::Excluded(_) => panic!("excluded range starts are unsupported"),
        Bound::Unbounded => 0,
    };
    let end = match range.end_bound() {
        Bound::Included(&end) => end.checked_add(1).expect("range end overflow"),
        Bound::Excluded(&end) => end,
        Bound::Unbounded => length,
    };
    assert!(start <= end, "range start exceeds range end");
    assert!(end <= length, "dimension range is out of bounds");
    start..end
}

#[cfg(test)]
mod tests {
    use super::*;
    use rug::Integer;

    fn int_vec(values: &[i32]) -> IntVec {
        IntVec::from_values(values.iter().copied().map(Integer::from))
    }

    fn row(values: &[i32]) -> Vec<Integer> {
        values.iter().copied().map(Integer::from).collect()
    }

    #[test]
    fn local_space_dimension_transforms_update_division_coefficients() {
        let ctx = Context::new();
        let local = LocalSpace::new(Space::set(&ctx, 1, 2))
            .add_div(int_vec(&[2, 3, 5, 7, 11]))
            .insert_dims(AffCoeffDim::Param, 1, 1)
            .insert_dims(AffCoeffDim::In, 1, 1);
        assert_eq!(local.n_div(), 1);
        assert_eq!(local.div_row(0), row(&[2, 3, 5, 0, 7, 0, 11, 0]));

        let restored = local
            .drop_dims(AffCoeffDim::In, 1..2)
            .drop_dims(AffCoeffDim::Param, 1..2);
        assert_eq!(restored.div_row(0), row(&[2, 3, 5, 7, 11, 0]));
    }

    #[test]
    fn local_space_domain_and_range_drop_matching_division_coefficients() {
        let ctx = Context::new();
        let local =
            LocalSpace::new(Space::map(&ctx, 1, 2, 2)).add_div(int_vec(&[2, 3, 5, 7, 11, 13, 17]));
        let domain = local.clone().domain();
        assert!(domain.is_set());
        assert_eq!(domain.space().dim(SpaceDim::Set), 2);
        assert_eq!(domain.div_row(0), row(&[2, 3, 5, 7, 11, 0]));

        let range = local.range();
        assert!(range.is_set());
        assert_eq!(range.space().dim(SpaceDim::Set), 2);
        assert_eq!(range.div_row(0), row(&[2, 3, 5, 13, 17, 0]));
    }

    #[test]
    fn local_space_tracks_recursive_division_knownness() {
        let ctx = Context::new();
        let known = LocalSpace::new(Space::set(&ctx, 0, 1))
            .add_div(int_vec(&[2, 3, 5]))
            .add_div(int_vec(&[3, 7, 11, 1]));
        assert!(known.divs_known());
        assert!(known.div_is_known(0));
        assert!(known.div_is_known(1));
        assert!(known.is_equal(&known.clone()));

        let unknown = known.add_div(int_vec(&[0, 0, 0, 0, 0]));
        assert!(!unknown.divs_known());
        assert!(!unknown.div_is_known(2));
        assert!(!unknown.is_equal(&unknown.clone()));
    }
    #[test]
    fn local_space_intersection_merges_distinct_divisions() {
        let ctx = Context::new();
        let left = LocalSpace::new(Space::set(&ctx, 0, 1)).add_div(int_vec(&[2, 0, 1]));
        let same = LocalSpace::new(Space::set(&ctx, 0, 1)).add_div(int_vec(&[2, 0, 1]));
        assert_eq!(left.clone().intersect(same).n_div(), 1);

        let different = LocalSpace::new(Space::set(&ctx, 0, 1)).add_div(int_vec(&[2, 1, 1]));
        let merged = left.intersect(different);
        assert_eq!(merged.n_div(), 2);
        assert_eq!(merged.div_row(0), row(&[2, 0, 1, 0, 0]));
        assert_eq!(merged.div_row(1), row(&[2, 1, 1, 0, 0]));
    }
}
