use super::{
    Aff, BasicMap, BasicMapFlags, BasicRelationData, BasicSet, Context, DenseRows, Int, IntVec,
    IntoVal, IslError, IslResult, LocalSpace, Map, MapDim, MapSpace, MultiVal, OnceCell, Rc,
    RelationCore, Set, SetDim, SetSpace, Space, SpaceDim, SpaceTuple, UnionCore, UnionMapFlags,
    check_named_alignment, equalities, layout_for_space, map_dimension, relation_column, seq,
    set_dimension, simplify, tab,
};
use crate::math::Tick;
use crate::{IntMat, MultiAff, PwMultiAff};
use core::cmp::Ordering;

type F = BasicMapFlags;

macro_rules! operation {
    ($doc:literal, $name:ident, $try_name:ident, $result:ty $(, $arg:ident : $ty:ty)* $(; $assert:ident)?) => {
        #[doc = $doc]
        ///
        /// # Panics
        ///
        /// Panics if the operation fails or the context interrupts it.
        #[must_use]
        #[track_caller]
        pub fn $name(self $(, $arg: $ty)*) -> $result {
            $(self.ctx().assert_same(std::borrow::Borrow::borrow(&$assert).ctx());)?
            self.$try_name($($arg),*).expect(concat!(stringify!($name), " failed"))
        }
    };
}

fn dim_range(space: &Space, dim: SpaceDim, first: usize, count: usize) -> IslResult<usize> {
    space
        .dim(dim)
        .filter(|&width| first <= width && count <= width - first)
        .ok_or_else(|| IslError::Invalid("dimension range out of bounds".into()))
}

fn get_column(core: &RelationCore, dim: SpaceDim, first: usize, count: usize) -> IslResult<usize> {
    dim_range(&core.space, dim, first, count)?;
    Ok(relation_column(core.data.layout(), dim, first))
}

fn finish(data: &mut BasicRelationData, tick: &mut Tick<'_>) -> IslResult<()> {
    simplify::simplify(data, tick)?;
    simplify::finalize(data, tick)
}

fn fresh(space: Space, locals: usize) -> RelationCore {
    let layout = layout_for_space(&space, locals);
    let mut divisions = DenseRows::empty(layout.constraint_width() + 1);
    divisions.insert_rows(0, locals);
    RelationCore {
        space,
        data: BasicRelationData::new(layout, divisions),
        local_space: OnceCell::new(),
    }
}

fn insert_constraint(data: &mut BasicRelationData, row: Vec<Int>, equality: bool) {
    if equality {
        data.eq.push(row);
        data.clear_flags(F::NORMALIZED_DIVS);
    } else {
        data.ineq.push(row);
    }
    data.clear_flags(F::CONSTRAINT_FACTS | F::COORDINATE_FACTS | F::FINAL);
    *data.sample.get_mut() = None;
}

fn copy_coefficients(src: &[Int], dst: &mut [Int], mapping: &[usize]) {
    debug_assert_eq!(src.len(), mapping.len() + 1);
    dst[0] = src[0].clone();
    for (&position, value) in mapping.iter().zip(&src[1..]) {
        dst[1 + position] = value.clone();
    }
}

fn append_constraints(
    target: &mut BasicRelationData,
    source: &BasicRelationData,
    mapping: &[usize],
    local: usize,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    for (dst, src) in [
        (&mut target.eq, &source.eq),
        (&mut target.ineq, &source.ineq),
    ] {
        for i in 0..src.rows() {
            tick()?;
            let mut row = vec![Int::zero(); dst.columns()];
            copy_coefficients(src.row(i), &mut row, mapping);
            dst.push(row);
        }
    }
    for i in 0..source.div.rows() {
        tick()?;
        let row = target.div.row_mut(local + i);
        row[0] = source.div.row(i)[0].clone();
        copy_coefficients(&source.div.row(i)[1..], &mut row[1..], mapping);
    }
    target.clear_flags(F::FINAL | F::CONSTRAINT_FACTS | F::COORDINATE_FACTS);
    if source.eq.rows() != 0 || source.div.rows() != 0 {
        target.clear_flags(F::NORMALIZED_DIVS);
    }
    Ok(())
}

fn sample_satisfies(data: &BasicRelationData, sample: &[Int]) -> bool {
    sample.len() == data.eq.columns()
        && (0..data.eq.rows()).all(|i| seq::inner_product(sample, data.eq.row(i)).is_zero())
        && (0..data.ineq.rows()).all(|i| seq::inner_product(sample, data.ineq.row(i)) >= 0)
}

pub(crate) fn intersect(
    mut left: Rc<RelationCore>,
    right: Rc<RelationCore>,
    side: Option<SpaceTuple>,
    tick: &mut Tick<'_>,
) -> IslResult<Rc<RelationCore>> {
    if !left.space.has_equal_params(&right.space) {
        return Err(IslError::Invalid(
            "intersection requires equal parameters".into(),
        ));
    }
    let l = left.data.layout();
    let r = right.data.layout();
    let pure_left = l.inputs + l.outputs == 0;
    let pure_right = r.inputs + r.outputs == 0;
    if side.is_none() && pure_left && !pure_right {
        return intersect(right, left, None, tick);
    }
    if !pure_right {
        let compatible = side.map_or_else(
            || left.space == right.space,
            |tuple| {
                left.space
                    .tuple_is_equal(tuple, &right.space, SpaceTuple::Set)
            },
        );
        if !compatible {
            return Err(IslError::Invalid("intersection spaces differ".into()));
        }
    }
    if side.is_none() {
        if left.is_explicit_empty() {
            return Ok(left);
        }
        if right.is_explicit_empty() {
            if left.space == right.space {
                return Ok(right);
            }
            simplify::set_to_empty(RelationCore::make_mut(&mut left).data_mut());
            return Ok(left);
        }
    }
    if side == Some(SpaceTuple::Out) && simplify::plain_is_universe(&right.data) {
        return Ok(left);
    }
    let sample = if side.is_none() {
        [&left.data, &right.data].into_iter().find_map(|data| {
            data.sample
                .borrow()
                .as_ref()
                .filter(|v| sample_satisfies(&left.data, v) && sample_satisfies(&right.data, v))
                .cloned()
        })
    } else {
        None
    };
    let mut mapping: Vec<_> = (0..r.parameters).collect();
    let start = r.parameters + usize::from(side == Some(SpaceTuple::Out)) * l.inputs;
    mapping.extend(start..start + r.inputs + r.outputs);
    mapping.extend(l.variable_width()..l.variable_width() + r.locals);
    let data = RelationCore::make_mut(&mut left).data_mut();
    for _ in 0..r.locals {
        data.alloc_div();
    }
    append_constraints(data, &right.data, &mapping, l.locals, tick)?;
    if let Some(sample) = sample {
        *data.sample.get_mut() = Some(sample);
    }
    finish(data, tick)?;
    Ok(left)
}

fn reverse_basic(core: &mut Rc<RelationCore>, tick: &mut Tick<'_>) -> IslResult<()> {
    let space = core.space.clone().reverse();
    let layout = core.data.layout();
    if layout.inputs != 0 && layout.outputs != 0 {
        let data = RelationCore::make_mut(core).data_mut();
        data.move_columns(
            1 + layout.parameters,
            1 + layout.parameters + layout.inputs,
            layout.outputs,
        );
        data.clear_flags(F::SORTED);
        *data.sample.get_mut() = None;
        simplify::gauss(data, &mut *tick)?;
        simplify::finalize(data, &mut *tick)?;
    }
    RelationCore::replace_space(core, space);
    Ok(())
}

fn apply_range(
    left: &RelationCore,
    right: &RelationCore,
    tick: &mut Tick<'_>,
) -> IslResult<Rc<RelationCore>> {
    let l = left.data.layout();
    let r = right.data.layout();
    if !left.space.has_equal_params(&right.space)
        || !left
            .space
            .tuple_is_equal(SpaceTuple::Out, &right.space, SpaceTuple::In)
    {
        return Err(IslError::Invalid("composition spaces differ".into()));
    }
    let space = left.space.join_raw(&right.space);
    let visible = space.total_dim();
    let middle = visible + l.locals + r.locals;
    let mut result = fresh(space, l.locals + r.locals + l.outputs);
    let left_map: Vec<_> = (0..l.parameters + l.inputs)
        .chain(middle..middle + l.outputs)
        .chain(visible..visible + l.locals)
        .collect();
    let right_map: Vec<_> = (0..r.parameters)
        .chain(middle..middle + r.inputs)
        .chain(l.parameters + l.inputs..visible)
        .chain(visible + l.locals..middle)
        .collect();
    append_constraints(&mut result.data, &left.data, &left_map, 0, tick)?;
    append_constraints(&mut result.data, &right.data, &right_map, l.locals, tick)?;
    simplify::simplify(&mut result.data, tick)?;
    simplify::drop_redundant_divs(&mut result.data, tick)?;
    simplify::finalize(&mut result.data, tick)?;
    Ok(crate::cow::new(result))
}

fn sum(
    left: &RelationCore,
    right: &RelationCore,
    tick: &mut Tick<'_>,
) -> IslResult<Rc<RelationCore>> {
    if left.space != right.space {
        return Err(IslError::Invalid("sum requires equal spaces".into()));
    }
    let l = left.data.layout();
    let r = right.data.layout();
    let visible = left.space.total_dim();
    let output = l.parameters + l.inputs;
    let extra = visible + l.locals + r.locals;
    let mut result = fresh(left.space.clone(), l.locals + r.locals + 2 * l.outputs);
    for i in 0..l.outputs {
        tick()?;
        let mut row = vec![Int::zero(); result.data.eq.columns()];
        row[1 + output + i] = Int::from(-1);
        row[1 + extra + i] = Int::one();
        row[1 + extra + l.outputs + i] = Int::one();
        result.data.eq.push(row);
    }
    for (data, first, locals) in [(&left.data, 0, l.locals), (&right.data, 1, r.locals)] {
        let local = if first == 0 { 0 } else { l.locals };
        let out = extra + first * l.outputs;
        let mapping: Vec<_> = (0..output)
            .chain(out..out + l.outputs)
            .chain(visible + local..visible + local + locals)
            .collect();
        append_constraints(&mut result.data, data, &mapping, local, tick)?;
    }
    finish(&mut result.data, tick)?;
    Ok(crate::cow::new(result))
}

fn floordiv(
    core: &RelationCore,
    denominator: &Int,
    tick: &mut Tick<'_>,
) -> IslResult<Rc<RelationCore>> {
    let layout = core.data.layout();
    let first = layout.parameters + layout.inputs;
    let last = layout.variable_width();
    let mut result = fresh(core.space.clone(), layout.locals + layout.outputs);
    let mapping: Vec<_> = (0..first)
        .chain(last..last + layout.outputs)
        .chain(first + layout.outputs..last)
        .collect();
    let data = &mut result.data;
    append_constraints(data, &core.data, &mapping, 0, tick)?;
    for i in 0..layout.outputs {
        tick()?;
        let mut row = vec![Int::zero(); data.eq.columns()];
        row[1 + first + i] = -denominator;
        row[1 + last + i] = Int::one();
        let mut upper: Vec<_> = row.iter().map(core::ops::Neg::neg).collect();
        upper[0] = denominator - &Int::one();
        data.ineq.push(row);
        data.ineq.push(upper);
    }
    finish(data, tick)?;
    Ok(crate::cow::new(result))
}

fn project(
    core: &mut Rc<RelationCore>,
    dimension: SpaceDim,
    first: usize,
    count: usize,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    if count == 0 {
        if core.space.is_named_or_nested(dimension) {
            RelationCore::make_mut(core).drop_dims(dimension, 0, 0);
        }
        return Ok(());
    }
    let col = get_column(core, dimension, first, count)?;
    let rational = core.is_rational();
    let core = RelationCore::make_mut(core);
    let last_visible = 1 + core.space.total_dim();
    let data = core.data_mut();
    if simplify::plain_is_empty(data) {
        simplify::set_to_empty(data);
    } else if simplify::plain_is_non_empty(data) {
        let mut relevant = vec![false; data.layout().variable_width()];
        relevant[..col - 1].fill(true);
        relevant[col + count - 1..last_visible - 1].fill(true);
        simplify::drop_unrelated_constraints(data, relevant, &mut *tick)?;
    }
    if rational {
        simplify::eliminate_vars(data, col - 1, count, tick)?;
        core.drop_dims(dimension, first, count);
        return finish(core.data_mut(), tick);
    }
    if col + count != last_visible {
        data.move_columns(last_visible, col, count);
        data.clear_flags(F::COORDINATE_FACTS | F::CONSTRAINT_FACTS | F::NORMALIZED_DIVS);
    }
    data.div.insert_rows(0, count);
    *data.sample.get_mut() = None;
    core.space.drop_dims_mut(dimension, first, count);
    core.sync_layout();
    let data = core.data_mut();
    simplify::simplify(data, tick)?;
    simplify::drop_redundant_divs(data, tick)?;
    simplify::finalize(data, tick)
}

fn remove_dims(
    core: &mut Rc<RelationCore>,
    dimension: SpaceDim,
    first: usize,
    count: usize,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    let col = get_column(core, dimension, first, count)?;
    if count != 0 || core.space.is_named_or_nested(dimension) {
        let core = RelationCore::make_mut(core);
        simplify::eliminate_vars(core.data_mut(), col - 1, count, tick)?;
        core.drop_dims(dimension, first, count);
        finish(core.data_mut(), tick)?;
    }
    Ok(())
}

fn eliminate(
    core: &mut Rc<RelationCore>,
    dimension: SpaceDim,
    first: usize,
    count: usize,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    if count == 0 {
        return Ok(());
    }
    let col = get_column(core, dimension, first, count)?;
    if core.is_rational() {
        let data = RelationCore::make_mut(core).data_mut();
        simplify::eliminate_vars(data, col - 1, count, tick)?;
        return simplify::finalize(data, tick);
    }
    let space = core.space.clone();
    project(core, dimension, first, count, tick)?;
    RelationCore::make_mut(core).insert_dims(dimension, first, count);
    RelationCore::replace_space(core, space);
    simplify::finalize(RelationCore::make_mut(core).data_mut(), tick)
}

fn integer_value(value: impl IntoVal, ctx: &Context) -> IslResult<Int> {
    let value = value.into_val(ctx);
    if !value.is_integer() {
        return Err(IslError::Invalid("expected an integer value".into()));
    }
    Ok(value.into_integer())
}

#[derive(Clone, Copy)]
enum Bound {
    Fix,
    Lower,
    Upper,
}

fn impose_bound(
    core: &mut Rc<RelationCore>,
    dim: SpaceDim,
    pos: usize,
    value: &Int,
    bound: Bound,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    let col = get_column(core, dim, pos, 1)?;
    let data = RelationCore::make_mut(core).data_mut();
    let mut row = vec![Int::zero(); data.eq.columns()];
    if matches!(bound, Bound::Lower) {
        row[0] = -value;
        row[col] = Int::one();
    } else {
        row[0] = value.clone();
        row[col] = Int::from(-1);
    }
    insert_constraint(data, row, matches!(bound, Bound::Fix));
    finish(data, tick)
}

#[derive(Clone, Copy)]
enum Comparison {
    Equal,
    GreaterEqual,
    Greater,
}

fn impose_comparison(
    core: &mut Rc<RelationCore>,
    left: (SpaceDim, usize),
    right: (SpaceDim, usize),
    comparison: Comparison,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    if left == right && matches!(comparison, Comparison::GreaterEqual) {
        return Ok(());
    }
    let a = get_column(core, left.0, left.1, 1)?;
    let b = get_column(core, right.0, right.1, 1)?;
    if core.is_explicit_empty() {
        return Ok(());
    }
    if a == b && matches!(comparison, Comparison::Greater) {
        *core = crate::cow::new(RelationCore::empty(LocalSpace::from(core.space.clone())));
        return Ok(());
    }
    let equality = matches!(comparison, Comparison::Equal);
    let data = RelationCore::make_mut(core).data_mut();
    if a != b {
        let mut row = vec![Int::zero(); data.eq.columns()];
        if matches!(comparison, Comparison::Greater) {
            row[0] = Int::from(-1);
        }
        row[a] = Int::from(if equality { -1 } else { 1 });
        row[b] = -&row[a];
        insert_constraint(data, row, equality);
    }
    finish(data, tick)
}

pub(super) fn overlying(
    mut core: Rc<RelationCore>,
    like: Rc<RelationCore>,
    tick: &mut Tick<'_>,
) -> IslResult<Rc<RelationCore>> {
    let data = &core.data;
    if data.layout().parameters != 0
        || data.div.rows() != 0
        || data.layout().outputs != like.data.layout().variable_width()
    {
        return Err(IslError::Invalid(
            "underlying set has incompatible dimensions".into(),
        ));
    }
    let like = Rc::unwrap_or_clone(like);
    RelationCore::replace_space(&mut core, like.space);
    let data = RelationCore::make_mut(&mut core).data_mut();
    if like.data.div.rows() == 0 {
        simplify::finalize(data, tick)?;
    } else {
        data.div = like.data.div;
        simplify::add_known_div_constraints(data, &mut *tick)?;
        finish(data, tick)?;
    }
    Ok(core)
}

fn update_matrix_preimage_space(core: &mut Rc<RelationCore>, columns: usize) {
    let new = columns - 1;
    let old = layout_for_space(&core.space, 0).outputs;
    if new == old {
        return;
    }
    let core = crate::cow::make_mut(core);
    if new > old {
        core.space.insert_dims_mut(SpaceDim::Set, old, new - old);
    } else {
        core.space.truncate_set_dims_preserving_tuple(new);
    }
    core.sync_layout();
}

impl BasicSet {
    operation!(
        "Remove explicit equalities by integer lattice compression.",
        remove_equalities,
        try_remove_equalities,
        (Self, IntMat, IntMat)
    );

    /// Remove equalities and return the embedding and projection matrices.
    ///
    /// # Errors
    ///
    /// Returns an error for a parameterized input, a nonempty input with local divisions,
    /// or when the context interrupts the computation.
    pub fn try_remove_equalities(mut self) -> IslResult<(Self, IntMat, IntMat)> {
        let ctx = self.ctx().clone();
        let tick = &mut || ctx.check_tick();
        tick()?;
        let data = RelationCore::make_mut(&mut self.core).data_mut();
        let (forward, backward) = equalities::basic_set_remove_equalities(data, tick)?;
        update_matrix_preimage_space(&mut self.core, forward.columns());
        Ok((
            self,
            IntMat::from_raw(&ctx, forward),
            IntMat::from_raw(&ctx, backward),
        ))
    }

    operation!("Take the preimage under a homogeneous affine matrix.", preimage_mat, try_preimage_mat, Self, transform: impl std::borrow::Borrow<IntMat>; transform);

    /// Take the preimage under a homogeneous affine matrix.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible dimensions or an interrupted computation.
    ///
    /// # Panics
    ///
    /// Panics if the operands have different contexts.
    pub fn try_preimage_mat(
        mut self,
        transform: impl std::borrow::Borrow<IntMat>,
    ) -> IslResult<Self> {
        let transform = transform.borrow().clone();
        self.ctx().assert_same(transform.ctx());
        let ctx = self.ctx().clone();
        ctx.check_tick()?;
        let transform = transform.into_raw();
        let data = RelationCore::make_mut(&mut self.core).data_mut();
        equalities::basic_set_preimage_mat(data, &transform, &mut || ctx.check_tick())?;
        update_matrix_preimage_space(&mut self.core, transform.columns());
        Ok(self)
    }
}

macro_rules! dimensional_basic {
    ($ty:ident, $dim:ty, $convert:ident) => {
        impl $ty {
            operation!("Project out a range of dimensions.", project_out, try_project_out, Self, dim: $dim, first: usize, count: usize);

            /// Project out a range of dimensions.
            ///
            /// # Errors
            ///
            /// Returns an error for an invalid range or when interrupted.
            pub fn try_project_out(mut self, dim: $dim, first: usize, count: usize) -> IslResult<Self> {
                let ctx = self.ctx().clone();
                ctx.check_tick()?;
                project(&mut self.core, $convert(dim), first, count, &mut || ctx.check_tick())?;
                Ok(self)
            }

            operation!("Eliminate dimensions from the constraints while retaining the space.", eliminate, try_eliminate, Self, dim: $dim, first: usize, count: usize);

            /// Eliminate dimensions from the constraints while retaining the space.
            ///
            /// # Errors
            ///
            /// Returns an error for an invalid range or when interrupted.
            pub fn try_eliminate(mut self, dim: $dim, first: usize, count: usize) -> IslResult<Self> {
                let ctx = self.ctx().clone();
                ctx.check_tick()?;
                eliminate(&mut self.core, $convert(dim), first, count, &mut || ctx.check_tick())?;
                Ok(self)
            }

            operation!("Remove dimensions using Fourier–Motzkin elimination.", remove_dims, try_remove_dims, Self, dim: $dim, first: usize, count: usize);

            /// Remove dimensions using Fourier–Motzkin elimination.
            ///
            /// # Errors
            ///
            /// Returns an error for an invalid range or when interrupted.
            pub fn try_remove_dims(mut self, dim: $dim, first: usize, count: usize) -> IslResult<Self> {
                let ctx = self.ctx().clone();
                ctx.check_tick()?;
                remove_dims(&mut self.core, $convert(dim), first, count, &mut || ctx.check_tick())?;
                Ok(self)
            }

            operation!("Drop constraints involving the specified dimensions.", drop_constraints_involving_dims, try_drop_constraints_involving_dims, Self, dim: $dim, first: usize, count: usize);

            /// Drop constraints involving the specified dimensions.
            ///
            /// # Errors
            ///
            /// Returns an error for an invalid range or when interrupted.
            pub fn try_drop_constraints_involving_dims(mut self, dim: $dim, first: usize, count: usize) -> IslResult<Self> {
                let ctx = self.ctx().clone();
                ctx.check_tick()?;
                drop_dim_constraints(&mut self.core, $convert(dim), first, count, &mut || ctx.check_tick())?;
                Ok(self)
            }

            operation!("Eliminate divisions defined in terms of the specified dimensions.", remove_divs_involving_dims, try_remove_divs_involving_dims, Self, dim: $dim, first: usize, count: usize);

            /// Eliminate divisions defined in terms of the specified dimensions.
            ///
            /// # Errors
            ///
            /// Returns an error for an invalid range or when interrupted.
            pub fn try_remove_divs_involving_dims(mut self, dim: $dim, first: usize, count: usize) -> IslResult<Self> {
                let ctx = self.ctx().clone();
                ctx.check_tick()?;
                remove_divs_involving_dims(&mut self.core, $convert(dim), first, count, &mut || ctx.check_tick())?;
                Ok(self)
            }
        }
    };
}
dimensional_basic!(BasicMap, MapDim, map_dimension);
dimensional_basic!(BasicSet, SetDim, set_dimension);

fn drop_dim_constraints(
    core: &mut Rc<RelationCore>,
    dim: SpaceDim,
    first: usize,
    count: usize,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    if count != 0 {
        let col = get_column(core, dim, first, count)?;
        remove_divs_involving_dims(core, dim, first, count, tick)?;
        let data = RelationCore::make_mut(core).data_mut();
        simplify::drop_constraints_involving(data, col..col + count);
        simplify::add_known_div_constraints(data, tick)?;
    }
    Ok(())
}

macro_rules! basic_pair {
    ($doc:literal, $name:ident, $try_name:ident, $other:ty, $impl:expr) => {
        operation!($doc, $name, $try_name, Self, other: impl std::borrow::Borrow<$other>; other);

        #[doc = $doc]
        ///
        /// # Errors
        ///
        /// Returns an error for incompatible spaces or when interrupted.
        ///
        /// # Panics
        ///
        /// Panics if the operands have different contexts.
        pub fn $try_name(mut self, other: impl std::borrow::Borrow<$other>) -> IslResult<Self> {
            let other = other.borrow().clone();
            self.ctx().assert_same(other.ctx());
            let ctx = self.ctx().clone();
            ctx.check_tick()?;
            self.core = $impl(self.core, other.core, &mut || ctx.check_tick())?;
            Ok(self)
        }
    };
}

macro_rules! common_basic {
    ($ty:ident) => {
        impl $ty {
            basic_pair!(
                "Intersect two basic relations.",
                intersect,
                try_intersect,
                Self,
                |left, right, tick: &mut Tick<'_>| intersect(left, right, None, tick)
            );
            basic_pair!(
                "Intersect with a parameter domain.",
                intersect_params,
                try_intersect_params,
                BasicSet,
                |left, right, tick: &mut Tick<'_>| intersect(left, right, None, tick)
            );
            basic_pair!(
                "Add output coordinates over the common domain.",
                sum,
                try_sum,
                Self,
                |left: Rc<RelationCore>, right: Rc<RelationCore>, tick: &mut Tick<'_>| sum(
                    &left, &right, tick
                )
            );
        }
    };
}
common_basic!(BasicSet);
common_basic!(BasicMap);

impl BasicMap {
    basic_pair!(
        "Intersect the input tuple with a basic set.",
        intersect_domain,
        try_intersect_domain,
        BasicSet,
        |left, right, tick: &mut Tick<'_>| intersect(left, right, Some(SpaceTuple::In), tick)
    );
    basic_pair!(
        "Intersect the output tuple with a basic set.",
        intersect_range,
        try_intersect_range,
        BasicSet,
        |left, right, tick: &mut Tick<'_>| intersect(left, right, Some(SpaceTuple::Out), tick)
    );
    basic_pair!(
        "Compose this basic map with a map on its range.",
        apply_range,
        try_apply_range,
        Self,
        |left: Rc<RelationCore>, right: Rc<RelationCore>, tick: &mut Tick<'_>| apply_range(
            &left, &right, tick
        )
    );
    basic_pair!(
        "Apply another basic map to this map's domain.",
        apply_domain,
        try_apply_domain,
        Self,
        |mut left: Rc<RelationCore>, right: Rc<RelationCore>, tick: &mut Tick<'_>| {
            if !left.space.has_equal_params(&right.space)
                || !left
                    .space
                    .tuple_is_equal(SpaceTuple::In, &right.space, SpaceTuple::In)
            {
                return Err(IslError::Invalid("composition spaces differ".into()));
            }
            reverse_basic(&mut left, tick)?;
            let mut result = apply_range(&left, &right, tick)?;
            reverse_basic(&mut result, tick)?;
            Ok(result)
        }
    );

    /// Combine a basic domain and basic range with no constraints linking their coordinates.
    ///
    /// # Panics
    ///
    /// Panics on incompatible spaces or when interrupted.
    #[must_use]
    pub fn from_domain_and_range(
        domain: impl std::borrow::Borrow<BasicSet>,
        range: impl std::borrow::Borrow<BasicSet>,
    ) -> Self {
        let domain = domain.borrow().clone();
        let range = range.borrow().clone();
        domain.ctx().assert_same(range.ctx());
        Self::try_from_domain_and_range(domain, range)
            .expect("domain and range construction failed")
    }

    /// Combine a basic domain and basic range with no constraints linking their coordinates.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible spaces or when interrupted.
    ///
    /// # Panics
    ///
    /// Panics if the operands have different contexts.
    pub fn try_from_domain_and_range(
        domain: impl std::borrow::Borrow<BasicSet>,
        range: impl std::borrow::Borrow<BasicSet>,
    ) -> IslResult<Self> {
        let mut domain = domain.borrow().clone();
        let mut range = range.borrow().clone();
        domain.ctx().assert_same(range.ctx());
        domain.ctx().check_tick()?;
        if !domain.space().is_proper_set() || !range.space().is_proper_set() {
            return Err(IslError::Invalid("expected proper set spaces".into()));
        }
        check_named_alignment(domain.space(), range.space())?;
        let model = range.space().clone();
        RelationCore::try_align_params(&mut domain.core, &model)?;
        RelationCore::try_align_params(&mut range.core, domain.space())?;
        Self::from_domain(domain).try_apply_range(Self::from_range(range))
    }

    /// Restore the space and division definitions of a basic map.
    ///
    /// # Panics
    ///
    /// Panics on incompatible operands or when interrupted.
    #[must_use]
    pub fn overlying_set(set: BasicSet, like: Self) -> Self {
        set.ctx().assert_same(like.ctx());
        Self::try_overlying_set(set, like).expect("overlying set construction failed")
    }

    /// Restore the space and division definitions of a basic map.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible operands or when interrupted.
    ///
    /// # Panics
    ///
    /// Panics if the operands have different contexts.
    pub fn try_overlying_set(set: BasicSet, like: Self) -> IslResult<Self> {
        set.ctx().assert_same(like.ctx());
        let ctx = set.ctx().clone();
        ctx.check_tick()?;
        overlying(set.core, like.core, &mut || ctx.check_tick()).map(|core| Self { core })
    }

    operation!(
        "Project onto the domain tuple.",
        domain,
        try_domain,
        BasicSet
    );

    /// Project onto the domain tuple.
    ///
    /// # Errors
    ///
    /// Returns an error when interrupted.
    pub fn try_domain(mut self) -> IslResult<BasicSet> {
        let ctx = self.ctx().clone();
        ctx.check_tick()?;
        let tick = &mut || ctx.check_tick();
        let space = self.space().clone().domain_raw();
        let count = self.core.data.layout().outputs;
        project(&mut self.core, SpaceDim::Out, 0, count, tick)?;
        RelationCore::replace_space(&mut self.core, space);
        simplify::finalize(RelationCore::make_mut(&mut self.core).data_mut(), tick)?;
        Ok(BasicSet { core: self.core })
    }

    operation!("Project onto the range tuple.", range, try_range, BasicSet);

    /// Project onto the range tuple.
    ///
    /// # Errors
    ///
    /// Returns an error when interrupted.
    pub fn try_range(mut self) -> IslResult<BasicSet> {
        let ctx = self.ctx().clone();
        ctx.check_tick()?;
        reverse_basic(&mut self.core, &mut || ctx.check_tick())?;
        self.try_domain()
    }

    operation!(
        "Map each wrapped pair to its domain coordinates.",
        domain_map,
        try_domain_map,
        Self
    );

    /// Map each wrapped pair to its domain coordinates.
    ///
    /// # Errors
    ///
    /// Returns an error when interrupted.
    pub fn try_domain_map(self) -> IslResult<Self> {
        self.try_tuple_map(false)
    }

    operation!(
        "Map each wrapped pair to its range coordinates.",
        range_map,
        try_range_map,
        Self
    );

    /// Map each wrapped pair to its range coordinates.
    ///
    /// # Errors
    ///
    /// Returns an error when interrupted.
    pub fn try_range_map(self) -> IslResult<Self> {
        self.try_tuple_map(true)
    }

    fn try_tuple_map(mut self, range: bool) -> IslResult<Self> {
        let ctx = self.ctx().clone();
        ctx.check_tick()?;
        let layout = self.core.data.layout();
        let space = self.map_space();
        let result = if range {
            space.clone().range()
        } else {
            space.clone().domain()
        };
        let space = space.wrap().into_space().into_domain_map_raw();
        RelationCore::replace_space(&mut self.core, space);
        let universe = Self::universe(MapSpace::from_range(result));
        self = self.try_apply_range(universe)?;
        let (offset, count) = if range {
            (layout.inputs, layout.outputs)
        } else {
            (0, layout.inputs)
        };
        let tick = &mut || ctx.check_tick();
        for i in 0..count {
            impose_comparison(
                &mut self.core,
                (SpaceDim::In, offset + i),
                (SpaceDim::Out, i),
                Comparison::Equal,
                tick,
            )?;
        }
        self.try_gauss()?.try_finalize()
    }

    operation!("Replace every output by its floor quotient with the given integer.", floordiv_val, try_floordiv_val, Self, denominator: impl IntoVal);

    /// Replace every output by its floor quotient with the given integer.
    ///
    /// # Errors
    ///
    /// Returns an error for a noninteger denominator or when interrupted.
    ///
    /// # Panics
    ///
    /// Panics if the denominator belongs to a different context.
    pub fn try_floordiv_val(mut self, denominator: impl IntoVal) -> IslResult<Self> {
        let ctx = self.ctx().clone();
        let denominator = integer_value(denominator, &ctx)?;
        ctx.check_tick()?;
        self.core = floordiv(&self.core, &denominator, &mut || ctx.check_tick())?;
        Ok(self)
    }
}

impl BasicSet {
    operation!("Apply a basic map to this set.", apply, try_apply, Self, map: impl std::borrow::Borrow<BasicMap>; map);

    /// Apply a basic map to this set.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible spaces or when interrupted.
    ///
    /// # Panics
    ///
    /// Panics if the operands have different contexts.
    pub fn try_apply(self, map: impl std::borrow::Borrow<BasicMap>) -> IslResult<Self> {
        let map = map.borrow().clone();
        self.ctx().assert_same(map.ctx());
        if !self.space().is_proper_set() {
            return Err(IslError::Invalid(
                "application requires a proper set space".into(),
            ));
        }
        let mut result = BasicMap::from_range(self).try_apply_range(map)?;
        let space = result.space().clone().range_raw();
        RelationCore::replace_space(&mut result.core, space);
        Ok(Self { core: result.core })
    }

    operation!("Restore the space and division definitions of a basic set.", from_underlying_set, try_from_underlying_set, Self, like: impl std::borrow::Borrow<Self>; like);

    /// Restore the space and division definitions of a basic set.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible operands or when interrupted.
    ///
    /// # Panics
    ///
    /// Panics if the operands have different contexts.
    pub fn try_from_underlying_set(
        mut self,
        like: impl std::borrow::Borrow<Self>,
    ) -> IslResult<Self> {
        let like = like.borrow().clone();
        self.ctx().assert_same(like.ctx());
        let ctx = self.ctx().clone();
        ctx.check_tick()?;
        self.core = overlying(self.core, like.core, &mut || ctx.check_tick())?;
        Ok(self)
    }

    operation!(
        "Project onto the parameter space.",
        params,
        try_params,
        Self
    );

    /// Project onto the parameter space.
    ///
    /// # Errors
    ///
    /// Returns an error when interrupted.
    pub fn try_params(mut self) -> IslResult<Self> {
        if self.space().is_params() {
            return Ok(self);
        }
        let count = self.core.data.layout().outputs;
        self = self.try_project_out(SetDim::Set, 0, count)?;
        let space = self.space().clone().params();
        RelationCore::replace_space(&mut self.core, space);
        self.try_finalize()
    }
}

macro_rules! bound_methods {
    ($ty:ident, $dim:ty, $convert:ident, $apply:ident,
     $si:ident, $try_si:ident, $val:ident, $try_val:ident, $kind:ident, $doc:literal) => {
        impl $ty {
            operation!($doc, $si, $try_si, Self, dim: $dim, position: usize, value: i64);
            operation!($doc, $val, $try_val, Self, dim: $dim, position: usize, value: impl IntoVal);

            #[doc = $doc]
            ///
            /// # Errors
            ///
            /// Returns an error for an invalid dimension or when interrupted.
            pub fn $try_si(self, dim: $dim, position: usize, value: i64) -> IslResult<Self> {
                self.$apply($convert(dim), position, &Int::from(value), Bound::$kind, true)
            }

            #[doc = $doc]
            ///
            /// # Errors
            ///
            /// Returns an error for an invalid dimension or noninteger value, or when interrupted.
            ///
            /// # Panics
            ///
            /// Panics if the value belongs to a different context.
            pub fn $try_val(self, dim: $dim, position: usize, value: impl IntoVal) -> IslResult<Self> {
                let value = integer_value(value, self.ctx())?;
                self.$apply($convert(dim), position, &value, Bound::$kind, false)
            }
        }
    };
}

macro_rules! bounds {
    ($ty:ident, $dim:ty, $convert:ident, $apply:ident) => {
        bound_methods!(
            $ty,
            $dim,
            $convert,
            $apply,
            fix_si,
            try_fix_si,
            fix_val,
            try_fix_val,
            Fix,
            "Fix the given dimension to an integer."
        );
        bound_methods!(
            $ty,
            $dim,
            $convert,
            $apply,
            lower_bound_si,
            try_lower_bound_si,
            lower_bound_val,
            try_lower_bound_val,
            Lower,
            "Impose an integer lower bound."
        );
        bound_methods!(
            $ty,
            $dim,
            $convert,
            $apply,
            upper_bound_si,
            try_upper_bound_si,
            upper_bound_val,
            try_upper_bound_val,
            Upper,
            "Impose an integer upper bound."
        );
    };
}

macro_rules! comparison_method {
    ($name:ident, $fallible:ident, $dim:ty, $convert:ident, $kind:ident, $swap:expr, $doc:literal) => {
        operation!($doc, $name, $fallible, Self, left: $dim, a: usize, right: $dim, b: usize);

        #[doc = $doc]
        ///
        /// # Errors
        ///
        /// Returns an error for an invalid dimension or when interrupted.
        pub fn $fallible(self, left: $dim, a: usize, right: $dim, b: usize) -> IslResult<Self> {
            let mut left = ($convert(left), a);
            let mut right = ($convert(right), b);
            if $swap { core::mem::swap(&mut left, &mut right); }
            self.apply_comparison(left, right, Comparison::$kind)
        }
    };
}

macro_rules! basic_ordering {
    ($ty:ident, $dim:ty, $convert:ident) => {
        bounds!($ty, $dim, $convert, apply_bound);
        impl $ty {
            fn apply_bound(
                mut self,
                dim: SpaceDim,
                pos: usize,
                value: &Int,
                bound: Bound,
                _: bool,
            ) -> IslResult<Self> {
                let ctx = self.ctx().clone();
                ctx.check_tick()?;
                impose_bound(&mut self.core, dim, pos, value, bound, &mut || {
                    ctx.check_tick()
                })?;
                Ok(self)
            }

            fn apply_comparison(
                mut self,
                left: (SpaceDim, usize),
                right: (SpaceDim, usize),
                comparison: Comparison,
            ) -> IslResult<Self> {
                let ctx = self.ctx().clone();
                ctx.check_tick()?;
                impose_comparison(&mut self.core, left, right, comparison, &mut || {
                    ctx.check_tick()
                })?;
                Ok(self)
            }

            comparison_method!(
                equate,
                try_equate,
                $dim,
                $convert,
                Equal,
                false,
                "Constrain two dimensions to be equal."
            );
            comparison_method!(
                order_ge,
                try_order_ge,
                $dim,
                $convert,
                GreaterEqual,
                false,
                "Require the first dimension to be at least the second."
            );
            comparison_method!(
                order_le,
                try_order_le,
                $dim,
                $convert,
                GreaterEqual,
                true,
                "Require the first dimension to be at most the second."
            );
            comparison_method!(
                order_gt,
                try_order_gt,
                $dim,
                $convert,
                Greater,
                false,
                "Require the first dimension to exceed the second by at least one."
            );
            comparison_method!(
                order_lt,
                try_order_lt,
                $dim,
                $convert,
                Greater,
                true,
                "Require the second dimension to exceed the first by at least one."
            );
        }
    };
}
basic_ordering!(BasicMap, MapDim, map_dimension);
basic_ordering!(BasicSet, SetDim, set_dimension);

fn preimage_space(space: &Space, side: SpaceTuple, affine: &MultiAff) -> IslResult<Space> {
    let af_space = affine.space();
    let range = crate::aff::multi_result_tuple(af_space);
    if !space.has_equal_params(af_space) || !space.tuple_is_equal(side, af_space, range) {
        return Err(IslError::Invalid(
            "multi-affine preimage spaces differ".into(),
        ));
    }
    let domain = crate::aff::expression_domain_space(af_space);
    Ok(replace_preimage_tuple(space, side, domain))
}

struct Preimage<'a> {
    components: Vec<(&'a Int, &'a [Int])>,
    mapping: Vec<usize>,
    old_first: usize,
    old_last: usize,
    after: usize,
    new_last: usize,
    new_locals: usize,
}

impl Preimage<'_> {
    fn row(&self, source: &[Int], width: usize, has_denom: bool) -> Vec<Int> {
        let mut row = vec![Int::zero(); width];
        let prefix = usize::from(has_denom);
        let old_first = self.old_first + prefix;
        let old_last = self.old_last + prefix;
        let new_last = self.new_last + prefix;
        let local = self.new_locals + prefix;
        row[..old_first].clone_from_slice(&source[..old_first]);
        let n_after = self.after;
        // Keep the unaffected suffix and insert the affine's division columns
        // between the ordinary dimensions and the old local variables.
        let old_locals = source.len() - old_last - n_after;
        row[new_last..new_last + n_after].clone_from_slice(&source[old_last..old_last + n_after]);
        row[local..local + old_locals].clone_from_slice(&source[old_last + n_after..]);

        let mut factor = Int::one();
        for (coefficient, &(denominator, affine)) in
            source[old_first..old_last].iter().zip(&self.components)
        {
            if coefficient.is_zero() {
                continue;
            }
            let scale = &factor * coefficient;
            let gcd = denominator.gcd(&scale);
            let a = denominator.div_exact(&gcd);
            let b = scale.div_exact(&gcd);
            factor *= &a;
            seq::scale(&mut row, &a);
            row[prefix].addmul(&b, &affine[0]);
            for (&position, coefficient) in self.mapping.iter().zip(&affine[1..]) {
                row[prefix + 1 + position].addmul(&b, coefficient);
            }
        }
        row
    }
}

fn preimage_affine(
    core: &RelationCore,
    space: Space,
    side: SpaceTuple,
    affine: &MultiAff,
    tick: &mut Tick<'_>,
) -> IslResult<Rc<RelationCore>> {
    let components: Vec<_> = affine
        .iter()
        .map(|component| {
            component.finite_parts().ok_or_else(|| {
                IslError::Invalid("preimage requires finite affine expressions".into())
            })
        })
        .collect::<IslResult<_>>()?;
    let layout = core.data.layout();
    let old_first = 1
        + layout.parameters
        + if side == SpaceTuple::Out {
            layout.inputs
        } else {
            0
        };
    let old_last = old_first + components.len();
    let domain = crate::aff::expression_domain_space(affine.space());
    let new_dim = domain.total_dim() - domain.n_param();
    let new_last = old_first + new_dim;
    let ma_div = affine.iter().next().map(|a| a.local_space().divisions());
    let n_div = ma_div.map_or(0, DenseRows::rows);
    let rational = core.is_rational();
    let strides = if rational {
        0
    } else {
        components.iter().filter(|(d, _)| *d != &1).count()
    };
    let visible = space.total_dim();
    let map: Vec<_> = (0..layout.parameters)
        .chain(old_first - 1..new_last - 1)
        .chain(visible..visible + n_div)
        .collect();
    let mut result = fresh(space, n_div + layout.locals + strides);
    let data = &mut result.data;
    if rational {
        data.set_flags(F::RATIONAL);
    }

    if let Some(divisions) = ma_div {
        for i in 0..n_div {
            tick()?;
            let source = divisions.row(i);
            let target = data.div.row_mut(i);
            target[0] = source[0].clone();
            copy_coefficients(&source[1..], &mut target[1..], &map);
            simplify::add_div_constraints(data, i);
        }
    }

    let preimage = Preimage {
        components,
        mapping: map,
        old_first,
        old_last,
        after: 1 + core.space.total_dim() - old_last,
        new_last,
        new_locals: 1 + visible + n_div,
    };
    for (target, source) in [
        (&mut data.eq, &core.data.eq),
        (&mut data.ineq, &core.data.ineq),
    ] {
        for i in 0..source.rows() {
            tick()?;
            target.push(preimage.row(source.row(i), target.columns(), false));
        }
    }
    for i in 0..layout.locals {
        tick()?;
        let line = core.data.div.row(i);
        if !line[0].is_zero() {
            let width = data.div.columns();
            data.div
                .row_mut(n_div + i)
                .clone_from_slice(&preimage.row(line, width, true));
        }
    }
    if !rational {
        for (i, &(denominator, affine)) in preimage
            .components
            .iter()
            .filter(|(d, _)| *d != &1)
            .enumerate()
        {
            tick()?;
            let mut row = vec![Int::zero(); data.eq.columns()];
            copy_coefficients(affine, &mut row, &preimage.mapping);
            row[preimage.new_locals + layout.locals + i] = -denominator;
            data.eq.push(row);
        }
    }
    finish(data, tick)?;
    Ok(crate::cow::new(result))
}

macro_rules! affine_preimage {
    ($name:ident, $try_name:ident, $side:expr, $apply:ident) => {
        operation!("Take the preimage under a multi-affine expression.", $name, $try_name, Self, affine: impl std::borrow::Borrow<MultiAff>; affine);

        /// Take the preimage under a multi-affine expression.
        ///
        /// # Errors
        ///
        /// Returns an error for incompatible spaces or when interrupted.
        ///
        /// # Panics
        ///
        /// Panics if the operands have different contexts.
        pub fn $try_name(self, affine: impl std::borrow::Borrow<MultiAff>) -> IslResult<Self> {
            let affine = affine.borrow().clone();
            self.ctx().assert_same(affine.ctx());
            self.$apply($side, affine)
        }
    };
}

macro_rules! basic_preimage {
    () => {
        fn apply_affine_preimage(mut self, side: SpaceTuple, affine: MultiAff) -> IslResult<Self> {
            let ctx = self.ctx().clone();
            ctx.check_tick()?;
            let space = preimage_space(self.space(), side, &affine)?;
            let affine = affine.align_divs();
            self.core =
                preimage_affine(&self.core, space, side, &affine, &mut || ctx.check_tick())?;
            Ok(self)
        }
    };
}
impl BasicSet {
    basic_preimage!();
    affine_preimage!(
        preimage_multi_aff,
        try_preimage_multi_aff,
        SpaceTuple::Set,
        apply_affine_preimage
    );
}
impl BasicMap {
    basic_preimage!();
    affine_preimage!(
        preimage_domain_multi_aff,
        try_preimage_domain_multi_aff,
        SpaceTuple::In,
        apply_affine_preimage
    );
    affine_preimage!(
        preimage_range_multi_aff,
        try_preimage_range_multi_aff,
        SpaceTuple::Out,
        apply_affine_preimage
    );
}

fn earlier_opposite(
    ineq: &DenseRows,
    row: usize,
    col: usize,
    width: usize,
    bound: &Int,
) -> Option<usize> {
    let line = ineq.row(row);
    let last = seq::last_non_zero(&line[col + 1..width]).map_or(col, |i| col + 1 + i);
    for i in (0..row).rev() {
        let other = ineq.row(i);
        if !line[last].cmp_abs(&other[last]).is_eq() {
            return None;
        }
        if seq::is_neg(&line[1..=last], &other[1..=last]) {
            return (&line[0] + &other[0]).cmp_abs(bound).is_lt().then_some(i);
        }
    }
    None
}

struct ModuloBounds {
    lower: usize,
    offset: usize,
    scale: Int,
    modulus: Int,
}

fn modulo_bounds(data: &BasicRelationData, column: usize) -> Option<ModuloBounds> {
    let ineq = &data.ineq;
    let local = ineq.columns() - data.div.rows();
    if ineq.rows() < 4 {
        return None;
    }
    for i in (1..ineq.rows()).rev() {
        let row = ineq.row(i);
        let gcd = seq::gcd(&row[local..]);
        if gcd.is_zero() {
            return None;
        }
        let scale = row[column].abs();
        let Some(j) = earlier_opposite(ineq, i, column, ineq.columns(), &scale) else {
            continue;
        };
        if !gcd.is_divisible_by(&scale) {
            continue;
        }
        let lower = if row[column] > 0 { i } else { j };
        let modulus = gcd.div_exact(&scale);
        for i in (1..j).rev() {
            let row = ineq.row(i);
            if seq::any_non_zero(&row[local..]) || row[column].abs() != 1 {
                continue;
            }
            if let Some(j) = earlier_opposite(ineq, i, column, local, &scale) {
                let offset = if row[column] > 0 { i } else { j };
                return Some(ModuloBounds {
                    lower,
                    offset,
                    scale,
                    modulus,
                });
            }
        }
        return None;
    }
    None
}

fn floor_expression(
    mut numerator: Vec<Int>,
    denominator: &Int,
    divisions: &mut DenseRows,
) -> Vec<Int> {
    if *denominator == 1 {
        return numerator;
    }
    if !seq::any_non_zero(&numerator[1..]) {
        numerator[0] = numerator[0].div_floor(denominator);
        return numerator;
    }

    let half = denominator.div_floor(&Int::from(2));
    let mut division = Vec::with_capacity(numerator.len() + 2);
    division.push(denominator.clone());
    for coefficient in &mut numerator {
        let mut remainder = coefficient.mod_floor(denominator);
        *coefficient = coefficient.div_floor(denominator);
        if remainder > half {
            remainder -= denominator;
            *coefficient += &Int::one();
        }
        division.push(remainder);
    }
    division.push(Int::zero());
    divisions.insert_columns(divisions.columns(), 1);
    let old = divisions.rows();
    if old == 1 {
        let col = division.len() - 3;
        if division[1 + col] == 1 {
            seq::substitute(&mut division, col, divisions.row(0));
            simplify::normalize_div_expression(&mut division);
        }
    }
    divisions.push(division);
    numerator.push(Int::one());
    numerator
}

fn normalize_modulo_divs(value: &mut Vec<Int>, divisions: &mut DenseRows) {
    let start = divisions.columns() - divisions.rows();
    if divisions.rows() == 2 {
        let first = divisions.row(0);
        let second = divisions.row(1);
        let cmp = seq::last_non_zero(first)
            .cmp(&seq::last_non_zero(second))
            .then_with(|| seq::cmp(first, second));
        if cmp.is_gt() {
            divisions.swap_rows(0, 1);
            for i in 0..2 {
                divisions.row_mut(i).swap(start, start + 1);
            }
            value.swap(start - 1, start);
        } else if cmp.is_eq() {
            let duplicate = core::mem::replace(&mut value[start], Int::zero());
            value[start - 1] += &duplicate;
        }
    }
    for i in (0..divisions.rows()).rev() {
        if value[start - 1 + i].is_zero()
            && (i + 1..divisions.rows()).all(|j| divisions.row(j)[start + i].is_zero())
        {
            divisions.drop_rows(i, 1);
            divisions.drop_columns(start + i, 1);
            value.remove(start - 1 + i);
        }
    }
}

fn substitute_modulo(
    core: &mut Rc<RelationCore>,
    column: usize,
    bounds: &ModuloBounds,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    let data = &core.data;
    let visible = core.space.total_dim();
    let width = 1 + visible;
    let mut value: Vec<_> = data.ineq.row(bounds.lower)[..width]
        .iter()
        .map(core::ops::Neg::neg)
        .collect();
    let mut offset: Vec<_> = data.ineq.row(bounds.offset)[..width]
        .iter()
        .map(core::ops::Neg::neg)
        .collect();
    value[column] = Int::zero();
    offset[column] = Int::zero();
    let mut divisions = DenseRows::empty(width + 1);
    // Form h = -floor(-f/m), then h - n floor((h-g)/n).
    seq::neg(&mut value);
    value = floor_expression(value, &bounds.scale, &mut divisions);
    seq::neg(&mut value);
    let mut numerator = value.clone();
    seq::sub(&mut numerator[..width], &offset);
    let gcd = seq::gcd_with(&bounds.modulus, &numerator);
    seq::scale_down(&mut numerator, &gcd);
    let quotient = floor_expression(numerator, &bounds.modulus.div_exact(&gcd), &mut divisions);
    value.resize_with(quotient.len(), Int::zero);
    seq::submul(&mut value, &bounds.modulus, &quotient);
    normalize_modulo_divs(&mut value, &mut divisions);

    let space = core.space.clone();
    let wrapped = if space.is_map() {
        space.clone().wrap()
    } else {
        space.clone()
    };
    let affine_space = wrapped
        .clone()
        .into_domain_map_raw()
        .join_raw(&wrapped.clone().into_range_map_raw());
    let local = LocalSpace::from_parts(wrapped.clone(), divisions.clone());
    let ctx = space.ctx().clone();
    let params = space.n_param();
    let mut components = Vec::with_capacity(visible - params);
    for i in 1 + params..width {
        let row = if i == column {
            value.clone()
        } else {
            let mut row = vec![Int::zero(); value.len()];
            row[i] = Int::one();
            row
        };
        components.push(Aff::from_coefficients(
            local.clone(),
            1,
            IntVec::from_ints(&ctx, row),
        ));
    }
    let affine = MultiAff::new(
        MapSpace::try_from_space(affine_space).expect("affine identity space"),
        components,
    );
    RelationCore::replace_space(core, wrapped.clone());
    let substituted = preimage_affine(core, wrapped.clone(), SpaceTuple::Set, &affine, tick)?;
    let mut equality = fresh(wrapped, divisions.rows());
    equality.data.div = divisions;
    let mut row = value;
    row[column] -= &Int::one();
    equality.data.eq.push(row);
    for i in 0..equality.data.div.rows() {
        simplify::add_div_constraints(&mut equality.data, i);
    }
    *core = intersect(substituted, crate::cow::new(equality), None, tick)?;
    RelationCore::replace_space(core, space);
    Ok(())
}

fn remove_divs_involving_dims(
    core: &mut Rc<RelationCore>,
    dim: SpaceDim,
    first: usize,
    count: usize,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    let col = get_column(core, dim, first, count)?;
    if count == 0 {
        return Ok(());
    }
    if dim != SpaceDim::Param && count == 1 {
        let data = RelationCore::make_mut(core).data_mut();
        if !(0..data.div.rows())
            .any(|i| !data.div.row(i)[0].is_zero() && !data.div.row(i)[col + 1].is_zero())
        {
            return Ok(());
        }
        simplify::sort_constraints(data);
        if let Some(bounds) = modulo_bounds(data, col) {
            return substitute_modulo(core, col, &bounds, tick);
        }
    }
    simplify::remove_divs_involving_vars(
        RelationCore::make_mut(core).data_mut(),
        col..col + count,
        tick,
    )
}

fn basic_cmp(left: &RelationCore, right: &RelationCore) -> Ordering {
    let a = left.data();
    let b = right.data();
    let numeric = right.is_rational().cmp(&left.is_rational());
    if !numeric.is_eq() {
        return numeric;
    }
    let empty = left.is_explicit_empty().cmp(&right.is_explicit_empty());
    if !empty.is_eq() || left.is_explicit_empty() {
        return empty;
    }
    let count =
        (a.eq.rows(), a.ineq.rows(), a.div.rows()).cmp(&(b.eq.rows(), b.ineq.rows(), b.div.rows()));
    if !count.is_eq() {
        return count;
    }
    for (left, right) in [(&a.eq, &b.eq), (&a.ineq, &b.ineq)] {
        for i in 0..left.rows() {
            let comparison = seq::cmp(left.row(i), right.row(i));
            if !comparison.is_eq() {
                return comparison;
            }
        }
    }
    for i in 0..a.div.rows() {
        let x = a.div.row(i);
        let y = b.div.row(i);
        let unknown = x[0].is_zero().cmp(&y[0].is_zero());
        if !unknown.is_eq() {
            return unknown;
        }
        if !x[0].is_zero() {
            let comparison = seq::cmp(x, y);
            if !comparison.is_eq() {
                return comparison;
            }
        }
    }
    Ordering::Equal
}

impl BasicSet {
    pub(crate) fn plain_cmp(&self, other: &Self) -> Ordering {
        self.ctx().assert_same(other.ctx());
        self.space()
            .cmp(other.space())
            .then_with(|| basic_cmp(&self.core, &other.core))
    }
}

fn clear_disjoint(core: &UnionCore, only_multiple: bool) {
    if !only_multiple || core.disjuncts.len() > 1 {
        core.flags
            .set(UnionMapFlags(core.flags.get().0 & !UnionMapFlags::DISJOINT));
    }
}

fn sort_and_dedup(core: &mut UnionCore) {
    core.disjuncts.retain(|part| !part.is_explicit_empty());
    core.disjuncts.sort_by(|a, b| basic_cmp(a, b));
    core.disjuncts.dedup_by(|a, b| {
        if basic_cmp(b, a).is_eq() {
            core::mem::swap(a, b);
            true
        } else {
            false
        }
    });
}

fn normalize(core: &mut Rc<UnionCore>, obvious_only: bool, tick: &mut Tick<'_>) -> IslResult<()> {
    let flags = core.flags.get();
    if flags.contains(UnionMapFlags::NORMALIZED)
        || (obvious_only && (core.disjuncts.len() <= 1 || flags.contains(UnionMapFlags::DISJOINT)))
    {
        return Ok(());
    }
    let core = UnionCore::make_mut(core);
    for part in &mut core.disjuncts {
        tick()?;
        let data = RelationCore::make_mut(part).data_mut();
        if !obvious_only {
            tab::remove_redundancies(data, tick)?;
        }
        simplify::sort_constraints(data);
    }
    sort_and_dedup(core);
    if !obvious_only {
        core.flags.set(UnionMapFlags(
            core.flags.get().0 | UnionMapFlags::NORMALIZED,
        ));
    }
    Ok(())
}

pub(super) fn union_equal(left: &Rc<UnionCore>, right: &Rc<UnionCore>) -> IslResult<bool> {
    if Rc::ptr_eq(left, right) {
        return Ok(true);
    }
    if left.space != right.space {
        return Ok(false);
    }
    let mut a = left.clone();
    let mut b = right.clone();
    let tick = &mut || left.space.ctx().check_tick();
    normalize(&mut a, false, tick)?;
    normalize(&mut b, false, tick)?;
    Ok(normalized_equal(&a, &b))
}

fn normalized_equal(left: &UnionCore, right: &UnionCore) -> bool {
    left.disjuncts.len() == right.disjuncts.len()
        && left
            .disjuncts
            .iter()
            .zip(&right.disjuncts)
            .all(|(a, b)| Rc::ptr_eq(a, b) || basic_cmp(a, b).is_eq())
}

pub(super) fn align_union(core: &mut Rc<UnionCore>, model: &Space) -> IslResult<()> {
    check_named_alignment(&core.space, model)?;
    if core.space.has_equal_params(model) {
        return Ok(());
    }
    let core = UnionCore::make_mut(core);
    core.space.align_params_to_mut(model);
    for part in &mut core.disjuncts {
        RelationCore::try_align_params(part, model)?;
    }
    core.clear_normalized();
    Ok(())
}

fn for_each_part(
    core: &mut Rc<UnionCore>,
    remove_empty: bool,
    mut apply: impl FnMut(&mut Rc<RelationCore>) -> IslResult<()>,
) -> IslResult<()> {
    let core = UnionCore::make_mut(core);
    for i in (0..core.disjuncts.len()).rev() {
        apply(&mut core.disjuncts[i])?;
        if remove_empty && core.disjuncts[i].is_explicit_empty() {
            core.disjuncts.swap_remove(i);
        }
    }
    core.clear_normalized();
    Ok(())
}

fn project_union(
    core: &mut Rc<UnionCore>,
    dim: SpaceDim,
    first: usize,
    count: usize,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    if count == 0 && !core.space.is_named_or_nested(dim) {
        return Ok(());
    }
    if count != 0 {
        dim_range(&core.space, dim, first, count)?;
    }
    for_each_part(core, false, |part| project(part, dim, first, count, tick))?;
    let core = UnionCore::make_mut(core);
    core.space
        .drop_dims_mut(dim, if count == 0 { 0 } else { first }, count);
    if count != 0 {
        clear_disjoint(core, true);
    }
    Ok(())
}

fn reset_union_space(core: &mut Rc<UnionCore>, space: Space, tick: &mut Tick<'_>) -> IslResult<()> {
    if core.space == space && core.space.has_equal_ids(&space) {
        return Ok(());
    }
    let core = UnionCore::make_mut(core);
    for part in &mut core.disjuncts {
        tick()?;
        RelationCore::replace_space(part, space.clone());
        simplify::finalize(RelationCore::make_mut(part).data_mut(), &mut *tick)?;
    }
    core.space = space;
    Ok(())
}

macro_rules! union_pass {
    ($name:ident, $try_name:ident, $pass:expr, $remove:expr, $doc:literal) => {
        operation!($doc, $name, $try_name, Self);

        #[doc = $doc]
        ///
        /// # Errors
        ///
        /// Returns an error when the context interrupts the computation.
        pub fn $try_name(mut self) -> IslResult<Self> {
            let ctx = self.ctx().clone();
            ctx.check_tick()?;
            for_each_part(&mut self.core, $remove, |part| {
                RelationCore::run_pass(part, &ctx, $pass)
            })?;
            Ok(self)
        }
    };
}

macro_rules! union_algebra {
    ($ty:ident, $dim:ty, $convert:ident, $params:expr) => {
        impl $ty {
            union_pass!(remove_redundancies, try_remove_redundancies, tab::remove_redundancies, true,
                "Remove redundant constraints from each disjunct.");
            union_pass!(remove_unknown_divs, try_remove_unknown_divs, simplify::remove_unknown_divs, false,
                "Eliminate unknown local divisions from each disjunct.");

            operation!("Drop constraints involving unknown local divisions.", drop_constraints_involving_unknown_divs, try_drop_constraints_involving_unknown_divs, Self);

            /// Drop constraints involving unknown local divisions.
            ///
            /// # Errors
            ///
            /// Returns an error when interrupted.
            pub fn try_drop_constraints_involving_unknown_divs(mut self) -> IslResult<Self> {
                if self.core.disjuncts.iter().all(|part| {
                    (0..part.data.div.rows()).all(|i| simplify::div_is_known(&part.data, i))
                }) { return Ok(self); }
                let ctx = self.ctx().clone();
                for_each_part(&mut self.core, false, |part| RelationCore::run_pass(part, &ctx, simplify::drop_constraints_involving_unknown_divs))?;
                clear_disjoint(&self.core, true);
                Ok(self)
            }

            operation!("Normalize and deduplicate the disjuncts.", normalize, try_normalize, Self);

            /// Normalize and deduplicate the disjuncts.
            ///
            /// # Errors
            ///
            /// Returns an error when interrupted.
            pub fn try_normalize(mut self) -> IslResult<Self> {
                let ctx = self.ctx().clone();
                normalize(&mut self.core, false, &mut || ctx.check_tick())?;
                Ok(self)
            }

            operation!("Sort constraints and remove identical disjuncts.", remove_obvious_duplicates, try_remove_obvious_duplicates, Self);

            /// Sort constraints and remove identical disjuncts.
            ///
            /// # Errors
            ///
            /// Returns an error when interrupted.
            pub fn try_remove_obvious_duplicates(mut self) -> IslResult<Self> {
                let ctx = self.ctx().clone();
                normalize(&mut self.core, true, &mut || ctx.check_tick())?;
                Ok(self)
            }

            /// Compare disjuncts after normalization.
            ///
            /// # Errors
            ///
            /// Returns an error when the context interrupts normalization.
            ///
            /// # Panics
            ///
            /// Panics if the operands have different contexts.
            pub fn try_plain_is_equal(&self, other: impl std::borrow::Borrow<Self>) -> IslResult<bool> {
            let other = other.borrow();
                self.ctx().assert_same(other.ctx());
                union_equal(&self.core, &other.core)
            }

            operation!("Combine the two relations into a union.", union, try_union, Self, other: impl std::borrow::Borrow<Self>; other);

            /// Combine the two relations into a union.
            ///
            /// # Errors
            ///
            /// Returns an error for incompatible spaces or an interrupted computation.
            ///
            /// # Panics
            ///
            /// Panics if the operands have different contexts.
            pub fn try_union(mut self, other: impl std::borrow::Borrow<Self>) -> IslResult<Self> {
            let mut other = other.borrow().clone();
                self.ctx().assert_same(other.ctx());
                align_union(&mut self.core, other.space())?;
                align_union(&mut other.core, self.space())?;
                if self.space() != other.space() {
                    return Err(IslError::Invalid("union requires equal spaces".into()));
                }
                if Rc::ptr_eq(&self.core, &other.core) {
                    return Ok(self);
                }
                let ctx = self.ctx().clone();
                let tick = &mut || ctx.check_tick();
                normalize(&mut self.core, false, tick)?;
                normalize(&mut other.core, false, tick)?;
                if normalized_equal(&self.core, &other.core) {
                    return Ok(self);
                }
                self.core = UnionCore::union_disjoint(self.core, other.core);
                clear_disjoint(&self.core, true);
                Ok(self)
            }

            /// Check whether the relations are plainly disjoint.
            ///
            /// # Panics
            ///
            /// Panics if the operands have different contexts or normalization fails.
            #[must_use]
            pub fn plain_is_disjoint(&self, other: impl std::borrow::Borrow<Self>) -> bool {
            let other = other.borrow();
                self.ctx().assert_same(other.ctx());
                self.try_plain_is_disjoint(other).expect("disjointness test failed")
            }

            /// Check whether the relations are plainly disjoint.
            ///
            /// # Errors
            ///
            /// Returns an error when the context interrupts the computation.
            ///
            /// # Panics
            ///
            /// Panics if the operands have different contexts.
            pub fn try_plain_is_disjoint(&self, other: impl std::borrow::Borrow<Self>) -> IslResult<bool> {
            let other = other.borrow();
                self.ctx().assert_same(other.ctx());
                if self.plain_is_empty() || other.plain_is_empty() || !self.space().has_equal_tuples(other.space()) {
                    return Ok(true);
                }
                if !self.space().has_equal_params(other.space()) || Rc::ptr_eq(&self.core, &other.core) {
                    return Ok(false);
                }
                let mut left = self.core.clone();
                let mut right = other.core.clone();
                let tick = &mut || self.ctx().check_tick();
                normalize(&mut left, false, tick)?;
                normalize(&mut right, false, tick)?;
                if normalized_equal(&left, &right) {
                    return Ok(false);
                }
                for a in &left.disjuncts {
                    for b in &right.disjuncts {
                        tick()?;
                        if !simplify::plain_is_disjoint(&a.data, &b.data) { return Ok(false); }
                    }
                }
                Ok(true)
            }

            operation!("Project out a range of dimensions in each disjunct.", project_out, try_project_out, Self, dim: $dim, first: usize, count: usize);

            /// Project out a range of dimensions in each disjunct.
            ///
            /// # Errors
            ///
            /// Returns an error for an invalid range or an interrupted computation.
            pub fn try_project_out(mut self, dim: $dim, first: usize, count: usize) -> IslResult<Self> {
                let ctx = self.ctx().clone();
                ctx.check_tick()?;
                project_union(&mut self.core, $convert(dim), first, count, &mut || ctx.check_tick())?;
                Ok(self)
            }

            operation!("Project out all dimensions of the specified type outside the retained range.", project_onto, try_project_onto, Self, dim: $dim, first: usize, count: usize);

            /// Project out all dimensions of the specified type outside the retained range.
            ///
            /// # Errors
            ///
            /// Returns an error for an invalid range or an interrupted computation.
            pub fn try_project_onto(self, dim: $dim, first: usize, count: usize) -> IslResult<Self> {
                let width = dim_range(self.space(), $convert(dim), first, count)?;
                self.try_project_out(dim, first + count, width - first - count)?.try_project_out(dim, 0, first)
            }

            operation!("Project out all parameters.", project_out_all_params, try_project_out_all_params, Self);

            /// Project out all parameters.
            ///
            /// # Errors
            ///
            /// Returns an error when interrupted.
            pub fn try_project_out_all_params(self) -> IslResult<Self> {
                let count = self.space().n_param();
                self.try_project_out($params, 0, count)
            }

            operation!("Eliminate dimensions from constraints in each disjunct.", eliminate, try_eliminate, Self, dim: $dim, first: usize, count: usize);

            /// Eliminate dimensions from constraints in each disjunct.
            ///
            /// # Errors
            ///
            /// Returns an error for an invalid range or an interrupted computation.
            pub fn try_eliminate(mut self, dim: $dim, first: usize, count: usize) -> IslResult<Self> {
                if count == 0 { return Ok(self); }
                let dim = $convert(dim);
                dim_range(self.space(), dim, first, count)?;
                let ctx = self.ctx().clone();
                let tick = &mut || ctx.check_tick();
                tick()?;
                UnionCore::for_each_basic(&mut self.core, |part| eliminate(part, dim, first, count, tick))?;
                Ok(self)
            }

            operation!("Remove dimensions in each disjunct using Fourier–Motzkin elimination.", remove_dims, try_remove_dims, Self, dim: $dim, first: usize, count: usize);

            /// Remove dimensions in each disjunct using Fourier–Motzkin elimination.
            ///
            /// # Errors
            ///
            /// Returns an error for an invalid range or when interrupted.
            pub fn try_remove_dims(mut self, dim: $dim, first: usize, count: usize) -> IslResult<Self> {
                if count == 0 { return Ok(self); }
                let dimension = $convert(dim);
                dim_range(self.space(), dimension, first, count)?;
                let ctx = self.ctx().clone();
                let tick = &mut || ctx.check_tick();
                tick()?;
                UnionCore::for_each_basic(&mut self.core, |part| remove_dims(part, dimension, first, count, tick))?;
                let core = UnionCore::make_mut(&mut self.core);
                core.space.drop_dims_mut(dimension, first, count);
                core.clear_normalized();
                Ok(self)
            }

            operation!("Eliminate divisions defined in terms of the specified dimensions.", remove_divs_involving_dims, try_remove_divs_involving_dims, Self, dim: $dim, first: usize, count: usize);

            /// Eliminate divisions defined in terms of the specified dimensions.
            ///
            /// # Errors
            ///
            /// Returns an error for an invalid range or when interrupted.
            pub fn try_remove_divs_involving_dims(mut self, dim: $dim, first: usize, count: usize) -> IslResult<Self> {
                if self.plain_is_empty() { return Ok(self); }
                let ctx = self.ctx().clone();
                let tick = &mut || ctx.check_tick();
                tick()?;
                UnionCore::for_each_basic(&mut self.core, |part| {
                    remove_divs_involving_dims(part, $convert(dim), first, count, tick)
                })?;
                Ok(self)
            }

            operation!("Drop constraints involving the specified dimensions.", drop_constraints_involving_dims, try_drop_constraints_involving_dims, Self, dim: $dim, first: usize, count: usize);

            /// Drop constraints involving the specified dimensions.
            ///
            /// # Errors
            ///
            /// Returns an error for an invalid range or when interrupted.
            pub fn try_drop_constraints_involving_dims(mut self, dim: $dim, first: usize, count: usize) -> IslResult<Self> {
                if count == 0 { return Ok(self); }
                let dim = $convert(dim);
                dim_range(self.space(), dim, first, count)?;
                let ctx = self.ctx().clone();
                let tick = &mut || ctx.check_tick();
                tick()?;
                for_each_part(&mut self.core, false, |part| drop_dim_constraints(part, dim, first, count, tick))?;
                clear_disjoint(&self.core, true);
                Ok(self)
            }

            fn apply_bound(mut self, dim: SpaceDim, position: usize, value: &Int, bound: Bound, small: bool) -> IslResult<Self> {
                dim_range(self.space(), dim, position, 1)?;
                let ctx = self.ctx().clone();
                let tick = &mut || ctx.check_tick();
                tick()?;
                let remove_empty = matches!(bound, Bound::Fix) || !small;
                for_each_part(&mut self.core, remove_empty, |part| impose_bound(part, dim, position, value, bound, tick))?;
                Ok(self)
            }

            fn apply_comparison(mut self, left: (SpaceDim, usize), right: (SpaceDim, usize), comparison: Comparison) -> IslResult<Self> {
                if left == right { return Ok(self); }
                dim_range(self.space(), left.0, left.1, 1)?;
                dim_range(self.space(), right.0, right.1, 1)?;
                let ctx = self.ctx().clone();
                let tick = &mut || ctx.check_tick();
                tick()?;
                for_each_part(&mut self.core, true, |part| impose_comparison(part, left, right, comparison, tick))?;
                Ok(self)
            }

            comparison_method!(order_ge, try_order_ge, $dim, $convert, GreaterEqual, false, "Require the first dimension to be at least the second.");
            comparison_method!(order_le, try_order_le, $dim, $convert, GreaterEqual, true, "Require the first dimension to be at most the second.");

            fn apply_affine_preimage(mut self, side: SpaceTuple, mut affine: MultiAff) -> IslResult<Self> {
                let ctx = self.ctx().clone();
                ctx.check_tick()?;
                align_union(&mut self.core, affine.space())?;
                affine.align_params_to_mut(self.space());
                let space = preimage_space(self.space(), side, &affine)?;
                let affine = affine.align_divs();
                let core = UnionCore::make_mut(&mut self.core);
                let tick = &mut || ctx.check_tick();
                for part in &mut core.disjuncts {
                    *part = preimage_affine(part, space.clone(), side, &affine, tick)?;
                }
                core.space = space;
                clear_disjoint(core, true);
                core.clear_normalized();
                Ok(self)
            }
        }
        bounds!($ty, $dim, $convert, apply_bound);
    };
}

union_algebra!(Set, SetDim, set_dimension, SetDim::Param);
union_algebra!(Map, MapDim, map_dimension, MapDim::Param);

impl Map {
    affine_preimage!(
        preimage_domain_multi_aff,
        try_preimage_domain_multi_aff,
        SpaceTuple::In,
        apply_affine_preimage
    );
    affine_preimage!(
        preimage_range_multi_aff,
        try_preimage_range_multi_aff,
        SpaceTuple::Out,
        apply_affine_preimage
    );

    operation!("Project onto the domain tuple.", domain, try_domain, Set);

    /// Project onto the domain tuple.
    ///
    /// # Errors
    ///
    /// Returns an error when interrupted.
    pub fn try_domain(mut self) -> IslResult<Set> {
        let ctx = self.ctx().clone();
        let tick = &mut || ctx.check_tick();
        tick()?;
        let space = self.space().clone().domain_raw();
        let count = layout_for_space(self.space(), 0).outputs;
        project_union(&mut self.core, SpaceDim::Out, 0, count, tick)?;
        reset_union_space(&mut self.core, space, tick)?;
        Ok(Set { core: self.core })
    }

    operation!("Project onto the range tuple.", range, try_range, Set);

    /// Project onto the range tuple.
    ///
    /// # Errors
    ///
    /// Returns an error when interrupted.
    pub fn try_range(mut self) -> IslResult<Set> {
        let ctx = self.ctx().clone();
        let tick = &mut || ctx.check_tick();
        tick()?;
        let space = self.space().clone().range_raw();
        let count = layout_for_space(self.space(), 0).inputs;
        project_union(&mut self.core, SpaceDim::In, 0, count, tick)?;
        reset_union_space(&mut self.core, space, tick)?;
        Ok(Set { core: self.core })
    }

    operation!("Project onto the parameter space.", params, try_params, Set);

    /// Project onto the parameter space.
    ///
    /// # Errors
    ///
    /// Returns an error when interrupted.
    pub fn try_params(mut self) -> IslResult<Set> {
        let ctx = self.ctx().clone();
        let tick = &mut || ctx.check_tick();
        tick()?;
        for dim in [SpaceDim::In, SpaceDim::Out] {
            let count = self.space().dim(dim).unwrap_or(0);
            project_union(&mut self.core, dim, 0, count, tick)?;
        }
        let space = self.space().clone().params();
        reset_union_space(&mut self.core, space, tick)?;
        Ok(Set { core: self.core })
    }

    operation!(
        "Map each wrapped pair to its domain coordinates.",
        domain_map,
        try_domain_map,
        Self
    );

    /// Map each wrapped pair to its domain coordinates.
    ///
    /// # Errors
    ///
    /// Returns an error when interrupted.
    pub fn try_domain_map(self) -> IslResult<Self> {
        self.try_tuple_map(false)
    }

    operation!(
        "Map each wrapped pair to its range coordinates.",
        range_map,
        try_range_map,
        Self
    );

    /// Map each wrapped pair to its range coordinates.
    ///
    /// # Errors
    ///
    /// Returns an error when interrupted.
    pub fn try_range_map(self) -> IslResult<Self> {
        self.try_tuple_map(true)
    }

    fn try_tuple_map(mut self, range: bool) -> IslResult<Self> {
        let space = self.map_space();
        for_each_part(&mut self.core, false, |part| {
            *part = BasicMap { core: part.clone() }.try_tuple_map(range)?.core;
            Ok(())
        })?;
        UnionCore::make_mut(&mut self.core).space = if range {
            space.range_map()
        } else {
            space.domain_map()
        }
        .into_space();
        Ok(self)
    }

    operation!("Replace each output by its floor quotient with the given integer.", floordiv_val, try_floordiv_val, Self, denominator: impl IntoVal);

    /// Replace each output by its floor quotient with the given integer.
    ///
    /// # Errors
    ///
    /// Returns an error for a noninteger denominator or when interrupted.
    ///
    /// # Panics
    ///
    /// Panics if the denominator belongs to a different context.
    pub fn try_floordiv_val(mut self, denominator: impl IntoVal) -> IslResult<Self> {
        let ctx = self.ctx().clone();
        let denominator = integer_value(denominator, &ctx)?;
        let tick = &mut || ctx.check_tick();
        tick()?;
        for_each_part(&mut self.core, false, |part| {
            *part = floordiv(part, &denominator, tick)?;
            Ok(())
        })?;
        clear_disjoint(&self.core, false);
        Ok(self)
    }
}

impl Set {
    affine_preimage!(
        preimage_multi_aff,
        try_preimage_multi_aff,
        SpaceTuple::Set,
        apply_affine_preimage
    );
    operation!(
        "Project onto the parameter space.",
        params,
        try_params,
        Self
    );

    /// Project onto the parameter space.
    ///
    /// # Errors
    ///
    /// Returns an error when interrupted.
    pub fn try_params(mut self) -> IslResult<Self> {
        if self.space().is_params() {
            return Ok(self);
        }
        let ctx = self.ctx().clone();
        let tick = &mut || ctx.check_tick();
        tick()?;
        let count = layout_for_space(self.space(), 0).outputs;
        project_union(&mut self.core, SpaceDim::Set, 0, count, tick)?;
        let space = self.space().clone().params();
        reset_union_space(&mut self.core, space, tick)?;
        Ok(self)
    }

    operation!("Bound each set dimension from below.", lower_bound_multi_val, try_lower_bound_multi_val, Self, bounds: impl std::borrow::Borrow<MultiVal>; bounds);

    /// Bound each set dimension from below.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible tuples, noninteger values, or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the bounds belong to a different context.
    pub fn try_lower_bound_multi_val(
        self,
        bounds: impl std::borrow::Borrow<MultiVal>,
    ) -> IslResult<Self> {
        let bounds = bounds.borrow().clone();
        self.ctx().assert_same(bounds.ctx());
        self.try_bound_multi(bounds, Bound::Lower)
    }

    operation!("Bound each set dimension from above.", upper_bound_multi_val, try_upper_bound_multi_val, Self, bounds: impl std::borrow::Borrow<MultiVal>; bounds);

    /// Bound each set dimension from above.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible tuples, noninteger values, or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the bounds belong to a different context.
    pub fn try_upper_bound_multi_val(
        self,
        bounds: impl std::borrow::Borrow<MultiVal>,
    ) -> IslResult<Self> {
        let bounds = bounds.borrow().clone();
        self.ctx().assert_same(bounds.ctx());
        self.try_bound_multi(bounds, Bound::Upper)
    }

    fn try_bound_multi(mut self, bounds: MultiVal, bound: Bound) -> IslResult<Self> {
        let (space, values) = bounds.into_values();
        if !self.space().has_equal_tuples(&space) {
            return Err(IslError::Invalid("set and bound tuples differ".into()));
        }
        for (position, value) in values.into_iter().enumerate() {
            let value = integer_value(value, self.ctx())?;
            self = self.apply_bound(SpaceDim::Set, position, &value, bound, false)?;
        }
        Ok(self)
    }
}

fn remove_shifted_constraints(
    mut core: Rc<RelationCore>,
    mut context: Rc<RelationCore>,
    tick: &mut Tick<'_>,
) -> IslResult<Rc<RelationCore>> {
    if core.space != context.space {
        return Err(IslError::Invalid(
            "context and relation spaces differ".into(),
        ));
    }
    if core.data.ineq.rows() == 0 || context.data.ineq.rows() == 0 {
        return Ok(core);
    }

    let data = RelationCore::make_mut(&mut context).data_mut();
    simplify::drop_constraints_involving_unknown_divs(data, tick)?;
    simplify::remove_unknown_divs(data, tick)?;
    simplify::order_divs(data, &mut *tick)?;
    simplify::align_divs(
        RelationCore::make_mut(&mut core).data_mut(),
        data,
        &mut *tick,
    )?;
    simplify::align_divs(data, &core.data, &mut *tick)?;
    let like = core.clone();
    RelationCore::underlying_set(&mut core);
    RelationCore::underlying_set(&mut context);
    simplify::drop_shifted_inequalities(
        RelationCore::make_mut(&mut core).data_mut(),
        &context.data,
        tick,
    )?;
    overlying(core, like, tick)
}

impl BasicSet {
    basic_pair!(
        "Drop inequalities implied by a parallel inequality in the context.",
        remove_shifted_constraints,
        try_remove_shifted_constraints,
        Self,
        remove_shifted_constraints
    );
}

impl BasicMap {
    basic_pair!(
        "Drop inequalities implied by a parallel inequality in the context.",
        remove_shifted_constraints,
        try_remove_shifted_constraints,
        Self,
        remove_shifted_constraints
    );
}

fn align_pair(left: &mut Rc<UnionCore>, right: &mut Rc<UnionCore>) -> IslResult<()> {
    align_union(left, &right.space)?;
    align_union(right, &left.space)
}

fn pair_parts(
    left: &UnionCore,
    right: &UnionCore,
    space: Space,
    disjoint: bool,
    check_empty: bool,
    mut combine: impl FnMut(
        &Rc<RelationCore>,
        &Rc<RelationCore>,
        &mut Tick<'_>,
    ) -> IslResult<Rc<RelationCore>>,
    tick: &mut Tick<'_>,
) -> IslResult<Rc<UnionCore>> {
    let mut result = UnionCore::empty(space);
    for a in &left.disjuncts {
        for b in &right.disjuncts {
            tick()?;
            let part = combine(a, b, tick)?;
            let empty = if check_empty {
                RelationCore::semantic_is_empty(&part, tick)?
            } else {
                part.is_explicit_empty()
            };
            if !empty {
                result.disjuncts.push(part);
            }
        }
    }
    result.flags.set(UnionMapFlags(if disjoint {
        UnionMapFlags::DISJOINT
    } else {
        0
    }));
    Ok(crate::cow::new(result))
}

fn intersect_union(
    mut left: Rc<UnionCore>,
    mut right: Rc<UnionCore>,
    params: bool,
    tick: &mut Tick<'_>,
) -> IslResult<Rc<UnionCore>> {
    tick()?;
    align_pair(&mut left, &mut right)?;
    if left.space == right.space {
        if left.disjuncts.is_empty() || right.plain_is_universe() {
            return Ok(left);
        }
        if right.disjuncts.is_empty() || left.plain_is_universe() {
            return Ok(right);
        }
        if let ([a], [b]) = (left.disjuncts.as_slice(), right.disjuncts.as_slice())
            && a.data.div.rows() + b.data.div.rows() == 0
        {
            let a_one = a.data.eq.rows() + a.data.ineq.rows() == 1;
            let b_one = b.data.eq.rows() + b.data.ineq.rows() == 1;
            if a_one || b_one {
                let (base, added) = if b_one { (&left, b) } else { (&right, a) };
                let mut result = (*base).clone();
                let core = UnionCore::make_mut(&mut result);
                let data = RelationCore::make_mut(&mut core.disjuncts[0]).data_mut();
                if added.data.eq.rows() != 0 {
                    insert_constraint(data, added.data.eq.row(0).to_vec(), true);
                } else {
                    insert_constraint(data, added.data.ineq.row(0).to_vec(), false);
                }
                finish(data, tick)?;
                if simplify::plain_is_empty(data) {
                    core.disjuncts.clear();
                }
                core.clear_normalized();
                return Ok(result);
            }
        }
        if Rc::ptr_eq(&left, &right) {
            return Ok(left);
        }
        normalize(&mut left, false, tick)?;
        normalize(&mut right, false, tick)?;
        if normalized_equal(&left, &right) {
            return Ok(left);
        }
    } else if !params || right.space.total_dim() != right.space.n_param() {
        return Err(IslError::Invalid("intersection spaces differ".into()));
    }
    pair_parts(
        &left,
        &right,
        left.space.clone(),
        left.is_disjoint() && right.is_disjoint(),
        true,
        |a, b, tick| intersect(a.clone(), b.clone(), None, tick),
        tick,
    )
}

macro_rules! union_intersections {
    ($ty:ty) => {
        impl $ty {
            operation!("Intersect two relations.", intersect, try_intersect, Self, other: impl std::borrow::Borrow<Self>; other);

            /// Intersect two relations.
            ///
            /// # Errors
            ///
            /// Returns an error for incompatible spaces or interruption.
            ///
            /// # Panics
            ///
            /// Panics if the contexts differ.
            pub fn try_intersect(self, other: impl std::borrow::Borrow<Self>) -> IslResult<Self> {
            let other = other.borrow().clone();
                self.ctx().assert_same(other.ctx());
                let ctx = self.ctx().clone();
                intersect_union(self.core, other.core, false, &mut || ctx.check_tick()).map(Self::from_core)
            }

            operation!("Intersect with a parameter domain.", intersect_params, try_intersect_params, Self, params: impl std::borrow::Borrow<Set>; params);

            /// Intersect with a parameter domain.
            ///
            /// # Errors
            ///
            /// Returns an error for incompatible spaces or interruption.
            ///
            /// # Panics
            ///
            /// Panics if the contexts differ.
            pub fn try_intersect_params(self, params: impl std::borrow::Borrow<Set>) -> IslResult<Self> {
            let params = params.borrow().clone();
                self.ctx().assert_same(params.ctx());
                let ctx = self.ctx().clone();
                intersect_union(self.core, params.core, true, &mut || ctx.check_tick()).map(Self::from_core)
            }

            operation!("Add outputs over the common domain.", sum, try_sum, Self, other: impl std::borrow::Borrow<Self>; other);

            /// Add outputs over the common domain.
            ///
            /// # Errors
            ///
            /// Returns an error for different spaces or interruption.
            ///
            /// # Panics
            ///
            /// Panics if the contexts differ.
            pub fn try_sum(self, other:impl std::borrow::Borrow<Self>) -> IslResult<Self> {
            let other = other.borrow().clone();
                self.ctx().assert_same(other.ctx());
                let tick = &mut || self.ctx().check_tick();
                tick()?;
                if self.space() != other.space() {
                    return Err(IslError::Invalid("sum requires equal spaces".into()));
                }
                pair_parts(&self.core, &other.core, self.space().clone(), false, true,
                    |a, b, tick| sum(a, b, tick), tick).map(Self::from_core)
            }
        }
    };
}
union_intersections!(Set);
union_intersections!(Map);

fn intersect_side(mut map: Map, mut set: Set, side: SpaceTuple) -> IslResult<Map> {
    map.ctx().assert_same(set.ctx());
    let ctx = map.ctx().clone();
    let tick = &mut || ctx.check_tick();
    tick()?;
    align_pair(&mut map.core, &mut set.core)?;
    if !map
        .space()
        .tuple_is_equal(side, set.space(), SpaceTuple::Set)
    {
        return Err(IslError::Invalid("incompatible intersection tuple".into()));
    }
    let mut space = map.space().clone();
    if side == SpaceTuple::In {
        for i in 0..space.dim(SpaceDim::In).expect("map input") {
            if space.dim_id(SpaceDim::In, i).is_none()
                && let Some(id) = set.space().dim_id(SpaceDim::Set, i)
            {
                space = space.set_dim_id(SpaceDim::In, i, id.clone());
            }
        }
    }
    if set.plain_is_universe() {
        reset_union_space(&mut map.core, space, tick)?;
        return Ok(map);
    }
    pair_parts(
        &map.core,
        &set.core,
        space.clone(),
        map.is_disjoint() && set.is_disjoint(),
        false,
        |a, b, tick| {
            let mut part = intersect(a.clone(), b.clone(), Some(side), tick)?;
            RelationCore::replace_space(&mut part, space.clone());
            simplify::mark_final(&part.data);
            Ok(part)
        },
        tick,
    )
    .map(Map::from_core)
}

macro_rules! map_side_intersection {
    ($name:ident, $fallible:ident, $side:expr) => {
        operation!("Intersect a map tuple with a set.", $name, $fallible, Self, set: impl std::borrow::Borrow<Set>; set);

        /// Intersect a map tuple with a set.
        ///
        /// # Errors
        ///
        /// Returns an error for incompatible spaces or interruption.
        ///
        /// # Panics
        ///
        /// Panics if the contexts differ.
        pub fn $fallible(self, set: impl std::borrow::Borrow<Set>) -> IslResult<Self> {
            let set = set.borrow().clone();
            self.ctx().assert_same(set.ctx());
            intersect_side(self, set, $side)
        }
    };
}

fn apply_union(
    left: &UnionCore,
    right: &UnionCore,
    tick: &mut Tick<'_>,
) -> IslResult<Rc<UnionCore>> {
    if !left
        .space
        .tuple_is_equal(SpaceTuple::Out, &right.space, SpaceTuple::In)
    {
        return Err(IslError::Invalid("composition spaces differ".into()));
    }
    let space = left.space.join_raw(&right.space);
    let mut result = pair_parts(
        left,
        right,
        space,
        false,
        false,
        |a, b, tick| apply_range(a, b, tick),
        tick,
    )?;
    if result.disjuncts.len() <= 1 {
        UnionCore::make_mut(&mut result)
            .flags
            .set(UnionMapFlags(UnionMapFlags::DISJOINT));
    }
    Ok(result)
}

fn reverse_union(core: &mut Rc<UnionCore>, tick: &mut Tick<'_>) -> IslResult<()> {
    let core = UnionCore::make_mut(core);
    for part in &mut core.disjuncts {
        reverse_basic(part, tick)?;
    }
    core.space = core.space.clone().reverse();
    core.clear_normalized();
    Ok(())
}

impl Map {
    // Match the C flow sort's normalized constraint hash for sources
    // without a textual order. Coefficients use little-endian 64-bit limbs.
    pub(crate) fn try_flow_order_hash(&self) -> IslResult<u32> {
        const INITIAL: u32 = 2_166_136_261;

        fn byte(hash: u32, byte: u8) -> u32 {
            hash.wrapping_mul(16_777_619) ^ u32::from(byte)
        }

        fn combine(hash: u32, other: u32) -> u32 {
            other.to_le_bytes().into_iter().fold(hash, byte)
        }

        fn row_hash(row: &[Int], ctx: &Context) -> IslResult<u32> {
            let mut hash = INITIAL;
            for (column, coefficient) in row.iter().enumerate() {
                ctx.check_tick()?;
                if coefficient.is_zero() {
                    continue;
                }
                hash = byte(hash, column.to_le_bytes()[0]);
                if coefficient < &Int::zero() {
                    hash = byte(hash, u8::MAX);
                }
                let mut magnitude = coefficient.abs_le_bytes();
                magnitude.resize(magnitude.len().next_multiple_of(8), 0);
                for value in magnitude {
                    ctx.check_tick()?;
                    hash = byte(hash, value);
                }
            }
            Ok(hash)
        }

        let map = self.clone().try_normalize()?;
        let ctx = self.ctx();
        let mut hash = INITIAL;
        for part in &map.core.disjuncts {
            ctx.check_tick()?;
            let data = part.data();
            let mut basic = INITIAL;
            for (is_division, rows) in [(false, &data.eq), (false, &data.ineq), (true, &data.div)] {
                ctx.check_tick()?;
                basic = byte(basic, rows.rows().to_le_bytes()[0]);
                for i in 0..rows.rows() {
                    ctx.check_tick()?;
                    let row = rows.row(i);
                    if is_division {
                        if row[0].is_zero() {
                            continue;
                        }
                        basic = byte(basic, i.to_le_bytes()[0]);
                    }
                    basic = combine(basic, row_hash(row, ctx)?);
                }
            }
            hash = combine(hash, basic);
        }
        Ok(hash)
    }

    pub(crate) fn try_reset_space(mut self, space: Space) -> IslResult<Self> {
        let ctx = self.ctx().clone();
        ctx.check_tick()?;
        reset_union_space(&mut self.core, space, &mut || ctx.check_tick())?;
        Ok(self)
    }

    pub(super) fn try_from_range(set: Set) -> IslResult<Self> {
        let space = set.space().clone().into_range_map_raw();
        set.into_map().try_reset_space(space)
    }

    pub(crate) fn try_reverse_for_predicate(mut self) -> IslResult<Self> {
        let ctx = self.ctx().clone();
        ctx.check_tick()?;
        reverse_union(&mut self.core, &mut || ctx.check_tick())?;
        Ok(self)
    }

    map_side_intersection!(intersect_domain, try_intersect_domain, SpaceTuple::In);
    map_side_intersection!(intersect_range, try_intersect_range, SpaceTuple::Out);

    operation!("Compose with a map on the range.", apply_range, try_apply_range, Self, other: impl std::borrow::Borrow<Self>; other);

    /// Compose with a map on the range.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible spaces or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the contexts differ.
    pub fn try_apply_range(mut self, other: impl std::borrow::Borrow<Self>) -> IslResult<Self> {
        let mut other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        let ctx = self.ctx().clone();
        let tick = &mut || ctx.check_tick();
        tick()?;
        align_pair(&mut self.core, &mut other.core)?;
        apply_union(&self.core, &other.core, tick).map(Self::from_core)
    }

    operation!("Apply a map to the domain.", apply_domain, try_apply_domain, Self, other: impl std::borrow::Borrow<Self>; other);

    /// Apply a map to the domain.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible spaces or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the contexts differ.
    pub fn try_apply_domain(mut self, other: impl std::borrow::Borrow<Self>) -> IslResult<Self> {
        let mut other = other.borrow().clone();
        self.ctx().assert_same(other.ctx());
        let ctx = self.ctx().clone();
        let tick = &mut || ctx.check_tick();
        tick()?;
        align_pair(&mut self.core, &mut other.core)?;
        reverse_union(&mut self.core, tick)?;
        self.core = apply_union(&self.core, &other.core, tick)?;
        reverse_union(&mut self.core, tick)?;
        Ok(self)
    }

    /// Combine a domain and range with independent coordinates.
    ///
    /// # Panics
    ///
    /// Panics for incompatible inputs or interruption.
    #[must_use]
    #[track_caller]
    pub fn from_domain_and_range(
        domain: impl std::borrow::Borrow<Set>,
        range: impl std::borrow::Borrow<Set>,
    ) -> Self {
        let domain = domain.borrow().clone();
        let range = range.borrow().clone();
        domain.ctx().assert_same(range.ctx());
        Self::try_from_domain_and_range(domain, range).expect("domain and range composition failed")
    }

    /// Combine a domain and range with independent coordinates.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible inputs or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the contexts differ.
    pub fn try_from_domain_and_range(
        domain: impl std::borrow::Borrow<Set>,
        range: impl std::borrow::Borrow<Set>,
    ) -> IslResult<Self> {
        let domain = domain.borrow().clone();
        let range = range.borrow().clone();
        domain.ctx().assert_same(range.ctx());
        domain.ctx().check_tick()?;
        if !domain.space().is_proper_set() || !range.space().is_proper_set() {
            return Err(IslError::Invalid("expected proper set spaces".into()));
        }
        Self::try_from_range(domain)?
            .try_reverse_for_predicate()?
            .try_apply_range(Self::try_from_range(range)?)
    }
}

impl Set {
    operation!("Apply a map to this set.", apply, try_apply, Self, map: impl std::borrow::Borrow<Map>; map);

    /// Apply a map to this set.
    ///
    /// # Errors
    ///
    /// Returns an error for incompatible spaces or interruption.
    ///
    /// # Panics
    ///
    /// Panics if the contexts differ.
    pub fn try_apply(self, map: impl std::borrow::Borrow<Map>) -> IslResult<Self> {
        let map = map.borrow().clone();
        self.ctx().assert_same(map.ctx());
        map.try_intersect_domain(self)?.try_range()
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ProductKind {
    Both,
    Domain,
    Range,
}

impl ProductKind {
    fn space(self, left: &Space, right: &Space) -> IslResult<Space> {
        if !left.has_equal_params(right) {
            return Err(IslError::Invalid(
                "product requires equal parameters".into(),
            ));
        }
        if left.is_proper_set() && right.is_proper_set() && self == Self::Range {
            let left = left.clone().try_into_set().expect("set space");
            let right = right.clone().try_into_set().expect("set space");
            return Ok(left.product(right).into_space());
        }
        if !left.is_map() || !right.is_map() {
            return Err(IslError::Invalid(
                "product requires proper tuple spaces".into(),
            ));
        }
        let left_map = left.clone().try_into_map().expect("map space");
        let right_map = right.clone().try_into_map().expect("map space");
        Ok(match self {
            Self::Both => left_map.product(right_map),
            Self::Domain if left.tuple_is_equal(SpaceTuple::Out, right, SpaceTuple::Out) => {
                left_map.domain_product(right_map)
            }
            Self::Range if left.tuple_is_equal(SpaceTuple::In, right, SpaceTuple::In) => {
                left_map.range_product(right_map)
            }
            _ => {
                return Err(IslError::Invalid(
                    "product requires compatible shared tuples".into(),
                ));
            }
        }
        .into_space())
    }
}

fn basic_product(
    left: &RelationCore,
    right: &RelationCore,
    space: Space,
    kind: ProductKind,
    tick: &mut Tick<'_>,
) -> IslResult<Rc<RelationCore>> {
    let l = left.data.layout();
    let r = right.data.layout();
    let visible = space.total_dim();
    let inputs = space.dim(SpaceDim::In).unwrap_or(0);
    let output = l.parameters + inputs;
    let right_input = l.parameters
        + if kind == ProductKind::Range {
            0
        } else {
            l.inputs
        };
    let right_output = output
        + if kind == ProductKind::Domain {
            0
        } else {
            l.outputs
        };
    let mut result = fresh(space, l.locals + r.locals);
    if kind == ProductKind::Range && left.is_rational() && right.is_rational() {
        result.data.set_flags(F::RATIONAL);
    }
    let left_map: Vec<_> = (0..l.parameters + l.inputs)
        .chain(output..output + l.outputs)
        .chain(visible..visible + l.locals)
        .collect();
    let right_map: Vec<_> = (0..r.parameters)
        .chain(right_input..right_input + r.inputs)
        .chain(right_output..right_output + r.outputs)
        .chain(visible + l.locals..visible + l.locals + r.locals)
        .collect();
    append_constraints(&mut result.data, &left.data, &left_map, 0, tick)?;
    append_constraints(&mut result.data, &right.data, &right_map, l.locals, tick)?;
    finish(&mut result.data, tick)?;
    Ok(crate::cow::new(result))
}

macro_rules! product_method {
    (basic, $name:ident, $fallible:ident, $kind:ident) => {
        basic_pair!("Compute a Cartesian product over the specified tuples.", $name, $fallible, Self,
            |a: Rc<RelationCore>, b: Rc<RelationCore>, tick: &mut Tick<'_>| {
                let kind = ProductKind::$kind;
                basic_product(&a, &b, kind.space(&a.space, &b.space)?, kind, tick)
            }
        );
    };
    (union, $name:ident, $fallible:ident, $kind:ident) => {
        operation!("Compute a Cartesian product over the specified tuples.", $name, $fallible, Self, other: impl std::borrow::Borrow<Self>; other);

        /// Compute a Cartesian product over the specified tuples.
        ///
        /// # Errors
        ///
        /// Returns an error if tuples are incompatible or the context is interrupted.
        ///
        /// # Panics
        ///
        /// Panics if the contexts differ.
        pub fn $fallible(mut self, other: impl std::borrow::Borrow<Self>) -> IslResult<Self> {
            let mut other = other.borrow().clone();
            self.ctx().assert_same(other.ctx());
            let ctx = self.ctx().clone();
            let tick = &mut || ctx.check_tick();
            tick()?;
            align_pair(&mut self.core, &mut other.core)?;
            let kind = ProductKind::$kind;
            let space = kind.space(self.space(), other.space())?;
            self.core = pair_parts(&self.core, &other.core, space.clone(), self.is_disjoint() && other.is_disjoint(), true,
                |left, right, tick| basic_product(left, right, space.clone(), kind, tick), tick)?;
            if kind == ProductKind::Both { Ok(self) } else { self.try_remove_obvious_duplicates() }
        }
    };
}

macro_rules! flat_product_method {
    ($name:ident, $fallible:ident, $product:ident, $flatten:ident) => {
        operation!("Compute a Cartesian product and flatten its product tuples.", $name, $fallible, Self, other: impl std::borrow::Borrow<Self>; other);

        /// Compute a Cartesian product and flatten its product tuples.
        ///
        /// # Errors
        ///
        /// Returns an error if tuples are incompatible or the context is interrupted.
        ///
        /// # Panics
        ///
        /// Panics if the contexts differ.
        pub fn $fallible(self, other: impl std::borrow::Borrow<Self>) -> IslResult<Self> {
            let other = other.borrow().clone();
            self.ctx().assert_same(other.ctx());
            self.$product(other)?.$flatten()
        }
    };
}

fn flatten_space(space: &Space, side: Option<SpaceTuple>) -> Space {
    if space.is_map() {
        let mut map = space.clone().try_into_map().expect("map space");
        if side != Some(SpaceTuple::Out) {
            map = map.flatten_domain();
        }
        if side != Some(SpaceTuple::In) {
            map = map.flatten_range();
        }
        map.into_space()
    } else {
        space
            .clone()
            .try_into_set()
            .expect("set space")
            .flatten()
            .into_space()
    }
}

macro_rules! flatten_method {
    ($class:ident, $name:ident, $fallible:ident, $side:expr) => {
        operation!("Remove nested tuple structure.", $name, $fallible, Self);

        /// Remove nested tuple structure.
        ///
        /// # Errors
        ///
        /// Returns an error if the context interrupts the operation.
        pub fn $fallible(mut self) -> IslResult<Self> {
            let ctx = self.ctx().clone();
            ctx.check_tick()?;
            let space = flatten_space(self.space(), $side);
            flatten_method!(@reset $class, self, space, ctx);
            Ok(self)
        }
    };
    (@reset basic, $self:ident, $space:ident, $ctx:ident) => {
        RelationCore::replace_space(&mut $self.core, $space);
        simplify::mark_final(&$self.core.data);
    };
    (@reset union, $self:ident, $space:ident, $ctx:ident) => {
        reset_union_space(&mut $self.core, $space, &mut || $ctx.check_tick())?;
    };
}

macro_rules! map_product_methods {
    ($class:ident) => {
        product_method!($class, product, try_product, Both);
        product_method!($class, domain_product, try_domain_product, Domain);
        product_method!($class, range_product, try_range_product, Range);
        flat_product_method!(flat_product, try_flat_product, try_product, try_flatten);
        flat_product_method!(
            flat_domain_product,
            try_flat_domain_product,
            try_domain_product,
            try_flatten_domain
        );
        flat_product_method!(
            flat_range_product,
            try_flat_range_product,
            try_range_product,
            try_flatten_range
        );
        flatten_method!($class, flatten, try_flatten, None);
        flatten_method!(
            $class,
            flatten_domain,
            try_flatten_domain,
            Some(SpaceTuple::In)
        );
        flatten_method!(
            $class,
            flatten_range,
            try_flatten_range,
            Some(SpaceTuple::Out)
        );
    };
}

impl BasicMap {
    map_product_methods!(basic);
}
impl Map {
    map_product_methods!(union);
}
impl BasicSet {
    product_method!(basic, product, try_product, Range);
    flat_product_method!(flat_product, try_flat_product, try_product, try_flatten);
    flatten_method!(basic, flatten, try_flatten, None);
}
impl Set {
    product_method!(union, product, try_product, Range);
    flat_product_method!(flat_product, try_flat_product, try_product, try_flatten);
    flatten_method!(union, flatten, try_flatten, None);
}

fn factor_space(space: &Space, side: Option<SpaceTuple>, keep_range: bool) -> IslResult<Space> {
    let invalid = || IslError::Invalid("factor requires a wrapped tuple".into());
    if space.is_map() {
        let mut map = space.clone().try_into_map().expect("map space");
        if side != Some(SpaceTuple::Out) {
            if !map.domain_is_wrapping() {
                return Err(invalid());
            }
            map = if keep_range {
                map.domain_factor_range()
            } else {
                map.domain_factor_domain()
            };
        }
        if side != Some(SpaceTuple::In) {
            if !map.range_is_wrapping() {
                return Err(invalid());
            }
            map = if keep_range {
                map.range_factor_range()
            } else {
                map.range_factor_domain()
            };
        }
        Ok(map.into_space())
    } else {
        let set = space.clone().try_into_set().expect("set space");
        if !set.is_wrapping() {
            return Err(invalid());
        }
        Ok(if keep_range {
            set.factor_range()
        } else {
            set.factor_domain()
        }
        .into_space())
    }
}

fn factor_ranges(
    old: &Space,
    new: &Space,
    side: Option<SpaceTuple>,
    keep_range: bool,
) -> impl Iterator<Item = (SpaceDim, usize, usize)> {
    let dims = if old.is_map() {
        match side {
            Some(SpaceTuple::In) => &[SpaceDim::In][..],
            Some(SpaceTuple::Out) => &[SpaceDim::Out][..],
            _ => &[SpaceDim::In, SpaceDim::Out][..],
        }
    } else {
        &[SpaceDim::Set][..]
    };
    dims.iter().map(move |&dim| {
        let keep = new.dim(dim).expect("factor dimensions");
        let remove = old.dim(dim).expect("product dimensions") - keep;
        (dim, if keep_range { 0 } else { keep }, remove)
    })
}

macro_rules! factor_method {
    ($class:ident, $name:ident, $fallible:ident, $side:expr, $range:literal) => {
        operation!("Project onto a factor of a wrapped tuple.", $name, $fallible, Self);

        /// Project onto a factor of a wrapped tuple.
        ///
        /// # Errors
        ///
        /// Returns an error for unwrapped tuples or an interrupted computation.
        pub fn $fallible(mut self) -> IslResult<Self> {
            let ctx = self.ctx().clone();
            let tick = &mut || ctx.check_tick();
            tick()?;
            let space = factor_space(self.space(), $side, $range)?;
            let ranges: Vec<_> = factor_ranges(self.space(), &space, $side, $range).collect();
            for (dim, first, count) in ranges {
                factor_method!(@project $class, self, dim, first, count, tick);
            }
            factor_method!(@reset $class, self, space, tick);
            Ok(self)
        }
    };
    (@project basic, $self:ident, $dim:ident, $first:ident, $count:ident, $tick:ident) => {
        project(&mut $self.core, $dim, $first, $count, $tick)?;
    };
    (@project union, $self:ident, $dim:ident, $first:ident, $count:ident, $tick:ident) => {
        project_union(&mut $self.core, $dim, $first, $count, $tick)?;
    };
    (@reset basic, $self:ident, $space:ident, $tick:ident) => {
        RelationCore::replace_space(&mut $self.core, $space);
        simplify::mark_final(&$self.core.data);
    };
    (@reset union, $self:ident, $space:ident, $tick:ident) => {
        reset_union_space(&mut $self.core, $space, $tick)?;
    };
}

macro_rules! map_factor_methods {
    ($class:ident) => {
        factor_method!($class, factor_domain, try_factor_domain, None, false);
        factor_method!($class, factor_range, try_factor_range, None, true);
        factor_method!(
            $class,
            domain_factor_domain,
            try_domain_factor_domain,
            Some(SpaceTuple::In),
            false
        );
        factor_method!(
            $class,
            domain_factor_range,
            try_domain_factor_range,
            Some(SpaceTuple::In),
            true
        );
        factor_method!(
            $class,
            range_factor_domain,
            try_range_factor_domain,
            Some(SpaceTuple::Out),
            false
        );
        factor_method!(
            $class,
            range_factor_range,
            try_range_factor_range,
            Some(SpaceTuple::Out),
            true
        );
    };
}
impl BasicMap {
    map_factor_methods!(basic);
}
impl Map {
    map_factor_methods!(union);
}
impl Set {
    factor_method!(union, factor_domain, try_factor_domain, None, false);
    factor_method!(union, factor_range, try_factor_range, None, true);
}

fn copy_tuple_id(space: Space, target: SpaceTuple, model: &Space, source: SpaceTuple) -> Space {
    if let Some(id) = model.tuple_id(source) {
        space.set_tuple_id(target, id.clone())
    } else {
        space
    }
}

fn intersect_map_factor(
    mut map: Map,
    mut factor: Map,
    side: SpaceTuple,
    keep_range: bool,
) -> IslResult<Map> {
    let ctx = map.ctx().clone();
    let tick = &mut || ctx.check_tick();
    tick()?;
    align_pair(&mut map.core, &mut factor.core)?;
    let other_space = factor_space(map.space(), Some(side), !keep_range)?
        .try_into_map()
        .expect("factor space");
    let other = Map::universe(other_space);
    let (left, right) = if keep_range {
        (other, factor)
    } else {
        (factor, other)
    };
    let mut product = if side == SpaceTuple::In {
        left.try_domain_product(right)?
    } else {
        left.try_range_product(right)?
    };
    let space = copy_tuple_id(product.space().clone(), side, map.space(), side);
    reset_union_space(&mut product.core, space, tick)?;
    map.try_intersect(product)
}

fn intersect_wrapped_domain(mut map: Map, mut domain: Set, side: SpaceTuple) -> IslResult<Map> {
    let ctx = map.ctx().clone();
    let tick = &mut || ctx.check_tick();
    tick()?;
    align_pair(&mut map.core, &mut domain.core)?;
    let nested = map
        .space()
        .nested(side)
        .ok_or_else(|| IslError::Invalid("intersection requires a wrapped tuple".into()))?;
    let other = Set::universe(
        nested
            .clone()
            .range_raw()
            .try_into_set()
            .expect("wrapped range"),
    );
    let mut product = domain.try_product(other)?;
    let space = copy_tuple_id(product.space().clone(), SpaceTuple::Set, map.space(), side);
    reset_union_space(&mut product.core, space, tick)?;
    intersect_side(map, product, side)
}

fn intersect_set_factor(mut set: Set, mut factor: Set, keep_range: bool) -> IslResult<Set> {
    let ctx = set.ctx().clone();
    let tick = &mut || ctx.check_tick();
    tick()?;
    align_pair(&mut set.core, &mut factor.core)?;
    let other_space = factor_space(set.space(), None, !keep_range)?
        .try_into_set()
        .expect("factor space");
    let other = Set::universe(other_space);
    let mut product = if keep_range {
        other.try_product(factor)?
    } else {
        factor.try_product(other)?
    };
    let space = copy_tuple_id(
        product.space().clone(),
        SpaceTuple::Set,
        set.space(),
        SpaceTuple::Set,
    );
    reset_union_space(&mut product.core, space, tick)?;
    set.try_intersect(product)
}

macro_rules! factor_intersection {
    ($name:ident, $fallible:ident, $other:ty, $apply:ident $(, $arg:expr)*) => {
        operation!("Intersect a factor of a wrapped tuple.", $name, $fallible, Self, factor: impl std::borrow::Borrow<$other>; factor);

        /// Intersect a factor of a wrapped tuple.
        ///
        /// # Errors
        ///
        /// Returns an error for incompatible spaces or interruption.
        ///
        /// # Panics
        ///
        /// Panics if the contexts differ.
        pub fn $fallible(self, factor: impl std::borrow::Borrow<$other>) -> IslResult<Self> {
            let factor = factor.borrow().clone();
            self.ctx().assert_same(factor.ctx());
            $apply(self, factor $(, $arg)*)
        }
    };
}
impl Map {
    factor_intersection!(
        intersect_domain_factor_domain,
        try_intersect_domain_factor_domain,
        Self,
        intersect_map_factor,
        SpaceTuple::In,
        false
    );
    factor_intersection!(
        intersect_domain_factor_range,
        try_intersect_domain_factor_range,
        Self,
        intersect_map_factor,
        SpaceTuple::In,
        true
    );
    factor_intersection!(
        intersect_range_factor_domain,
        try_intersect_range_factor_domain,
        Self,
        intersect_map_factor,
        SpaceTuple::Out,
        false
    );
    factor_intersection!(
        intersect_range_factor_range,
        try_intersect_range_factor_range,
        Self,
        intersect_map_factor,
        SpaceTuple::Out,
        true
    );
    factor_intersection!(
        intersect_domain_wrapped_domain,
        try_intersect_domain_wrapped_domain,
        Set,
        intersect_wrapped_domain,
        SpaceTuple::In
    );
    factor_intersection!(
        intersect_range_wrapped_domain,
        try_intersect_range_wrapped_domain,
        Set,
        intersect_wrapped_domain,
        SpaceTuple::Out
    );
}
impl Set {
    factor_intersection!(
        intersect_factor_domain,
        try_intersect_factor_domain,
        Self,
        intersect_set_factor,
        false
    );
    factor_intersection!(
        intersect_factor_range,
        try_intersect_factor_range,
        Self,
        intersect_set_factor,
        true
    );
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CoordinateConstraint {
    Equate,
    Oppose,
    Greater,
}

fn coordinate_constraint(
    space: Space,
    a: (SpaceDim, usize),
    b: (SpaceDim, usize),
    kind: CoordinateConstraint,
) -> IslResult<Rc<RelationCore>> {
    dim_range(&space, a.0, a.1, 1)?;
    dim_range(&space, b.0, b.1, 1)?;
    let mut relation = fresh(space, 0);
    let layout = relation.data.layout();
    let ai = relation_column(layout, a.0, a.1);
    let bi = relation_column(layout, b.0, b.1);
    if ai == bi && kind == CoordinateConstraint::Equate {
        return Ok(crate::cow::new(relation));
    }
    if ai == bi && kind == CoordinateConstraint::Greater {
        simplify::set_to_empty(&mut relation.data);
        return Ok(crate::cow::new(relation));
    }
    let mut row = vec![Int::zero(); relation.data.eq.columns()];
    match kind {
        CoordinateConstraint::Equate => {
            row[ai] = Int::from(-1);
            row[bi] = Int::one();
        }
        CoordinateConstraint::Oppose => {
            row[ai] = Int::one();
            row[bi] = Int::one();
        }
        CoordinateConstraint::Greater => {
            row[0] = Int::from(-1);
            row[ai] = Int::one();
            row[bi] = Int::from(-1);
        }
    }
    insert_constraint(
        &mut relation.data,
        row,
        kind != CoordinateConstraint::Greater,
    );
    simplify::mark_final(&relation.data);
    Ok(crate::cow::new(relation))
}

macro_rules! coordinate_method {
    ($class:ident, $name:ident, $fallible:ident, $dim:ty, $convert:ident, $kind:ident, $swap:literal) => {
        operation!("Add a constraint relating two coordinates.", $name, $fallible, Self,
            first: $dim, a: usize, second: $dim, b: usize);

        /// Add a constraint relating two coordinates.
        ///
        /// # Errors
        ///
        /// Returns an error for invalid coordinates or interruption.
        pub fn $fallible(self, first: $dim, a: usize, second: $dim, b: usize) -> IslResult<Self> {
            let ctx = self.ctx().clone();
            let tick = &mut || ctx.check_tick();
            tick()?;
            let (a, b) = (($convert(first), a), ($convert(second), b));
            let (a, b) = if $swap { (b, a) } else { (a, b) };
            let constraint = coordinate_constraint(self.space().clone(), a, b, CoordinateConstraint::$kind)?;
            coordinate_method!(@apply $class, self, constraint, tick)
        }
    };
    (@apply basic, $self:ident, $constraint:ident, $tick:ident) => {
        intersect($self.core, $constraint, None, $tick).map(Self::from_core)
    };
    (@apply union, $self:ident, $constraint:ident, $tick:ident) => {{
        let space = $self.space().clone();
        let constraint = if $constraint.is_explicit_empty() { UnionCore::empty(space) } else { UnionCore::singleton(space, $constraint) };
        intersect_union($self.core, crate::cow::new(constraint), false, $tick).map(Self::from_core)
    }};
}
impl BasicSet {
    coordinate_method!(
        basic,
        oppose,
        try_oppose,
        SetDim,
        set_dimension,
        Oppose,
        false
    );
}
impl BasicMap {
    coordinate_method!(
        basic,
        oppose,
        try_oppose,
        MapDim,
        map_dimension,
        Oppose,
        false
    );
}

macro_rules! union_coordinates {
    ($dim:ty, $convert:ident) => {
        coordinate_method!(union, equate, try_equate, $dim, $convert, Equate, false);
        coordinate_method!(union, oppose, try_oppose, $dim, $convert, Oppose, false);
        coordinate_method!(
            union,
            order_gt,
            try_order_gt,
            $dim,
            $convert,
            Greater,
            false
        );
        coordinate_method!(union, order_lt, try_order_lt, $dim, $convert, Greater, true);
    };
}
impl Set {
    union_coordinates!(SetDim, set_dimension);
}
impl Map {
    union_coordinates!(MapDim, map_dimension);
}

impl Set {
    operation!("Map each point to a range of its coordinates.", project_onto_map, try_project_onto_map, Map,
        dim: SetDim, first: usize, count: usize);

    /// Map each point to a range of its coordinates.
    ///
    /// # Errors
    ///
    /// Returns an error for invalid dimensions or interruption.
    pub fn try_project_onto_map(self, dim: SetDim, first: usize, count: usize) -> IslResult<Map> {
        self.ctx().check_tick()?;
        if dim != SetDim::Set || !self.space().is_proper_set() {
            return Err(IslError::Invalid("expected set dimensions".into()));
        }
        dim_range(self.space(), SpaceDim::Set, first, count)?;
        let mut map = Map::from_domain(self).add_range_dims(count);
        for i in 0..count {
            map = map.try_equate(MapDim::In, first + i, MapDim::Out, i)?;
        }
        Ok(map)
    }

    operation!(
        "Map each point to the same coordinates in a flat space.",
        flatten_map,
        try_flatten_map,
        Map
    );

    /// Map each point to the same coordinates in a flat space.
    ///
    /// # Errors
    ///
    /// Returns an error for a parameter domain or interruption.
    pub fn try_flatten_map(self) -> IslResult<Map> {
        let ctx = self.ctx();
        ctx.check_tick()?;
        if !self.space().is_proper_set() {
            return Err(IslError::Invalid("expected proper set space".into()));
        }
        let domain = self
            .space()
            .clone()
            .try_into_set()
            .map_err(|_| IslError::Invalid("expected set space".into()))?;
        let space = MapSpace::from_domain_and_range(domain.clone(), domain.flatten());
        let mut identity = fresh(space.into_space(), 0);
        let layout = identity.data.layout();
        for i in 0..layout.inputs {
            ctx.check_tick()?;
            let mut row = vec![Int::zero(); identity.data.eq.columns()];
            row[1 + layout.parameters + i] = Int::from(-1);
            row[1 + layout.parameters + layout.inputs + i] = Int::one();
            identity.data.eq.push(row);
        }
        simplify::mark_final(&identity.data);
        Map::from_basic_map(BasicMap::from_core(crate::cow::new(identity)))
            .try_intersect_domain(self)
    }
}

fn lex_first(space: MapSpace, n: usize, greater: bool, equal: bool) -> IslResult<Map> {
    let space = space.into_space();
    let ctx = space.ctx();
    let tick = &mut || ctx.check_tick();
    tick()?;
    let inputs = space.dim(SpaceDim::In).expect("map space");
    let outputs = space.dim(SpaceDim::Out).expect("map space");
    if n > inputs.min(outputs) {
        return Err(IslError::Invalid(
            "lexicographic prefix out of range".into(),
        ));
    }
    let mut result = UnionCore::empty(space.clone());
    let first = 1 + space.n_param();
    if n == 0 && equal {
        result
            .disjuncts
            .push(crate::cow::new(RelationCore::universe(LocalSpace::from(
                space.clone(),
            ))));
    }
    for i in 0..n {
        tick()?;
        let mut part = fresh(space.clone(), 0);
        let width = part.data.eq.columns();
        for j in 0..i {
            let mut row = vec![Int::zero(); width];
            row[first + j] = Int::from(-1);
            row[first + inputs + j] = Int::one();
            part.data.eq.push(row);
        }
        let mut row = vec![Int::zero(); width];
        row[0] = Int::from(if equal && i + 1 == n { 0 } else { -1 });
        row[first + i] = Int::from(if greater { 1 } else { -1 });
        row[first + inputs + i] = -&row[first + i];
        part.data.ineq.push(row);
        simplify::mark_final(&part.data);
        result.disjuncts.push(crate::cow::new(part));
    }
    result.flags.set(UnionMapFlags(UnionMapFlags::DISJOINT));
    Ok(Map::from_core(crate::cow::new(result)))
}

macro_rules! lex_constructor {
    ($name:ident, $fallible:ident, $prefix:ident, $try_prefix:ident, $greater:literal, $equal:literal) => {
        /// Construct a lexicographic comparison on a set tuple.
        ///
        /// # Panics
        ///
        /// Panics if construction fails or is interrupted.
        #[must_use]
        #[track_caller]
        pub fn $name(space: impl std::borrow::Borrow<SetSpace>) -> Self {
            let space = space.borrow().clone();
            Self::$fallible(space).expect("lexicographic comparison failed")
        }

        /// Construct a lexicographic comparison on a set tuple.
        ///
        /// # Errors
        ///
        /// Returns an error for a parameter domain or interruption.
        pub fn $fallible(space: impl std::borrow::Borrow<SetSpace>) -> IslResult<Self> {
            let space = space.borrow().clone();
            if !space.is_proper_set() {
                return Err(IslError::Invalid("expected proper set space".into()));
            }
            let n = space.as_space().dim(SpaceDim::Set).expect("set space");
            Self::$try_prefix(MapSpace::from_set(space), n)
        }

        /// Compare the first coordinates lexicographically.
        ///
        /// # Panics
        ///
        /// Panics for an invalid prefix length or interruption.
        #[must_use]
        #[track_caller]
        pub fn $prefix(space: impl std::borrow::Borrow<MapSpace>, n: usize) -> Self {
            let space = space.borrow().clone();
            Self::$try_prefix(space, n).expect("lexicographic comparison failed")
        }

        /// Compare the first coordinates lexicographically.
        ///
        /// # Errors
        ///
        /// Returns an error for an invalid prefix length or interruption.
        pub fn $try_prefix(space: impl std::borrow::Borrow<MapSpace>, n: usize) -> IslResult<Self> {
            let space = space.borrow().clone();
            lex_first(space, n, $greater, $equal)
        }
    };
}

macro_rules! lex_parts {
    ($class:ident, $name:ident, $fallible:ident, $constructor:ident) => {
        operation!("Compare the two relations lexicographically.", $name, $fallible, Map, other: impl std::borrow::Borrow<Self>; other);

        /// Compare the two relations lexicographically.
        ///
        /// # Errors
        ///
        /// Returns an error for incompatible spaces or interruption.
        ///
        /// # Panics
        ///
        /// Panics if the contexts differ.
        pub fn $fallible(self, other: impl std::borrow::Borrow<Self>) -> IslResult<Map> {
            let other = other.borrow().clone();
            self.ctx().assert_same(other.ctx());
            lex_parts!(@apply $class, self, other, $constructor)
        }
    };
    (@apply set, $self:ident, $other:ident, $constructor:ident) => {{
        let space = $self.space().clone().try_into_set().expect("set space");
        Map::$constructor(space)?.try_intersect_domain($self)?.try_intersect_range($other)
    }};
    (@apply map, $self:ident, $other:ident, $constructor:ident) => {{
        let ctx = $self.ctx().clone();
        let tick = &mut || ctx.check_tick();
        tick()?;
        let space = $self.space().clone().range_raw().try_into_set().expect("range space");
        let comparison = Map::$constructor(space)?;
        let mut left = $self;
        reverse_union(&mut left.core, tick)?;
        let comparison = comparison.try_apply_domain(left)?;
        let mut right = $other;
        reverse_union(&mut right.core, tick)?;
        comparison.try_apply_range(right)
    }};
}
impl Map {
    lex_constructor!(
        lex_lt,
        try_lex_lt,
        lex_lt_first,
        try_lex_lt_first,
        false,
        false
    );
    lex_constructor!(
        lex_le,
        try_lex_le,
        lex_le_first,
        try_lex_le_first,
        false,
        true
    );
    lex_constructor!(
        lex_gt,
        try_lex_gt,
        lex_gt_first,
        try_lex_gt_first,
        true,
        false
    );
    lex_constructor!(
        lex_ge,
        try_lex_ge,
        lex_ge_first,
        try_lex_ge_first,
        true,
        true
    );
    lex_parts!(map, lex_lt_map, try_lex_lt_map, try_lex_lt);
    lex_parts!(map, lex_le_map, try_lex_le_map, try_lex_le);
    lex_parts!(map, lex_gt_map, try_lex_gt_map, try_lex_gt);
    lex_parts!(map, lex_ge_map, try_lex_ge_map, try_lex_ge);
}
impl Set {
    lex_parts!(set, lex_lt_set, try_lex_lt_set, try_lex_lt);
    lex_parts!(set, lex_le_set, try_lex_le_set, try_lex_le);
    lex_parts!(set, lex_gt_set, try_lex_gt_set, try_lex_gt);
    lex_parts!(set, lex_ge_set, try_lex_ge_set, try_lex_ge);
}

fn replace_preimage_tuple(space: &Space, side: SpaceTuple, domain: Space) -> Space {
    if side == SpaceTuple::Set {
        return domain;
    }
    let domain = if domain.is_params() {
        SetSpace::set_from_params(domain).into_space()
    } else {
        domain
    };
    if side == SpaceTuple::In {
        domain
            .into_domain_map_raw()
            .join_raw(&space.clone().range_raw().into_range_map_raw())
    } else {
        space
            .clone()
            .domain_raw()
            .into_domain_map_raw()
            .join_raw(&domain.into_range_map_raw())
    }
}

fn preimage_union(
    mut core: Rc<UnionCore>,
    side: SpaceTuple,
    affine: MultiAff,
    tick: &mut Tick<'_>,
) -> IslResult<Rc<UnionCore>> {
    let space = preimage_space(&core.space, side, &affine)?;
    let affine = affine.align_divs();
    let result = UnionCore::make_mut(&mut core);
    for part in &mut result.disjuncts {
        *part = preimage_affine(part, space.clone(), side, &affine, tick)?;
    }
    result.space = space;
    clear_disjoint(result, true);
    result.clear_normalized();
    Ok(core)
}

macro_rules! piecewise_preimage {
    ($name:ident, $fallible:ident, $side:expr, $restrict:ident) => {
        operation!("Take the preimage under a piecewise multi-affine expression.", $name, $fallible, Self, affine: impl std::borrow::Borrow<PwMultiAff>; affine);

        /// Take the preimage under a piecewise multi-affine expression.
        ///
        /// # Errors
        ///
        /// Returns an error for incompatible spaces or interruption.
        ///
        /// # Panics
        ///
        /// Panics if the contexts differ.
        pub fn $fallible(mut self, affine: impl std::borrow::Borrow<PwMultiAff>) -> IslResult<Self> {
            let mut affine = affine.borrow().clone();
            self.ctx().assert_same(affine.ctx());
            let ctx = self.ctx().clone();
            let tick = &mut || ctx.check_tick();
            tick()?;
            if !self.space().has_equal_params(affine.space()) {
                align_union(&mut self.core, affine.space())?;
                affine = affine.align_params(self.space());
            }
            let mut result = None;
            for (domain, expression) in affine.pieces() {
                let preimage = Self::from_core(preimage_union(self.core.clone(), $side, expression, tick)?);
                let part = preimage.$restrict(domain)?;
                result = Some(if let Some(old) = result {
                    Self::try_union(old, part)?
                } else {
                    part
                });
            }
            Ok(result.unwrap_or_else(|| {
                let domain = crate::aff::expression_domain_space(affine.space());
                let space = replace_preimage_tuple(self.space(), $side, domain);
                Self::from_core(crate::cow::new(UnionCore::empty(space)))
            }))
        }
    };
}
impl Set {
    piecewise_preimage!(
        preimage_pw_multi_aff,
        try_preimage_pw_multi_aff,
        SpaceTuple::Set,
        try_intersect
    );
}
impl Map {
    piecewise_preimage!(
        preimage_domain_pw_multi_aff,
        try_preimage_domain_pw_multi_aff,
        SpaceTuple::In,
        try_intersect_domain
    );
    piecewise_preimage!(
        preimage_range_pw_multi_aff,
        try_preimage_range_pw_multi_aff,
        SpaceTuple::Out,
        try_intersect_range
    );
}

pub(crate) fn apply_basic_morph(
    mut set: Rc<RelationCore>,
    range: &Rc<RelationCore>,
    affine: &MultiAff,
    tick: &mut Tick<'_>,
) -> IslResult<Rc<RelationCore>> {
    let space = set
        .space
        .ctx()
        .set_space(0, set.space.total_dim())
        .into_space();
    RelationCore::replace_space(&mut set, space);
    let mut preimage = preimage_affine(
        &set,
        crate::aff::expression_domain_space(affine.space()),
        SpaceTuple::Set,
        affine,
        tick,
    )?;
    RelationCore::replace_space(&mut preimage, range.space.clone());
    intersect(preimage, range.clone(), None, tick)
}

pub(crate) fn apply_union_morph(
    mut set: Rc<UnionCore>,
    range: &Rc<RelationCore>,
    affine: MultiAff,
    tick: &mut Tick<'_>,
) -> IslResult<Rc<UnionCore>> {
    let space = set
        .space
        .ctx()
        .set_space(0, set.space.total_dim())
        .into_space();
    reset_union_space(&mut set, space, tick)?;
    let mut preimage = preimage_union(set, SpaceTuple::Set, affine, tick)?;
    reset_union_space(&mut preimage, range.space.clone(), tick)?;
    let union = Set::from_basic_set(BasicSet::from_core(range.clone())).into_core();
    intersect_union(preimage, union, false, tick)
}

pub(crate) fn pullback_aff(value: &Aff, affine: &MultiAff, tick: &mut Tick<'_>) -> IslResult<Aff> {
    use crate::aff::expression_domain_space;

    tick()?;
    let domain = expression_domain_space(affine.space());
    let Some((denominator, coefficients)) = value.finite_parts() else {
        return Ok(Aff::nan_on_domain(LocalSpace::from(domain)));
    };
    let components = affine
        .iter()
        .map(|a| {
            a.finite_parts().ok_or_else(|| {
                IslError::Invalid("pullback requires a finite affine mapping".into())
            })
        })
        .collect::<IslResult<Vec<_>>>()?;
    let ma_div = affine.iter().next().map(|a| a.local_space().divisions());
    let extra = ma_div.map_or(0, DenseRows::rows);
    let n_old = value.local_space().n_div();
    let first = 1 + domain.n_param();
    let visible = 1 + domain.total_dim();
    let width = 1 + visible + extra + n_old;
    let preimage = Preimage {
        old_first: first,
        old_last: 1 + value.local_space().space().total_dim(),
        after: 0,
        new_last: visible,
        new_locals: visible + extra,
        mapping: (0..visible + extra - 1).collect(),
        components,
    };
    let mut divisions = DenseRows::empty(width);
    if let Some(ma_div) = ma_div {
        for i in 0..extra {
            tick()?;
            let mut row = ma_div.row(i).to_vec();
            row.resize(width, Int::zero());
            divisions.push(row);
        }
    }
    for i in 0..n_old {
        tick()?;
        let row = preimage.row(value.local_space().divisions().row(i), width, true);
        divisions.push(row);
    }
    let line: Vec<_> = core::iter::once(denominator)
        .chain(coefficients)
        .cloned()
        .collect();
    let mut row = preimage.row(&line, width, true);
    let denom = row.remove(0);
    let ctx = value.ctx();
    Aff::from_coefficients(
        LocalSpace::from_parts(domain, divisions),
        crate::Val::from_integer(ctx, denom),
        IntVec::from_ints(ctx, row),
    )
    .try_normalize()
}
