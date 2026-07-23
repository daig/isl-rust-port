//! Shared structural relation transformations.

use std::fmt;
use std::fmt::Write as _;
use std::ops::BitOr;

use crate::private::coeff::{CoefficientLayout, DenseMatrix};
use crate::private::format::{DefaultFormat, FormatSink, write_default};
use crate::private::relation::{BasicRelationData, RelationData};
use crate::private::shared::CowHandle;
use crate::space::write_relation_space;
use crate::{
    BasicMap, BasicSet, Constraint, ConstraintDim, Context, Dyn, Map, MapSpace, Pair, Parse,
    ParseError, Set, SpaceDim, TupleSpec,
};

pub(crate) fn set_product<S: TupleSpec, T: TupleSpec>(
    left: Set<S>,
    right: Set<T>,
) -> Set<crate::Pair<S, T>> {
    assert!(
        left.ctx().same_context(right.ctx()),
        "set product operands belong to different Contexts"
    );
    let left = left.align_params(right.space().as_space().clone());
    let right = right.align_params(left.space().as_space().clone());
    let space = left.space().clone().product(right.space().clone());
    if left.handle.payload().pieces().is_empty() || right.handle.payload().pieces().is_empty() {
        return Set::empty(space);
    }
    let mut pieces = Vec::new();
    for left_piece in left.handle.payload().pieces() {
        for right_piece in right.handle.payload().pieces() {
            pieces.push(CowHandle::new(product_basic(
                left_piece.get(),
                right_piece.get(),
            )));
        }
    }
    Set::new(space, RelationData::from_pieces(pieces, false))
}

fn product_basic(left: &BasicRelationData, right: &BasicRelationData) -> BasicRelationData {
    let params = left.layout().parameter_count();
    assert_eq!(right.layout().parameter_count(), params);
    let left_set = left.layout().input_or_set_count();
    let right_set = right.layout().input_or_set_count();
    let left_div = left.layout().division_count();
    let right_div = right.layout().division_count();
    let layout = CoefficientLayout::set(params, left_set + right_set, left_div + right_div);
    let mut equalities = DenseMatrix::zero(
        left.equalities().rows() + right.equalities().rows(),
        layout.constraint_cols(),
    );
    let mut inequalities = DenseMatrix::zero(
        left.inequalities().rows() + right.inequalities().rows(),
        layout.constraint_cols(),
    );
    copy_relation_rows(
        left.equalities(),
        &mut equalities,
        0,
        params,
        0,
        left_set,
        left_set + right_set,
        0,
        left_div,
    );
    copy_relation_rows(
        right.equalities(),
        &mut equalities,
        left.equalities().rows(),
        params,
        left_set,
        right_set,
        left_set + right_set,
        left_div,
        right_div,
    );
    copy_relation_rows(
        left.inequalities(),
        &mut inequalities,
        0,
        params,
        0,
        left_set,
        left_set + right_set,
        0,
        left_div,
    );
    copy_relation_rows(
        right.inequalities(),
        &mut inequalities,
        left.inequalities().rows(),
        params,
        left_set,
        right_set,
        left_set + right_set,
        left_div,
        right_div,
    );
    let mut divisions = DenseMatrix::zero(left_div + right_div, layout.division_cols());
    copy_division_rows(
        left.divisions(),
        &mut divisions,
        0,
        params,
        0,
        left_set,
        left_set + right_set,
        0,
        left_div,
    );
    copy_division_rows(
        right.divisions(),
        &mut divisions,
        left_div,
        params,
        left_set,
        right_set,
        left_set + right_set,
        left_div,
        right_div,
    );
    BasicRelationData::from_tables(layout, divisions, equalities, inequalities)
}

pub(crate) fn basic_from_domain_and_range<D: TupleSpec, R: TupleSpec>(
    domain: BasicSet<D>,
    range: BasicSet<R>,
) -> BasicMap<D, R> {
    assert!(
        domain.ctx().same_context(range.ctx()),
        "domain and range belong to different Contexts"
    );
    let domain = domain.align_params(range.space().as_space().clone());
    let range = range.align_params(domain.space().as_space().clone());
    let space = MapSpace::from_domain_and_range(domain.space().clone(), range.space().clone());
    let params = space.as_space().dim(SpaceDim::Param);
    let input = space.as_space().dim(SpaceDim::In);
    let output = space.as_space().dim(SpaceDim::Out);
    let data = combine_two(
        domain.payload(),
        range.payload(),
        CoefficientLayout::map(
            params,
            input,
            output,
            domain.payload().layout().division_count() + range.payload().layout().division_count(),
        ),
        &(0..input).collect::<Vec<_>>(),
        &(input..input + output).collect::<Vec<_>>(),
    );
    BasicMap::new(space, data)
}

pub(crate) fn basic_map_product<D: TupleSpec, R: TupleSpec, D2: TupleSpec, R2: TupleSpec>(
    left: BasicMap<D, R>,
    right: BasicMap<D2, R2>,
) -> BasicMap<Pair<D, D2>, Pair<R, R2>> {
    assert!(left.ctx().same_context(right.ctx()));
    let left = left.align_params(right.space().as_space().clone());
    let right = right.align_params(left.space().as_space().clone());
    let space = left.space().clone().product(right.space().clone());
    let li = left.dim(crate::BasicMapDim::In);
    let lo = left.dim(crate::BasicMapDim::Out);
    let ri = right.dim(crate::BasicMapDim::In);
    let ro = right.dim(crate::BasicMapDim::Out);
    let left_map = (0..li).chain(li + ri..li + ri + lo).collect::<Vec<_>>();
    let right_map = (li..li + ri)
        .chain(li + ri + lo..li + ri + lo + ro)
        .collect::<Vec<_>>();
    let data = combine_two(
        left.payload(),
        right.payload(),
        CoefficientLayout::map(
            left.dim(crate::BasicMapDim::Param),
            li + ri,
            lo + ro,
            left.dim(crate::BasicMapDim::Div) + right.dim(crate::BasicMapDim::Div),
        ),
        &left_map,
        &right_map,
    );
    BasicMap::new(space, data)
}

pub(crate) fn basic_domain_product<D: TupleSpec, R: TupleSpec, D2: TupleSpec>(
    left: BasicMap<D, R>,
    right: BasicMap<D2, R>,
) -> BasicMap<Pair<D, D2>, R> {
    assert!(left.ctx().same_context(right.ctx()));
    let left = left.align_params(right.space().as_space().clone());
    let right = right.align_params(left.space().as_space().clone());
    assert!(
        left.space().as_space().tuple_is_equal(
            crate::SpaceTuple::Out,
            right.space().as_space(),
            crate::SpaceTuple::Out,
        ),
        "domain product ranges do not match"
    );
    let li = left.dim(crate::BasicMapDim::In);
    let ri = right.dim(crate::BasicMapDim::In);
    let out = left.dim(crate::BasicMapDim::Out);
    let left_map = (0..li).chain(li + ri..li + ri + out).collect::<Vec<_>>();
    let right_map = (li..li + ri)
        .chain(li + ri..li + ri + out)
        .collect::<Vec<_>>();
    let space = left.space().clone().domain_product(right.space().clone());
    let data = combine_two(
        left.payload(),
        right.payload(),
        CoefficientLayout::map(
            left.dim(crate::BasicMapDim::Param),
            li + ri,
            out,
            left.dim(crate::BasicMapDim::Div) + right.dim(crate::BasicMapDim::Div),
        ),
        &left_map,
        &right_map,
    );
    BasicMap::new(space, data)
}

pub(crate) fn basic_range_product<D: TupleSpec, R: TupleSpec, R2: TupleSpec>(
    left: BasicMap<D, R>,
    right: BasicMap<D, R2>,
) -> BasicMap<D, Pair<R, R2>> {
    assert!(left.ctx().same_context(right.ctx()));
    let left = left.align_params(right.space().as_space().clone());
    let right = right.align_params(left.space().as_space().clone());
    assert!(
        left.space().as_space().tuple_is_equal(
            crate::SpaceTuple::In,
            right.space().as_space(),
            crate::SpaceTuple::In,
        ),
        "range product domains do not match"
    );
    let input = left.dim(crate::BasicMapDim::In);
    let lo = left.dim(crate::BasicMapDim::Out);
    let ro = right.dim(crate::BasicMapDim::Out);
    let left_map = (0..input).chain(input..input + lo).collect::<Vec<_>>();
    let right_map = (0..input)
        .chain(input + lo..input + lo + ro)
        .collect::<Vec<_>>();
    let space = left.space().clone().range_product(right.space().clone());
    let data = combine_two(
        left.payload(),
        right.payload(),
        CoefficientLayout::map(
            left.dim(crate::BasicMapDim::Param),
            input,
            lo + ro,
            left.dim(crate::BasicMapDim::Div) + right.dim(crate::BasicMapDim::Div),
        ),
        &left_map,
        &right_map,
    );
    BasicMap::new(space, data)
}

pub(crate) fn basic_domain_map<D: TupleSpec, R: TupleSpec>(
    source: BasicMap<D, R>,
) -> BasicMap<Pair<D, R>, D> {
    let graph = source.space().clone().wrap();
    let endpoint = source.space().clone().domain();
    let space = MapSpace::from_domain_and_range(graph, endpoint);
    let input = space.as_space().dim(SpaceDim::In);
    let output = space.as_space().dim(SpaceDim::Out);
    let mapping = (0..input).collect::<Vec<_>>();
    let data = embed_basic(
        source.payload(),
        map_layout(&space, source.dim(crate::BasicMapDim::Div)),
        &mapping,
    );
    let mut result = BasicMap::new(space, data);
    for pos in 0..output {
        let constraint = Constraint::equality(result.local_space())
            .set_coefficient(ConstraintDim::In, pos, 1)
            .set_coefficient(ConstraintDim::Out, pos, -1);
        result = result.add_constraint(constraint);
    }
    result
}

pub(crate) fn basic_range_map<D: TupleSpec, R: TupleSpec>(
    source: BasicMap<D, R>,
) -> BasicMap<Pair<D, R>, R> {
    let domain_len = source.dim(crate::BasicMapDim::In);
    let graph = source.space().clone().wrap();
    let endpoint = source.space().clone().range();
    let space = MapSpace::from_domain_and_range(graph, endpoint);
    let input = space.as_space().dim(SpaceDim::In);
    let output = space.as_space().dim(SpaceDim::Out);
    let mapping = (0..input).collect::<Vec<_>>();
    let data = embed_basic(
        source.payload(),
        map_layout(&space, source.dim(crate::BasicMapDim::Div)),
        &mapping,
    );
    let mut result = BasicMap::new(space, data);
    for pos in 0..output {
        let constraint = Constraint::equality(result.local_space())
            .set_coefficient(ConstraintDim::In, domain_len + pos, 1)
            .set_coefficient(ConstraintDim::Out, pos, -1);
        result = result.add_constraint(constraint);
    }
    result
}

fn combine_two(
    left: &BasicRelationData,
    right: &BasicRelationData,
    layout: CoefficientLayout,
    left_map: &[usize],
    right_map: &[usize],
) -> BasicRelationData {
    let params = layout.parameter_count();
    let left_div = left.layout().division_count();
    let right_div = right.layout().division_count();
    let mut equalities = DenseMatrix::zero(
        left.equalities().rows() + right.equalities().rows(),
        layout.constraint_cols(),
    );
    let mut inequalities = DenseMatrix::zero(
        left.inequalities().rows() + right.inequalities().rows(),
        layout.constraint_cols(),
    );
    copy_mapped_rows(
        left.equalities(),
        &mut equalities,
        0,
        params,
        left_map,
        0,
        left_div + right_div,
    );
    copy_mapped_rows(
        right.equalities(),
        &mut equalities,
        left.equalities().rows(),
        params,
        right_map,
        left_div,
        left_div + right_div,
    );
    copy_mapped_rows(
        left.inequalities(),
        &mut inequalities,
        0,
        params,
        left_map,
        0,
        left_div + right_div,
    );
    copy_mapped_rows(
        right.inequalities(),
        &mut inequalities,
        left.inequalities().rows(),
        params,
        right_map,
        left_div,
        left_div + right_div,
    );
    let mut divisions = DenseMatrix::zero(left_div + right_div, layout.division_cols());
    copy_mapped_divs(
        left.divisions(),
        &mut divisions,
        0,
        params,
        left_map,
        0,
        left_div + right_div,
    );
    copy_mapped_divs(
        right.divisions(),
        &mut divisions,
        left_div,
        params,
        right_map,
        left_div,
        left_div + right_div,
    );
    BasicRelationData::from_tables(layout, divisions, equalities, inequalities)
}

fn embed_basic(
    source: &BasicRelationData,
    layout: CoefficientLayout,
    mapping: &[usize],
) -> BasicRelationData {
    let params = layout.parameter_count();
    let mut equalities = DenseMatrix::zero(source.equalities().rows(), layout.constraint_cols());
    let mut inequalities =
        DenseMatrix::zero(source.inequalities().rows(), layout.constraint_cols());
    copy_mapped_rows(
        source.equalities(),
        &mut equalities,
        0,
        params,
        mapping,
        0,
        source.layout().division_count(),
    );
    copy_mapped_rows(
        source.inequalities(),
        &mut inequalities,
        0,
        params,
        mapping,
        0,
        source.layout().division_count(),
    );
    let mut divisions = DenseMatrix::zero(source.divisions().rows(), layout.division_cols());
    copy_mapped_divs(
        source.divisions(),
        &mut divisions,
        0,
        params,
        mapping,
        0,
        source.layout().division_count(),
    );
    BasicRelationData::from_tables(layout, divisions, equalities, inequalities)
}

fn copy_mapped_rows(
    source: &DenseMatrix,
    target: &mut DenseMatrix,
    target_row: usize,
    params: usize,
    mapping: &[usize],
    target_div: usize,
    target_divisions: usize,
) {
    let source_divs = source.cols() - 1 - params - mapping.len();
    let target_ordinary = target.cols() - 1 - target_divisions;
    for row in 0..source.rows() {
        target.set_element(target_row + row, 0, source.element(row, 0));
        for param in 0..params {
            target.set_element(target_row + row, 1 + param, source.element(row, 1 + param));
        }
        for (source_pos, &target_pos) in mapping.iter().enumerate() {
            target.set_element(
                target_row + row,
                1 + params + target_pos,
                source.element(row, 1 + params + source_pos),
            );
        }
        for div in 0..source_divs {
            target.set_element(
                target_row + row,
                1 + params + target_ordinary + target_div + div,
                source.element(row, 1 + params + mapping.len() + div),
            );
        }
    }
}

fn copy_mapped_divs(
    source: &DenseMatrix,
    target: &mut DenseMatrix,
    target_row: usize,
    params: usize,
    mapping: &[usize],
    target_div: usize,
    target_divisions: usize,
) {
    let source_divs = source.rows();
    let target_ordinary = target.cols() - 2 - target_divisions;
    for row in 0..source.rows() {
        target.set_element(target_row + row, 0, source.element(row, 0));
        target.set_element(target_row + row, 1, source.element(row, 1));
        for param in 0..params {
            target.set_element(target_row + row, 2 + param, source.element(row, 2 + param));
        }
        for (source_pos, &target_pos) in mapping.iter().enumerate() {
            target.set_element(
                target_row + row,
                2 + params + target_pos,
                source.element(row, 2 + params + source_pos),
            );
        }
        for div in 0..source_divs {
            target.set_element(
                target_row + row,
                2 + target_ordinary + target_div + div,
                source.element(row, 2 + params + mapping.len() + div),
            );
        }
    }
}

fn map_layout<D: TupleSpec, R: TupleSpec>(
    space: &MapSpace<D, R>,
    divs: usize,
) -> CoefficientLayout {
    CoefficientLayout::map(
        space.as_space().dim(SpaceDim::Param),
        space.as_space().dim(SpaceDim::In),
        space.as_space().dim(SpaceDim::Out),
        divs,
    )
}

#[allow(clippy::too_many_arguments)]
fn copy_relation_rows(
    source: &DenseMatrix,
    target: &mut DenseMatrix,
    target_row: usize,
    params: usize,
    target_set: usize,
    source_set: usize,
    total_set: usize,
    target_div: usize,
    source_div: usize,
) {
    for row in 0..source.rows() {
        target.set_element(target_row + row, 0, source.element(row, 0));
        for param in 0..params {
            target.set_element(target_row + row, 1 + param, source.element(row, 1 + param));
        }
        for set in 0..source_set {
            target.set_element(
                target_row + row,
                1 + params + target_set + set,
                source.element(row, 1 + params + set),
            );
        }
        for div in 0..source_div {
            target.set_element(
                target_row + row,
                1 + params + total_set + target_div + div,
                source.element(row, 1 + params + source_set + div),
            );
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn copy_division_rows(
    source: &DenseMatrix,
    target: &mut DenseMatrix,
    target_row: usize,
    params: usize,
    target_set: usize,
    source_set: usize,
    total_set: usize,
    target_div: usize,
    source_div: usize,
) {
    for row in 0..source.rows() {
        target.set_element(target_row + row, 0, source.element(row, 0));
        target.set_element(target_row + row, 1, source.element(row, 1));
        for param in 0..params {
            target.set_element(target_row + row, 2 + param, source.element(row, 2 + param));
        }
        for set in 0..source_set {
            target.set_element(
                target_row + row,
                2 + params + target_set + set,
                source.element(row, 2 + params + set),
            );
        }
        for div in 0..source_div {
            target.set_element(
                target_row + row,
                2 + params + total_set + target_div + div,
                source.element(row, 2 + params + source_set + div),
            );
        }
    }
}

impl<D: TupleSpec, R: TupleSpec> DefaultFormat for BasicMap<D, R> {
    fn write_isl<W: fmt::Write + ?Sized>(&self, sink: &mut FormatSink<'_, W>) -> fmt::Result {
        write_relation_space(
            self.space().as_space(),
            1,
            |_| self.payload().layout().division_count(),
            sink,
            |sink, _, names| {
                write_basic_relation(self.space().as_space(), self.payload(), names, sink)
            },
        )
    }
}

impl<D: TupleSpec, R: TupleSpec> DefaultFormat for Map<D, R> {
    fn write_isl<W: fmt::Write + ?Sized>(&self, sink: &mut FormatSink<'_, W>) -> fmt::Result {
        let pieces = self.handle.payload().pieces();
        write_relation_space(
            self.space().as_space(),
            pieces.len(),
            |piece| pieces[piece].get().layout().division_count(),
            sink,
            |sink, piece, names| {
                if pieces.is_empty() {
                    sink.write_str("false")
                } else {
                    write_basic_relation(self.space().as_space(), pieces[piece].get(), names, sink)
                }
            },
        )
    }
}

impl<D: TupleSpec, R: TupleSpec> fmt::Display for BasicMap<D, R> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_default(self, formatter)
    }
}

impl<D: TupleSpec, R: TupleSpec> fmt::Debug for BasicMap<D, R> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("BasicMap(")?;
        fmt::Display::fmt(self, formatter)?;
        formatter.write_str(")")
    }
}

impl<D: TupleSpec, R: TupleSpec> fmt::Display for Map<D, R> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_default(self, formatter)
    }
}

impl<D: TupleSpec, R: TupleSpec> fmt::Debug for Map<D, R> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("Map(")?;
        fmt::Display::fmt(self, formatter)?;
        formatter.write_str(")")
    }
}

impl<D: TupleSpec, R: TupleSpec> BitOr<Map<D, R>> for Map<D, R> {
    type Output = Map<D, R>;

    fn bitor(self, right: Map<D, R>) -> Self::Output {
        self.union(right)
    }
}

impl Parse for BasicMap<Dyn, Dyn> {
    fn parse(ctx: &Context, text: &str) -> Result<Self, ParseError> {
        crate::private::syntax::parse_complete(text, "basic map", |parser| {
            let (space, pieces) = crate::set::structural::parse_relation(ctx, parser)?;
            if !space.is_map() || pieces.len() > 1 {
                let token = parser.peek()?;
                return Err(parser.error(
                    crate::ParseErrorKind::UnexpectedToken {
                        expected: String::from("one basic-map conjunction"),
                        found: token.description(),
                    },
                    token.span,
                ));
            }
            let space = MapSpace::from_valid_space(space);
            let payload = pieces.into_iter().next().unwrap_or_else(|| {
                CowHandle::new(BasicRelationData::empty(crate::map::map_layout(&space, 0)))
            });
            Ok(BasicMap::from_parts(space, payload))
        })
    }
}

impl Parse for Map<Dyn, Dyn> {
    fn parse(ctx: &Context, text: &str) -> Result<Self, ParseError> {
        crate::private::syntax::parse_complete(text, "map", |parser| {
            let (space, pieces) = crate::set::structural::parse_relation(ctx, parser)?;
            if !space.is_map() {
                let token = parser.peek()?;
                return Err(parser.error(
                    crate::ParseErrorKind::UnexpectedToken {
                        expected: String::from("a map relation"),
                        found: token.description(),
                    },
                    token.span,
                ));
            }
            Ok(Map::new(
                MapSpace::from_valid_space(space),
                RelationData::from_pieces(pieces, false),
            ))
        })
    }
}

fn write_basic_relation<W: fmt::Write + ?Sized>(
    space: &crate::Space,
    data: &BasicRelationData,
    names: &crate::space::PrintedDimNames,
    sink: &mut FormatSink<'_, W>,
) -> fmt::Result {
    if data.plain_is_empty() {
        return sink.write_str("false");
    }
    if data.plain_is_universe() {
        return sink.write_str("true");
    }
    let local = data.local_space(space.clone());
    let unknowns = (0..data.layout().division_count())
        .filter(|&position| local.division_is_marked_unknown(position))
        .collect::<Vec<_>>();
    if !unknowns.is_empty() {
        sink.write_str("exists (")?;
        for (index, &position) in unknowns.iter().enumerate() {
            if index != 0 {
                sink.write_str(", ")?;
            }
            sink.write_str(&names.divisions[position])?;
        }
        sink.write_str(" : ")?;
    }
    let mut first = true;
    for (equality, row) in data.rows() {
        if !first {
            sink.write_str(" and ")?;
        }
        let constraint = Constraint::from_row(
            if equality {
                crate::low_level::constraint::ConstraintKind::Equality
            } else {
                crate::low_level::constraint::ConstraintKind::Inequality
            },
            local.clone(),
            row,
        );
        constraint.write_isl(sink)?;
        first = false;
    }
    if !unknowns.is_empty() {
        sink.write_str(")")?;
    }
    Ok(())
}
