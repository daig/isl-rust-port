use crate::ctx::ParseError;
use crate::formula::{
    CompareOp, ParsedDocument, ParsedExpr, ParsedFormula, ParsedPiece, ParsedTuple,
};
use crate::native_relation::RelationData;
use crate::space::SpaceTuple;
use crate::{Context, Id, Space};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::ops::{Bound, Range, RangeBounds};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum TupleShape {
    Flat { name: Option<String>, arity: usize },
    Pair(Box<TupleShape>, Box<TupleShape>),
}

impl TupleShape {
    pub(crate) fn arity(&self) -> usize {
        match self {
            TupleShape::Flat { arity, .. } => *arity,
            TupleShape::Pair(left, right) => left.arity() + right.arity(),
        }
    }

    pub(crate) fn tuple_name(&self) -> Option<&str> {
        match self {
            TupleShape::Flat { name, .. } => name.as_deref(),
            TupleShape::Pair(_, _) => None,
        }
    }

    pub(crate) fn pair(left: TupleShape, right: TupleShape) -> Self {
        Self::Pair(Box::new(left), Box::new(right))
    }

    pub(crate) fn remove_flat_dims(&self, range: Range<usize>) -> TupleShape {
        match self {
            TupleShape::Flat { arity, .. } => TupleShape::Flat {
                name: None,
                arity: arity - range.len(),
            },
            TupleShape::Pair(_, _) => {
                panic!("dimension surgery on a nested tuple requires explicit unwrapping")
            }
        }
    }

    pub(crate) fn format(&self, prefix: &str, offset: &mut usize) -> String {
        match self {
            TupleShape::Flat { name, arity } => {
                let dimensions = (0..*arity)
                    .map(|_| {
                        let name = format!("{prefix}{}", *offset);
                        *offset += 1;
                        name
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("{}[{dimensions}]", name.as_deref().unwrap_or(""))
            }
            TupleShape::Pair(left, right) => {
                format!(
                    "[{} -> {}]",
                    left.format(prefix, offset),
                    right.format(prefix, offset)
                )
            }
        }
    }
}

#[derive(Clone)]
pub(crate) struct SetCore {
    pub(crate) params: Vec<String>,
    pub(crate) tuple: TupleShape,
    pub(crate) relation: RelationData,
}

#[derive(Clone)]
pub(crate) struct MapCore {
    pub(crate) params: Vec<String>,
    pub(crate) domain: TupleShape,
    pub(crate) range: TupleShape,
    pub(crate) relation: RelationData,
}

pub(crate) fn parse_sets(
    ctx: &Context,
    document: ParsedDocument,
) -> Result<Vec<SetCore>, ParseError> {
    let ParsedDocument { params, pieces } = document;
    let mut sets = Vec::<SetCore>::new();
    for piece in pieces {
        if piece.range.is_some() {
            return Err(ParseError::new(0, "expected a set, found a relation"));
        }
        let (tuple, formula) = canonicalize_piece(&params, piece, false)?;
        let tuple = tuple.0;
        let space = set_space(ctx, &params, &tuple);
        let names = params
            .iter()
            .cloned()
            .chain((0..tuple.arity()).map(set_var))
            .collect::<Vec<_>>();
        let relation = RelationData::compile_parsed(space, &names, &formula)
            .ok_or_else(|| ParseError::new(0, "set is outside Presburger arithmetic"))?;
        let set = SetCore {
            params: params.clone(),
            tuple,
            relation,
        };
        if let Some(existing) = sets.iter_mut().find(|existing| existing.tuple == set.tuple) {
            existing.relation = existing.relation.clone().union(set.relation);
        } else {
            sets.push(set);
        }
    }
    Ok(sets)
}

pub(crate) fn parse_maps(
    ctx: &Context,
    document: ParsedDocument,
) -> Result<Vec<MapCore>, ParseError> {
    let ParsedDocument { params, pieces } = document;
    let mut maps = Vec::<MapCore>::new();
    for piece in pieces {
        if piece.range.is_none() {
            return Err(ParseError::new(0, "expected a relation, found a set"));
        }
        let ((domain, range), formula) = canonicalize_piece(&params, piece, true)?;
        let space = map_space(ctx, &params, &domain, &range);
        let names = params
            .iter()
            .cloned()
            .chain((0..domain.arity()).map(input_var))
            .chain((0..range.arity()).map(output_var))
            .collect::<Vec<_>>();
        let relation = RelationData::compile_parsed(space, &names, &formula)
            .ok_or_else(|| ParseError::new(0, "map is outside Presburger arithmetic"))?;
        let map = MapCore {
            params: params.clone(),
            domain,
            range,
            relation,
        };
        if let Some(existing) = maps
            .iter_mut()
            .find(|existing| existing.domain == map.domain && existing.range == map.range)
        {
            existing.relation = existing.relation.clone().union(map.relation);
        } else {
            maps.push(map);
        }
    }
    Ok(maps)
}

fn canonicalize_piece(
    params: &[String],
    piece: ParsedPiece,
    map: bool,
) -> Result<((TupleShape, TupleShape), ParsedFormula), ParseError> {
    let ParsedPiece {
        domain,
        range,
        condition,
    } = piece;
    let domain_shape = shape_from_parsed(&domain);
    let range_shape = range
        .as_ref()
        .map(shape_from_parsed)
        .unwrap_or_else(|| TupleShape::Flat {
            name: None,
            arity: 0,
        });
    let mut replacements = BTreeMap::<String, String>::new();
    for param in params {
        replacements.insert(param.clone(), param.clone());
    }
    let domain_elements = flatten_elements(&domain);
    for (index, element) in domain_elements.iter().enumerate() {
        if let Some(binding) = &element.binding
            && !params.contains(binding)
        {
            replacements.insert(
                binding.clone(),
                if map {
                    input_var(index)
                } else {
                    set_var(index)
                },
            );
        }
    }
    let range_elements = range.as_ref().map(flatten_elements).unwrap_or_default();
    for (index, element) in range_elements.iter().enumerate() {
        if let Some(binding) = &element.binding
            && !params.contains(binding)
        {
            replacements.insert(binding.clone(), output_var(index));
        }
    }

    let mut formula = condition.rename(&replacements);
    for (index, element) in domain_elements.iter().enumerate() {
        let canonical = if map {
            input_var(index)
        } else {
            set_var(index)
        };
        let expression = element.expression.rename(&replacements);
        if expression != ParsedExpr::Wildcard {
            formula = formula.and(ParsedFormula::Compare(
                CompareOp::Eq,
                ParsedExpr::var(canonical),
                expression,
            ));
        }
    }
    for (index, element) in range_elements.iter().enumerate() {
        let expression = element.expression.rename(&replacements);
        if expression != ParsedExpr::Wildcard {
            formula = formula.and(ParsedFormula::Compare(
                CompareOp::Eq,
                ParsedExpr::var(output_var(index)),
                expression,
            ));
        }
    }

    let allowed = params
        .iter()
        .cloned()
        .chain((0..domain_shape.arity()).map(|index| {
            if map {
                input_var(index)
            } else {
                set_var(index)
            }
        }))
        .chain((0..range_shape.arity()).map(output_var))
        .collect::<BTreeSet<_>>();
    let unknown = formula
        .variables()
        .difference(&allowed)
        .cloned()
        .collect::<Vec<_>>();
    if !unknown.is_empty() {
        return Err(ParseError::new(
            0,
            format!("unbound identifiers: {}", unknown.join(", ")),
        ));
    }
    Ok(((domain_shape, range_shape), formula.simplify()))
}

pub(crate) fn shape_from_parsed(tuple: &ParsedTuple) -> TupleShape {
    if let Some(pair) = &tuple.nested {
        TupleShape::pair(shape_from_parsed(&pair.0), shape_from_parsed(&pair.1))
    } else {
        TupleShape::Flat {
            name: tuple.name.clone(),
            arity: tuple.elements.len(),
        }
    }
}

pub(crate) fn flatten_elements(tuple: &ParsedTuple) -> Vec<crate::formula::ParsedTupleElement> {
    if let Some(pair) = &tuple.nested {
        let mut elements = flatten_elements(&pair.0);
        elements.extend(flatten_elements(&pair.1));
        elements
    } else {
        tuple.elements.clone()
    }
}

pub(crate) fn set_var(index: usize) -> String {
    format!("@set{index}")
}

pub(crate) fn input_var(index: usize) -> String {
    format!("@in{index}")
}

pub(crate) fn output_var(index: usize) -> String {
    format!("@out{index}")
}

pub(crate) fn align_params(left: &[String], right: &[String]) -> Vec<String> {
    let mut aligned = left.to_vec();
    for param in right {
        if !aligned.contains(param) {
            aligned.push(param.clone());
        }
    }
    aligned
}

pub(crate) fn assert_same_set_space(left: &SetCore, right: &SetCore) {
    assert!(left.tuple == right.tuple, "set tuple spaces do not match");
}

pub(crate) fn assert_same_map_space(left: &MapCore, right: &MapCore) {
    assert!(
        left.domain == right.domain && left.range == right.range,
        "map tuple spaces do not match"
    );
}

pub(crate) fn normalize_range(range: impl RangeBounds<usize>, length: usize) -> Range<usize> {
    let start = match range.start_bound() {
        Bound::Included(value) => *value,
        Bound::Excluded(value) => value.checked_add(1).expect("range start overflow"),
        Bound::Unbounded => 0,
    };
    let end = match range.end_bound() {
        Bound::Included(value) => value.checked_add(1).expect("range end overflow"),
        Bound::Excluded(value) => *value,
        Bound::Unbounded => length,
    };
    assert!(start <= end, "range start exceeds range end");
    assert!(end <= length, "dimension range is out of bounds");
    start..end
}

pub(crate) fn set_space(ctx: &Context, params: &[String], tuple: &TupleShape) -> Space {
    let mut space = Space::set_from_shape(ctx, params.len(), tuple);
    for (index, param) in params.iter().enumerate() {
        space = space.set_dim_id(crate::SpaceDim::Param, index, Id::new(ctx, param.clone()));
    }
    if let Some(name) = tuple.tuple_name() {
        space = space.set_tuple_id(SpaceTuple::Set, Id::new(ctx, name));
    }
    space
}

pub(crate) fn map_space(
    ctx: &Context,
    params: &[String],
    domain: &TupleShape,
    range: &TupleShape,
) -> Space {
    let mut space = Space::map_from_shapes(ctx, params.len(), domain, range);
    for (index, param) in params.iter().enumerate() {
        space = space.set_dim_id(crate::SpaceDim::Param, index, Id::new(ctx, param.clone()));
    }
    if let Some(name) = domain.tuple_name() {
        space = space.set_tuple_id(SpaceTuple::In, Id::new(ctx, name));
    }
    if let Some(name) = range.tuple_name() {
        space = space.set_tuple_id(SpaceTuple::Out, Id::new(ctx, name));
    }
    space
}

pub(crate) fn format_set(core: &SetCore) -> String {
    let mut offset = 0;
    let tuple = core.tuple.format("s", &mut offset);
    let names = core
        .params
        .iter()
        .cloned()
        .chain((0..core.tuple.arity()).map(|index| format!("s{index}")))
        .collect::<Vec<_>>();
    let condition = core.relation.format_condition(&names);
    format_object_prefix(&core.params) + "{ " + &tuple + &format_condition(&condition) + " }"
}

pub(crate) fn format_map(core: &MapCore) -> String {
    let mut input_offset = 0;
    let mut output_offset = 0;
    let domain = core.domain.format("i", &mut input_offset);
    let range = core.range.format("o", &mut output_offset);
    let names = core
        .params
        .iter()
        .cloned()
        .chain((0..core.domain.arity()).map(|index| format!("i{index}")))
        .chain((0..core.range.arity()).map(|index| format!("o{index}")))
        .collect::<Vec<_>>();
    let condition = core.relation.format_condition(&names);
    format_object_prefix(&core.params)
        + "{ "
        + &domain
        + " -> "
        + &range
        + &format_condition(&condition)
        + " }"
}

pub(crate) fn format_union_sets(cores: &[SetCore]) -> String {
    let params = cores.first().map_or(&[][..], |core| core.params.as_slice());
    let pieces = cores
        .iter()
        .map(|core| {
            let text = format_set(core);
            text[text.find('{').unwrap() + 1..text.rfind('}').unwrap()]
                .trim()
                .to_string()
        })
        .collect::<Vec<_>>()
        .join("; ");
    format!("{}{{ {} }}", format_object_prefix(params), pieces)
}

pub(crate) fn format_union_maps(cores: &[MapCore]) -> String {
    let params = cores
        .iter()
        .find(|core| !core.relation.is_empty())
        .map_or(&[][..], |core| core.params.as_slice());
    let pieces = cores
        .iter()
        .filter(|core| !core.relation.is_empty())
        .map(|core| {
            let text = format_map(core);
            text[text.find('{').unwrap() + 1..text.rfind('}').unwrap()]
                .trim()
                .to_string()
        })
        .collect::<Vec<_>>()
        .join("; ");
    format!("{}{{ {} }}", format_object_prefix(params), pieces)
}

fn format_object_prefix(params: &[String]) -> String {
    if params.is_empty() {
        String::new()
    } else {
        format!("[{}] -> ", params.join(", "))
    }
}

fn format_condition(condition: &str) -> String {
    if condition == "true" {
        String::new()
    } else {
        format!(" : {condition}")
    }
}

impl fmt::Debug for SetCore {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&format_set(self))
    }
}

impl fmt::Debug for MapCore {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&format_map(self))
    }
}
