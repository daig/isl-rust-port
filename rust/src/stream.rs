use crate::ctx::{Context, Parse, ParseError};
use crate::formula::{ParsedExpr, parse_document};
use crate::{
    Aff, Map, MultiAff, MultiUnionPwAff, PwAff, PwMultiAff, Set, UnionMap, UnionPwAff,
    UnionPwMultiAff, UnionSet,
};
use std::fmt;

#[derive(Clone)]
#[must_use]
pub enum Value {
    Set(Set),
    Map(Map),
    UnionSet(UnionSet),
    UnionMap(UnionMap),
    Aff(Aff),
    PwAff(PwAff),
    MultiAff(MultiAff),
    PwMultiAff(PwMultiAff),
    UnionPwAff(UnionPwAff),
    UnionPwMultiAff(UnionPwMultiAff),
    MultiUnionPwAff(MultiUnionPwAff),
}

impl Value {
    pub fn parse(ctx: &Context, source: &str) -> Result<Self, ParseError> {
        let trimmed = source.trim();
        if trimmed.starts_with("[{") {
            return MultiUnionPwAff::parse(ctx, source).map(Value::MultiUnionPwAff);
        }
        let document = parse_document(source)?;
        if document.pieces.iter().all(|piece| piece.range.is_none()) {
            let set_spaces = document
                .pieces
                .iter()
                .map(|piece| {
                    (
                        &piece.domain.name,
                        piece.domain.elements.len(),
                        &piece.domain.nested,
                    )
                })
                .collect::<Vec<_>>();
            let homogeneous = set_spaces
                .first()
                .is_none_or(|first| set_spaces.iter().all(|space| space == first));
            return if homogeneous && !document.pieces.is_empty() {
                Set::parse(ctx, source).map(Value::Set)
            } else {
                UnionSet::parse(ctx, source).map(Value::UnionSet)
            };
        }
        if document.pieces.iter().any(|piece| piece.range.is_none()) {
            return Err(ParseError::new(0, "mixed set and relation pieces"));
        }

        let affine = document.pieces.iter().all(|piece| {
            let range = piece.range.as_ref().unwrap();
            range.name.is_none()
                && range.nested.is_none()
                && range
                    .elements
                    .iter()
                    .any(|element| match &element.expression {
                        ParsedExpr::Var(name) => !piece.condition.variables().contains(name),
                        _ => true,
                    })
        });
        if affine {
            let output_arity = document
                .pieces
                .first()
                .map_or(0, |piece| piece.range.as_ref().unwrap().elements.len());
            let conditioned = document
                .pieces
                .iter()
                .any(|piece| piece.condition != crate::formula::ParsedFormula::True)
                || document.pieces.len() > 1;
            let heterogeneous = document.pieces.windows(2).any(|pair| {
                pair[0].domain.name != pair[1].domain.name
                    || pair[0].domain.elements.len() != pair[1].domain.elements.len()
            });
            return match (output_arity, conditioned, heterogeneous) {
                (1, false, _) => Aff::parse(ctx, source).map(Value::Aff),
                (1, true, false) => PwAff::parse(ctx, source).map(Value::PwAff),
                (1, true, true) => UnionPwAff::parse(ctx, source).map(Value::UnionPwAff),
                (_, false, _) => MultiAff::parse(ctx, source).map(Value::MultiAff),
                (_, true, false) => PwMultiAff::parse(ctx, source).map(Value::PwMultiAff),
                (_, true, true) => UnionPwMultiAff::parse(ctx, source).map(Value::UnionPwMultiAff),
            };
        }

        let map_spaces = document
            .pieces
            .iter()
            .map(|piece| {
                let range = piece.range.as_ref().unwrap();
                (
                    &piece.domain.name,
                    piece.domain.elements.len(),
                    &range.name,
                    range.elements.len(),
                )
            })
            .collect::<Vec<_>>();
        let homogeneous = map_spaces
            .first()
            .is_none_or(|first| map_spaces.iter().all(|space| space == first));
        if homogeneous && !document.pieces.is_empty() {
            Map::parse(ctx, source).map(Value::Map)
        } else {
            UnionMap::parse(ctx, source).map(Value::UnionMap)
        }
    }

    pub fn ctx(&self) -> &Context {
        match self {
            Value::Set(value) => value.ctx(),
            Value::Map(value) => value.ctx(),
            Value::UnionSet(value) => value.ctx(),
            Value::UnionMap(value) => value.ctx(),
            Value::Aff(value) => value.ctx(),
            Value::PwAff(value) => value.ctx(),
            Value::MultiAff(value) => value.ctx(),
            Value::PwMultiAff(value) => value.ctx(),
            Value::UnionPwAff(value) => value.ctx(),
            Value::UnionPwMultiAff(value) => value.ctx(),
            Value::MultiUnionPwAff(value) => value.ctx(),
        }
    }
}

impl fmt::Display for Value {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Value::Set(value) => value.fmt(formatter),
            Value::Map(value) => value.fmt(formatter),
            Value::UnionSet(value) => value.fmt(formatter),
            Value::UnionMap(value) => value.fmt(formatter),
            Value::Aff(value) => value.fmt(formatter),
            Value::PwAff(value) => value.fmt(formatter),
            Value::MultiAff(value) => value.fmt(formatter),
            Value::PwMultiAff(value) => value.fmt(formatter),
            Value::UnionPwAff(value) => value.fmt(formatter),
            Value::UnionPwMultiAff(value) => value.fmt(formatter),
            Value::MultiUnionPwAff(value) => value.fmt(formatter),
        }
    }
}

impl fmt::Debug for Value {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_tuple(match self {
                Value::Set(_) => "Set",
                Value::Map(_) => "Map",
                Value::UnionSet(_) => "UnionSet",
                Value::UnionMap(_) => "UnionMap",
                Value::Aff(_) => "Aff",
                Value::PwAff(_) => "PwAff",
                Value::MultiAff(_) => "MultiAff",
                Value::PwMultiAff(_) => "PwMultiAff",
                Value::UnionPwAff(_) => "UnionPwAff",
                Value::UnionPwMultiAff(_) => "UnionPwMultiAff",
                Value::MultiUnionPwAff(_) => "MultiUnionPwAff",
            })
            .field(&self.to_string())
            .finish()
    }
}
