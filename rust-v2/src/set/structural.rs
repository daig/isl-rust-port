//! Set parsing, formatting, and operator implementations.

use std::fmt;
use std::fmt::Write as _;
use std::ops::BitOr;

use crate::aff::structural::parse_aff_expression_with_locals;
use crate::private::coeff::DenseMatrix;
use crate::private::format::{DefaultFormat, FormatSink, write_default};
use crate::private::relation::{BasicRelationData, RelationData};
use crate::private::shared::CowHandle;
use crate::private::syntax::lexer::{Symbol, TokenKind};
use crate::private::syntax::parser::Parser;
use crate::space::{parse_relation_open, parse_relation_piece_space, write_relation_space};
use crate::{
    Aff, BasicSet, Constraint, Context, Dyn, LocalSpace, MapSpace, Parse, ParseError, Set,
    SetSpace, Space, TupleSpec,
};

impl<S: TupleSpec> DefaultFormat for BasicSet<S> {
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

impl<S: TupleSpec> DefaultFormat for Set<S> {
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

impl<S: TupleSpec> fmt::Display for BasicSet<S> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_default(self, formatter)
    }
}

impl<S: TupleSpec> fmt::Debug for BasicSet<S> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("BasicSet(")?;
        fmt::Display::fmt(self, formatter)?;
        formatter.write_str(")")
    }
}

impl<S: TupleSpec> fmt::Display for Set<S> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_default(self, formatter)
    }
}

impl<S: TupleSpec> fmt::Debug for Set<S> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("Set(")?;
        fmt::Display::fmt(self, formatter)?;
        formatter.write_str(")")
    }
}

impl<S: TupleSpec> BitOr<BasicSet<S>> for BasicSet<S> {
    type Output = Set<S>;

    fn bitor(self, right: BasicSet<S>) -> Self::Output {
        self.union(right)
    }
}

impl<S: TupleSpec> BitOr<Set<S>> for Set<S> {
    type Output = Set<S>;

    fn bitor(self, right: Set<S>) -> Self::Output {
        self.union(right)
    }
}

impl Parse for BasicSet<Dyn> {
    fn parse(ctx: &Context, text: &str) -> Result<Self, ParseError> {
        crate::private::syntax::parse_complete(text, "basic set", |parser| {
            let (space, pieces) = parse_relation(ctx, parser)?;
            if !space.is_set() || pieces.len() > 1 {
                let token = parser.peek()?;
                return Err(unexpected(parser, token, "one basic-set conjunction"));
            }
            let space = SetSpace::from_valid_space(space);
            let payload = pieces.into_iter().next().unwrap_or_else(|| {
                CowHandle::new(BasicRelationData::empty(crate::set::model::set_layout(
                    &space, 0,
                )))
            });
            Ok(BasicSet::from_parts(space, payload))
        })
    }
}

impl Parse for Set<Dyn> {
    fn parse(ctx: &Context, text: &str) -> Result<Self, ParseError> {
        crate::private::syntax::parse_complete(text, "set", |parser| {
            let (space, pieces) = parse_relation(ctx, parser)?;
            if !space.is_set() {
                let token = parser.peek()?;
                return Err(unexpected(parser, token, "a set relation"));
            }
            Ok(Set::new(
                SetSpace::from_valid_space(space),
                RelationData::from_pieces(pieces, false),
            ))
        })
    }
}

pub(crate) fn parse_relation(
    ctx: &Context,
    parser: &mut Parser<'_>,
) -> Result<(Space, Vec<CowHandle<BasicRelationData>>), ParseError> {
    let header = parse_relation_open(ctx, parser)?;
    let mut common_space = None;
    let mut pieces = Vec::new();
    loop {
        let space = parse_relation_piece_space(ctx, parser, &header)?;
        if let Some(common) = common_space.as_ref() {
            if common != &space {
                let token = parser.peek()?;
                return Err(unexpected(
                    parser,
                    token,
                    "the same relation space in every piece",
                ));
            }
        } else {
            common_space = Some(space.clone());
        }
        let alternatives = if parser.eat(Symbol::Colon)? {
            parse_condition(ctx, parser, &space)?
        } else {
            vec![Vec::new()]
        };
        for conjunction in alternatives {
            pieces.push(CowHandle::new(build_piece(&space, conjunction)));
        }
        if parser.eat(Symbol::Semicolon)? {
            continue;
        }
        parser.expect_symbol(Symbol::RightBrace)?;
        break;
    }
    Ok((
        common_space.expect("a relation contains at least one tuple piece"),
        pieces,
    ))
}

#[derive(Clone)]
struct PendingConstraint {
    expression: Aff<Dyn>,
    equality: bool,
    strict: bool,
}

fn parse_condition(
    ctx: &Context,
    parser: &mut Parser<'_>,
    space: &Space,
) -> Result<Vec<Vec<PendingConstraint>>, ParseError> {
    parse_condition_with_locals(ctx, parser, space, &[])
}

fn parse_condition_with_locals(
    ctx: &Context,
    parser: &mut Parser<'_>,
    space: &Space,
    locals: &[String],
) -> Result<Vec<Vec<PendingConstraint>>, ParseError> {
    if matches!(parser.peek()?.kind, TokenKind::Identifier("exists")) {
        parser.next()?;
        let parenthesized = parser.eat(Symbol::LeftParen)?;
        let mut nested = locals.to_vec();
        loop {
            let (name, _) = parser.expect_name()?;
            nested.push(name.to_owned());
            if !parser.eat(Symbol::Comma)? {
                break;
            }
        }
        parser.expect_symbol(Symbol::Colon)?;
        let result = parse_condition_with_locals(ctx, parser, space, &nested)?;
        if parenthesized {
            parser.expect_symbol(Symbol::RightParen)?;
        }
        return Ok(result);
    }
    let mut alternatives = parse_conjunction(ctx, parser, space, locals)?;
    while eat_word_or_symbol(parser, "or", Symbol::Or)? {
        alternatives.extend(parse_conjunction(ctx, parser, space, locals)?);
    }
    Ok(alternatives)
}

fn parse_conjunction(
    ctx: &Context,
    parser: &mut Parser<'_>,
    space: &Space,
    locals: &[String],
) -> Result<Vec<Vec<PendingConstraint>>, ParseError> {
    let mut alternatives = parse_comparison(ctx, parser, space, locals)?;
    while eat_word_or_symbol(parser, "and", Symbol::And)? {
        let right = parse_comparison(ctx, parser, space, locals)?;
        alternatives = dnf_and(alternatives, right);
    }
    Ok(alternatives)
}

fn parse_comparison(
    ctx: &Context,
    parser: &mut Parser<'_>,
    space: &Space,
    locals: &[String],
) -> Result<Vec<Vec<PendingConstraint>>, ParseError> {
    if parser.peek()?.kind == TokenKind::Symbol(Symbol::LeftParen) {
        let checkpoint = parser.checkpoint();
        parser.next()?;
        if let Ok(grouped) = parse_condition_with_locals(ctx, parser, space, locals) {
            if parser.eat(Symbol::RightParen)? {
                return Ok(grouped);
            }
        }
        parser.restore(checkpoint);
    }
    if matches!(parser.peek()?.kind, TokenKind::Identifier("true")) {
        parser.next()?;
        return Ok(vec![Vec::new()]);
    }
    if matches!(parser.peek()?.kind, TokenKind::Identifier("false")) {
        parser.next()?;
        return Ok(Vec::new());
    }
    let mut left = parse_aff_expression_with_locals(ctx, parser, space, locals)?;
    let mut result = vec![Vec::new()];
    let mut compared = false;
    while let Some(operator) = comparison_operator(parser)? {
        compared = true;
        let right = parse_aff_expression_with_locals(ctx, parser, space, locals)?;
        result = dnf_and(
            result,
            comparison_constraints(left, right.clone(), operator),
        );
        left = right;
    }
    if !compared {
        let token = parser.peek()?;
        return Err(unexpected(parser, token, "an affine comparison"));
    }
    Ok(result)
}

#[derive(Clone, Copy)]
enum Comparison {
    Equal,
    NotEqual,
    Greater,
    GreaterEqual,
    Less,
    LessEqual,
}

fn comparison_operator(parser: &mut Parser<'_>) -> Result<Option<Comparison>, ParseError> {
    let symbols = [
        (Symbol::Equal, Comparison::Equal),
        (Symbol::EqualEqual, Comparison::Equal),
        (Symbol::NotEqual, Comparison::NotEqual),
        (Symbol::Greater, Comparison::Greater),
        (Symbol::GreaterEqual, Comparison::GreaterEqual),
        (Symbol::Less, Comparison::Less),
        (Symbol::LessEqual, Comparison::LessEqual),
    ];
    for (symbol, operator) in symbols {
        if parser.eat(symbol)? {
            return Ok(Some(operator));
        }
    }
    Ok(None)
}

fn comparison_constraints(
    left: Aff<Dyn>,
    right: Aff<Dyn>,
    operator: Comparison,
) -> Vec<Vec<PendingConstraint>> {
    let ge = |left: Aff<Dyn>, right: Aff<Dyn>, strict| PendingConstraint {
        expression: left.sub(right),
        equality: false,
        strict,
    };
    match operator {
        Comparison::Equal => vec![vec![PendingConstraint {
            expression: left.sub(right),
            equality: true,
            strict: false,
        }]],
        Comparison::NotEqual => vec![
            vec![ge(left.clone(), right.clone(), true)],
            vec![ge(right, left, true)],
        ],
        Comparison::Greater => vec![vec![ge(left, right, true)]],
        Comparison::GreaterEqual => vec![vec![ge(left, right, false)]],
        Comparison::Less => vec![vec![ge(right, left, true)]],
        Comparison::LessEqual => vec![vec![ge(right, left, false)]],
    }
}

fn dnf_and(
    left: Vec<Vec<PendingConstraint>>,
    right: Vec<Vec<PendingConstraint>>,
) -> Vec<Vec<PendingConstraint>> {
    let mut result = Vec::new();
    for lhs in &left {
        for rhs in &right {
            let mut conjunction = lhs.clone();
            conjunction.extend(rhs.iter().cloned());
            result.push(conjunction);
        }
    }
    result
}

fn build_piece(space: &Space, constraints: Vec<PendingConstraint>) -> BasicRelationData {
    let mut merged = if space.is_map() {
        LocalSpace::from(space.clone()).wrap()
    } else {
        LocalSpace::from(space.clone())
    };
    for constraint in &constraints {
        merged = merged.intersect(constraint.expression.domain_local_space());
    }
    let divisions = merged.dim(crate::LocalSpaceDim::Div);
    let layout = if space.is_set() {
        crate::set::model::set_layout(&SetSpace::<Dyn>::from_valid_space(space.clone()), divisions)
    } else {
        crate::map::map_layout(
            &MapSpace::<Dyn, Dyn>::from_valid_space(space.clone()),
            divisions,
        )
    };
    let mut data = BasicRelationData::from_tables(
        layout,
        merged.division_table().clone(),
        DenseMatrix::zero(0, layout.constraint_cols()),
        DenseMatrix::zero(0, layout.constraint_cols()),
    );
    for constraint in constraints {
        let expression = constraint.expression.align_to_local(merged.clone());
        let mut row = expression.coefficient_row()[1..].to_vec();
        if constraint.strict {
            row[0].add_i64_assign(-1);
        }
        if constraint.equality {
            data.add_equality(&row);
        } else {
            data.add_inequality(&row);
        }
    }
    data
}

fn eat_word_or_symbol(
    parser: &mut Parser<'_>,
    word: &str,
    symbol: Symbol,
) -> Result<bool, ParseError> {
    if parser.eat(symbol)? {
        return Ok(true);
    }
    if matches!(parser.peek()?.kind, TokenKind::Identifier(found) if found == word) {
        parser.next()?;
        return Ok(true);
    }
    Ok(false)
}

fn unexpected(
    parser: &Parser<'_>,
    token: crate::private::syntax::lexer::Token<'_>,
    expected: &str,
) -> ParseError {
    parser.error(
        crate::ParseErrorKind::UnexpectedToken {
            expected: expected.to_owned(),
            found: token.description(),
        },
        token.span,
    )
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

#[cfg(test)]
mod tests {
    use crate::{Aff, Context, Map, Set};

    #[test]
    fn parses_and_reprints_affine_set_and_map_families() {
        let context = Context::new();

        let aff = Aff::parse(&context, "[n] -> { [i] -> [(floor((i + n)/2))] }").unwrap();
        let aff_roundtrip = Aff::parse(&context, &aff.to_string()).unwrap();
        assert!(aff.plain_is_equal(&aff_roundtrip));

        let set = Set::parse(
            &context,
            "[n] -> { S[i] : 0 <= i < n and i mod 2 = 0; S[i] : i = n }",
        )
        .unwrap();
        let set_roundtrip = Set::parse(&context, &set.to_string()).unwrap();
        assert!(set.plain_is_equal(&set_roundtrip));

        let map = Map::parse(&context, "{ [i] -> [j] : j = floor((i + 1)/2) and j >= 0 }").unwrap();
        let map_roundtrip = Map::parse(&context, &map.to_string()).unwrap();
        assert!(map.plain_is_equal(&map_roundtrip));

        let _ = Set::parse(
            &context,
            "{ S[i, j] : j = 2i + 1 and (0 <= i <= 3 or 8 <= i <= 10) }",
        )
        .unwrap();
        let existential =
            Set::parse(&context, "{ [i] : exists (q : 2q <= i and i <= 2q + 1) }").unwrap();
        let printed = existential.to_string();
        assert!(printed.contains("exists ("), "{printed}");
        let reparsed = Set::parse(&context, &printed).unwrap();
        assert!(existential.plain_is_equal(&reparsed));
    }
}
