//! Set parsing, formatting, and operator implementations.

use std::fmt;
use std::fmt::Write as _;
use std::ops::BitOr;

use crate::aff::structural::parse_aff_expression_with_locals;
use crate::private::coeff::DenseMatrix;
use crate::private::format::{DefaultFormat, FormatSink, write_default};
use crate::private::int::Integer;
use crate::private::relation::{BasicRelationData, RelationData};
use crate::private::shared::CowHandle;
use crate::private::syntax::lexer::{Symbol, TokenKind};
use crate::private::syntax::parser::Parser;
use crate::space::{
    parse_relation_open, parse_relation_piece_space, with_printed_dim_names,
    write_relation_disjunction_space, write_relation_space,
};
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
            |_| self.payload().is_rational(),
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
            |piece| !pieces.is_empty() && pieces[piece].get().is_rational(),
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
        merged = merged.merge_scoped(constraint.expression.domain_local_space());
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

pub(crate) fn write_basic_relation<W: fmt::Write + ?Sized>(
    space: &crate::Space,
    data: &BasicRelationData,
    names: &crate::space::PrintedDimNames,
    sink: &mut FormatSink<'_, W>,
) -> fmt::Result {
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
        sink.write_str(": ")?;
    }
    write_c_constraints(data, &local, false, sink)?;
    if !unknowns.is_empty() {
        sink.write_str(")")?;
    }
    Ok(())
}

pub(crate) fn format_basic_relation_dump(space: &crate::Space, data: &BasicRelationData) -> String {
    let mut output = String::new();
    write_relation_space(
        space,
        1,
        |_| data.layout().division_count(),
        |_| data.is_rational(),
        &mut FormatSink::new(&mut output),
        |sink, _, names| write_basic_relation_dump(data, space, names, sink),
    )
    .expect("formatting into String cannot fail");
    output
}

pub(crate) fn format_relation_dump(space: &crate::Space, data: &RelationData) -> String {
    let pieces = data.pieces();
    let mut output = String::new();
    let universe = data.plain_is_universe();
    write_relation_disjunction_space(
        space,
        pieces
            .first()
            .is_some_and(|piece| piece.get().is_rational()),
        !universe,
        &mut FormatSink::new(&mut output),
        |sink| {
            if pieces.is_empty() {
                return sink.write_str("false");
            }
            for (index, piece) in pieces.iter().enumerate() {
                if index != 0 {
                    sink.write_str(" or ")?;
                }
                let piece = piece.get();
                let parenthesize =
                    pieces.len() > 1 && piece.equalities().rows() + piece.inequalities().rows() > 1;
                if parenthesize {
                    sink.write_str("(")?;
                }
                with_printed_dim_names(space, piece.layout().division_count(), |names| {
                    write_basic_relation_dump(piece, space, names, sink)
                })?;
                if parenthesize {
                    sink.write_str(")")?;
                }
            }
            Ok(())
        },
    )
    .expect("formatting into String cannot fail");
    output
}

fn write_basic_relation_dump<W: fmt::Write + ?Sized>(
    data: &BasicRelationData,
    space: &crate::Space,
    names: &crate::space::PrintedDimNames,
    sink: &mut FormatSink<'_, W>,
) -> fmt::Result {
    let local = data.local_space(space.clone());
    if data.layout().division_count() != 0 {
        sink.write_str("exists (")?;
        for div in 0..data.layout().division_count() {
            if div != 0 {
                sink.write_str(", ")?;
            }
            sink.write_str(&names.divisions[div])?;
            let definition = data.divisions().row(div);
            if definition[0].is_zero() {
                continue;
            }
            sink.write_str(" = floor((")?;
            write_raw_affine_row(&local, &definition[1..], div, sink)?;
            sink.write_str(")/")?;
            sink.write_display(&definition[0])?;
            sink.write_str(")")?;
        }
        sink.write_str(": ")?;
    }
    write_c_constraints(data, &local, true, sink)?;
    if data.layout().division_count() != 0 {
        sink.write_str(")")?;
    }
    Ok(())
}

fn write_c_constraints<W: fmt::Write + ?Sized>(
    data: &BasicRelationData,
    local: &LocalSpace,
    dump: bool,
    sink: &mut FormatSink<'_, W>,
) -> fmt::Result {
    let mut first = true;
    for (index, row) in data
        .equalities()
        .data()
        .chunks(data.equalities().cols())
        .enumerate()
        .rev()
    {
        let Some(last) = row.iter().rposition(|value| !value.is_zero()) else {
            if index + 1 != data.equalities().rows() {
                sink.write_str(" and ")?;
            }
            sink.write_str("0 = 0")?;
            continue;
        };
        if !first {
            sink.write_str(" and ")?;
        }
        let mut value = row.to_vec();
        if value[last].sign() != std::cmp::Ordering::Less {
            for coefficient in &mut value {
                coefficient.neg_assign();
            }
        }
        if dump || !write_eq_mod_constraint(data, local, &mut value, last, sink)? {
            write_solved_constraint(
                local,
                &mut value,
                last,
                "=",
                if dump {
                    0
                } else {
                    data.layout().division_count()
                },
                sink,
            )?;
        }
        first = false;
    }

    if !dump {
        data.sort_inequalities_by(compare_constraint_rows);
    }
    let inequality_table = data.inequalities();
    let inequalities = inequality_table
        .data()
        .chunks(inequality_table.cols())
        .collect::<Vec<_>>();
    for (index, row) in inequalities.iter().enumerate() {
        let Some(last) = row.iter().rposition(|value| !value.is_zero()) else {
            continue;
        };
        if !dump && last >= data.layout().divisions().start {
            let constraint = Constraint::from_row(
                crate::low_level::constraint::ConstraintKind::Inequality,
                local.clone(),
                row,
            );
            if !local.division_is_marked_unknown(last - data.layout().divisions().start)
                && constraint.is_div_constraint()
            {
                continue;
            }
        }
        if !first {
            sink.write_str(" and ")?;
        }
        let sign = row[last].sign();
        let mut value = row.to_vec();
        if sign != std::cmp::Ordering::Less {
            for coefficient in &mut value {
                coefficient.neg_assign();
            }
        }
        let strict = !data.is_rational() && row[0] == Integer::from(-1);
        if strict {
            value[0].assign_i64(0);
        }
        let combine = inequalities
            .get(index + 1)
            .is_some_and(|next| !dump && next_is_opposite(data, local, row, next, last));
        let operator = constraint_operator(if combine { sign.reverse() } else { sign }, strict);
        if combine {
            value[last].assign_i64(0);
            write_raw_affine_row(local, &value, data.layout().division_count(), sink)?;
            sink.write_str(" ")?;
            sink.write_str(operator)?;
            sink.write_str(" ")?;
            first = true;
        } else {
            write_solved_constraint(
                local,
                &mut value,
                last,
                operator,
                if dump {
                    0
                } else {
                    data.layout().division_count()
                },
                sink,
            )?;
            first = false;
        }
    }
    Ok(())
}

fn write_eq_mod_constraint<W: fmt::Write + ?Sized>(
    data: &BasicRelationData,
    local: &LocalSpace,
    row: &mut [Integer],
    last: usize,
    sink: &mut FormatSink<'_, W>,
) -> Result<bool, fmt::Error> {
    if last < data.layout().divisions().start {
        return Ok(false);
    }
    let div = last - data.layout().divisions().start;
    let definition = data.divisions().row(div);
    let modulus = &definition[0];
    if modulus.is_zero() || !row[last].is_divisible_by(modulus) {
        return Ok(false);
    }

    let mut multiplier = row[last].clone();
    multiplier.div_exact_assign(modulus);
    if multiplier.sign() == std::cmp::Ordering::Less {
        multiplier.neg_assign();
    }
    if !multiplier.is_one() {
        sink.write_display(&multiplier)?;
        sink.write_str("*(")?;
    }
    sink.write_str("(")?;
    write_raw_affine_row(local, &definition[1..], div, sink)?;
    sink.write_str(") mod ")?;
    sink.write_display(modulus)?;
    if !multiplier.is_one() {
        sink.write_str(")")?;
    }
    sink.write_str(" = ")?;

    for index in 0..last {
        row[index].neg_assign();
        row[index].add_mul(&multiplier, &definition[1 + index]);
    }
    row[last].assign_i64(0);
    write_raw_affine_row(local, row, data.layout().division_count(), sink)?;
    Ok(true)
}

fn compare_constraint_rows(left: &[Integer], right: &[Integer]) -> std::cmp::Ordering {
    let left_last = left[1..].iter().rposition(|value| !value.is_zero());
    let right_last = right[1..].iter().rposition(|value| !value.is_zero());
    left_last
        .cmp(&right_last)
        .then_with(|| match (left_last, right_last) {
            (Some(left_last), Some(right_last)) => left[1 + left_last]
                .cmp_abs(&right[1 + right_last])
                .then_with(|| right[1 + right_last].cmp(&left[1 + left_last])),
            _ => std::cmp::Ordering::Equal,
        })
        .then_with(|| left[1..].cmp(&right[1..]))
}

fn next_is_opposite(
    data: &BasicRelationData,
    local: &LocalSpace,
    row: &[Integer],
    next: &[Integer],
    last: usize,
) -> bool {
    if next.iter().rposition(|value| !value.is_zero()) != Some(last) {
        return false;
    }
    if last >= data.layout().divisions().start {
        let div = last - data.layout().divisions().start;
        let constraint = Constraint::from_row(
            crate::low_level::constraint::ConstraintKind::Inequality,
            local.clone(),
            next,
        );
        if !local.division_is_marked_unknown(div) && constraint.is_div_constraint() {
            return false;
        }
    }
    row[last].cmp_abs(&next[last]) == std::cmp::Ordering::Equal && row[last] != next[last]
}

fn constraint_operator(sign: std::cmp::Ordering, strict: bool) -> &'static str {
    match (sign, strict) {
        (std::cmp::Ordering::Less, true) => "<",
        (std::cmp::Ordering::Less, false) => "<=",
        (_, true) => ">",
        (_, false) => ">=",
    }
}

fn write_solved_constraint<W: fmt::Write + ?Sized>(
    local: &LocalSpace,
    row: &mut [Integer],
    last: usize,
    operator: &str,
    available_divs: usize,
    sink: &mut FormatSink<'_, W>,
) -> fmt::Result {
    if row[last].sign() == std::cmp::Ordering::Less {
        row[last].neg_assign();
    }
    let mut term = vec![Integer::zero(); row.len()];
    term[last].assign(&row[last]);
    write_raw_affine_row(local, &term, available_divs, sink)?;
    sink.write_str(" ")?;
    sink.write_str(operator)?;
    sink.write_str(" ")?;
    row[last].assign_i64(0);
    write_raw_affine_row(local, row, available_divs, sink)
}

fn write_raw_affine_row<W: fmt::Write + ?Sized>(
    local: &LocalSpace,
    row: &[Integer],
    available_divs: usize,
    sink: &mut FormatSink<'_, W>,
) -> fmt::Result {
    let constraint = Constraint::from_row(
        crate::low_level::constraint::ConstraintKind::Inequality,
        local.clone(),
        row,
    );
    crate::aff::structural::write_linear_affine_expression(&constraint.aff(), available_divs, sink)
}

#[cfg(test)]
mod tests {
    use crate::{Aff, Context, Map, Set};

    #[test]
    fn internal_parser_accepts_current_relation_rendering() {
        let context = Context::new();

        let aff = Aff::parse(&context, "[n] -> { [i] -> [(floor((i + n)/2))] }").unwrap();
        let aff_roundtrip = Aff::parse(&context, &aff.to_string()).unwrap();
        assert!(aff.plain_is_equal(&aff_roundtrip));

        let set = Set::parse(
            &context,
            "[n] -> { S[i] : 0 <= i < n and i mod 2 = 0; S[i] : i = n }",
        )
        .unwrap();
        let _ = Set::parse(&context, &set.to_string()).unwrap();

        let map = Map::parse(&context, "{ [i] -> [j] : j = floor((i + 1)/2) and j >= 0 }").unwrap();
        let _ = Map::parse(&context, &map.to_string()).unwrap();

        let _ = Set::parse(
            &context,
            "{ S[i, j] : j = 2i + 1 and (0 <= i <= 3 or 8 <= i <= 10) }",
        )
        .unwrap();
        let existential =
            Set::parse(&context, "{ [i] : exists (q : 2q <= i and i <= 2q + 1) }").unwrap();
        let printed = existential.to_string();
        assert!(printed.contains("exists ("), "{printed}");
        let _ = Set::parse(&context, &printed).unwrap();
    }
}
