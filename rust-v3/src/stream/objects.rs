use super::grammar::{Env, Input, checked_set, closing, definition, next_tuple, tuple, value};
use super::{Char, Ident, Stream, Token, TokenKind, Value};
use crate::int::Int;
use crate::{
    Aff, AstExpr, AstNode, BasicMap, BasicSet, Constraint, ConstraintKind, Context, FixedBox, Id,
    IntVec, LocalSpace, Map, MapSpace, MultiAff, MultiId, MultiPwAff, MultiUnionPwAff, MultiVal,
    ParseError, ParseResult, Point, PwAff, PwMultiAff, Schedule, ScheduleConstraints, Set,
    SetSpace, Space, SpaceDim, UnionAccessInfo, UnionMap, UnionPwAff, UnionPwMultiAff, UnionSet,
    Val,
};
#[cfg(feature = "polynomial")]
use crate::{
    PwQPolynomial, PwQPolynomialFold, QPolynomial, QPolynomialFold, UnionPwQPolynomial,
    UnionPwQPolynomialFold,
};
use std::io::BufRead;

use TokenKind::{EqEq, Ge, Le, Or, Rat, To};

/// An object whose type was inferred from the input syntax.
#[cfg(feature = "stream")]
#[derive(Debug)]
#[non_exhaustive]
pub enum StreamObj {
    Val(Val),
    Set(Set),
    Map(Map),
    UnionSet(UnionSet),
    UnionMap(UnionMap),
    PwMultiAff(PwMultiAff),
    Schedule(Schedule),
    #[cfg(feature = "polynomial")]
    PwQPolynomial(PwQPolynomial),
    #[cfg(feature = "polynomial")]
    UnionPwQPolynomial(UnionPwQPolynomial),
    #[cfg(feature = "polynomial")]
    PwQPolynomialFold(PwQPolynomialFold),
    #[cfg(feature = "polynomial")]
    UnionPwQPolynomialFold(UnionPwQPolynomialFold),
}

macro_rules! readers {
    ($ty:ident, $read:ident, $parser:expr) => {
        impl Stream<'_> {
            #[doc = concat!("Read one ", stringify!($ty), " from the stream.")]
            ///
            /// # Errors
            ///
            /// Returns an error for invalid input, unsupported syntax, I/O failure or interruption.
            #[track_caller]
            pub fn $read(&mut self) -> ParseResult<$ty> {
                $parser(self)
            }
        }

        impl $ty {
            #[doc = concat!("Parse a ", stringify!($ty), " from a string.")]
            ///
            /// # Errors
            ///
            /// Returns an error for invalid input, trailing tokens, unsupported syntax or interruption.
            #[track_caller]
            pub fn read_from_str(ctx: &Context, input: &str) -> ParseResult<Self> {
                let mut stream = Stream::new_str(ctx, input);
                let result = stream.$read()?;
                if !stream.is_empty()? {
                    return Err(stream.error("unexpected trailing token"));
                }
                Ok(result)
            }

            #[doc = concat!("Read one ", stringify!($ty), " from a buffered reader.")]
            ///
            /// # Errors
            ///
            /// Returns an error for invalid input, unsupported syntax, I/O failure or interruption.
            #[track_caller]
            pub fn read_from<R: BufRead>(ctx: &Context, reader: R) -> ParseResult<Self> {
                Stream::new_buf_read(ctx, reader).$read()
            }
        }
    };
}

readers!(Id, read_id, Stream::parse_id);
readers!(Val, read_val, Stream::parse_val);
readers!(IntVec, read_int_vec, Stream::parse_vec);
readers!(Space, read_space, Stream::parse_space);
readers!(Point, read_point, Stream::parse_point);
readers!(Set, read_set, Stream::parse_set);
readers!(Map, read_map, Stream::parse_map);
readers!(BasicSet, read_basic_set, Stream::parse_basic_set);
readers!(BasicMap, read_basic_map, Stream::parse_basic_map);
readers!(UnionSet, read_union_set, Stream::parse_union_set);
readers!(UnionMap, read_union_map, Stream::parse_union_map);
readers!(MultiVal, read_multi_val, Stream::parse_multi_val);
readers!(MultiId, read_multi_id, Stream::parse_multi_id);
readers!(Aff, read_aff, Stream::parse_aff);
readers!(PwAff, read_pw_aff, Stream::parse_pw_aff);
readers!(MultiAff, read_multi_aff, Stream::parse_multi_aff);
readers!(PwMultiAff, read_pw_multi_aff, Stream::parse_pw_multi_aff);
readers!(MultiPwAff, read_multi_pw_aff, Stream::parse_multi_pw_aff);
readers!(UnionPwAff, read_union_pw_aff, Stream::parse_union_pw_aff);
readers!(
    UnionPwMultiAff,
    read_union_pw_multi_aff,
    Stream::parse_union_pw_multi_aff
);
readers!(
    MultiUnionPwAff,
    read_multi_union_pw_aff,
    Stream::parse_multi_union_pw_aff
);
readers!(FixedBox, read_fixed_box, Stream::parse_fixed_box);
readers!(Schedule, read_schedule, Stream::parse_schedule);
readers!(
    ScheduleConstraints,
    read_schedule_constraints,
    Stream::parse_schedule_constraints
);
readers!(
    UnionAccessInfo,
    read_union_access_info,
    Stream::parse_union_access_info
);
readers!(AstExpr, read_ast_expr, Stream::parse_ast_expr);
readers!(AstNode, read_ast_node, Stream::parse_ast_node);
#[cfg(feature = "polynomial")]
readers!(QPolynomial, read_qpolynomial, Stream::parse_qpolynomial);
#[cfg(feature = "polynomial")]
readers!(
    QPolynomialFold,
    read_qpolynomial_fold,
    Stream::parse_qpolynomial_fold
);
#[cfg(feature = "polynomial")]
readers!(
    PwQPolynomial,
    read_pw_qpolynomial,
    Stream::parse_pw_qpolynomial
);
#[cfg(feature = "polynomial")]
readers!(
    PwQPolynomialFold,
    read_pw_qpolynomial_fold,
    Stream::parse_pw_qpolynomial_fold
);
#[cfg(feature = "polynomial")]
readers!(
    UnionPwQPolynomial,
    read_union_pw_qpolynomial,
    Stream::parse_union_pw_qpolynomial
);
#[cfg(feature = "polynomial")]
readers!(
    UnionPwQPolynomialFold,
    read_union_pw_qpolynomial_fold,
    Stream::parse_union_pw_qpolynomial_fold
);

impl Stream<'_> {
    pub(super) fn parse_id(&mut self) -> ParseResult<Id> {
        let token = self.required()?;
        if token.kind() == Ident || token.kind() == TokenKind::String || token.is_keyword() {
            return Ok(self.ctx.id(token.as_str().unwrap_or_default()));
        }
        Err(token.error("expected identifier"))
    }

    pub(super) fn parse_val(&mut self) -> ParseResult<Val> {
        let mut tokens = Vec::new();
        self.value_factor(&mut tokens)?;
        if tokens.last().is_some_and(|t| t.kind() == Value) && self.peek_punct(b'/')? {
            tokens.push(self.required()?);
            self.value_factor(&mut tokens)?;
        }
        value(
            &self.ctx,
            Input {
                tokens: &tokens,
                end: self.offset,
            },
        )
    }

    fn value_factor(&mut self, tokens: &mut Vec<Token>) -> ParseResult<()> {
        let mut token = self.required()?;
        if matches!(token.kind(), Char('-' | '+')) {
            tokens.push(token);
            token = self.required()?;
        }
        let integer = token.kind() == Value;
        tokens.push(token);
        if integer && self.peek_punct(b'^')? {
            tokens.push(self.required()?);
            tokens.push(self.required()?);
        }
        Ok(())
    }

    fn signed(&mut self, same_line: bool) -> ParseResult<Int> {
        let token = self.next_number_token(same_line)?;
        match token.kind() {
            Char('-') => Ok(-self.next_number_token(same_line)?.int()?),
            Char('+') => self.next_number_token(same_line)?.int(),
            _ => token.int(),
        }
    }

    fn next_number_token(&mut self, same_line: bool) -> ParseResult<Token> {
        self.lex(same_line)?
            .ok_or_else(|| self.error("expected an integer"))
    }

    fn parse_vec(&mut self) -> ParseResult<IntVec> {
        let mut values = Vec::new();
        if self.peek_punct(b'[')? {
            self.eat(Char('['))?;
            if !self.eat_if_available(Char(']'))? {
                loop {
                    values.push(self.signed(false)?);
                    if !self.eat_if_available(Char(','))? {
                        break;
                    }
                }
                self.eat(Char(']'))?;
            }
        } else {
            let n = size(&self.required()?)?;
            for _ in 0..n {
                values.push(self.signed(false)?);
            }
        }
        Ok(IntVec::from_ints(&self.ctx, values))
    }

    pub(super) fn collect_group(&mut self, tokens: &mut Vec<Token>) -> ParseResult<()> {
        let open = self.required()?;
        let mut stack =
            vec![closing(open.kind()).ok_or_else(|| open.error("expected opening delimiter"))?];
        tokens.push(open);
        while !stack.is_empty() {
            let token = self.required()?;
            match token.kind() {
                end @ Char(')' | ']' | '}') => {
                    if stack.pop() != Some(end) {
                        return Err(token.error("mismatched closing delimiter"));
                    }
                }
                kind => {
                    if let Some(end) = closing(kind) {
                        if stack.len() == 128 {
                            return Err(token.error("delimiter nesting limit exceeded"));
                        }
                        stack.push(end);
                    }
                }
            }
            tokens.push(token);
        }
        Ok(())
    }

    pub(super) fn braced(&mut self) -> ParseResult<Vec<Token>> {
        let mut tokens = Vec::new();
        if self.peek_punct(b'[')? {
            self.collect_group(&mut tokens)?;
            let arrow = self.required()?;
            if arrow.kind() != To {
                return Err(arrow.error("expected '->' after parameters"));
            }
            tokens.push(arrow);
        }
        if !self.peek_punct(b'{')? {
            return Err(self.error("expected '{'"));
        }
        self.collect_group(&mut tokens)?;
        Ok(tokens)
    }

    fn parse_space(&mut self) -> ParseResult<Space> {
        let tokens = self.braced()?;
        let (params, names, body) = header(&self.ctx, &tokens, false)?;
        if body.tokens.len() == 1 && body.first() == Some(Char(':')) {
            return Ok(params);
        }
        let (left, entries, rest) = tuple(body, true)?;
        let mut names = names;
        let start = names.len();
        declare_space_names(&mut names, &entries)?;
        let domain = left.space(&params, &dimension_names(&names_of(&names[start..])));
        if rest.is_empty() {
            return Ok(domain.into_space());
        }
        if rest.first() != Some(To) {
            return Err(rest.error("expected '->'"));
        }
        let (right, entries, rest) = tuple(rest.tail(1), true)?;
        require_end(rest)?;
        let start = names.len();
        declare_space_names(&mut names, &entries)?;
        let range = right.space(&params, &dimension_names(&names_of(&names[start..])));
        Ok(MapSpace::from_domain_and_range(domain, range).into_space())
    }

    fn parse_point(&mut self) -> ParseResult<Point> {
        if self.peek_token()?.and_then(Token::as_str) == Some("void") {
            self.required()?;
            return Ok(Point::void(checked_set(self.ctx.params_space(0))));
        }
        let tokens = self.braced()?;
        let (params, names, body) = header(&self.ctx, &tokens, true)?;
        let (body, _) = rational(body);
        if matches!(body.tokens, [one, eq, zero] if one.int().is_ok_and(|n| n == 1) && eq.kind() == Char('=') && zero.int().is_ok_and(|n| n.is_zero()))
        {
            return Ok(Point::void(checked_set(params)));
        }
        let (shape, entries, rest) = tuple(body, false)?;
        if let [entry] = entries.as_slice()
            && matches!(entry.tokens, [one, eq, zero] if one.int().is_ok_and(|n| n == 1) && eq.kind() == Char('=') && zero.int().is_ok_and(|n| n.is_zero()))
        {
            require_end(rest)?;
            return Ok(Point::void(shape.space(&params, &[])));
        }
        let parameter_values = names.iter().map(|entry| entry.value.as_ref());
        let coordinates = entries
            .iter()
            .map(|entry| {
                let (name, expr) = definition(*entry)?;
                Ok((name.map(str::to_owned), expr))
            })
            .collect::<ParseResult<Vec<_>>>()?;
        let space = shape.space(
            &params,
            &dimension_names(
                &coordinates
                    .iter()
                    .map(|(name, _)| name.clone())
                    .collect::<Vec<_>>(),
            ),
        );
        if rest.first() == Some(Char(':'))
            && rest.tail(1).tokens.len() == 1
            && rest.tail(1).first() == Some(TokenKind::False)
        {
            return Ok(Point::void(space));
        }
        require_end(rest)?;
        let mut values = Vec::new();
        for entry in parameter_values {
            let entry = entry.ok_or_else(|| body.error("point parameter requires a coordinate"))?;
            values.push(value(&self.ctx, *entry)?);
        }
        for (_, entry) in coordinates {
            let entry = entry.ok_or_else(|| body.error("point requires a coordinate"))?;
            values.push(value(&self.ctx, entry)?);
        }
        point_from_values(space, &values, body)
    }

    fn parse_set(&mut self) -> ParseResult<Set> {
        if self.next_token_is(Value)? {
            let map = self.polylib()?;
            if !can_be_set(map.space()) {
                return Err(self.error("expected a set matrix"));
            }
            return map.range().map_err(Into::into);
        }
        let tokens = self.braced()?;
        self.read_set_members(relations(&self.ctx, &tokens)?)
    }

    fn read_set_members(&self, members: Vec<Relation>) -> ParseResult<Set> {
        let mut result: Option<Set> = None;
        for member in members {
            let set = match member {
                Relation::Set(set) => set,
                Relation::Map(map) if can_be_set(map.space()) => map.range()?,
                Relation::Map(_) => return Err(self.error("expected a set")),
            };
            result = Some(match result {
                Some(old) if old.space() == set.space() => old.union(set)?,
                Some(_) => return Err(self.error("incompatible set spaces")),
                None => set,
            });
        }
        result.ok_or_else(|| self.error("expected a set space"))
    }

    fn parse_map(&mut self) -> ParseResult<Map> {
        if self.next_token_is(Value)? {
            return self.polylib();
        }
        let tokens = self.braced()?;
        self.read_map_members(relations(&self.ctx, &tokens)?)
    }

    fn read_map_members(&self, members: Vec<Relation>) -> ParseResult<Map> {
        let mut result: Option<Map> = None;
        for member in members {
            let map = member.into_map();
            result = Some(match result {
                Some(old) if old.space() == map.space() => old.union(map)?,
                Some(_) => return Err(self.error("incompatible map spaces")),
                None => map,
            });
        }
        result.ok_or_else(|| self.error("expected a map space"))
    }

    fn parse_basic_set(&mut self) -> ParseResult<BasicSet> {
        let set = self.read_set()?;
        match set.n_basic_set() {
            0 => Ok(BasicSet::empty(checked_set(set.space().clone()))),
            1 => set
                .basic_sets()
                .next()
                .ok_or_else(|| self.error("expected basic set")),
            _ => Err(self.error("expected one basic set")),
        }
    }

    fn parse_basic_map(&mut self) -> ParseResult<BasicMap> {
        let map = self.read_map()?;
        match map.n_basic_map() {
            0 => Ok(BasicMap::empty(map.map_space())),
            1 => map
                .basic_maps()
                .next()
                .ok_or_else(|| self.error("expected basic map")),
            _ => Err(self.error("expected one basic map")),
        }
    }

    fn parse_union_set(&mut self) -> ParseResult<UnionSet> {
        if self.next_token_is(Value)? {
            let set = self.read_set()?;
            return Ok(UnionSet::empty(set.space().clone().params()).add_set(set));
        }
        let tokens = self.braced()?;
        let (params, names, body) = header(&self.ctx, &tokens, true)?;
        let (set, map) = relation_body(&params, &names, body)?;
        if !map.plain_is_empty() {
            return Err(self.error("expected union set"));
        }
        Ok(set)
    }

    fn parse_union_map(&mut self) -> ParseResult<UnionMap> {
        if self.next_token_is(Value)? {
            let map = self.read_map()?;
            if can_be_set(map.space()) && !map.plain_is_empty() {
                return Err(self.error("expected a map matrix"));
            }
            return Ok(UnionMap::empty(map.space().clone().params()).add_map(map));
        }
        let tokens = self.braced()?;
        let (params, names, body) = header(&self.ctx, &tokens, true)?;
        let (set, map) = relation_body(&params, &names, body)?;
        if !set.plain_is_empty() {
            return Err(self.error("expected union map"));
        }
        Ok(map)
    }

    fn matrix(&mut self) -> ParseResult<BasicMap> {
        let row = self.required()?;
        let col = self.next_number_token(true)?;
        let rows = size(&row)?;
        let cols = size(&col)?;
        if cols < 2 {
            return Err(col.error("invalid matrix width"));
        }
        let (out, input, local, param) = if let Some(out) = self.next_token_on_same_line()? {
            let out = size(&out)?;
            let input = size(&self.next_number_token(true)?)?;
            let local = size(&self.next_number_token(true)?)?;
            let param = size(&self.next_number_token(true)?)?;
            let width = [out, input, local, param]
                .into_iter()
                .try_fold(2_usize, usize::checked_add);
            if width != Some(cols) || self.next_token_on_same_line()?.is_some() {
                return Err(col.error("inconsistent matrix dimensions"));
            }
            (out, input, local, param)
        } else {
            (cols - 2, 0, 0, 0)
        };
        // Read the rows first, so a malformed header cannot cause a large allocation.
        let mut constraints = Vec::new();
        for _ in 0..rows {
            self.ctx.check_tick()?;
            let token = self.required()?;
            let row_type = match token.int()?.to_i64() {
                Some(0) if token.on_new_line() => ConstraintKind::Equality,
                Some(1) if token.on_new_line() => ConstraintKind::Inequality,
                _ => return Err(token.error("expected row type 0 or 1 at start of line")),
            };
            let mut values = Vec::new();
            for _ in 1..cols {
                values.push(self.signed(true)?);
            }
            if self.next_token_on_same_line()?.is_some() {
                return Err(self.error("unexpected extra matrix coefficient"));
            }
            constraints.push((row_type, values));
        }
        let space = self.ctx.map_space(param, input, out).into_space();
        let mut ls = LocalSpace::from(space.clone());
        if local > 4096 {
            return Err(col.error("too many local matrix dimensions"));
        }
        for _ in 0..local {
            self.ctx.check_tick()?;
            ls = ls.add_unknown();
        }
        let constraints = constraints
            .into_iter()
            .map(|(kind, values)| {
                let mut coefficients = Vec::with_capacity(cols - 1);
                coefficients.push(values[cols - 2].clone());
                coefficients.extend_from_slice(&values[out + input + local..cols - 2]);
                coefficients.extend_from_slice(&values[out..out + input]);
                coefficients.extend_from_slice(&values[..out]);
                coefficients.extend_from_slice(&values[out + input..out + input + local]);
                Constraint::new(ls.clone(), kind, IntVec::from_ints(&self.ctx, coefficients))
            })
            .collect();
        BasicMap::from_constraints(ls, constraints)
            .try_simplify_parsed()
            .map_err(Into::into)
    }

    fn polylib(&mut self) -> ParseResult<Map> {
        let first = self.required()?;
        if let Some(next) = self.next_token_on_same_line()? {
            self.push_token(next);
            self.push_token(first);
            return Ok(Map::from_basic_map(self.matrix()?));
        }
        let n = size(&first)?;
        if n == 0 {
            return Err(first.error("expected at least one basic matrix"));
        }
        let mut result = Map::from_basic_map(self.matrix()?);
        for _ in 1..n {
            let basic = self.matrix()?;
            if basic.space() != result.space() {
                return Err(self.error("incompatible component matrix dimensions"));
            }
            result = result.union(Map::from_basic_map(basic))?;
        }
        Ok(result)
    }

    fn parse_multi_val(&mut self) -> ParseResult<MultiVal> {
        self.parse_multi_literal(value)
            .map(|(space, values)| MultiVal::new(space, values))
    }

    fn parse_multi_id(&mut self) -> ParseResult<MultiId> {
        self.parse_multi_literal(|ctx, input| {
            if let [token] = input.tokens
                && let Some(name) = token.as_str().filter(|_| {
                    token.kind() == Ident || token.is_keyword() || token.kind() == TokenKind::String
                })
            {
                return Ok(ctx.id(name));
            }
            Err(input.error("expected identifier"))
        })
        .map(|(space, ids)| MultiId::new(space, ids))
    }

    fn parse_multi_literal<T>(
        &mut self,
        read: impl Fn(&Context, Input<'_>) -> ParseResult<T>,
    ) -> ParseResult<(SetSpace, Vec<T>)> {
        let tokens = self.braced()?;
        let (params, _, body) = header(&self.ctx, &tokens, false)?;
        let (shape, entries, rest) = tuple(body, false)?;
        require_end(rest)?;
        let values = entries
            .into_iter()
            .map(|entry| read(&self.ctx, entry))
            .collect::<ParseResult<Vec<_>>>()?;
        Ok((shape.space(&params, &[]), values))
    }

    fn parse_multi_pw_aff(&mut self) -> ParseResult<MultiPwAff> {
        let tokens = self.braced()?;
        let (params, names, body) = header(&self.ctx, &tokens, true)?;
        multi_piece(&params, &names, body)
    }

    fn parse_multi_aff(&mut self) -> ParseResult<MultiAff> {
        let multi = self.read_multi_pw_aff()?;
        if multi
            .explicit_domain()
            .is_some_and(|domain| !domain.plain_is_universe())
        {
            return Err(self.error("expected universe domain"));
        }
        let values = multi
            .iter()
            .map(|item| self.extract_aff(&item))
            .collect::<ParseResult<Vec<_>>>()?;
        Ok(MultiAff::new_in_space(multi.space().clone(), values))
    }

    fn extract_aff(&self, pw: &PwAff) -> ParseResult<Aff> {
        if let Some((domain, value)) = pw.pieces().next()
            && pw.len() == 1
            && domain.plain_is_universe()
        {
            return Ok(value);
        }
        Err(self.error("expected one affine expression on a universe domain"))
    }

    fn parse_aff(&mut self) -> ParseResult<Aff> {
        let multi = self.read_multi_aff()?;
        if multi.len() != 1 {
            return Err(self.error("expected one affine expression"));
        }
        Ok(multi.at(0).clone())
    }

    fn parse_pw_multi_aff(&mut self) -> ParseResult<PwMultiAff> {
        let tokens = self.braced()?;
        let (params, names, body) = header(&self.ctx, &tokens, true)?;
        let mut result: Option<PwMultiAff> = None;
        for part in pieces(body) {
            let member = PwMultiAff::from_multi_pw_aff(multi_piece(&params, &names, part)?)?;
            result = Some(match result {
                Some(old) if old.space() == member.space() => old.union_add(member)?,
                Some(_) => return Err(part.error("incompatible piece spaces")),
                None => member,
            });
        }
        result.ok_or_else(|| body.error("expected a tuple of affine expressions"))
    }

    fn parse_pw_aff(&mut self) -> ParseResult<PwAff> {
        let pw = self.read_pw_multi_aff()?;
        let n = pw
            .space()
            .tuple_dim(crate::aff::multi_result_tuple(pw.space()))
            .unwrap_or(0);
        if n != 1 {
            return Err(self.error("expected one affine expression"));
        }
        pw.pw_aff_at(0).map_err(Into::into)
    }

    fn parse_union_pw_multi_aff(&mut self) -> ParseResult<UnionPwMultiAff> {
        let tokens = self.braced()?;
        let (params, names, body) = header(&self.ctx, &tokens, true)?;
        let mut result = UnionPwMultiAff::empty(params.clone());
        for part in pieces(body) {
            let member = PwMultiAff::from_multi_pw_aff(multi_piece(&params, &names, part)?)?;
            for previous in result.entries() {
                if previous.space() != member.space()
                    && crate::aff::expression_domain_space(previous.space())
                        == crate::aff::expression_domain_space(member.space())
                    && !previous.domain()?.is_disjoint_from(member.domain()?)?
                {
                    return Err(part.error("overlapping domains with different output tuples"));
                }
            }
            result = result.union_add(UnionPwMultiAff::from_pw_multi_aff(member)?)?;
        }
        Ok(result)
    }

    fn parse_union_pw_aff(&mut self) -> ParseResult<UnionPwAff> {
        let tokens = self.braced()?;
        union_scalar(&self.ctx, &tokens, None)
    }

    fn parse_multi_union_pw_aff(&mut self) -> ParseResult<MultiUnionPwAff> {
        let mut tokens = Vec::new();
        let first = self.required()?;
        let start = first.kind();
        self.push_token(first);
        self.collect_union_tuple(&mut tokens)?;
        if start == Char('[') && self.peek_punct(b'-')? {
            let arrow = self.required()?;
            if arrow.kind() != To {
                return Err(arrow.error("expected parameter arrow"));
            }
            tokens.push(arrow);
            self.collect_union_tuple(&mut tokens)?;
        }
        let input = token_input(&tokens);
        let (params, names, body) = prefixed(&self.ctx, input, false)?;
        let (body, parenthesized) = if body.first() == Some(Char('(')) {
            let (body, rest) = body.group('(')?;
            require_end(rest)?;
            (body, true)
        } else {
            (body, false)
        };
        let (shape, entries, rest) = tuple(body, false)?;
        let members = entries
            .into_iter()
            .map(|entry| union_scalar(&self.ctx, entry.tokens, Some((&params, &names))))
            .collect::<ParseResult<Vec<_>>>()?;
        let explicit = if parenthesized && rest.first() == Some(Char(':')) {
            let domain_input = rest.tail(1);
            let (domain, maps) = if domain_input.first() == Some(Char('[')) {
                let (p, vars, body) = header(&self.ctx, domain_input.tokens, true)?;
                relation_body(&p, &vars, body)?
            } else {
                let (body, rest) = domain_input.group('{')?;
                require_end(rest)?;
                relation_body(&params, &names, body)?
            };
            let body = domain_input;
            if !maps.plain_is_empty() {
                return Err(body.error("expected union set"));
            }
            Some(domain)
        } else {
            require_end(rest)?;
            None
        };
        let params = if let Some(domain) = &explicit {
            super::yaml::append_params(&params, domain.parameter_space())?
        } else {
            params
        };
        let space = shape.space(&params, &[]);
        let explicit = explicit.map(|domain| domain.align_params(&params));
        let members: Vec<_> = members
            .into_iter()
            .map(|member| member.align_params(&params))
            .collect();
        if members.is_empty() {
            let domain = explicit.unwrap_or_else(|| {
                UnionSet::empty(params.clone()).add_set(Set::universe(checked_set(params)))
            });
            return Ok(MultiUnionPwAff::new(space, members, Some(domain)));
        }
        let multi = MultiUnionPwAff::new(space, members, None);
        if let Some(domain) = explicit {
            multi.intersect_domain(domain).map_err(Into::into)
        } else {
            Ok(multi)
        }
    }

    fn collect_union_tuple(&mut self, tokens: &mut Vec<Token>) -> ParseResult<()> {
        if self
            .peek_token()?
            .is_some_and(|t| t.kind() == Ident || t.is_keyword())
        {
            tokens.push(self.required()?);
        }
        self.collect_group(tokens)
    }

    /// Read an object and infer its type from the input.
    ///
    /// # Errors
    ///
    /// Returns an error for invalid input, unsupported syntax, I/O failure or interruption.
    #[cfg(feature = "stream")]
    #[track_caller]
    pub fn read_obj(&mut self) -> ParseResult<StreamObj> {
        self.parse_obj()
    }

    #[cfg(feature = "stream")]
    fn parse_obj(&mut self) -> ParseResult<StreamObj> {
        let first = self.required()?;
        let kind = first.kind();
        let schedule = if kind == Char('{') {
            let second = self.required()?;
            let schedule = second.as_str().is_some_and(schedule_key) && self.peek_punct(b':')?;
            self.push_token(second);
            schedule
        } else {
            first.as_str().is_some_and(schedule_key) && self.peek_punct(b':')?
        };
        self.push_token(first);
        if schedule {
            return self.read_schedule().map(StreamObj::Schedule);
        }
        if kind == Value {
            let first = self.required()?;
            let second = self.next_token()?;
            let matrix = second.as_ref().is_some_and(|next| next.kind() == Value);
            if let Some(token) = second {
                self.push_token(token);
            }
            self.push_token(first);
            if matrix {
                let map = self.polylib()?;
                return if map.space().dim(SpaceDim::In).unwrap_or(0) == 0 {
                    map.range().map(StreamObj::Set).map_err(Into::into)
                } else {
                    Ok(StreamObj::Map(map))
                };
            }
            return self.read_val().map(StreamObj::Val);
        }
        if matches!(kind, Char('-' | '+') | TokenKind::Nan | TokenKind::Infty) {
            return self.read_val().map(StreamObj::Val);
        }
        let tokens = self.braced()?;
        let (params, names, body) = header(&self.ctx, &tokens, true)?;
        if object_is_polynomial(body)? {
            #[cfg(feature = "polynomial")]
            return super::polynomial::read_object(&params, &names, body);
            #[cfg(not(feature = "polynomial"))]
            return Err(crate::ParseError::DisabledFeature("polynomial"));
        }
        let members = relation_members(&params, &names, body)?;
        let Some(first) = members.first() else {
            return Ok(StreamObj::UnionSet(UnionSet::empty(params)));
        };
        let is_map = first.space().is_map();
        if members
            .iter()
            .any(|member| member.space().is_map() != is_map)
        {
            return Err(body.error("mixed set and map objects"));
        }
        if members.iter().all(|member| member.space() == first.space()) {
            // Retain the concrete type and tuple metadata of an empty relation.
            return if is_map {
                self.read_map_members(members).map(StreamObj::Map)
            } else {
                self.read_set_members(members).map(StreamObj::Set)
            };
        }
        let (sets, maps) = relation_union(&params, members)?;
        if is_map {
            Ok(StreamObj::UnionMap(maps))
        } else {
            Ok(StreamObj::UnionSet(sets))
        }
    }
}

#[cfg(feature = "stream")]
fn schedule_key(key: &str) -> bool {
    matches!(
        key,
        "domain"
            | "extension"
            | "context"
            | "filter"
            | "guard"
            | "mark"
            | "leaf"
            | "sequence"
            | "set"
            | "contraction"
            | "expansion"
            | "schedule"
            | "child"
    )
}

fn size(token: &Token) -> ParseResult<usize> {
    token
        .int()?
        .to_u64()
        .and_then(|n| usize::try_from(n).ok())
        .filter(|&n| i32::try_from(n).is_ok())
        .ok_or_else(|| token.error("invalid dimension"))
}

pub(super) fn token_input(tokens: &[Token]) -> Input<'_> {
    Input {
        tokens,
        end: tokens.last().map_or(0, |t| t.offset() + 1),
    }
}

pub(super) fn require_end(input: Input<'_>) -> ParseResult<()> {
    if input.is_empty() {
        Ok(())
    } else {
        Err(input.error("unexpected token"))
    }
}

fn point_from_values(space: SetSpace, values: &[Val], input: Input<'_>) -> ParseResult<Point> {
    let mut denominator = Int::one();
    for v in values {
        let (_, d) = v
            .finite_parts()
            .ok_or_else(|| input.error("point coordinates must be finite"))?;
        denominator = &denominator * d;
    }
    let mut numerators = Vec::new();
    for v in values {
        let (n, d) = v
            .finite_parts()
            .ok_or_else(|| input.error("point coordinates must be finite"))?;
        numerators.push(n * &denominator.div_exact(d));
    }
    let ctx = space.ctx().clone();
    Ok(Point::new(
        space,
        Val::from_integer(&ctx, denominator),
        IntVec::from_ints(&ctx, numerators),
    ))
}

#[derive(Clone)]
pub(super) struct Binding<'a> {
    name: Option<String>,
    value: Option<Input<'a>>,
    previous: usize,
}

pub(super) fn dimension_names(names: &[Option<String>]) -> Vec<Option<String>> {
    names
        .iter()
        .map(|name| name.as_deref().map(unprime).map(str::to_owned))
        .collect()
}

fn unprime(name: &str) -> &str {
    name.split_once('\'').map_or(name, |(base, _)| base)
}

fn declare_space_names(names: &mut Vec<Binding<'_>>, entries: &[Input<'_>]) -> ParseResult<()> {
    for entry in entries {
        let (name, expression) = definition(*entry)?;
        if name.is_none() && !matches!(entry.tokens, [token] if token.kind() == Char('*'))
            || name.is_some() && expression.is_some()
        {
            return Err(entry.error("expected a fresh identifier or '*'"));
        }
        if name.is_some() && names.iter().any(|item| item.name.as_deref() == name) {
            return Err(entry.error("duplicate dimension name"));
        }
        names.push(Binding {
            name: name.map(str::to_owned),
            value: None,
            previous: names.len(),
        });
    }
    Ok(())
}

pub(super) fn bindings<'a>(
    names: &mut Vec<Binding<'a>>,
    entries: Vec<Input<'a>>,
) -> ParseResult<()> {
    for input in entries {
        let (mut name, mut expr) = definition(input)?;
        if matches!(input.tokens, [token] if token.kind() == Char('*')) {
            expr = None;
        }
        if name.is_some() && names.iter().any(|item| item.name.as_deref() == name) {
            if expr.is_some() {
                return Err(input.error("duplicate defined variable"));
            }
            expr = Some(input);
            name = None;
        }
        names.push(Binding {
            name: name.map(str::to_owned),
            value: expr,
            previous: names.len(),
        });
    }
    Ok(())
}

pub(super) fn names_of(bindings: &[Binding<'_>]) -> Vec<Option<String>> {
    bindings.iter().map(|entry| entry.name.clone()).collect()
}

fn param_tuple<'a>(
    ctx: &Context,
    entries: Vec<Input<'a>>,
    allow_expr: bool,
) -> ParseResult<(Space, Vec<Binding<'a>>)> {
    let mut names = Vec::new();
    if allow_expr {
        bindings(&mut names, entries)?;
    } else {
        declare_space_names(&mut names, &entries)?;
    }
    let mut params = ctx.params_space(names.len());
    for (i, var) in names.iter().enumerate() {
        let name = var.name.as_deref().ok_or_else(|| {
            super::parse_error("expected named parameter", var.value.map_or(0, |v| v.end))
        })?;
        if (0..i).any(|j| params.dim_name(SpaceDim::Param, j) == Some(unprime(name))) {
            return Err(super::parse_error(
                "duplicate parameter name",
                var.value.map_or(0, |v| v.end),
            ));
        }
        params = params.set_dim_name(SpaceDim::Param, i, unprime(name));
    }
    Ok((params, names))
}

fn prefixed<'a>(
    ctx: &Context,
    input: Input<'a>,
    allow_expr: bool,
) -> ParseResult<(Space, Vec<Binding<'a>>, Input<'a>)> {
    if input.first() == Some(Char('[')) {
        let (_, rest) = input.group('[')?;
        if rest.first() == Some(To) {
            let (shape, entries, _) = tuple(input, true)?;
            if !shape.is_plain() {
                return Err(input.error("expected a parameter tuple"));
            }
            let (params, names) = param_tuple(ctx, entries, allow_expr)?;
            return Ok((params, names, rest.tail(1)));
        }
    }
    Ok((ctx.params_space(0), Vec::new(), input))
}

pub(super) fn header<'a>(
    ctx: &Context,
    tokens: &'a [Token],
    allow_expr: bool,
) -> ParseResult<(Space, Vec<Binding<'a>>, Input<'a>)> {
    let (mut params, mut names, input) = prefixed(ctx, token_input(tokens), allow_expr)?;
    let (mut body, rest) = input.group('{')?;
    require_end(rest)?;
    if matches!(body.tokens, [a,b,..] if a.as_str() == Some("Sym") && b.kind() == Char('=')) {
        if !names.is_empty() {
            return Err(body.error("repeated parameter tuple"));
        }
        let (shape, entries, rest) = tuple(body.tail(2), true)?;
        if !shape.is_plain() {
            return Err(body.error("expected a parameter tuple"));
        }
        (params, names) = param_tuple(ctx, entries, allow_expr)?;
        body = rest;
    }
    Ok((params, names, body))
}

pub(super) fn pieces(body: Input<'_>) -> impl Iterator<Item = Input<'_>> {
    body.split(Char(';'))
        .filter(move |part| !part.is_empty() || part.end != body.end)
}

pub(super) fn rational(input: Input<'_>) -> (Input<'_>, bool) {
    if matches!(input.tokens, [a,b,..] if a.kind() == Rat && b.kind() == Char(':')) {
        (input.tail(2), true)
    } else {
        (input, false)
    }
}

fn can_be_set(space: &Space) -> bool {
    space.dim(SpaceDim::In) == Some(0)
        && space.tuple_id(crate::SpaceTuple::In).is_none()
        && space.nested(crate::SpaceTuple::In).is_none()
}

enum Relation {
    Set(Set),
    Map(Map),
}

impl Relation {
    #[cfg(feature = "stream")]
    fn space(&self) -> &Space {
        match self {
            Self::Set(set) => set.space(),
            Self::Map(map) => map.space(),
        }
    }

    fn into_map(self) -> Map {
        match self {
            Self::Set(set) => Map::from_range(set),
            Self::Map(map) => map,
        }
    }
}

fn relations(ctx: &Context, tokens: &[Token]) -> ParseResult<Vec<Relation>> {
    let (params, names, body) = header(ctx, tokens, true)?;
    relation_members(&params, &names, body)
}

fn relation_body(
    params: &Space,
    params_names: &[Binding<'_>],
    body: Input<'_>,
) -> ParseResult<(UnionSet, UnionMap)> {
    relation_union(params, relation_members(params, params_names, body)?)
}

fn relation_union(params: &Space, members: Vec<Relation>) -> ParseResult<(UnionSet, UnionMap)> {
    let mut sets = UnionSet::empty(params.clone());
    let mut maps = UnionMap::empty(params.clone());
    for member in members {
        match member {
            Relation::Set(set) => sets = sets.try_add_normalized_set(set)?,
            Relation::Map(map) => maps = maps.add_map(map),
        }
    }
    let ordered_sets =
        crate::ast_model::bucket_order(params.ctx(), sets.entries().collect(), 16, Set::space)?;
    let ordered_maps =
        crate::ast_model::bucket_order(params.ctx(), maps.entries().collect(), 16, Map::space)?;
    Ok((
        ordered_sets
            .into_iter()
            .fold(UnionSet::empty(params.clone()), UnionSet::add_set),
        ordered_maps
            .into_iter()
            .fold(UnionMap::empty(params.clone()), UnionMap::add_map),
    ))
}

fn relation_members(
    params: &Space,
    params_names: &[Binding<'_>],
    body: Input<'_>,
) -> ParseResult<Vec<Relation>> {
    let mut result = Vec::new();
    for part in pieces(body) {
        params.ctx().check_tick()?;
        let (part, rational) = rational(part);
        let mut names = params_names.to_vec();
        let start = names.len();
        let (mut space, rest) = if next_tuple(part) {
            let (shape, vars, rest) = tuple(part, false)?;
            bindings(&mut names, vars)?;
            let domain = shape.space(params, &dimension_names(&names_of(&names[start..])));
            if rest.first() == Some(To) {
                let (shape, vars, rest) = tuple(rest.tail(1), false)?;
                let start = names.len();
                bindings(&mut names, vars)?;
                let range = shape.space(params, &dimension_names(&names_of(&names[start..])));
                (
                    MapSpace::from_domain_and_range(domain, range).into_space(),
                    rest,
                )
            } else {
                (domain.into_space(), rest)
            }
        } else if matches!(part.first(), Some(Char(':') | Or)) {
            (params.clone(), part)
        } else {
            return Err(polynomial_expected(part));
        };
        let is_map = space.is_map();
        if is_map {
            space = space.wrap();
        }
        let domain = eval_domain(checked_set(space), &names, rest, rational)?;
        if is_map {
            result.push(Relation::Map(domain.unwrap()));
        } else {
            result.push(Relation::Set(domain));
        }
    }
    Ok(result)
}

fn polynomial_expected(input: Input<'_>) -> ParseError {
    if cfg!(feature = "polynomial") {
        input.error("expected a relation tuple")
    } else if matches!(
        input.first(),
        Some(
            Value
                | Ident
                | Char('(' | '-')
                | TokenKind::Min
                | TokenKind::Max
                | TokenKind::Nan
                | TokenKind::Infty
        )
    ) {
        crate::ParseError::DisabledFeature("polynomial")
    } else {
        input.error("expected a relation tuple")
    }
}

#[cfg(feature = "stream")]
pub(super) fn object_is_polynomial(body: Input<'_>) -> ParseResult<bool> {
    let (body, _) = rational(body);
    if body.is_empty() || matches!(body.first(), Some(Char(':') | Or)) {
        return Ok(false);
    }
    if !next_tuple(body) {
        return Ok(true);
    }
    let (_, _, rest) = tuple(body, false)?;
    Ok(rest.first() == Some(To) && !next_tuple(rest.tail(1)))
}

pub(super) fn eval_domain(
    space: SetSpace,
    bindings: &[Binding<'_>],
    rest: Input<'_>,
    rational: bool,
) -> ParseResult<Set> {
    let names = names_of(bindings);
    let env = Env::new(space, &names, rational);
    let mut set = env.universe();
    for (index, binding) in bindings.iter().enumerate() {
        if let Some(expr) = binding.value {
            let scope = Env::new(env.space.clone(), &names[..binding.previous], rational);
            let var = env.variable(index);
            set = set.intersect(binding_constraint(&scope, expr, var)?)?;
        }
    }
    condition(&env, rest, set)
}

fn condition(env: &Env<'_>, rest: Input<'_>, set: Set) -> ParseResult<Set> {
    if rest.is_empty() {
        return Ok(set);
    }
    if rest.first() == Some(Char(':')) || rest.tokens[0].as_str() == Some("|") {
        let formula = rest.tail(1);
        return if formula.is_empty() {
            Ok(set)
        } else {
            env.formula_on(formula, set)
        };
    }
    Err(rest.error("expected a formula separator"))
}

fn binding_constraint(env: &Env<'_>, input: Input<'_>, variable: PwAff) -> ParseResult<Set> {
    let colon = input.position(Char(':'));
    if let Some(colon) = colon.filter(|&colon| {
        let tail = input.tail(colon + 1);
        input.position(Char('?')).is_none()
            && input.position(Char(';')).is_none()
            && !tail.tokens.iter().any(|t| {
                super::grammar::is_comparator(t.kind())
                    || matches!(
                        t.kind(),
                        TokenKind::True | TokenKind::False | TokenKind::Not | TokenKind::Exists
                    )
            })
    }) {
        let low = input.head(colon);
        let high = input.tail(colon + 1);
        let mut result = env.universe();
        if !low.is_empty() {
            result = env.compare(Ge, variable.clone(), env.piecewise(low)?)?;
        }
        if !high.is_empty() {
            result = result.intersect(env.compare(Le, variable, env.piecewise(high)?)?)?;
        }
        Ok(result)
    } else {
        env.compare(EqEq, variable, env.piecewise(input)?)
    }
}

fn multi_piece(
    params: &Space,
    params_names: &[Binding<'_>],
    body: Input<'_>,
) -> ParseResult<MultiPwAff> {
    let mut names = params_names.to_vec();
    let (first_shape, first_vars, rest) = tuple(body, false)?;
    let (domain, shape, entries, rest) = if rest.first() == Some(To) {
        let start = names.len();
        bindings(&mut names, first_vars)?;
        let domain = first_shape.space(params, &dimension_names(&names_of(&names[start..])));
        let (shape, entries, rest) = tuple(rest.tail(1), false)?;
        (domain, shape, entries, rest)
    } else {
        (checked_set(params.clone()), first_shape, first_vars, rest)
    };
    let mut range_names = Vec::new();
    for entry in &entries {
        let (name, expression) = definition(*entry)?;
        let name = name.filter(|_| expression.is_some());
        if let Some(name) = name
            && (names
                .iter()
                .any(|prior| prior.name.as_deref() == Some(name))
                || range_names
                    .iter()
                    .any(|prior: &Option<String>| prior.as_deref() == Some(name)))
        {
            return Err(entry.error("duplicate defined variable"));
        }
        range_names.push(name.map(str::to_owned));
    }
    let range = shape.space(params, &dimension_names(&range_names));
    let runtime = if domain.is_params() {
        range.into_space()
    } else {
        MapSpace::from_domain_and_range(domain.clone(), range).into_space()
    };
    let guard = eval_domain(domain.clone(), &names, rest, false)?;
    let names = names_of(&names);
    let env = Env::new(domain, &names, false);
    let mut elements = Vec::new();
    for entry in entries {
        let (_, expression) = definition(entry)?;
        elements.push(
            env.piecewise(expression.unwrap_or(entry))?
                .intersect_domain(guard.clone())?,
        );
    }
    let explicit = elements.is_empty().then_some(guard);
    Ok(MultiPwAff::new_in_space(runtime, elements, explicit))
}

fn union_scalar(
    ctx: &Context,
    tokens: &[Token],
    inherited: Option<(&Space, &[Binding<'_>])>,
) -> ParseResult<UnionPwAff> {
    let (params, names, body) = if let Some((params, names)) = inherited {
        let (body, rest) = token_input(tokens).group('{')?;
        require_end(rest)?;
        (params.clone(), names.to_vec(), body)
    } else {
        header(ctx, tokens, true)?
    };
    let mut result = UnionPwAff::empty(params.clone());
    for part in pieces(body) {
        let multi = multi_piece(&params, &names, part)?;
        if multi.len() != 1 {
            return Err(part.error("expected one affine expression per piece"));
        }
        result = result.union_add(UnionPwAff::from_pw_aff(multi.at(0))?)?;
    }
    Ok(result)
}
