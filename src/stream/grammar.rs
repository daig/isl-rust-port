use super::{Char, Ident, Token, TokenKind, Value, parse_error};
use crate::int::Int;
use crate::{
    Aff, ConstraintKind, Context, LocalSpace, MapSpace, ParseResult, PwAff, Set, SetDim, SetSpace,
    Space, SpaceDim, SpaceTuple, Val,
};
use TokenKind::{
    And, Ceil, Ceild, Def, EqEq, Exists, False, Floor, Floord, Ge, Gt, Implies, Infty, IntDiv, Le,
    LexGe, LexGt, LexLe, LexLt, Lt, Max, Min, Mod, Nan, Ne, Not, Or, To, True,
};
use std::string::String;

pub(super) fn closing(kind: TokenKind) -> Option<TokenKind> {
    Some(Char(match kind {
        Char('(') => ')',
        Char('[') => ']',
        Char('{') => '}',
        _ => return None,
    }))
}

#[derive(Clone, Copy)]
pub(super) struct Input<'a> {
    pub(super) tokens: &'a [Token],
    pub(super) end: usize,
}

impl<'a> Input<'a> {
    pub(super) fn error(self, message: impl Into<String>) -> crate::ParseError {
        parse_error(message, self.tokens.first().map_or(self.end, Token::offset))
    }

    pub(super) fn first(self) -> Option<TokenKind> {
        self.tokens.first().map(Token::kind)
    }

    pub(super) fn is_empty(self) -> bool {
        self.tokens.is_empty()
    }

    pub(super) fn tail(self, first: usize) -> Self {
        Self {
            tokens: &self.tokens[first..],
            end: self.end,
        }
    }

    pub(super) fn head(self, last: usize) -> Self {
        Self {
            tokens: &self.tokens[..last],
            end: self.tokens.get(last).map_or(self.end, Token::offset),
        }
    }

    pub(super) fn top(self) -> impl Iterator<Item = (usize, &'a Token)> {
        let mut depth = 0_usize;
        self.tokens.iter().enumerate().filter(move |(_, token)| {
            if matches!(token.kind(), Char(')' | ']' | '}')) {
                depth = depth.saturating_sub(1);
                false
            } else {
                let top = depth == 0;
                depth += usize::from(closing(token.kind()).is_some());
                top
            }
        })
    }

    pub(super) fn position(self, kind: TokenKind) -> Option<usize> {
        self.top()
            .find_map(|(i, t)| (t.kind() == kind).then_some(i))
    }

    pub(super) fn split(self, kind: TokenKind) -> impl Iterator<Item = Self> {
        self.parts(
            self.top()
                .filter_map(move |(i, t)| (t.kind() == kind).then_some(i)),
        )
    }

    fn parts(self, boundaries: impl Iterator<Item = usize>) -> impl Iterator<Item = Self> {
        let mut start = 0;
        boundaries
            .chain(std::iter::once(self.tokens.len()))
            .map(move |end| {
                let part = self.head(end).tail(start);
                start = end + 1;
                part
            })
    }

    fn logical_operators(self, kind: TokenKind) -> impl Iterator<Item = usize> {
        self.top()
            .take_while(move |(i, token)| {
                // Without parentheses, the existential formula consumes the rest
                // of the surrounding expression.
                token.kind() != Exists
                    || self
                        .tokens
                        .get(i + 1)
                        .is_some_and(|t| t.kind() == Char('('))
            })
            .filter_map(move |(i, token)| (token.kind() == kind).then_some(i))
    }

    pub(super) fn group(self, open: char) -> ParseResult<(Self, Self)> {
        if self.first() != Some(Char(open)) {
            return Err(self.error(format!("expected '{open}'")));
        }
        let close = self.top().nth(1).map_or(self.tokens.len(), |(i, _)| i) - 1;
        Ok((self.head(close).tail(1), self.tail(close + 1)))
    }

    fn outer(self, open: char) -> Option<Self> {
        self.group(open)
            .ok()
            .and_then(|(group, rest)| rest.is_empty().then_some(group))
    }
}

pub(super) enum Shape {
    Flat(usize),
    Wrapped(Box<TupleShape>, Box<TupleShape>),
}

pub(super) struct TupleShape {
    name: Option<String>,
    shape: Shape,
}

impl TupleShape {
    pub(super) fn space(&self, params: &Space, names: &[Option<String>]) -> SetSpace {
        let mut space = match &self.shape {
            Shape::Flat(n) => {
                let mut space = SetSpace::set_from_params(params.clone())
                    .insert_set_dims(0, *n)
                    .into_space();
                for (i, name) in names.iter().enumerate() {
                    if let Some(name) = name {
                        space = space.set_dim_name(SpaceDim::Set, i, name.as_str());
                    }
                }
                space
            }
            Shape::Wrapped(domain, range) => {
                let (left, right) = names.split_at(domain.len().min(names.len()));
                MapSpace::from_domain_and_range(
                    domain.space(params, left),
                    range.space(params, right),
                )
                .wrap()
                .into_space()
            }
        };
        if let Some(name) = &self.name {
            space = space.set_tuple_name(SpaceTuple::Set, name.as_str());
        }
        checked_set(space)
    }

    pub(super) fn len(&self) -> usize {
        match &self.shape {
            Shape::Flat(n) => *n,
            Shape::Wrapped(a, b) => a.len() + b.len(),
        }
    }

    pub(super) fn is_plain(&self) -> bool {
        self.name.is_none() && matches!(self.shape, Shape::Flat(_))
    }
}

pub(super) fn tuple(
    input: Input<'_>,
    comma: bool,
) -> ParseResult<(TupleShape, Vec<Input<'_>>, Input<'_>)> {
    let (name, input) = if input
        .tokens
        .first()
        .is_some_and(|t| t.kind() == Ident || t.is_keyword())
    {
        (input.tokens[0].as_str().map(str::to_owned), input.tail(1))
    } else {
        (None, input)
    };
    let (body, mut rest) = input.group('[')?;
    let mut entries = Vec::new();
    let shape = if let Some(arrow) = body.position(To) {
        let (left, mut a, l) = tuple(body.head(arrow), comma)?;
        let (right, mut b, r) = tuple(body.tail(arrow + 1), comma)?;
        if !l.is_empty() || !r.is_empty() {
            return Err(body.error("unexpected token in wrapped tuple"));
        }
        entries.append(&mut a);
        entries.append(&mut b);
        Shape::Wrapped(Box::new(left), Box::new(right))
    } else {
        if !body.is_empty() {
            entries.extend(body.split(Char(',')));
        }
        while !comma && rest.first() == Some(Char('[')) {
            let (part, trailing) = rest.group('[')?;
            entries.extend(part.split(Char(',')));
            rest = trailing;
        }
        Shape::Flat(entries.len())
    };
    Ok((TupleShape { name, shape }, entries, rest))
}

pub(super) fn next_tuple(input: Input<'_>) -> bool {
    matches!(input.tokens, [a, ..] if a.kind() == Char('['))
        || matches!(input.tokens, [a, b, ..] if (a.kind() == Ident || a.is_keyword()) && b.kind() == Char('['))
}

pub(super) fn checked_set(space: Space) -> SetSpace {
    SetSpace::try_from_space(space).expect("space constructed as a set")
}

pub(super) fn signed_integer(input: Input<'_>) -> ParseResult<Int> {
    match input.tokens {
        [number] => number.int(),
        [sign, number] if sign.kind() == Char('-') => Ok(-number.int()?),
        [sign, number] if sign.kind() == Char('+') => number.int(),
        _ => Err(input.error("expected integer")),
    }
}

pub(super) fn value(ctx: &Context, input: Input<'_>) -> ParseResult<Val> {
    match input.tokens {
        [tok] if tok.kind() == Infty => Ok(ctx.val_infty()),
        [tok] if tok.kind() == Nan => Ok(ctx.val_nan()),
        [sign, tok] if sign.kind() == Char('-') && tok.kind() == Infty => Ok(ctx.val_neg_infty()),
        _ => {
            let Some(slash) = input.position(Char('/')) else {
                return Ok(Val::from_integer(ctx, whole_power(input)?));
            };
            let den = whole_power(input.tail(slash + 1))?;
            if den.is_zero() {
                return Err(input.tail(slash + 1).error("zero denominator"));
            }
            Ok(Val::from_integers(
                ctx,
                whole_power(input.head(slash))?,
                den,
            ))
        }
    }
}

#[derive(Clone)]
pub(super) struct Env<'a> {
    pub(super) space: SetSpace,
    pub(super) names: &'a [Option<String>],
    pub(super) rational: bool,
    depth: usize,
}

impl<'a> Env<'a> {
    pub(super) fn new(space: SetSpace, names: &'a [Option<String>], rational: bool) -> Self {
        Self {
            space,
            names,
            rational,
            depth: 0,
        }
    }

    pub(super) fn ctx(&self) -> &Context {
        self.space.ctx()
    }

    pub(super) fn descend<T>(
        &self,
        input: Input<'_>,
        parse: impl FnOnce(&Self, Input<'_>) -> ParseResult<T>,
    ) -> ParseResult<T> {
        self.ctx().check_tick()?;
        if self.depth >= 128 {
            return Err(input.error("expression nesting limit exceeded"));
        }
        let mut nested = self.clone();
        nested.depth += 1;
        parse(&nested, input)
    }

    pub(super) fn universe(&self) -> Set {
        Set::from_basic_set(
            crate::BasicSet::universe(self.space.clone()).set_rational(self.rational),
        )
    }

    fn empty(&self) -> Set {
        Set::empty(self.space.clone())
    }

    pub(super) fn variable(&self, i: usize) -> PwAff {
        let n = self.space.as_space().n_param();
        let (dim, i) = if i < n {
            (SetDim::Param, i)
        } else {
            (SetDim::Set, i - n)
        };
        PwAff::from_aff(Aff::var_on_domain(
            LocalSpace::from(self.space.as_space().clone()),
            dim,
            i,
        ))
    }

    pub(super) fn variable_index(&self, token: &Token) -> ParseResult<usize> {
        self.names
            .iter()
            .position(|entry| {
                entry
                    .as_deref()
                    .is_some_and(|name| Some(name) == token.as_str())
            })
            .ok_or_else(|| token.error("unknown identifier"))
    }

    fn constant(&self, int: Int) -> PwAff {
        PwAff::from_aff(Aff::val_on_domain(
            LocalSpace::from(self.space.as_space().clone()),
            Val::from_integer(self.ctx(), int),
        ))
    }

    pub(super) fn piecewise(&self, input: Input<'_>) -> ParseResult<PwAff> {
        self.descend(input, Self::piecewise_inner)
    }

    fn piecewise_inner(&self, input: Input<'_>) -> ParseResult<PwAff> {
        let wrapped = input.outer('(');
        let body = wrapped.unwrap_or(input);
        let mut pieces = body.split(Char(';'));
        let first = pieces
            .next()
            .ok_or_else(|| input.error("expected affine expression"))?;
        let mut result = self.piece(first)?;
        for piece in pieces {
            result = result.union_add(self.piece(piece)?)?;
        }
        Ok(result)
    }

    fn piece(&self, input: Input<'_>) -> ParseResult<PwAff> {
        if let Some(question) = input.position(Char('?')) {
            let rest = input.tail(question + 1);
            let mut nested = 0;
            let colon = rest
                .top()
                .find_map(|(i, token)| {
                    match token.kind() {
                        Char('?') => nested += 1,
                        Char(':') if nested == 0 => return Some(i),
                        Char(':') => nested -= 1,
                        _ => {}
                    }
                    None
                })
                .ok_or_else(|| rest.error("expected ':' in conditional"))?;
            let condition = self.formula(input.head(question))?;
            return self
                .piecewise(rest.head(colon))?
                .intersect_domain(condition.clone())?
                .add_disjoint(
                    self.piecewise(rest.tail(colon + 1))?
                        .intersect_domain(condition.complement()?)?,
                )
                .map_err(Into::into);
        }
        if let Some(colon) = input.position(Char(':')) {
            return self
                .piecewise(input.head(colon))?
                .intersect_domain(self.formula(input.tail(colon + 1))?)
                .map_err(Into::into);
        }
        self.affine(input)
    }

    fn affine(&self, input: Input<'_>) -> ParseResult<PwAff> {
        self.descend(input, |env, mut remaining| {
            let mut result = None;
            let mut subtract = false;
            loop {
                let mut negative = false;
                while remaining.first() == Some(Char('-')) {
                    negative = !negative;
                    remaining = remaining.tail(1);
                }
                let signed_constant = remaining.first() == Some(Value) && negative;
                let (mut term, rest) = env.factor(remaining, signed_constant)?;
                if subtract ^ (negative && !signed_constant) {
                    term = term.scale_val(env.ctx().val(-1))?;
                }
                result = Some(if let Some(previous) = result {
                    PwAff::add(previous, term)?
                } else {
                    term
                });
                subtract = rest.first() == Some(Char('-'));
                if !subtract && rest.first() != Some(Char('+')) {
                    if !rest.is_empty() {
                        return Err(rest.error("unexpected token in affine expression"));
                    }
                    return result.ok_or_else(|| input.error("expected affine expression"));
                }
                remaining = rest.tail(1);
            }
        })
    }

    fn factor<'b>(&self, input: Input<'b>, negative: bool) -> ParseResult<(PwAff, Input<'b>)> {
        self.ctx().check_tick()?;
        let token = input
            .tokens
            .first()
            .ok_or_else(|| input.error("expected affine factor"))?;
        let (mut value, mut rest) = match token.kind() {
            Value => {
                let (mut number, mut rest) = power(input)?;
                if negative {
                    number = -number;
                }
                if rest.first() == Some(Char('*')) || rest.first() == Some(Ident) {
                    if rest.first() == Some(Char('*')) {
                        rest = rest.tail(1);
                    }
                    if rest.first() == Some(Char('-')) {
                        rest = rest.tail(1);
                        number = -number;
                    }
                    return self.descend(rest, |env, _| {
                        let (value, rest) = env.factor(rest, false)?;
                        Ok((value.scale_val(Val::from_integer(env.ctx(), number))?, rest))
                    });
                }
                (self.constant(number), rest)
            }
            Ident => (self.variable(self.variable_index(token)?), input.tail(1)),
            Nan => (
                PwAff::from_aff(Aff::nan_on_domain(LocalSpace::from(
                    self.space.as_space().clone(),
                ))),
                input.tail(1),
            ),
            Char('(') => {
                let (body, rest) = input.group('(')?;
                (self.piecewise(body)?, rest)
            }
            Char('[') | Floor | Ceil | Floord | Ceild | Min | Max => {
                self.function(input, token.kind())?
            }
            _ => return Err(input.error("expected affine factor")),
        };
        while let Some(kind @ (Char('*' | '/' | '%') | IntDiv | Mod)) = rest.first() {
            let (number, next) = signed_power(rest.tail(1))?;
            let scalar = Val::from_integer(self.ctx(), number);
            if !matches!(kind, Char('*')) && !scalar.is_positive() {
                return Err(rest.error("expected positive divisor"));
            }
            value = match kind {
                Char('*') => value.scale_val(scalar),
                Char('%') | Mod => value.mod_val(scalar),
                IntDiv => value.scale_down_val(scalar)?.floor(),
                _ => value.scale_down_val(scalar),
            }?;
            rest = next;
        }
        Ok((value, rest))
    }

    fn function<'b>(&self, input: Input<'b>, kind: TokenKind) -> ParseResult<(PwAff, Input<'b>)> {
        let (body, rest) = if kind == Char('[') {
            input.group('[')?
        } else {
            input.tail(1).group('(')?
        };
        let mut args = body.split(Char(','));
        let first = args
            .next()
            .ok_or_else(|| body.error("expected an argument"))?;
        let mut result = self.piecewise(first)?;
        if matches!(kind, Min | Max) {
            for arg in args {
                let other = self.piecewise(arg)?;
                result = if kind == Min {
                    result.min(other)?
                } else {
                    result.max(other)?
                };
            }
            return Ok((result, rest));
        }
        if matches!(kind, Floord | Ceild) {
            let denominator = args
                .next()
                .ok_or_else(|| body.error("expected denominator"))?;
            let val = Val::from_integer(self.ctx(), signed_integer(denominator)?);
            if !val.is_positive() {
                return Err(denominator.error("expected positive denominator"));
            }
            result = result.scale_down_val(val)?;
        }
        if args.next().is_some() {
            return Err(body.error("unexpected argument"));
        }
        Ok((
            if matches!(kind, Ceil | Ceild) {
                result.ceil()?
            } else {
                result.floor()?
            },
            rest,
        ))
    }

    pub(super) fn formula(&self, input: Input<'_>) -> ParseResult<Set> {
        self.formula_on(input, self.universe())
    }

    pub(super) fn formula_on(&self, input: Input<'_>, base: Set) -> ParseResult<Set> {
        self.descend(input, |env, input| env.formula_inner(input, base))
    }

    fn formula_inner(&self, input: Input<'_>, base: Set) -> ParseResult<Set> {
        if let Some(body) = input.outer('(') {
            return self.formula_on(body, base);
        }
        if input.first() == Some(Exists)
            && input.tokens.get(1).is_some_and(|t| t.kind() != Char('('))
        {
            return base
                .intersect(self.exists(input.tail(1))?)
                .map_err(Into::into);
        }
        if let Some(index) = input.logical_operators(Implies).next() {
            let left = self.formula_on(input.head(index), base.clone())?;
            let right = self.formula_on(input.tail(index + 1), base.clone())?;
            return base.subtract(left)?.union(right).map_err(Into::into);
        }
        for operator in [Or, And] {
            let mut positions = input.logical_operators(operator).peekable();
            if let Some(&first) = positions.peek() {
                positions.next();
                let mut result = self.formula_on(input.head(first), base.clone())?;
                let rest = input.tail(first + 1);
                for part in rest.parts(positions.map(|i| i - first - 1)) {
                    let right = self.formula_on(part, base.clone())?;
                    result = if operator == Or {
                        result.union(right)?
                    } else {
                        result.intersect(right)?
                    };
                }
                return Ok(result);
            }
        }
        match input.first() {
            Some(Exists) => base
                .intersect(self.exists(input.tail(1))?)
                .map_err(Into::into),
            Some(Not) => {
                let excludes = self.formula_on(input.tail(1), base.clone())?;
                base.subtract(excludes).map_err(Into::into)
            }
            Some(True) if input.tokens.len() == 1 => Ok(base),
            Some(False) if input.tokens.len() == 1 => Ok(self.empty()),
            _ => self.comparisons(input, base),
        }
    }

    fn comparisons(&self, input: Input<'_>, mut result: Set) -> ParseResult<Set> {
        let mut comparisons = input
            .top()
            .filter(|(_, t)| is_comparator(t.kind()))
            .peekable();
        let Some((first, _)) = comparisons.peek() else {
            return Err(input.error("expected comparison"));
        };
        let mut left = self.affine_list(input.head(*first))?;
        while let Some((index, op)) = comparisons.next() {
            let end = comparisons
                .peek()
                .map_or(input.tokens.len(), |(next, _)| *next);
            let right = self.affine_list(input.head(end).tail(index + 1))?;
            result = result.intersect(self.compare_lists(op, &left, &right)?)?;
            left = right;
        }
        Ok(result)
    }

    fn affine_list(&self, input: Input<'_>) -> ParseResult<Vec<PwAff>> {
        input
            .split(Char(','))
            .map(|part| self.piecewise(part))
            .collect()
    }

    fn compare_lists(&self, op: &Token, left: &[PwAff], right: &[PwAff]) -> ParseResult<Set> {
        let kind = op.kind();
        if matches!(kind, LexLt | LexLe | LexGt | LexGe) {
            if left.len() != right.len() {
                return Err(op.error("lexicographic comparison requires equal tuple lengths"));
            }
            let mut equal = self.universe();
            let mut result = self.empty();
            let lt = if matches!(kind, LexLt | LexLe) {
                Lt
            } else {
                Gt
            };
            for (a, b) in left.iter().zip(right) {
                result = result.union(equal.clone().intersect(self.compare(
                    lt,
                    a.clone(),
                    b.clone(),
                )?)?)?;
                equal = equal.intersect(self.compare(EqEq, a.clone(), b.clone())?)?;
            }
            return if matches!(kind, LexLe | LexGe) {
                result.union(equal).map_err(Into::into)
            } else {
                Ok(result)
            };
        }
        let mut result = self.universe();
        for a in left {
            for b in right {
                result = result.intersect(self.compare(kind, a.clone(), b.clone())?)?;
            }
        }
        Ok(result)
    }

    pub(super) fn compare(&self, kind: TokenKind, left: PwAff, right: PwAff) -> ParseResult<Set> {
        let mut result = self.empty();
        for (domain, diff) in left.sub(right)?.into_pieces() {
            let make = |aff: Aff, kind, strict| {
                aff.try_relation(kind, strict, self.rational)
                    .map(Set::from_basic_set)
            };
            let condition = match kind {
                Lt => make(diff.neg(), ConstraintKind::Inequality, true)?,
                Le => make(diff.neg(), ConstraintKind::Inequality, false)?,
                Gt => make(diff, ConstraintKind::Inequality, true)?,
                Ge => make(diff, ConstraintKind::Inequality, false)?,
                Ne => make(diff.clone(), ConstraintKind::Inequality, true)?.union(make(
                    diff.neg(),
                    ConstraintKind::Inequality,
                    true,
                )?)?,
                _ => make(diff, ConstraintKind::Equality, false)?,
            };
            result = result.union(domain.intersect(condition)?)?;
        }
        Ok(result)
    }

    fn exists(&self, input: Input<'_>) -> ParseResult<Set> {
        let body = input.outer('(').unwrap_or(input);
        let colon = body
            .position(Char(':'))
            .ok_or_else(|| body.error("expected ':' after existential variables"))?;
        let mut names = self.names.to_vec();
        let first = self.space.as_space().dim(SpaceDim::Set).unwrap_or(0);
        let start = names.len();
        let mut definitions = Vec::new();
        for binding in body.head(colon).split(Char(',')) {
            self.ctx().check_tick()?;
            let (name, expr) = definition(binding)?;
            let name = name.ok_or_else(|| binding.error("expected existential variable"))?;
            if names.iter().any(|prior| prior.as_deref() == Some(name)) {
                return Err(binding.error("duplicate existential variable"));
            }
            names.push(Some(name.to_owned()));
            definitions.push(expr);
        }
        let n = names.len() - start;
        let space = self.space.clone().flatten().insert_set_dims(first, n);
        let env = Env {
            space,
            names: &names,
            rational: self.rational,
            depth: self.depth,
        };
        let mut set = env.universe();
        for (i, expr) in definitions.into_iter().enumerate() {
            if let Some(expr) = expr {
                let scope = Env {
                    names: &names[..start + i],
                    ..env.clone()
                };
                set = set.intersect(env.compare(
                    EqEq,
                    env.variable(start + i),
                    scope.piecewise(expr)?,
                )?)?;
            }
        }
        set = env.formula_on(body.tail(colon + 1), set)?;
        set = set.project_out(SetDim::Set, first, n)?;
        set.reset_equal_dim_space(self.space.as_space().clone());
        Ok(set)
    }
}

pub(super) fn definition(input: Input<'_>) -> ParseResult<(Option<&str>, Option<Input<'_>>)> {
    if let [name, rest @ ..] = input.tokens
        && name.kind() == Ident
    {
        if rest.is_empty() {
            return Ok((name.as_str(), None));
        }
        if matches!(rest[0].kind(), Char('=') | Def) {
            return Ok((name.as_str(), Some(input.tail(2))));
        }
    }
    if input.is_empty() {
        return Err(input.error("missing tuple entry"));
    }
    Ok((None, Some(input)))
}

pub(super) fn is_comparator(kind: TokenKind) -> bool {
    matches!(
        kind,
        Char('=') | EqEq | Ne | Le | Lt | Ge | Gt | LexLe | LexLt | LexGe | LexGt
    )
}

fn whole_power(input: Input<'_>) -> ParseResult<Int> {
    let (value, rest) = signed_power(input)?;
    if !rest.is_empty() {
        return Err(rest.error("unexpected token after integer"));
    }
    Ok(value)
}

pub(super) fn signed_power(input: Input<'_>) -> ParseResult<(Int, Input<'_>)> {
    if input.first() == Some(Char('-')) {
        let (val, rest) = power(input.tail(1))?;
        Ok((-val, rest))
    } else if input.first() == Some(Char('+')) {
        power(input.tail(1))
    } else {
        power(input)
    }
}

fn power(input: Input<'_>) -> ParseResult<(Int, Input<'_>)> {
    let first = input
        .tokens
        .first()
        .ok_or_else(|| input.error("expected integer"))?;
    if let [_, caret, exponent, ..] = input.tokens
        && caret.kind() == Char('^')
    {
        let exponent = exponent
            .int()?
            .to_u64()
            .and_then(|n| u32::try_from(n).ok())
            .ok_or_else(|| exponent.error("invalid exponent"))?;
        let base = first.int()?;
        let bits = u64::from(exponent)
            .saturating_mul(u64::try_from(base.significant_bits()).unwrap_or(u64::MAX));
        if bits > 8_000_000 && base.abs() > 1 {
            return Err(caret.error("constant power exceeds the supported size"));
        }
        return Ok((base.pow(exponent), input.tail(3)));
    }
    Ok((first.int()?, input.tail(1)))
}
