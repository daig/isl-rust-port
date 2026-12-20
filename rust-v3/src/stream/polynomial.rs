use super::grammar::{Env, Input, checked_set, next_tuple, tuple};
#[cfg(feature = "stream")]
use super::objects::StreamObj;
use super::objects::{
    Binding, bindings, dimension_names, eval_domain, header, names_of, pieces, rational,
    require_end, token_input,
};
use super::{
    Char, Stream,
    TokenKind::{Ceil, Ceild, Floor, Floord, Ident, Infty, Max, Min, Nan, To, Value},
};
use crate::{
    FoldKind, ParseResult, PwQPolynomial, PwQPolynomialFold, QPolynomial, QPolynomialFold, SetDim,
    Space, UnionPwQPolynomial, UnionPwQPolynomialFold, Val,
};

impl Stream<'_> {
    pub(super) fn parse_qpolynomial(&mut self) -> ParseResult<QPolynomial> {
        let value = self.parse_pw_qpolynomial()?;
        if !value.isa_qpolynomial() {
            return Err(self.error("expected one polynomial expression on the full domain"));
        }
        value.as_qpolynomial().map_err(Into::into)
    }

    pub(super) fn parse_qpolynomial_fold(&mut self) -> ParseResult<QPolynomialFold> {
        if self.next_token_is(Min)? || self.next_token_is(Max)? {
            let mut tokens = vec![self.required()?];
            self.collect_group(&mut tokens)?;
            let env = Env::new(checked_set(self.ctx.params_space(0)), &[], false);
            return fold(&env, token_input(&tokens), fold_kind(token_input(&tokens)));
        }
        let value = self.parse_pw_qpolynomial_fold()?;
        if !value.isa_qpolynomial_fold() {
            return Err(self.error("expected one polynomial expression on the full domain"));
        }
        value.as_qpolynomial_fold().map_err(Into::into)
    }

    pub(super) fn parse_pw_qpolynomial(&mut self) -> ParseResult<PwQPolynomial> {
        let tokens = self.braced()?;
        let (params, names, body) = header(&self.ctx, &tokens, true)?;
        let mut result: Option<PwQPolynomial> = None;
        for part in pieces(body) {
            let next = read_piece(&params, &names, part, polynomial)?;
            result = Some(match result {
                Some(old) if old.domain_space() == next.domain_space() => old.add(next)?,
                Some(_) => return Err(part.error("incompatible polynomial domain spaces")),
                None => next,
            });
        }
        result.ok_or_else(|| body.error("expected a piecewise polynomial"))
    }

    pub(super) fn parse_pw_qpolynomial_fold(&mut self) -> ParseResult<PwQPolynomialFold> {
        let tokens = self.braced()?;
        let (params, names, body) = header(&self.ctx, &tokens, true)?;
        let mut result: Option<PwQPolynomialFold> = None;
        for part in pieces(body) {
            let next = read_piece(&params, &names, part, polynomial_fold)?;
            result = Some(match result {
                Some(old)
                    if old.kind() == next.kind() && old.domain_space() == next.domain_space() =>
                {
                    old.fold(next)?
                }
                Some(_) => return Err(part.error("incompatible fold kind or domain")),
                None => next,
            });
        }
        Ok(result.unwrap_or_else(|| PwQPolynomialFold::empty(FoldKind::Max, checked_set(params))))
    }

    pub(super) fn parse_union_pw_qpolynomial(&mut self) -> ParseResult<UnionPwQPolynomial> {
        let tokens = self.braced()?;
        let (params, names, body) = header(&self.ctx, &tokens, true)?;
        union_polynomial(&params, &names, body)
    }

    pub(super) fn parse_union_pw_qpolynomial_fold(
        &mut self,
    ) -> ParseResult<UnionPwQPolynomialFold> {
        let tokens = self.braced()?;
        let (params, names, body) = header(&self.ctx, &tokens, true)?;
        union_fold(&params, &names, body)
    }
}

#[cfg(feature = "stream")]
pub(super) fn read_object(
    params: &Space,
    names: &[Binding<'_>],
    body: Input<'_>,
) -> ParseResult<StreamObj> {
    let first = pieces(body)
        .next()
        .ok_or_else(|| body.error("expected polynomial"))?;
    let (_, _, expr, _) = polynomial_domain(params, names, first)?;
    if matches!(expr.first(), Some(Min | Max)) {
        let result = union_fold(params, names, body)?;
        if result.len() == 1 {
            let entry = result
                .entries()
                .next()
                .ok_or_else(|| body.error("expected fold"))?;
            return Ok(StreamObj::PwQPolynomialFold(entry));
        }
        return Ok(StreamObj::UnionPwQPolynomialFold(result));
    }
    let result = union_polynomial(params, names, body)?;
    if result.len() == 1 {
        let entry = result
            .entries()
            .next()
            .ok_or_else(|| body.error("expected polynomial"))?;
        return Ok(StreamObj::PwQPolynomial(entry));
    }
    if result.is_empty() && pieces(body).count() == 1 {
        return read_piece(params, names, first, polynomial).map(StreamObj::PwQPolynomial);
    }
    Ok(StreamObj::UnionPwQPolynomial(result))
}

fn union_polynomial(
    params: &Space,
    names: &[Binding<'_>],
    body: Input<'_>,
) -> ParseResult<UnionPwQPolynomial> {
    let mut result = UnionPwQPolynomial::empty(params.clone());
    for part in pieces(body) {
        result = result.add_pw_qpolynomial(read_piece(params, names, part, polynomial)?)?;
    }
    Ok(result)
}

fn union_fold(
    params: &Space,
    names: &[Binding<'_>],
    body: Input<'_>,
) -> ParseResult<UnionPwQPolynomialFold> {
    let mut result: Option<UnionPwQPolynomialFold> = None;
    for part in pieces(body) {
        let next = read_piece(params, names, part, polynomial_fold)?;
        result = Some(match result {
            Some(old) if old.kind() == next.kind() => old.fold_pw_qpolynomial_fold(next)?,
            Some(_) => return Err(part.error("incompatible fold kind")),
            None => UnionPwQPolynomialFold::checked_from_pw_qpolynomial_fold(next)?,
        });
    }
    Ok(result.unwrap_or_else(|| UnionPwQPolynomialFold::empty(FoldKind::Max, params.clone())))
}

fn polynomial_domain<'a>(
    params: &Space,
    names: &[Binding<'a>],
    part: Input<'a>,
) -> ParseResult<(crate::SetSpace, Vec<Binding<'a>>, Input<'a>, bool)> {
    let (mut expr, rational) = rational(part);
    let mut vars = names.to_vec();
    let space = if next_tuple(expr) && expr.position(To).is_some() {
        let (shape, entries, rest) = tuple(expr, false)?;
        if rest.first() != Some(To) {
            return Err(rest.error("expected polynomial domain arrow"));
        }
        bindings(&mut vars, entries)?;
        expr = rest.tail(1);
        shape.space(params, &dimension_names(&names_of(&vars[names.len()..])))
    } else {
        checked_set(params.clone())
    };
    Ok((space, vars, expr, rational))
}

fn read_piece<'a, T>(
    params: &Space,
    names: &[Binding<'a>],
    part: Input<'a>,
    read: impl FnOnce(&Env<'_>, Input<'_>, crate::Set) -> ParseResult<T>,
) -> ParseResult<T> {
    params.ctx().check_tick()?;
    let (space, vars, mut expr, rational) = polynomial_domain(params, names, part)?;
    let separator = expr
        .top()
        .find_map(|(i, t)| (t.kind() == Char(':') || t.as_str() == Some("|")).then_some(i));
    let guard = if let Some(colon) = separator {
        let guard = expr.tail(colon);
        expr = expr.head(colon);
        guard
    } else {
        expr.tail(expr.tokens.len())
    };
    let guard = eval_domain(space.clone(), &vars, guard, rational)?;
    let names = names_of(&vars);
    read(&Env::new(space, &names, rational), expr, guard)
}

fn polynomial(env: &Env<'_>, expr: Input<'_>, guard: crate::Set) -> ParseResult<PwQPolynomial> {
    sum(env, expr)?.intersect_domain(guard).map_err(Into::into)
}

fn polynomial_fold(
    env: &Env<'_>,
    expr: Input<'_>,
    guard: crate::Set,
) -> ParseResult<PwQPolynomialFold> {
    let kind = fold_kind(expr);
    if matches!(expr.first(), Some(Min | Max)) {
        return PwQPolynomialFold::checked_from_piece(guard, fold(env, expr, kind)?)
            .map_err(Into::into);
    }
    let zero = sum(env, expr)?;
    if !zero.is_zero() {
        return Err(expr.error("expected min or max fold"));
    }
    Ok(PwQPolynomialFold::empty(kind, env.space.clone()))
}

fn fold_kind(input: Input<'_>) -> FoldKind {
    if input.first() == Some(Min) {
        FoldKind::Min
    } else {
        FoldKind::Max
    }
}

fn fold(env: &Env<'_>, input: Input<'_>, kind: FoldKind) -> ParseResult<QPolynomialFold> {
    let (args, rest) = input.tail(1).group('(')?;
    require_end(rest)?;
    let mut value = QPolynomialFold::empty(kind, env.space.clone());
    if !args.is_empty() {
        for arg in args.split(Char(',')) {
            let qp = sum(env, arg)?.as_qpolynomial()?;
            value = value.fold(QPolynomialFold::from_qpolynomial(kind, qp))?;
        }
    }
    Ok(value)
}

fn sum(env: &Env<'_>, input: Input<'_>) -> ParseResult<PwQPolynomial> {
    env.descend(input, |env, input| {
        let (mut value, mut rest) = product(env, input)?;
        while let Some(op @ Char('+' | '-')) = rest.first() {
            let (right, next) = product(env, rest.tail(1))?;
            value = if op == Char('+') {
                value.add(right)?
            } else {
                value.sub(right)?
            };
            rest = next;
        }
        require_end(rest)?;
        Ok(value)
    })
}

fn product<'a>(env: &Env<'_>, input: Input<'a>) -> ParseResult<(PwQPolynomial, Input<'a>)> {
    let (mut value, mut rest) = factor(env, input)?;
    loop {
        if rest.first() == Some(Char('*')) {
            rest = rest.tail(1);
        } else if rest.first() != Some(Ident) {
            break;
        }
        let (right, next) = factor(env, rest)?;
        value = value.mul(right)?;
        rest = next;
    }
    Ok((value, rest))
}

fn factor<'a>(env: &Env<'_>, input: Input<'a>) -> ParseResult<(PwQPolynomial, Input<'a>)> {
    env.ctx().check_tick()?;
    let token = input
        .tokens
        .first()
        .ok_or_else(|| input.error("expected polynomial factor"))?;
    let (mut value, mut rest) = match token.kind() {
        Char('-') => {
            return env.descend(input, |env, _| {
                let (value, rest) = factor(env, input.tail(1))?;
                Ok((value.neg()?, rest))
            });
        }
        Char('(') => {
            let (body, rest) = input.group('(')?;
            (sum(env, body)?, rest)
        }
        Ident => {
            let index = env.variable_index(token)?;
            let n = env.space.as_space().n_param();
            let (dim, pos) = if index < n {
                (SetDim::Param, index)
            } else {
                (SetDim::Set, index - n)
            };
            (
                PwQPolynomial::from_qpolynomial(QPolynomial::var_on_domain(
                    env.space.clone(),
                    dim,
                    pos,
                )),
                input.tail(1),
            )
        }
        Value | Infty | Nan => {
            let val = match token.kind() {
                Infty => env.ctx().val_infty(),
                Nan => env.ctx().val_nan(),
                _ => Val::from_integer(env.ctx(), token.int()?),
            };
            (
                PwQPolynomial::from_qpolynomial(QPolynomial::val_on_domain(env.space.clone(), val)),
                input.tail(1),
            )
        }
        Char('[') | Floor | Ceil | Floord | Ceild => {
            let rest = if token.kind() == Char('[') {
                input.group('[')?.1
            } else {
                input.tail(1).group('(')?.1
            };
            let part = input.head(input.tokens.len() - rest.tokens.len());
            (PwQPolynomial::from_pw_aff(env.piecewise(part)?), rest)
        }
        _ => return Err(input.error("expected polynomial factor")),
    };
    if rest.first() == Some(Char('^')) {
        let exponent = rest
            .tokens
            .get(1)
            .ok_or_else(|| rest.error("expected exponent"))?;
        let exponent = exponent
            .int()?
            .to_u64()
            .and_then(|n| u32::try_from(n).ok())
            .filter(|&n| n <= 10_000)
            .ok_or_else(|| exponent.error("invalid or excessively large exponent"))?;
        value = if exponent == 0 {
            PwQPolynomial::from_qpolynomial(QPolynomial::val_on_domain(env.space.clone(), 1))
        } else {
            value.pow(exponent)?
        };
        rest = rest.tail(2);
    }
    if rest.first() == Some(Char('/')) {
        let (denominator, next) = super::grammar::signed_power(rest.tail(1))?;
        if denominator.is_zero() {
            return Err(rest.error("zero denominator"));
        }
        value = value.scale_down_val(Val::from_integer(env.ctx(), denominator))?;
        rest = next;
    }
    Ok((value, rest))
}
