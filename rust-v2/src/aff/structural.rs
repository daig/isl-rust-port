//! Affine formatting, parsing, and operator surface.

use std::fmt;
use std::fmt::Write as _;
use std::ops::{Add, Div, Mul, Neg, Sub};

use crate::private::format::{DefaultFormat, FormatSink, write_default};
use crate::private::int::Integer;
use crate::private::syntax::lexer::{Symbol, TokenKind};
use crate::private::syntax::parser::Parser;
use crate::space::{PrintedDimNames, with_printed_dim_names, write_aff_space};
use crate::{
    Aff, AffCoeffDim, Context, Dyn, LocalSpace, Parse, ParseError, Space, SpaceDim, TupleSpec, Val,
};

impl<S: TupleSpec> DefaultFormat for Aff<S> {
    fn write_isl<W: fmt::Write + ?Sized>(&self, sink: &mut FormatSink<'_, W>) -> fmt::Result {
        write_aff_space(
            &self.local_space_ref().space(),
            self.dim(crate::AffCoeffDim::Div),
            sink,
            |sink, names| write_aff_body_with_names(self, names, sink),
        )
    }
}

impl<S: TupleSpec> fmt::Display for Aff<S> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_default(self, formatter)
    }
}

impl<S: TupleSpec> fmt::Debug for Aff<S> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("Aff(")?;
        fmt::Display::fmt(self, formatter)?;
        formatter.write_str(")")
    }
}

impl Parse for Aff<Dyn> {
    fn parse(ctx: &Context, text: &str) -> Result<Self, ParseError> {
        crate::private::syntax::parse_complete(text, "affine expression", |parser| {
            let space = crate::space::parse_aff_domain_space(ctx, parser)?;
            parser.expect_symbol(Symbol::LeftBracket)?;
            let parenthesized = parser.eat(Symbol::LeftParen)?;
            let value = parse_aff_expression(ctx, parser, &space)?;
            if parenthesized {
                parser.expect_symbol(Symbol::RightParen)?;
            }
            parser.expect_symbol(Symbol::RightBracket)?;
            parser.expect_symbol(Symbol::RightBrace)?;
            Ok(value)
        })
    }
}

pub(crate) fn parse_aff_expression(
    ctx: &Context,
    parser: &mut Parser<'_>,
    space: &Space,
) -> Result<Aff<Dyn>, ParseError> {
    parse_aff_expression_with_locals(ctx, parser, space, &[])
}

pub(crate) fn parse_aff_expression_with_locals(
    ctx: &Context,
    parser: &mut Parser<'_>,
    space: &Space,
    locals: &[String],
) -> Result<Aff<Dyn>, ParseError> {
    parse_sum(ctx, parser, space, locals)
}

fn parse_sum(
    ctx: &Context,
    parser: &mut Parser<'_>,
    space: &Space,
    locals: &[String],
) -> Result<Aff<Dyn>, ParseError> {
    let mut value = parse_product(ctx, parser, space, locals)?;
    loop {
        if parser.eat(Symbol::Plus)? {
            value = value.add(parse_product(ctx, parser, space, locals)?);
        } else if parser.eat(Symbol::Minus)? {
            value = value.sub(parse_product(ctx, parser, space, locals)?);
        } else {
            return Ok(value);
        }
    }
}

fn parse_product(
    ctx: &Context,
    parser: &mut Parser<'_>,
    space: &Space,
    locals: &[String],
) -> Result<Aff<Dyn>, ParseError> {
    let mut value = parse_unary(ctx, parser, space, locals)?;
    loop {
        if parser.eat(Symbol::Star)? {
            value = value.mul(parse_unary(ctx, parser, space, locals)?);
        } else if parser.eat(Symbol::Slash)? {
            value = value.div(parse_unary(ctx, parser, space, locals)?);
        } else if parser.eat(Symbol::IntegerDivide)? {
            value = value.div(parse_unary(ctx, parser, space, locals)?).floor();
        } else if parser.eat(Symbol::Percent)?
            || matches!(parser.peek()?.kind, TokenKind::Identifier("mod")) && {
                parser.next()?;
                true
            }
        {
            let modulus = parse_unary(ctx, parser, space, locals)?;
            if !modulus.is_constant() {
                let token = parser.peek()?;
                return Err(parser.error(
                    crate::ParseErrorKind::UnexpectedToken {
                        expected: String::from("a constant modulus"),
                        found: token.description(),
                    },
                    token.span,
                ));
            }
            value = value.mod_floor(modulus.constant());
        } else if atom_starts(parser)? {
            let right = parse_unary(ctx, parser, space, locals)?;
            if !value.is_constant() && !right.is_constant() {
                let token = parser.peek()?;
                return Err(parser.error(
                    crate::ParseErrorKind::UnexpectedToken {
                        expected: String::from(
                            "an explicit affine operator between nonconstant expressions",
                        ),
                        found: token.description(),
                    },
                    token.span,
                ));
            }
            value = value.mul(right);
        } else {
            return Ok(value);
        }
    }
}

fn atom_starts(parser: &mut Parser<'_>) -> Result<bool, ParseError> {
    Ok(match parser.peek()?.kind {
        TokenKind::Integer(_) | TokenKind::Symbol(Symbol::LeftParen) => true,
        TokenKind::Identifier(name) => !matches!(name, "and" | "or" | "mod"),
        _ => false,
    })
}

fn parse_unary(
    ctx: &Context,
    parser: &mut Parser<'_>,
    space: &Space,
    locals: &[String],
) -> Result<Aff<Dyn>, ParseError> {
    if parser.eat(Symbol::Plus)? {
        return parse_unary(ctx, parser, space, locals);
    }
    if parser.eat(Symbol::Minus)? {
        return Ok(parse_unary(ctx, parser, space, locals)?.neg());
    }
    parse_atom(ctx, parser, space, locals)
}

fn parse_atom(
    ctx: &Context,
    parser: &mut Parser<'_>,
    space: &Space,
    locals: &[String],
) -> Result<Aff<Dyn>, ParseError> {
    if parser.eat(Symbol::LeftParen)? {
        let value = parse_sum(ctx, parser, space, locals)?;
        parser.expect_symbol(Symbol::RightParen)?;
        return Ok(value);
    }
    let token = parser.peek()?;
    if matches!(
        token.kind,
        TokenKind::Integer(_) | TokenKind::Identifier("NaN")
    ) {
        let value = Val::parse_from_parser(ctx, parser)?;
        return Ok(Aff::val_on_local_space(
            expression_local_space(space, locals.len()),
            value,
        ));
    }
    let TokenKind::Identifier(name) = token.kind else {
        return Err(parser.error(
            crate::ParseErrorKind::UnexpectedToken {
                expected: String::from("an affine atom"),
                found: token.description(),
            },
            token.span,
        ));
    };
    parser.next()?;
    if name == "floor" || name == "ceil" {
        parser.expect_symbol(Symbol::LeftParen)?;
        let value = parse_sum(ctx, parser, space, locals)?;
        parser.expect_symbol(Symbol::RightParen)?;
        return Ok(if name == "floor" {
            value.floor()
        } else {
            value.ceil()
        });
    }
    let (dim, pos) = resolve_variable(space, locals, name).ok_or_else(|| {
        parser.error(
            crate::ParseErrorKind::UnexpectedToken {
                expected: String::from("a declared affine dimension"),
                found: name.to_owned(),
            },
            token.span,
        )
    })?;
    Ok(Aff::var_on_local_space(
        expression_local_space(space, locals.len()),
        dim,
        pos,
    ))
}

fn expression_local_space(space: &Space, locals: usize) -> LocalSpace {
    let local = if space.is_map() {
        LocalSpace::from(space.clone()).wrap()
    } else {
        LocalSpace::from(space.clone())
    };
    if locals == 0 {
        local
    } else {
        local.add_dims(crate::LocalSpaceDim::Div, locals)
    }
}

fn resolve_variable(space: &Space, locals: &[String], name: &str) -> Option<(AffCoeffDim, usize)> {
    if let Some(pos) = locals.iter().position(|local| local == name) {
        return Some((AffCoeffDim::Div, pos));
    }
    if let Some(pos) = space.find_dim_by_name(SpaceDim::Param, name) {
        return Some((AffCoeffDim::Param, pos));
    }
    if space.is_set() {
        return space
            .find_dim_by_name(SpaceDim::Set, name)
            .map(|pos| (AffCoeffDim::In, pos));
    }
    if let Some(pos) = space.find_dim_by_name(SpaceDim::In, name) {
        return Some((AffCoeffDim::In, pos));
    }
    let input = space.dim(SpaceDim::In);
    space
        .find_dim_by_name(SpaceDim::Out, name)
        .map(|pos| (AffCoeffDim::In, input + pos))
}

pub(crate) fn write_affine_expression<S: TupleSpec, W: fmt::Write + ?Sized>(
    aff: &Aff<S>,
    sink: &mut FormatSink<'_, W>,
) -> fmt::Result {
    with_printed_dim_names(
        &aff.local_space_ref().space(),
        aff.dim(crate::AffCoeffDim::Div),
        |names| write_aff_num(aff, names, sink),
    )
}

/// Writes an affine numerator without the modulo rewrite used by standalone
/// affine-object formatting.
///
/// C relation printing calls `print_affine` for constraint sides and division
/// definitions.  Only its dedicated equality branch rewrites a divisible
/// local-division term as a modulo expression.
pub(crate) fn write_linear_affine_expression<S: TupleSpec, W: fmt::Write + ?Sized>(
    aff: &Aff<S>,
    available_divs: usize,
    sink: &mut FormatSink<'_, W>,
) -> fmt::Result {
    with_printed_dim_names(
        &aff.local_space_ref().space(),
        aff.dim(crate::AffCoeffDim::Div),
        |names| {
            let mut active = vec![false; names.divisions.len()];
            write_linear(
                sink,
                aff,
                names,
                &aff.coefficient_row()[1..],
                available_divs,
                &mut active,
            )
        },
    )
}

fn write_aff_body_with_names<S: TupleSpec, W: fmt::Write + ?Sized>(
    aff: &Aff<S>,
    names: &PrintedDimNames,
    sink: &mut FormatSink<'_, W>,
) -> fmt::Result {
    if aff.is_nan() {
        return sink.write_str("NaN");
    }
    let row = aff.coefficient_row();
    let denominator = &row[0];
    sink.write_str("(")?;
    write_aff_num(aff, names, sink)?;
    if denominator.is_one() {
        sink.write_str(")")
    } else {
        sink.write_str(")/")?;
        sink.write_display(denominator)
    }
}

fn write_aff_num<S: TupleSpec, W: fmt::Write + ?Sized>(
    aff: &Aff<S>,
    names: &PrintedDimNames,
    sink: &mut FormatSink<'_, W>,
) -> fmt::Result {
    let ordinary = names.params.len() + names.input.len();
    let last_modulo = (0..names.divisions.len()).rev().find(|&division| {
        let coefficient = &aff.coefficient_row()[2 + ordinary + division];
        !coefficient.is_zero()
            && coefficient
                .is_divisible_by(aff.local_space_ref().division_table().element(division, 0))
    });
    let Some(last) = last_modulo else {
        let mut active = vec![false; names.divisions.len()];
        return write_linear(
            sink,
            aff,
            names,
            &aff.coefficient_row()[1..],
            names.divisions.len(),
            &mut active,
        );
    };

    let denominator = aff.coefficient_row()[0].clone();
    let mut rest = aff.clone();
    rest.scale_integer(&denominator);
    let column = 2 + ordinary + last;
    let coefficient = rest.coefficient_row()[column].clone();
    rest.row_mut()[column].assign_i64(0);

    let mut division = aff.local_div(last);
    let modulus = division.coefficient_row()[0].clone();
    let mut multiplier = coefficient;
    multiplier.div_exact_assign(&modulus);
    division.scale_integer(&modulus);
    let mut term = division.clone();
    term.scale_integer(&multiplier);
    rest = rest.add(term);

    let first = rest.plain_is_zero();
    if !first {
        with_printed_dim_names(
            &rest.local_space_ref().space(),
            rest.dim(crate::AffCoeffDim::Div),
            |rest_names| write_aff_num(&rest, rest_names, sink),
        )?;
    }
    multiplier.neg_assign();
    write_modulo_term(sink, &division, names, first, multiplier, &modulus)
}

fn write_modulo_term<S: TupleSpec, W: fmt::Write + ?Sized>(
    sink: &mut FormatSink<'_, W>,
    division: &Aff<S>,
    names: &PrintedDimNames,
    first: bool,
    mut multiplier: Integer,
    modulus: &Integer,
) -> fmt::Result {
    let negative = multiplier.sign() == std::cmp::Ordering::Less;
    if !first {
        if negative {
            multiplier.neg_assign();
            sink.write_str(" - ")?;
        } else {
            sink.write_str(" + ")?;
        }
    }
    let unit = multiplier.is_one();
    if !unit {
        sink.write_display(&multiplier)?;
        sink.write_str("*(")?;
    }
    sink.write_str("(")?;
    write_aff_num(division, names, sink)?;
    sink.write_str(") mod ")?;
    sink.write_display(modulus)?;
    if !unit {
        sink.write_str(")")?;
    }
    Ok(())
}

fn write_linear<S: TupleSpec, W: fmt::Write + ?Sized>(
    sink: &mut FormatSink<'_, W>,
    aff: &Aff<S>,
    names: &PrintedDimNames,
    row: &[Integer],
    available_divs: usize,
    active: &mut [bool],
) -> fmt::Result {
    let ordinary = names.params.len() + names.input.len();
    let mut first = true;
    for (position, coefficient) in row.iter().enumerate() {
        if coefficient.is_zero() {
            continue;
        }
        let negative = coefficient.sign() == std::cmp::Ordering::Less;
        if first {
            if negative {
                sink.write_str("-")?;
            }
        } else if negative {
            sink.write_str(" - ")?;
        } else {
            sink.write_str(" + ")?;
        }
        let mut magnitude = coefficient.clone();
        if negative {
            magnitude.neg_assign();
        }
        if position == 0 {
            sink.write_display(&magnitude)?;
            first = false;
            continue;
        }
        let variable = position - 1;
        let is_division = variable >= ordinary;
        let is_defined = is_division
            && variable - ordinary < available_divs
            && !aff
                .local_space_ref()
                .division_table()
                .element(variable - ordinary, 0)
                .is_zero();
        if !magnitude.is_one() {
            sink.write_display(&magnitude)?;
            if is_defined {
                sink.write_str("*")?;
            }
        }
        if variable < names.params.len() {
            sink.write_str(&names.params[variable])?;
        } else if variable < ordinary {
            sink.write_str(&names.input[variable - names.params.len()])?;
        } else {
            let div = variable - ordinary;
            if is_defined {
                write_division(sink, aff, names, div, active)?;
            } else {
                sink.write_str(&names.divisions[div])?;
            }
        }
        first = false;
    }
    if first {
        sink.write_str("0")?;
    }
    Ok(())
}

fn write_division<S: TupleSpec, W: fmt::Write + ?Sized>(
    sink: &mut FormatSink<'_, W>,
    aff: &Aff<S>,
    names: &PrintedDimNames,
    div: usize,
    active: &mut [bool],
) -> fmt::Result {
    if active[div] {
        return sink.write_str(&names.divisions[div]);
    }
    active[div] = true;
    let row = aff.local_space_ref().division_table().row(div);
    sink.write_str("floor((")?;
    write_linear(sink, aff, names, &row[1..], div, active)?;
    sink.write_str(")/")?;
    sink.write_display(&row[0])?;
    sink.write_str(")")?;
    active[div] = false;
    Ok(())
}

macro_rules! impl_aff_binary {
    ($trait:ident, $method:ident, $operation:ident) => {
        impl<S: TupleSpec> $trait<Aff<S>> for Aff<S> {
            type Output = Aff<S>;

            fn $method(self, right: Aff<S>) -> Self::Output {
                self.$operation(right)
            }
        }

        impl<S: TupleSpec> $trait<&Aff<S>> for Aff<S> {
            type Output = Aff<S>;

            fn $method(self, right: &Aff<S>) -> Self::Output {
                self.$operation(right.clone())
            }
        }

        impl<S: TupleSpec> $trait<Aff<S>> for &Aff<S> {
            type Output = Aff<S>;

            fn $method(self, right: Aff<S>) -> Self::Output {
                self.clone().$operation(right)
            }
        }

        impl<S: TupleSpec> $trait<&Aff<S>> for &Aff<S> {
            type Output = Aff<S>;

            fn $method(self, right: &Aff<S>) -> Self::Output {
                self.clone().$operation(right.clone())
            }
        }
    };
}

impl_aff_binary!(Add, add, add);
impl_aff_binary!(Sub, sub, sub);
impl_aff_binary!(Mul, mul, mul);
impl_aff_binary!(Div, div, div);

impl<S: TupleSpec> Neg for Aff<S> {
    type Output = Aff<S>;

    fn neg(self) -> Self::Output {
        Aff::neg(self)
    }
}

impl<S: TupleSpec> Neg for &Aff<S> {
    type Output = Aff<S>;

    fn neg(self) -> Self::Output {
        self.clone().neg()
    }
}

macro_rules! impl_aff_scalar {
    ($scalar:ty) => {
        impl<S: TupleSpec> Add<$scalar> for Aff<S> {
            type Output = Aff<S>;

            fn add(self, right: $scalar) -> Self::Output {
                self.add_constant(right)
            }
        }

        impl<S: TupleSpec> Add<$scalar> for &Aff<S> {
            type Output = Aff<S>;

            fn add(self, right: $scalar) -> Self::Output {
                self.clone().add_constant(right)
            }
        }

        impl<S: TupleSpec> Sub<$scalar> for Aff<S> {
            type Output = Aff<S>;

            fn sub(self, right: $scalar) -> Self::Output {
                let value = crate::IntoVal::into_val(right, self.ctx());
                self.add_constant(-value)
            }
        }

        impl<S: TupleSpec> Sub<$scalar> for &Aff<S> {
            type Output = Aff<S>;

            fn sub(self, right: $scalar) -> Self::Output {
                self.clone()
                    .add_constant(-crate::IntoVal::into_val(right, self.ctx()))
            }
        }

        impl<S: TupleSpec> Mul<$scalar> for Aff<S> {
            type Output = Aff<S>;

            fn mul(self, right: $scalar) -> Self::Output {
                self.scale(right)
            }
        }

        impl<S: TupleSpec> Mul<$scalar> for &Aff<S> {
            type Output = Aff<S>;

            fn mul(self, right: $scalar) -> Self::Output {
                self.clone().scale(right)
            }
        }

        impl<S: TupleSpec> Div<$scalar> for Aff<S> {
            type Output = Aff<S>;

            fn div(self, right: $scalar) -> Self::Output {
                self.scale_down(right)
            }
        }

        impl<S: TupleSpec> Div<$scalar> for &Aff<S> {
            type Output = Aff<S>;

            fn div(self, right: $scalar) -> Self::Output {
                self.clone().scale_down(right)
            }
        }
    };
}

impl_aff_scalar!(crate::Val);
impl_aff_scalar!(&crate::Val);
impl_aff_scalar!(i8);
impl_aff_scalar!(i16);
impl_aff_scalar!(i32);
impl_aff_scalar!(i64);
impl_aff_scalar!(i128);
impl_aff_scalar!(isize);
impl_aff_scalar!(u8);
impl_aff_scalar!(u16);
impl_aff_scalar!(u32);
impl_aff_scalar!(u64);
impl_aff_scalar!(u128);
impl_aff_scalar!(usize);
