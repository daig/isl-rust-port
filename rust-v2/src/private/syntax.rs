//! Reusable parser substrate.

pub(crate) mod lexer;
pub(crate) mod parser;

use crate::error::ParseError;

use parser::Parser;

/// Runs one family-owned lowering function and leaves trailing input unread.
pub(crate) fn parse_prefix<T>(
    input: &str,
    family: &str,
    lower: impl FnOnce(&mut Parser<'_>) -> Result<T, ParseError>,
) -> Result<T, ParseError> {
    let mut parser = Parser::new(input);
    parser.with_context(family, lower)
}

/// Runs one family-owned lowering function and requires complete input.
pub(crate) fn parse_complete<T>(
    input: &str,
    family: &str,
    lower: impl FnOnce(&mut Parser<'_>) -> Result<T, ParseError>,
) -> Result<T, ParseError> {
    let mut parser = Parser::new(input);
    parser.with_context(family, |parser| {
        let value = lower(parser)?;
        parser.finish()?;
        Ok(value)
    })
}
