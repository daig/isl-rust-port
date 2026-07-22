//! Focused recoverable errors and context-bound parsing.

use std::fmt;
use std::ops::Range;

use crate::Context;

/// A half-open UTF-8 byte range with one-based source coordinates.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SourceSpan {
    byte_start: usize,
    byte_end: usize,
    start_line: usize,
    start_column: usize,
    end_line: usize,
    end_column: usize,
}

impl SourceSpan {
    pub(crate) const fn new(
        byte_start: usize,
        byte_end: usize,
        start_line: usize,
        start_column: usize,
        end_line: usize,
        end_column: usize,
    ) -> Self {
        Self {
            byte_start,
            byte_end,
            start_line,
            start_column,
            end_line,
            end_column,
        }
    }

    /// Returns the half-open UTF-8 byte range.
    #[inline]
    pub fn byte_range(&self) -> Range<usize> {
        self.byte_start..self.byte_end
    }

    /// Returns the one-based line containing the first source character.
    #[inline]
    pub const fn start_line(&self) -> usize {
        self.start_line
    }

    /// Returns the one-based column containing the first source character.
    #[inline]
    pub const fn start_column(&self) -> usize {
        self.start_column
    }

    /// Returns the one-based line immediately after the covered source text.
    #[inline]
    pub const fn end_line(&self) -> usize {
        self.end_line
    }

    /// Returns the one-based column immediately after the covered source text.
    #[inline]
    pub const fn end_column(&self) -> usize {
        self.end_column
    }
}

/// The stable category of a runtime parse failure.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ParseErrorKind {
    /// Input ended before the named grammar element was found.
    UnexpectedEnd {
        /// Human-readable grammar element expected at end of input.
        expected: String,
    },
    /// A valid token occurred where another grammar element was required.
    UnexpectedToken {
        /// Human-readable grammar element required by the grammar.
        expected: String,
        /// Canonical spelling or category of the token that was found.
        found: String,
    },
    /// The lexer encountered a source character or lexeme it cannot tokenize.
    InvalidToken {
        /// The rejected source character or lexeme.
        found: String,
    },
    /// A decimal integer token could not be converted exactly.
    InvalidInteger,
    /// A closing delimiter does not match the innermost opening delimiter.
    MismatchedDelimiter {
        /// Closing delimiter required by the innermost open group.
        expected: char,
        /// Closing delimiter present in the input.
        found: char,
    },
    /// Input ended while a delimited group remained open.
    UnclosedDelimiter {
        /// The opening delimiter whose group is incomplete.
        opened: char,
        /// Closing delimiter required to finish the group.
        expected: char,
    },
    /// A complete value was followed by another token.
    TrailingInput,
    /// The input is valid syntax for a deliberately unsupported operation.
    Unsupported(UnsupportedError),
}

impl fmt::Display for ParseErrorKind {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnexpectedEnd { expected } => {
                write!(formatter, "unexpected end of input; expected {expected}")
            }
            Self::UnexpectedToken { expected, found } => {
                write!(formatter, "expected {expected}, found {found}")
            }
            Self::InvalidToken { found } => {
                write!(formatter, "invalid token {found}")
            }
            Self::InvalidInteger => formatter.write_str("invalid decimal integer"),
            Self::MismatchedDelimiter { expected, found } => {
                write!(
                    formatter,
                    "expected closing delimiter '{expected}', found '{found}'"
                )
            }
            Self::UnclosedDelimiter { opened, expected } => {
                write!(
                    formatter,
                    "delimiter '{opened}' is not closed by '{expected}'"
                )
            }
            Self::TrailingInput => formatter.write_str("unexpected trailing input"),
            Self::Unsupported(error) => fmt::Display::fmt(error, formatter),
        }
    }
}

/// An owned runtime parsing failure with exact source coordinates.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParseError {
    kind: ParseErrorKind,
    span: SourceSpan,
    source_label: Option<String>,
    contexts: Vec<String>,
}

impl ParseError {
    pub(crate) fn new(kind: ParseErrorKind, span: SourceSpan) -> Self {
        Self {
            kind,
            span,
            source_label: None,
            contexts: Vec::new(),
        }
    }

    pub(crate) fn with_contexts(mut self, contexts: &[String]) -> Self {
        if self.contexts.is_empty() {
            self.contexts.extend(contexts.iter().cloned());
        }
        self
    }

    pub(crate) fn with_source_label(mut self, label: impl Into<String>) -> Self {
        self.source_label = Some(label.into());
        self
    }

    /// Returns the stable failure category.
    #[inline]
    pub const fn kind(&self) -> &ParseErrorKind {
        &self.kind
    }

    /// Returns the exact source range associated with the failure.
    #[inline]
    pub const fn span(&self) -> SourceSpan {
        self.span
    }

    /// Returns an optional caller- or parser-provided source label.
    #[inline]
    pub fn source_label(&self) -> Option<&str> {
        self.source_label.as_deref()
    }

    /// Returns outer-to-inner grammar contexts active at the failure.
    #[inline]
    pub fn contexts(&self) -> &[String] {
        &self.contexts
    }
}

impl fmt::Display for ParseError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(label) = &self.source_label {
            write!(formatter, "{label}:")?;
        }
        write!(
            formatter,
            "{}:{}: {}",
            self.span.start_line, self.span.start_column, self.kind
        )?;
        if !self.contexts.is_empty() {
            write!(formatter, " while parsing {}", self.contexts.join(" > "))?;
        }
        Ok(())
    }
}

impl std::error::Error for ParseError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match &self.kind {
            ParseErrorKind::Unsupported(error) => Some(error),
            _ => None,
        }
    }
}

/// A valid operation or output request not supported by this implementation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnsupportedError {
    operation: String,
    detail: String,
}

impl UnsupportedError {
    pub(crate) fn new(operation: impl Into<String>, detail: impl Into<String>) -> Self {
        Self {
            operation: operation.into(),
            detail: detail.into(),
        }
    }

    /// Returns the stable operation or format classification.
    #[inline]
    pub fn operation(&self) -> &str {
        &self.operation
    }

    /// Returns the Rust-authored explanation of the unsupported request.
    #[inline]
    pub fn detail(&self) -> &str {
        &self.detail
    }
}

impl fmt::Display for UnsupportedError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "unsupported {}: {}", self.operation, self.detail)
    }
}

impl std::error::Error for UnsupportedError {}

/// Constructs one semantic value by parsing text under a target [`Context`].
pub trait Parse: Sized {
    /// Parses a complete input and returns a structured, recoverable failure.
    fn parse(ctx: &Context, text: &str) -> Result<Self, ParseError>;
}

impl Context {
    /// Parses a complete value whose type implements [`Parse`].
    #[inline]
    pub fn parse<T: Parse>(&self, text: &str) -> Result<T, ParseError> {
        T::parse(self, text)
    }
}

#[cfg(test)]
mod tests {
    use static_assertions::assert_impl_all;

    use super::*;

    assert_impl_all!(SourceSpan: Send, Sync);
    assert_impl_all!(ParseError: Send, Sync);
    assert_impl_all!(ParseErrorKind: Send, Sync);
    assert_impl_all!(UnsupportedError: Send, Sync);

    #[test]
    fn structured_error_reports_owned_location_and_context() {
        let error = ParseError::new(
            ParseErrorKind::UnexpectedEnd {
                expected: String::from("an integer"),
            },
            SourceSpan::new(4, 4, 2, 3, 2, 3),
        )
        .with_contexts(&[String::from("value"), String::from("denominator")])
        .with_source_label("fixture.isl");

        assert_eq!(error.span().byte_range(), 4..4);
        assert_eq!(error.span().start_line(), 2);
        assert_eq!(error.span().start_column(), 3);
        assert_eq!(error.contexts(), ["value", "denominator"]);
        assert_eq!(
            error.to_string(),
            "fixture.isl:2:3: unexpected end of input; expected an integer while parsing value > denominator"
        );
    }
}
