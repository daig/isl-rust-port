//! Reusable parser state and transactional lookahead.

use crate::error::{ParseError, ParseErrorKind, SourceSpan};

use super::lexer::{Lexer, Symbol, Token, TokenKind};

/// A bounded snapshot used for one explicit speculative parse.
pub(crate) struct Checkpoint<'input> {
    lexer: Lexer<'input>,
    lookahead: Option<Token<'input>>,
    delimiters: Vec<(char, SourceSpan)>,
    contexts: Vec<String>,
}

/// Context-free parser mechanics shared by family-specific lowerers.
pub(crate) struct Parser<'input> {
    lexer: Lexer<'input>,
    lookahead: Option<Token<'input>>,
    delimiters: Vec<(char, SourceSpan)>,
    contexts: Vec<String>,
    source_label: Option<String>,
}

impl<'input> Parser<'input> {
    pub(crate) fn new(input: &'input str) -> Self {
        Self {
            lexer: Lexer::new(input),
            lookahead: None,
            delimiters: Vec::new(),
            contexts: Vec::new(),
            source_label: None,
        }
    }

    pub(crate) fn set_source_label(&mut self, label: impl Into<String>) {
        self.source_label = Some(label.into());
    }

    pub(crate) fn peek(&mut self) -> Result<Token<'input>, ParseError> {
        if let Some(token) = self.lookahead {
            return Ok(token);
        }
        let token = self
            .lexer
            .next_token()
            .map_err(|error| self.attach_context(error))?;
        self.lookahead = Some(token);
        Ok(token)
    }

    pub(crate) fn next(&mut self) -> Result<Token<'input>, ParseError> {
        let token = self.peek()?;
        self.lookahead = None;
        self.update_delimiters(token)?;
        Ok(token)
    }

    pub(crate) fn eat(&mut self, symbol: Symbol) -> Result<bool, ParseError> {
        if self.peek()?.kind != TokenKind::Symbol(symbol) {
            return Ok(false);
        }
        self.next()?;
        Ok(true)
    }

    pub(crate) fn expect_symbol(&mut self, symbol: Symbol) -> Result<SourceSpan, ParseError> {
        let token = self.peek()?;
        if token.kind == TokenKind::Symbol(symbol) {
            self.next()?;
            return Ok(token.span);
        }
        Err(self.expected(symbol.spelling(), token))
    }

    pub(crate) fn expect_integer(&mut self) -> Result<(&'input str, SourceSpan), ParseError> {
        let token = self.peek()?;
        if let TokenKind::Integer(value) = token.kind {
            self.next()?;
            return Ok((value, token.span));
        }
        Err(self.expected("an integer", token))
    }

    pub(crate) fn expect_name(&mut self) -> Result<(&'input str, SourceSpan), ParseError> {
        let token = self.peek()?;
        let value = match token.kind {
            TokenKind::Identifier(value) | TokenKind::String(value) => value,
            _ => return Err(self.expected("a name", token)),
        };
        self.next()?;
        Ok((value, token.span))
    }

    pub(crate) fn finish(&mut self) -> Result<(), ParseError> {
        let token = self.peek()?;
        if let Some(&(opened, _)) = self.delimiters.last() {
            return Err(self.error(
                ParseErrorKind::UnclosedDelimiter {
                    opened,
                    expected: Symbol::expected_close(opened),
                },
                token.span,
            ));
        }
        if token.kind != TokenKind::End {
            return Err(self.error(ParseErrorKind::TrailingInput, token.span));
        }
        Ok(())
    }

    pub(crate) fn checkpoint(&self) -> Checkpoint<'input> {
        Checkpoint {
            lexer: self.lexer.clone(),
            lookahead: self.lookahead,
            delimiters: self.delimiters.clone(),
            contexts: self.contexts.clone(),
        }
    }

    pub(crate) fn restore(&mut self, checkpoint: Checkpoint<'input>) {
        self.lexer = checkpoint.lexer;
        self.lookahead = checkpoint.lookahead;
        self.delimiters = checkpoint.delimiters;
        self.contexts = checkpoint.contexts;
    }

    pub(crate) fn with_context<T>(
        &mut self,
        context: impl Into<String>,
        parse: impl FnOnce(&mut Self) -> Result<T, ParseError>,
    ) -> Result<T, ParseError> {
        self.contexts.push(context.into());
        let result = parse(self);
        self.contexts.pop();
        result
    }

    pub(crate) fn error(&self, kind: ParseErrorKind, span: SourceSpan) -> ParseError {
        self.attach_context(ParseError::new(kind, span))
    }

    fn expected(&self, expected: &str, token: Token<'_>) -> ParseError {
        let kind = if token.kind == TokenKind::End {
            ParseErrorKind::UnexpectedEnd {
                expected: expected.to_owned(),
            }
        } else {
            ParseErrorKind::UnexpectedToken {
                expected: expected.to_owned(),
                found: token.description(),
            }
        };
        self.error(kind, token.span)
    }

    fn attach_context(&self, mut error: ParseError) -> ParseError {
        error = error.with_contexts(&self.contexts);
        if let Some(label) = &self.source_label {
            error = error.with_source_label(label);
        }
        error
    }

    fn update_delimiters(&mut self, token: Token<'_>) -> Result<(), ParseError> {
        let TokenKind::Symbol(symbol) = token.kind else {
            if token.kind == TokenKind::End {
                if let Some(&(opened, _)) = self.delimiters.last() {
                    return Err(self.error(
                        ParseErrorKind::UnclosedDelimiter {
                            opened,
                            expected: Symbol::expected_close(opened),
                        },
                        token.span,
                    ));
                }
            }
            return Ok(());
        };

        if let Some(opened) = symbol.opening() {
            self.delimiters.push((opened, token.span));
            return Ok(());
        }
        let Some(found) = symbol.closing() else {
            return Ok(());
        };
        let Some(&(opened, _)) = self.delimiters.last() else {
            return Err(self.error(
                ParseErrorKind::UnexpectedToken {
                    expected: String::from("an opening delimiter"),
                    found: found.to_string(),
                },
                token.span,
            ));
        };
        let expected = Symbol::expected_close(opened);
        if found != expected {
            return Err(self.error(
                ParseErrorKind::MismatchedDelimiter { expected, found },
                token.span,
            ));
        }
        self.delimiters.pop();
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn delimiter_stack_accepts_nesting_and_rejects_mismatch() {
        let mut parser = Parser::new("{ [ (x) ] }");
        while parser.next().unwrap().kind != TokenKind::End {}
        parser.finish().unwrap();

        let mut parser = Parser::new("{ x ]");
        parser.next().unwrap();
        parser.next().unwrap();
        let error = parser.next().unwrap_err();
        assert_eq!(
            error.kind(),
            &ParseErrorKind::MismatchedDelimiter {
                expected: '}',
                found: ']'
            }
        );
        assert_eq!(error.span().byte_range(), 4..5);
    }

    #[test]
    fn checkpoint_restores_lexer_lookahead_and_delimiters() {
        let mut parser = Parser::new("(first) second");
        let checkpoint = parser.checkpoint();
        parser.expect_symbol(Symbol::LeftParen).unwrap();
        assert_eq!(parser.expect_name().unwrap().0, "first");
        parser.expect_symbol(Symbol::RightParen).unwrap();
        parser.restore(checkpoint);

        assert_eq!(
            parser.next().unwrap().kind,
            TokenKind::Symbol(Symbol::LeftParen)
        );
        assert_eq!(parser.expect_name().unwrap().0, "first");
        parser.expect_symbol(Symbol::RightParen).unwrap();
        assert_eq!(parser.expect_name().unwrap().0, "second");
        parser.finish().unwrap();
    }

    #[test]
    fn errors_capture_context_label_and_eof_position() {
        let mut parser = Parser::new("12\n(");
        parser.set_source_label("input.isl");
        parser.expect_integer().unwrap();
        parser.expect_symbol(Symbol::LeftParen).unwrap();
        let error = parser
            .with_context("set", |parser| parser.finish())
            .unwrap_err();
        assert_eq!(error.source_label(), Some("input.isl"));
        assert_eq!(error.contexts(), ["set"]);
        assert_eq!(
            (error.span().start_line(), error.span().start_column()),
            (2, 2)
        );
        assert_eq!(
            error.kind(),
            &ParseErrorKind::UnclosedDelimiter {
                opened: '(',
                expected: ')'
            }
        );
    }

    #[test]
    fn trailing_input_is_a_distinct_failure() {
        let mut parser = Parser::new("name other");
        assert_eq!(parser.expect_name().unwrap().0, "name");
        let error = parser.finish().unwrap_err();
        assert_eq!(error.kind(), &ParseErrorKind::TrailingInput);
        assert_eq!(error.span().byte_range(), 5..10);
    }
}
