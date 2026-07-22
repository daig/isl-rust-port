//! Context-free lexical mechanics.

use crate::error::{ParseError, ParseErrorKind, SourceSpan};

/// One punctuation or operator token shared by isl grammars.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Symbol {
    LeftParen,
    RightParen,
    Plus,
    Minus,
    Star,
    Percent,
    Question,
    Caret,
    At,
    Dollar,
    Comma,
    Dot,
    Semicolon,
    LeftBracket,
    RightBracket,
    LeftBrace,
    RightBrace,
    Arrow,
    Equal,
    EqualEqual,
    Colon,
    Define,
    Greater,
    GreaterEqual,
    LexGreater,
    LexGreaterEqual,
    Less,
    LessEqual,
    LexLess,
    LexLessEqual,
    And,
    Or,
    Slash,
    IntegerDivide,
    Backslash,
    Not,
    NotEqual,
}

impl Symbol {
    pub(crate) const fn spelling(self) -> &'static str {
        match self {
            Self::LeftParen => "(",
            Self::RightParen => ")",
            Self::Plus => "+",
            Self::Minus => "-",
            Self::Star => "*",
            Self::Percent => "%",
            Self::Question => "?",
            Self::Caret => "^",
            Self::At => "@",
            Self::Dollar => "$",
            Self::Comma => ",",
            Self::Dot => ".",
            Self::Semicolon => ";",
            Self::LeftBracket => "[",
            Self::RightBracket => "]",
            Self::LeftBrace => "{",
            Self::RightBrace => "}",
            Self::Arrow => "->",
            Self::Equal => "=",
            Self::EqualEqual => "==",
            Self::Colon => ":",
            Self::Define => ":=",
            Self::Greater => ">",
            Self::GreaterEqual => ">=",
            Self::LexGreater => ">>",
            Self::LexGreaterEqual => ">>=",
            Self::Less => "<",
            Self::LessEqual => "<=",
            Self::LexLess => "<<",
            Self::LexLessEqual => "<<=",
            Self::And => "&&",
            Self::Or => "||",
            Self::Slash => "/",
            Self::IntegerDivide => "//",
            Self::Backslash => "\\",
            Self::Not => "!",
            Self::NotEqual => "!=",
        }
    }

    pub(crate) const fn opening(self) -> Option<char> {
        match self {
            Self::LeftParen => Some('('),
            Self::LeftBracket => Some('['),
            Self::LeftBrace => Some('{'),
            _ => None,
        }
    }

    pub(crate) const fn closing(self) -> Option<char> {
        match self {
            Self::RightParen => Some(')'),
            Self::RightBracket => Some(']'),
            Self::RightBrace => Some('}'),
            _ => None,
        }
    }

    pub(crate) const fn expected_close(opened: char) -> char {
        match opened {
            '(' => ')',
            '[' => ']',
            '{' => '}',
            _ => unreachable!(),
        }
    }
}

/// One token borrowing its source spelling.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TokenKind<'input> {
    Integer(&'input str),
    Identifier(&'input str),
    String(&'input str),
    Symbol(Symbol),
    End,
}

/// One token and its exact source extent.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Token<'input> {
    pub(crate) kind: TokenKind<'input>,
    pub(crate) span: SourceSpan,
}

impl Token<'_> {
    pub(crate) fn description(&self) -> String {
        match self.kind {
            TokenKind::Integer(value) => value.to_owned(),
            TokenKind::Identifier(name) => name.to_owned(),
            TokenKind::String(value) => format!("\"{value}\""),
            TokenKind::Symbol(symbol) => symbol.spelling().to_owned(),
            TokenKind::End => String::from("end of input"),
        }
    }
}

/// A monotonically advancing lexer over one UTF-8 input.
#[derive(Clone)]
pub(crate) struct Lexer<'input> {
    input: &'input str,
    cursor: usize,
    line: usize,
    column: usize,
}

impl<'input> Lexer<'input> {
    pub(crate) const fn new(input: &'input str) -> Self {
        Self {
            input,
            cursor: 0,
            line: 1,
            column: 1,
        }
    }

    pub(crate) fn next_token(&mut self) -> Result<Token<'input>, ParseError> {
        self.skip_trivia();
        let start = self.position();
        let Some(character) = self.peek_char() else {
            return Ok(Token {
                kind: TokenKind::End,
                span: self.span_from(start),
            });
        };

        if character.is_ascii_digit() {
            return Ok(self.lex_integer(start));
        }
        if character.is_ascii_alphabetic() || character == '_' {
            return Ok(self.lex_identifier(start));
        }
        if character == '"' {
            return self.lex_string(start);
        }
        if let Some(symbol) = self.lex_symbol() {
            return Ok(Token {
                kind: TokenKind::Symbol(symbol),
                span: self.span_from(start),
            });
        }

        self.advance_char();
        Err(ParseError::new(
            ParseErrorKind::InvalidToken {
                found: character.to_string(),
            },
            self.span_from(start),
        ))
    }

    pub(crate) fn end_span(&self) -> SourceSpan {
        let position = self.position();
        self.span_from(position)
    }

    fn lex_integer(&mut self, start: Position) -> Token<'input> {
        while self.peek_char().is_some_and(|c| c.is_ascii_digit()) {
            self.advance_char();
        }
        Token {
            kind: TokenKind::Integer(&self.input[start.byte..self.cursor]),
            span: self.span_from(start),
        }
    }

    fn lex_identifier(&mut self, start: Position) -> Token<'input> {
        while self
            .peek_char()
            .is_some_and(|c| c.is_ascii_alphanumeric() || c == '_')
        {
            self.advance_char();
        }
        while self.peek_char() == Some('\'') {
            self.advance_char();
        }
        Token {
            kind: TokenKind::Identifier(&self.input[start.byte..self.cursor]),
            span: self.span_from(start),
        }
    }

    fn lex_string(&mut self, start: Position) -> Result<Token<'input>, ParseError> {
        self.advance_char();
        let contents_start = self.cursor;
        loop {
            match self.peek_char() {
                Some('"') => {
                    let contents_end = self.cursor;
                    self.advance_char();
                    return Ok(Token {
                        kind: TokenKind::String(&self.input[contents_start..contents_end]),
                        span: self.span_from(start),
                    });
                }
                Some('\n') => {
                    self.advance_char();
                    return Err(ParseError::new(
                        ParseErrorKind::UnexpectedToken {
                            expected: String::from("a closing quote"),
                            found: String::from("a newline"),
                        },
                        self.span_from(start),
                    ));
                }
                Some(_) => {
                    self.advance_char();
                }
                None => {
                    return Err(ParseError::new(
                        ParseErrorKind::UnexpectedEnd {
                            expected: String::from("a closing quote"),
                        },
                        self.span_from(start),
                    ));
                }
            }
        }
    }

    fn lex_symbol(&mut self) -> Option<Symbol> {
        let symbol = match self.peek_char()? {
            '(' => self.one(Symbol::LeftParen),
            ')' => self.one(Symbol::RightParen),
            '+' => self.one(Symbol::Plus),
            '*' => self.one(Symbol::Star),
            '%' => self.one(Symbol::Percent),
            '?' => self.one(Symbol::Question),
            '^' => self.one(Symbol::Caret),
            '@' => self.one(Symbol::At),
            '$' => self.one(Symbol::Dollar),
            ',' => self.one(Symbol::Comma),
            '.' => self.one(Symbol::Dot),
            ';' => self.one(Symbol::Semicolon),
            '[' => self.one(Symbol::LeftBracket),
            ']' => self.one(Symbol::RightBracket),
            '{' => self.one(Symbol::LeftBrace),
            '}' => self.one(Symbol::RightBrace),
            '-' => {
                self.advance_char();
                if self.take_if('>') {
                    Symbol::Arrow
                } else {
                    Symbol::Minus
                }
            }
            '=' => {
                self.advance_char();
                if self.take_if('=') {
                    Symbol::EqualEqual
                } else {
                    Symbol::Equal
                }
            }
            ':' => {
                self.advance_char();
                if self.take_if('=') {
                    Symbol::Define
                } else {
                    Symbol::Colon
                }
            }
            '>' => {
                self.advance_char();
                if self.take_if('=') {
                    Symbol::GreaterEqual
                } else if self.take_if('>') {
                    if self.take_if('=') {
                        Symbol::LexGreaterEqual
                    } else {
                        Symbol::LexGreater
                    }
                } else {
                    Symbol::Greater
                }
            }
            '<' => {
                self.advance_char();
                if self.take_if('=') {
                    Symbol::LessEqual
                } else if self.take_if('<') {
                    if self.take_if('=') {
                        Symbol::LexLessEqual
                    } else {
                        Symbol::LexLess
                    }
                } else {
                    Symbol::Less
                }
            }
            '&' => {
                self.advance_char();
                self.take_if('&');
                Symbol::And
            }
            '|' => {
                self.advance_char();
                self.take_if('|');
                Symbol::Or
            }
            '/' => {
                self.advance_char();
                if self.take_if('/') {
                    Symbol::IntegerDivide
                } else if self.take_if('\\') {
                    Symbol::And
                } else {
                    Symbol::Slash
                }
            }
            '\\' => {
                self.advance_char();
                if self.take_if('/') {
                    Symbol::Or
                } else {
                    Symbol::Backslash
                }
            }
            '!' => {
                self.advance_char();
                if self.take_if('=') {
                    Symbol::NotEqual
                } else {
                    Symbol::Not
                }
            }
            _ => return None,
        };
        Some(symbol)
    }

    fn one(&mut self, symbol: Symbol) -> Symbol {
        self.advance_char();
        symbol
    }

    fn skip_trivia(&mut self) {
        loop {
            while self.peek_char().is_some_and(char::is_whitespace) {
                self.advance_char();
            }
            if self.peek_char() != Some('#') {
                return;
            }
            while let Some(character) = self.advance_char() {
                if character == '\n' {
                    break;
                }
            }
        }
    }

    fn take_if(&mut self, expected: char) -> bool {
        if self.peek_char() != Some(expected) {
            return false;
        }
        self.advance_char();
        true
    }

    fn peek_char(&self) -> Option<char> {
        self.input[self.cursor..].chars().next()
    }

    fn advance_char(&mut self) -> Option<char> {
        let character = self.peek_char()?;
        self.cursor += character.len_utf8();
        if character == '\n' {
            self.line += 1;
            self.column = 1;
        } else {
            self.column += 1;
        }
        Some(character)
    }

    const fn position(&self) -> Position {
        Position {
            byte: self.cursor,
            line: self.line,
            column: self.column,
        }
    }

    const fn span_from(&self, start: Position) -> SourceSpan {
        SourceSpan::new(
            start.byte,
            self.cursor,
            start.line,
            start.column,
            self.line,
            self.column,
        )
    }
}

#[derive(Clone, Copy)]
struct Position {
    byte: usize,
    line: usize,
    column: usize,
}

#[cfg(test)]
mod tests {
    use super::*;

    fn kinds(input: &str) -> Vec<TokenKind<'_>> {
        let mut lexer = Lexer::new(input);
        let mut tokens = Vec::new();
        loop {
            let token = lexer.next_token().unwrap();
            tokens.push(token.kind);
            if token.kind == TokenKind::End {
                return tokens;
            }
        }
    }

    #[test]
    fn tokenizes_numbers_names_strings_comments_and_operators() {
        assert_eq!(
            kinds("  120 # ignored\n alpha'' \"beta gamma\" -> >= >>= /\\ // \\/ !="),
            [
                TokenKind::Integer("120"),
                TokenKind::Identifier("alpha''"),
                TokenKind::String("beta gamma"),
                TokenKind::Symbol(Symbol::Arrow),
                TokenKind::Symbol(Symbol::GreaterEqual),
                TokenKind::Symbol(Symbol::LexGreaterEqual),
                TokenKind::Symbol(Symbol::And),
                TokenKind::Symbol(Symbol::IntegerDivide),
                TokenKind::Symbol(Symbol::Or),
                TokenKind::Symbol(Symbol::NotEqual),
                TokenKind::End,
            ]
        );
    }

    #[test]
    fn spans_track_utf8_bytes_and_one_based_coordinates() {
        let mut lexer = Lexer::new("# λ\nabc @");
        let name = lexer.next_token().unwrap();
        assert_eq!(name.span.byte_range(), 5..8);
        assert_eq!((name.span.start_line(), name.span.start_column()), (2, 1));
        assert_eq!((name.span.end_line(), name.span.end_column()), (2, 4));

        let at = lexer.next_token().unwrap();
        assert_eq!(at.span.byte_range(), 9..10);
        assert_eq!((at.span.start_line(), at.span.start_column()), (2, 5));
    }

    #[test]
    fn malformed_tokens_keep_the_rejected_extent() {
        let mut lexer = Lexer::new("λ");
        let error = lexer.next_token().unwrap_err();
        assert_eq!(
            error.kind(),
            &ParseErrorKind::InvalidToken {
                found: String::from("λ")
            }
        );
        assert_eq!(error.span().byte_range(), 0..2);
        assert_eq!(
            (error.span().start_column(), error.span().end_column()),
            (1, 2)
        );

        let mut lexer = Lexer::new("\"unterminated");
        let error = lexer.next_token().unwrap_err();
        assert!(matches!(error.kind(), ParseErrorKind::UnexpectedEnd { .. }));
        assert_eq!(error.span().byte_range(), 0..13);
    }
}
