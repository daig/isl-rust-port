#[cfg(feature = "stream")]
use crate::Val;
use crate::int::Int;
use crate::{Context, IslError, IslResult};
use std::collections::HashMap;
use std::io::BufRead;
#[cfg(feature = "stream")]
use std::io::{BufReader, Read};

mod grammar;
mod objects;
#[cfg(feature = "polynomial")]
mod polynomial;
pub(crate) mod yaml;

#[cfg(feature = "stream")]
pub use objects::StreamObj;

/// The lexical category of an input token.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum TokenKind {
    Char(char),
    Unknown,
    Value,
    Ident,
    String,
    Ge,
    Le,
    Gt,
    Lt,
    Ne,
    EqEq,
    LexGe,
    LexLe,
    LexGt,
    LexLt,
    To,
    And,
    Or,
    Exists,
    Not,
    Def,
    Infty,
    Nan,
    Min,
    Max,
    Rat,
    True,
    False,
    Ceild,
    Floord,
    Mod,
    Ceil,
    Floor,
    Implies,
    IntDiv,
    #[cfg(feature = "stream")]
    Keyword(u32),
    #[doc(hidden)]
    #[cfg(feature = "stream")]
    Map,
    #[doc(hidden)]
    #[cfg(feature = "stream")]
    Aff,
}

use TokenKind::{Char, Ident, Value};

/// A token and its position in the source. Lines and columns start at one.
#[derive(Clone, Debug)]
pub struct Token {
    kind: TokenKind,
    #[cfg(feature = "stream")]
    line: usize,
    col: usize,
    offset: usize,
    on_new_line: bool,
    keyword: bool,
    string: Option<String>,
    integer: Option<Int>,
}

impl Token {
    #[must_use]
    pub fn kind(&self) -> TokenKind {
        self.kind
    }

    #[must_use]
    #[cfg(feature = "stream")]
    pub fn line(&self) -> usize {
        self.line
    }

    #[must_use]
    pub fn col(&self) -> usize {
        self.col
    }

    #[must_use]
    pub fn offset(&self) -> usize {
        self.offset
    }

    #[must_use]
    pub fn on_new_line(&self) -> bool {
        self.on_new_line
    }

    #[must_use]
    pub fn is_keyword(&self) -> bool {
        self.keyword
    }

    #[must_use]
    #[cfg(feature = "stream")]
    pub fn has_str(&self) -> bool {
        self.string.is_some()
    }

    #[must_use]
    pub fn as_str(&self) -> Option<&str> {
        self.string.as_deref()
    }

    /// Get the integer represented by this token.
    ///
    /// # Errors
    ///
    /// Returns an error for a noninteger token or an interrupted context.
    #[cfg(feature = "stream")]
    pub fn try_val(&self, ctx: &Context) -> IslResult<Val> {
        ctx.check_tick()?;
        Ok(Val::from_integer(ctx, self.int()?))
    }

    fn int(&self) -> IslResult<Int> {
        self.integer
            .clone()
            .ok_or_else(|| self.error("expected integer"))
    }

    fn error(&self, message: impl Into<String>) -> IslError {
        parse_error(message, self.offset)
    }
}

fn parse_error(message: impl Into<String>, offset: usize) -> IslError {
    IslError::Parse(crate::ParseError::Syntax {
        message: message.into(),
        offset: Some(offset),
    })
}

fn parse_context(error: IslError, offset: usize) -> IslError {
    match error {
        IslError::Limit(crate::LimitError::Aborted | crate::LimitError::QuotaExceeded { .. })
        | IslError::Parse(_) => error,
        _ => parse_error(error.to_string(), offset),
    }
}

/// Incremental text and YAML reader attached to an isl context.
pub struct Stream<'a> {
    ctx: Context,
    reader: Box<dyn BufRead + 'a>,
    line: usize,
    col: usize,
    offset: usize,
    last_line: usize,
    newline: bool,
    backslash: Option<(usize, usize, usize)>,
    tokens: Vec<Token>,
    keywords: HashMap<String, TokenKind>,
    yaml: Vec<yaml::Frame>,
    depth: usize,
}

impl<'a> Stream<'a> {
    #[must_use]
    pub fn new_str(ctx: &Context, input: &'a str) -> Self {
        Self::new_buf_read(ctx, input.as_bytes())
    }

    #[must_use]
    pub fn new_buf_read<R: BufRead + 'a>(ctx: &Context, reader: R) -> Self {
        Self {
            ctx: ctx.clone(),
            reader: Box::new(reader),
            line: 1,
            col: 1,
            offset: 0,
            last_line: 0,
            newline: false,
            backslash: None,
            tokens: Vec::new(),
            keywords: HashMap::new(),
            yaml: Vec::new(),
            depth: 0,
        }
    }

    /// Wrap a reader in a buffer owned by the stream.
    #[cfg(feature = "stream")]
    #[must_use]
    pub fn new_reader<R: Read + 'a>(ctx: &Context, reader: R) -> Self {
        Self::new_buf_read(ctx, BufReader::new(reader))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        &self.ctx
    }

    pub(crate) fn error(&self, message: impl Into<String>) -> IslError {
        parse_error(
            message,
            self.tokens.last().map_or(self.offset, Token::offset),
        )
    }

    fn raw_peek(&mut self) -> IslResult<Option<u8>> {
        self.reader
            .fill_buf()
            .map(|buf| buf.first().copied())
            .map_err(|err| parse_error(err.to_string(), self.offset))
    }

    fn raw_advance(&mut self, byte: u8) -> IslResult<()> {
        self.ctx.check_tick()?;
        self.reader.consume(1);
        self.offset += 1;
        if byte == b'\n' {
            self.line += 1;
            self.col = 1;
        } else {
            self.col += 1;
        }
        Ok(())
    }

    fn peek_byte(&mut self) -> IslResult<Option<u8>> {
        if self.backslash.is_some() {
            return Ok(Some(b'\\'));
        }
        loop {
            let byte = self.raw_peek()?;
            if byte != Some(b'\\') {
                return Ok(byte);
            }
            let location = (self.line, self.col, self.offset);
            self.raw_advance(b'\\')?;
            if self.raw_peek()? == Some(b'\n') {
                self.raw_advance(b'\n')?;
            } else {
                self.backslash = Some(location);
                return Ok(byte);
            }
        }
    }

    fn advance(&mut self, byte: u8) -> IslResult<()> {
        if self.backslash.take().is_some() {
            Ok(())
        } else {
            self.raw_advance(byte)
        }
    }

    fn take_byte(&mut self, expected: u8) -> IslResult<bool> {
        if self.peek_byte()? == Some(expected) {
            self.advance(expected)?;
            Ok(true)
        } else {
            Ok(false)
        }
    }

    /// Skip through the next logical newline.
    ///
    /// # Errors
    ///
    /// Returns an error on I/O failure or interruption.
    pub fn skip_line(&mut self) -> IslResult<bool> {
        self.ctx.check_tick()?;
        while let Some(byte) = self.peek_byte()? {
            self.advance(byte)?;
            if byte == b'\n' {
                self.newline = true;
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn skip_layout(&mut self, same_line: bool) -> IslResult<Option<u8>> {
        if same_line && self.newline {
            return Ok(None);
        }
        while let Some(byte) = self.peek_byte()? {
            match byte {
                b'#' => {
                    self.skip_line()?;
                    if same_line {
                        return Ok(None);
                    }
                }
                b'\n' if same_line => {
                    self.advance(byte)?;
                    self.newline = true;
                    return Ok(None);
                }
                byte if byte.is_ascii_whitespace() => self.advance(byte)?,
                _ => return Ok(Some(byte)),
            }
        }
        Ok(None)
    }

    fn peek_punct(&mut self, byte: u8) -> IslResult<bool> {
        self.ctx.check_tick()?;
        if let Some(token) = self.tokens.last() {
            return Ok(token.kind == Char(char::from(byte)));
        }
        Ok(self.skip_layout(false)? == Some(byte))
    }

    /// Read a token, skipping whitespace and comments.
    ///
    /// # Errors
    ///
    /// Returns an error on malformed text, I/O failure or interruption.
    pub fn next_token(&mut self) -> IslResult<Option<Token>> {
        self.lex(false)
    }

    /// Read a token without passing the next unescaped newline.
    ///
    /// # Errors
    ///
    /// Returns an error on malformed text, I/O failure or interruption.
    pub fn next_token_on_same_line(&mut self) -> IslResult<Option<Token>> {
        self.lex(true)
    }

    fn lex(&mut self, same_line: bool) -> IslResult<Option<Token>> {
        self.ctx.check_tick()?;
        if let Some(token) = self.tokens.last() {
            return if same_line && token.on_new_line {
                Ok(None)
            } else {
                Ok(self.tokens.pop())
            };
        }
        let Some(byte) = self.skip_layout(same_line)? else {
            return Ok(None);
        };
        let (line, col, offset) = self.backslash.unwrap_or((self.line, self.col, self.offset));
        let mut tok = Token {
            kind: TokenKind::Unknown,
            #[cfg(feature = "stream")]
            line,
            col,
            offset,
            on_new_line: self.last_line != line,
            keyword: false,
            string: None,
            integer: None,
        };
        self.last_line = line;
        self.newline = false;
        self.advance(byte)?;
        if byte.is_ascii_digit() {
            let mut bytes = vec![byte];
            self.scan(&mut bytes, u8::is_ascii_digit)?;
            tok.integer = num_bigint::BigInt::parse_bytes(&bytes, 10).map(Int::from_bigint);
            tok.kind = Value;
        } else if byte.is_ascii_alphabetic() || byte == b'_' {
            let mut bytes = vec![byte];
            self.scan(&mut bytes, |b| b.is_ascii_alphanumeric() || *b == b'_')?;
            self.scan(&mut bytes, |b| *b == b'\'')?;
            let name = String::from_utf8(bytes).map_err(|err| tok.error(err.to_string()))?;
            tok.kind = builtin(&name)
                .or_else(|| self.keywords.get(&name).copied())
                .unwrap_or(Ident);
            tok.keyword = tok.kind != Ident;
            tok.string = Some(name);
        } else if byte == b'"' {
            let mut bytes = Vec::new();
            self.scan(&mut bytes, |b| !matches!(b, b'"' | b'\n'))?;
            if !self.take_byte(b'"')? {
                return Err(tok.error("unterminated string"));
            }
            tok.string = Some(String::from_utf8(bytes).map_err(|err| tok.error(err.to_string()))?);
            tok.kind = TokenKind::String;
        } else {
            (tok.kind, tok.string) = self.operator(byte)?;
        }
        Ok(Some(tok))
    }

    fn scan(&mut self, bytes: &mut Vec<u8>, accept: impl Fn(&u8) -> bool) -> IslResult<()> {
        while let Some(byte) = self.peek_byte()?.filter(&accept) {
            self.advance(byte)?;
            bytes.push(byte);
        }
        Ok(())
    }

    fn operator(&mut self, byte: u8) -> IslResult<(TokenKind, Option<String>)> {
        use TokenKind::{And, Def, EqEq, IntDiv, Ne, Not, Or, To, Unknown};
        let op = match byte {
            b'=' if self.take_byte(b'=')? => (EqEq, "=="),
            b':' if self.take_byte(b'=')? => (Def, ":="),
            b'-' if self.take_byte(b'>')? => (To, "->"),
            b'>' | b'<' => return self.comparison(byte),
            b'&' if self.take_byte(b'&')? => (And, "&&"),
            b'&' => (And, "&"),
            b'|' if self.take_byte(b'|')? => (Or, "||"),
            b'|' => (Or, "|"),
            b'!' if self.take_byte(b'=')? => (Ne, "!="),
            b'!' => (Not, "!"),
            b'/' if self.take_byte(b'/')? => (IntDiv, "//"),
            b'/' if self.take_byte(b'\\')? => (And, "/\\"),
            b'\\' if self.take_byte(b'/')? => (Or, "\\/"),
            b'(' | b')' | b'+' | b'-' | b'*' | b'/' | b'%' | b'?' | b'^' | b'@' | b'$' | b'\\'
            | b',' | b'.' | b';' | b'[' | b']' | b'{' | b'}' | b':' | b'=' => {
                return Ok((Char(char::from(byte)), None));
            }
            _ => return Ok((Unknown, None)),
        };
        Ok((op.0, Some(op.1.into())))
    }

    fn comparison(&mut self, byte: u8) -> IslResult<(TokenKind, Option<String>)> {
        use TokenKind::{Ge, Gt, Le, LexGe, LexGt, LexLe, LexLt, Lt};
        let double = self.take_byte(byte)?;
        let equal = self.take_byte(b'=')?;
        let (kind, spelling) = match (byte == b'>', double, equal) {
            (true, true, true) => (LexGe, ">>="),
            (true, true, false) => (LexGt, ">>"),
            (true, false, true) => (Ge, ">="),
            (true, false, false) => (Gt, ">"),
            (false, true, true) => (LexLe, "<<="),
            (false, true, false) => (LexLt, "<<"),
            (false, false, true) => (Le, "<="),
            (false, false, false) => (Lt, "<"),
        };
        Ok((kind, Some(spelling.into())))
    }

    fn required(&mut self) -> IslResult<Token> {
        self.next_token()?
            .ok_or_else(|| self.error("unexpected end of input"))
    }

    fn peek_token(&mut self) -> IslResult<Option<&Token>> {
        if self.tokens.is_empty()
            && let Some(token) = self.next_token()?
        {
            self.push_token(token);
        }
        Ok(self.tokens.last())
    }

    /// Check whether the next token has the given kind.
    ///
    /// # Errors
    ///
    /// Propagates lexer errors.
    pub fn next_token_is(&mut self, kind: TokenKind) -> IslResult<bool> {
        Ok(self.peek_token()?.is_some_and(|token| token.kind == kind))
    }

    pub fn push_token(&mut self, token: Token) {
        self.tokens.push(token);
    }

    #[cfg(feature = "stream")]
    pub fn flush_tokens(&mut self) {
        self.tokens.clear();
    }

    /// Consume a token if the next token has the given kind.
    ///
    /// # Errors
    ///
    /// Propagates lexer errors.
    pub fn eat_if_available(&mut self, kind: TokenKind) -> IslResult<bool> {
        let matches = self.next_token_is(kind)?;
        if matches {
            self.tokens.pop();
        }
        Ok(matches)
    }

    /// Consume a token of the given kind.
    ///
    /// # Errors
    ///
    /// Returns an error if the token is missing, or if the lexer fails.
    pub fn eat(&mut self, kind: TokenKind) -> IslResult<()> {
        let token = self.required()?;
        if token.kind == kind {
            Ok(())
        } else {
            Err(token.error(format!("expected {kind:?}")))
        }
    }

    /// Read the next identifier if present.
    ///
    /// # Errors
    ///
    /// Propagates lexer errors.
    #[cfg(feature = "stream")]
    pub fn read_ident_if_available(&mut self) -> IslResult<Option<String>> {
        if self.next_token_is(Ident)? {
            Ok(self.required()?.string)
        } else {
            Ok(None)
        }
    }

    /// Check whether any tokens remain.
    ///
    /// # Errors
    ///
    /// Propagates lexer errors.
    pub fn is_empty(&mut self) -> IslResult<bool> {
        Ok(self.peek_token()?.is_none())
    }

    /// Register a case-sensitive keyword and return its lexical category.
    #[cfg(feature = "stream")]
    pub fn register_keyword(&mut self, name: &str) -> TokenKind {
        let index = u32::try_from(self.keywords.len()).unwrap_or(u32::MAX);
        *self
            .keywords
            .entry(name.to_owned())
            .or_insert(TokenKind::Keyword(index))
    }

    pub(crate) fn nested<T>(
        &mut self,
        parse: impl FnOnce(&mut Self) -> IslResult<T>,
    ) -> IslResult<T> {
        self.ctx.check_tick()?;
        if self.depth >= 128 {
            return Err(self.error("nesting limit exceeded"));
        }
        self.depth += 1;
        let result = parse(self);
        self.depth -= 1;
        result
    }
}

fn builtin(name: &str) -> Option<TokenKind> {
    use TokenKind::{
        And, Ceil, Ceild, Exists, False, Floor, Floord, Implies, Infty, Max, Min, Mod, Nan, Not,
        Or, Rat, True,
    };
    Some(match name.to_ascii_lowercase().as_str() {
        "exists" => Exists,
        "and" => And,
        "or" => Or,
        "implies" => Implies,
        "not" => Not,
        "infty" | "infinity" => Infty,
        "nan" => Nan,
        "min" => Min,
        "max" => Max,
        "rat" => Rat,
        "true" => True,
        "false" => False,
        "ceild" => Ceild,
        "floord" => Floord,
        "mod" => Mod,
        "ceil" => Ceil,
        "floor" => Floor,
        _ => return None,
    })
}
