//! Text and YAML emission shared by the object printers.

mod aff;
mod ast;
mod objects;
#[cfg(feature = "polynomial")]
mod polynomial;
mod relation;
mod space;
mod structural;
mod yaml;

pub use ast::AstPrintOptions;

use crate::{AstOp, Context, Id, IslError, IslResult};
use std::collections::{HashMap, HashSet};
use std::fmt;
use std::io::Write;
use std::num::NonZeroU64;

/// Output syntax requested from an isl printer.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum OutputFormat {
    #[default]
    Isl,
    Polylib,
    PolylibConstraints,
    Omega,
    C,
    Latex,
    ExtPolylib,
}

/// Layout of YAML mappings and sequences.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum YamlStyle {
    Block,
    #[default]
    Flow,
}

enum Output {
    String(String),
    Writer(Box<dyn Write>),
}

/// A context-owned string or writer destination with isl formatting state.
#[must_use]
pub struct Printer {
    ctx: Context,
    output: Output,
    format: OutputFormat,
    style: YamlStyle,
    indent: usize,
    indent_prefix: Option<String>,
    prefix: Option<String>,
    suffix: Option<String>,
    int_width: usize,
    yaml: Vec<yaml::State>,
    notes: HashMap<NonZeroU64, (Id, Id)>,
    op_names: HashMap<AstOp, String>,
    printed_macros: HashSet<AstOp>,
}

impl fmt::Debug for Printer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Printer")
            .field("ctx", &self.ctx)
            .field("format", &self.format)
            .field("style", &self.style)
            .field("indent", &self.indent)
            .finish_non_exhaustive()
    }
}

macro_rules! printer_action {
    ($try:ident, $method:ident, $inner:ident $(, $arg:ident: $ty:ty)*) => {
        /// Emits output or advances the printer state.
        ///
        /// # Errors
        ///
        /// Returns an error on cancellation, quota exhaustion, invalid state, or write failure.
        pub fn $try(mut self, $($arg: $ty),*) -> IslResult<Self> {
            self.ctx.check_tick()?;
            self.$inner($($arg),*)?;
            Ok(self)
        }

        /// Emits output or advances the printer state.
        ///
        /// # Panics
        ///
        /// Panics if the corresponding fallible operation fails.
        pub fn $method(self, $($arg: $ty),*) -> Self {
            self.$try($($arg),*).expect("isl printer operation failed")
        }
    };
}

use printer_action;

impl Printer {
    fn new(ctx: &Context, output: Output) -> Self {
        Self {
            ctx: ctx.clone(),
            output,
            format: OutputFormat::Isl,
            style: YamlStyle::Flow,
            indent: 0,
            indent_prefix: None,
            prefix: None,
            suffix: None,
            int_width: 0,
            yaml: Vec::new(),
            notes: HashMap::new(),
            op_names: HashMap::new(),
            printed_macros: HashSet::new(),
        }
    }

    pub fn to_str(ctx: &Context) -> Self {
        Self::new(ctx, Output::String(String::new()))
    }

    pub fn to_writer(ctx: &Context, writer: impl Write + 'static) -> Self {
        Self::new(ctx, Output::Writer(Box::new(writer)))
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        &self.ctx
    }

    #[must_use]
    pub fn output_format(&self) -> OutputFormat {
        self.format
    }

    pub fn set_output_format(mut self, format: OutputFormat) -> Self {
        self.format = format;
        self
    }

    #[must_use]
    pub fn yaml_style(&self) -> YamlStyle {
        self.style
    }

    pub fn set_yaml_style(mut self, style: YamlStyle) -> Self {
        self.style = style;
        self
    }

    #[must_use]
    pub fn indent_level(&self) -> usize {
        self.indent
    }

    pub fn set_indent(mut self, indent: usize) -> Self {
        self.indent = indent;
        self
    }

    pub fn indent(mut self, delta: i32) -> Self {
        self.adjust_indent(delta);
        self
    }

    pub fn set_indent_prefix(mut self, prefix: Option<&str>) -> Self {
        self.indent_prefix = prefix.map(str::to_owned);
        self
    }

    pub fn set_prefix(mut self, prefix: Option<&str>) -> Self {
        self.prefix = prefix.map(str::to_owned);
        self
    }

    pub fn set_suffix(mut self, suffix: Option<&str>) -> Self {
        self.suffix = suffix.map(str::to_owned);
        self
    }

    pub fn set_int_width(mut self, width: usize) -> Self {
        self.int_width = width;
        self
    }

    /// # Errors
    ///
    /// Returns an error if checking the operation budget or cancellation fails.
    ///
    /// # Panics
    ///
    /// Panics if the identifier belongs to a different context.
    pub fn try_has_note(&self, id: &Id) -> IslResult<bool> {
        self.ctx.assert_same(id.ctx());
        self.ctx.check_tick()?;
        Ok(self.notes.contains_key(&id.allocation_key()))
    }

    /// # Panics
    ///
    /// Panics if the identifier belongs to a different context or the operation fails.
    #[must_use]
    pub fn has_note(&self, id: &Id) -> bool {
        self.try_has_note(id).expect("checking printer note")
    }

    /// # Errors
    ///
    /// Returns an error if checking the operation budget or cancellation fails.
    ///
    /// # Panics
    ///
    /// Panics if the identifier belongs to a different context.
    pub fn try_get_note(&self, id: &Id) -> IslResult<Option<Id>> {
        self.ctx.assert_same(id.ctx());
        self.ctx.check_tick()?;
        Ok(self
            .notes
            .get(&id.allocation_key())
            .map(|(_, note)| note.clone()))
    }

    /// # Panics
    ///
    /// Panics if the identifier belongs to a different context or the operation fails.
    #[must_use]
    pub fn get_note(&self, id: &Id) -> Option<Id> {
        self.try_get_note(id).expect("getting printer note")
    }

    /// # Errors
    ///
    /// Returns an error if checking the operation budget or cancellation fails.
    ///
    /// # Panics
    ///
    /// Panics if either identifier belongs to a different context.
    pub fn try_set_note(mut self, id: Id, note: Id) -> IslResult<Self> {
        self.ctx.assert_same(id.ctx());
        self.ctx.assert_same(note.ctx());
        self.ctx.check_tick()?;
        self.notes.insert(id.allocation_key(), (id, note));
        Ok(self)
    }

    /// # Panics
    ///
    /// Panics if either identifier belongs to a different context or the operation fails.
    pub fn set_note(self, id: Id, note: Id) -> Self {
        self.try_set_note(id, note).expect("setting printer note")
    }

    /// # Errors
    ///
    /// Returns an error on a writer printer, cancellation, or quota exhaustion.
    pub fn try_get_str(&self) -> IslResult<String> {
        self.ctx.check_tick()?;
        match &self.output {
            Output::String(buffer) => Ok(buffer.clone()),
            Output::Writer(_) => Err(IslError::Invalid("expected a string printer".into())),
        }
    }

    /// # Panics
    ///
    /// Panics if the printer has no string output or the operation fails.
    #[must_use]
    pub fn get_str(&self) -> String {
        self.try_get_str().expect("getting printer string")
    }

    printer_action!(try_start_line, start_line, begin_line);
    printer_action!(try_end_line, end_line, finish_line);
    printer_action!(try_print_str, print_str, text, value: &str);
    printer_action!(try_print_int, print_int, small_int, value: i32);
    printer_action!(try_print_double, print_double, double, value: f64);
    printer_action!(try_flush, flush, flush_output);

    fn adjust_indent(&mut self, delta: i32) {
        self.indent = self.indent.saturating_add_signed(delta as isize);
    }

    fn write(output: &mut Output, text: &str) -> IslResult<()> {
        match output {
            Output::String(buffer) => {
                buffer.push_str(text);
                Ok(())
            }
            Output::Writer(writer) => writer
                .write_all(text.as_bytes())
                .map_err(|error| write_error(&error)),
        }
    }

    fn raw(&mut self, text: &str) -> IslResult<()> {
        Self::write(&mut self.output, text)
    }

    fn spaces(&mut self, mut n: usize) -> IslResult<()> {
        const SPACES: &str = "                                                                ";
        while n >= SPACES.len() {
            self.raw(SPACES)?;
            n -= SPACES.len();
        }
        self.raw(&SPACES[..n])
    }

    fn begin_line(&mut self) -> IslResult<()> {
        Self::write(
            &mut self.output,
            self.indent_prefix.as_deref().unwrap_or(""),
        )?;
        self.spaces(self.indent)?;
        Self::write(&mut self.output, self.prefix.as_deref().unwrap_or(""))
    }

    fn finish_line(&mut self) -> IslResult<()> {
        Self::write(&mut self.output, self.suffix.as_deref().unwrap_or(""))?;
        self.raw("\n")
    }

    fn text(&mut self, value: &str) -> IslResult<()> {
        self.enter_yaml(false)?;
        self.raw(value)
    }

    fn small_int(&mut self, value: i32) -> IslResult<()> {
        self.text(&value.to_string())
    }

    fn integer(&mut self, value: &crate::int::Int) -> IslResult<()> {
        let number = value.to_string();
        self.enter_yaml(false)?;
        self.spaces(self.int_width.saturating_sub(number.len()))?;
        self.raw(&number)
    }

    fn double(&mut self, value: f64) -> IslResult<()> {
        self.text(&format_double(value))
    }

    fn flush_output(&mut self) -> IslResult<()> {
        match &mut self.output {
            Output::String(buffer) => {
                buffer.clear();
                Ok(())
            }
            Output::Writer(writer) => writer.flush().map_err(|error| write_error(&error)),
        }
    }

    fn unsupported(&self, object: &str) -> IslError {
        IslError::Unsupported(format!("{:?} output for {object}", self.format))
    }
}

fn write_error(error: &std::io::Error) -> IslError {
    IslError::Internal(format!("printer I/O failed: {error}"))
}

// %g rounds to six significant digits and chooses notation using the rounded exponent.
fn format_double(value: f64) -> String {
    let sign = if value.is_sign_negative() { "-" } else { "" };
    if !value.is_finite() {
        let name = if value.is_nan() { "nan" } else { "inf" };
        return format!("{sign}{name}");
    }
    let scientific = format!("{:.5e}", value.abs());
    let (mantissa, exponent) = scientific.split_once('e').expect("scientific notation");
    let exponent: i32 = exponent.parse().expect("decimal exponent");
    let mantissa = mantissa.trim_end_matches('0').trim_end_matches('.');
    if !(-4..6).contains(&exponent) {
        return format!("{sign}{mantissa}e{exponent:+03}");
    }
    let mut digits = mantissa.replace('.', "");
    if exponent < 0 {
        return format!(
            "{sign}0.{}{digits}",
            "0".repeat(exponent.unsigned_abs() as usize - 1)
        );
    }
    let point = exponent.unsigned_abs() as usize + 1;
    if point < digits.len() {
        digits.insert(point, '.');
    } else {
        digits.push_str(&"0".repeat(point - digits.len()));
    }
    format!("{sign}{digits}")
}
