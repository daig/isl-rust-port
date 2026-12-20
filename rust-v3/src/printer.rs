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

mod sealed {
    use super::{IoWriter, IslResult, Write, write_error};
    pub trait Sink {
        fn emit(&mut self, text: &str) -> IslResult<()>;
        fn flush_sink(&mut self) -> IslResult<()>;
    }
    impl Sink for String {
        fn emit(&mut self, text: &str) -> IslResult<()> {
            self.push_str(text);
            Ok(())
        }
        fn flush_sink(&mut self) -> IslResult<()> {
            self.clear();
            Ok(())
        }
    }
    impl<W: Write> Sink for IoWriter<W> {
        fn emit(&mut self, text: &str) -> IslResult<()> {
            self.0
                .write_all(text.as_bytes())
                .map_err(|e| write_error(&e))
        }
        fn flush_sink(&mut self) -> IslResult<()> {
            self.0.flush().map_err(|e| write_error(&e))
        }
    }
    impl Sink for &mut dyn Sink {
        fn emit(&mut self, text: &str) -> IslResult<()> {
            (**self).emit(text)
        }
        fn flush_sink(&mut self) -> IslResult<()> {
            (**self).flush_sink()
        }
    }
}
pub struct IoWriter<W>(W);
pub type DynPrinter<'a> = Printer<&'a mut dyn sealed::Sink>;
/// A printer with a statically chosen destination.
///
/// ```compile_fail
/// let p = isl::Printer::to_writer(&isl::Context::new(), Vec::new());
/// p.get_str();
/// ```
/// ```compile_fail
/// let p = isl::Printer::to_writer(&isl::Context::new(), Vec::new());
/// p.into_string();
/// ```
pub struct Printer<S = String> {
    ctx: Context,
    output: S,
    state: State,
}
#[derive(Default)]
struct State {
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

impl<S> fmt::Debug for Printer<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Printer")
            .field("ctx", &self.ctx)
            .field("format", &self.state.format)
            .field("style", &self.state.style)
            .field("indent", &self.state.indent)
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
        pub fn $try(&mut self, $($arg: $ty),*) -> IslResult<&mut Self> {
            self.ctx.check_tick()?;
            self.$inner($($arg),*)?;
            Ok(self)
        }

        /// Emits output or advances the printer state.
        ///
        /// # Panics
        ///
        /// Panics if the corresponding fallible operation fails.
        pub fn $method(&mut self, $($arg: $ty),*) -> &mut Self {
            self.$try($($arg),*).expect("isl printer operation failed")
        }
    };
}

use printer_action;

impl Printer<String> {
    #[must_use]
    pub fn to_str(ctx: &Context) -> Self {
        Self::new(ctx, String::new())
    }
    pub fn to_writer<W: Write>(ctx: &Context, writer: W) -> Printer<IoWriter<W>> {
        Printer::new(ctx, IoWriter(writer))
    }
    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.output
    }
    #[must_use]
    pub fn get_str(&self) -> String {
        self.output.clone()
    }
    #[must_use]
    pub fn into_string(self) -> String {
        self.output
    }
    /// # Errors
    /// Returns cancellation or quota errors.
    pub fn try_get_str(&self) -> IslResult<String> {
        self.ctx.check_tick()?;
        Ok(self.get_str())
    }
}
impl<W> Printer<IoWriter<W>> {
    pub fn writer(&self) -> &W {
        &self.output.0
    }
    pub fn writer_mut(&mut self) -> &mut W {
        &mut self.output.0
    }
    pub fn into_writer(self) -> W {
        self.output.0
    }
}
impl<S: crate::printer::sealed::Sink> Printer<S> {
    fn new(ctx: &Context, output: S) -> Self {
        Self {
            ctx: ctx.clone(),
            output,
            state: State::default(),
        }
    }
    #[must_use]
    pub fn ctx(&self) -> &Context {
        &self.ctx
    }

    #[must_use]
    pub fn output_format(&self) -> OutputFormat {
        self.state.format
    }

    pub fn set_output_format(&mut self, format: OutputFormat) -> &mut Self {
        self.state.format = format;
        self
    }

    #[must_use]
    pub fn yaml_style(&self) -> YamlStyle {
        self.state.style
    }

    pub fn set_yaml_style(&mut self, style: YamlStyle) -> &mut Self {
        self.state.style = style;
        self
    }

    #[must_use]
    pub fn indent_level(&self) -> usize {
        self.state.indent
    }

    pub fn set_indent(&mut self, indent: usize) -> &mut Self {
        self.state.indent = indent;
        self
    }

    pub fn indent(&mut self, delta: i32) -> &mut Self {
        self.adjust_indent(delta);
        self
    }

    pub fn set_indent_prefix(&mut self, prefix: Option<&str>) -> &mut Self {
        self.state.indent_prefix = prefix.map(str::to_owned);
        self
    }

    pub fn set_prefix(&mut self, prefix: Option<&str>) -> &mut Self {
        self.state.prefix = prefix.map(str::to_owned);
        self
    }

    pub fn set_suffix(&mut self, suffix: Option<&str>) -> &mut Self {
        self.state.suffix = suffix.map(str::to_owned);
        self
    }

    pub fn set_int_width(&mut self, width: usize) -> &mut Self {
        self.state.int_width = width;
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
        Ok(self.state.notes.contains_key(&id.allocation_key()))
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
            .state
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
    pub fn try_set_note(&mut self, id: Id, note: Id) -> IslResult<&mut Self> {
        self.ctx.assert_same(id.ctx());
        self.ctx.assert_same(note.ctx());
        self.ctx.check_tick()?;
        self.state.notes.insert(id.allocation_key(), (id, note));
        Ok(self)
    }

    /// # Panics
    ///
    /// Panics if either identifier belongs to a different context or the operation fails.
    pub fn set_note(&mut self, id: Id, note: Id) -> &mut Self {
        self.try_set_note(id, note).expect("setting printer note")
    }

    printer_action!(try_start_line, start_line, begin_line);
    printer_action!(try_end_line, end_line, finish_line);
    printer_action!(try_print_str, print_str, text, value: &str);
    printer_action!(try_print_int, print_int, small_int, value: i32);
    printer_action!(try_print_double, print_double, double, value: f64);
    printer_action!(try_flush, flush, flush_output);

    fn adjust_indent(&mut self, delta: i32) {
        self.state.indent = self.state.indent.saturating_add_signed(delta as isize);
    }

    fn write(output: &mut S, text: &str) -> IslResult<()> {
        output.emit(text)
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
            self.state.indent_prefix.as_deref().unwrap_or(""),
        )?;
        self.spaces(self.state.indent)?;
        Self::write(&mut self.output, self.state.prefix.as_deref().unwrap_or(""))
    }

    fn finish_line(&mut self) -> IslResult<()> {
        Self::write(&mut self.output, self.state.suffix.as_deref().unwrap_or(""))?;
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
        self.spaces(self.state.int_width.saturating_sub(number.len()))?;
        self.raw(&number)
    }

    fn double(&mut self, value: f64) -> IslResult<()> {
        self.text(&format_double(value))
    }

    fn flush_output(&mut self) -> IslResult<()> {
        self.output.flush_sink()
    }
    fn unsupported(&self, object: &str) -> IslError {
        IslError::Unsupported(format!("{:?} output for {object}", self.state.format))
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
