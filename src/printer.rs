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

use crate::{AstOp, Context, Id, PrintError, PrintResult};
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
    use super::{IoWriter, PrintResult, Write, write_error};
    pub trait Sink {
        fn emit(&mut self, text: &str) -> PrintResult<()>;
        fn flush_sink(&mut self) -> PrintResult<()>;
    }
    impl Sink for String {
        fn emit(&mut self, text: &str) -> PrintResult<()> {
            self.push_str(text);
            Ok(())
        }
        fn flush_sink(&mut self) -> PrintResult<()> {
            self.clear();
            Ok(())
        }
    }
    impl<W: Write> Sink for IoWriter<W> {
        fn emit(&mut self, text: &str) -> PrintResult<()> {
            self.0
                .write_all(text.as_bytes())
                .map_err(|e| write_error(&e))
        }
        fn flush_sink(&mut self) -> PrintResult<()> {
            self.0.flush().map_err(|e| write_error(&e))
        }
    }
    impl Sink for &mut dyn Sink {
        fn emit(&mut self, text: &str) -> PrintResult<()> {
            (**self).emit(text)
        }
        fn flush_sink(&mut self) -> PrintResult<()> {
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
    ($method:ident, $inner:ident $(, $arg:ident: $ty:ty)*) => {
        /// Emits output or advances the printer state.
        ///
        /// # Errors
        ///
        /// Returns an error on cancellation, quota exhaustion, invalid state, or write failure.
        #[track_caller]
        pub fn $method(&mut self, $($arg: $ty),*) -> PrintResult<&mut Self> {
            self.ctx.check_tick()?;
            self.$inner($($arg),*)?;
            Ok(self)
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

    /// # Panics
    ///
    /// Panics if the identifier belongs to a different context.
    #[must_use]
    #[track_caller]
    pub fn has_note(&self, id: &Id) -> bool {
        self.ctx.assert_same(id.ctx());
        self.ctx.record_op();
        self.state.notes.contains_key(&id.allocation_key())
    }

    /// # Panics
    ///
    /// Panics if the identifier belongs to a different context.
    #[must_use]
    #[track_caller]
    pub fn get_note(&self, id: &Id) -> Option<Id> {
        self.ctx.assert_same(id.ctx());
        self.ctx.record_op();
        self.state
            .notes
            .get(&id.allocation_key())
            .map(|(_, note)| note.clone())
    }

    /// # Panics
    ///
    /// Panics if either identifier belongs to a different context.
    #[track_caller]
    pub fn set_note(&mut self, id: Id, note: Id) -> &mut Self {
        self.ctx.assert_same(id.ctx());
        self.ctx.assert_same(note.ctx());
        self.ctx.record_op();
        self.state.notes.insert(id.allocation_key(), (id, note));
        self
    }

    printer_action!(start_line, begin_line);
    printer_action!(end_line, finish_line);
    printer_action!(print_str, text, value: &str);
    printer_action!(print_int, small_int, value: i32);
    printer_action!(print_double, double, value: f64);
    printer_action!(flush, flush_output);

    fn adjust_indent(&mut self, delta: i32) {
        self.state.indent = self.state.indent.saturating_add_signed(delta as isize);
    }

    fn write(output: &mut S, text: &str) -> PrintResult<()> {
        output.emit(text)
    }
    fn raw(&mut self, text: &str) -> PrintResult<()> {
        Self::write(&mut self.output, text)
    }

    fn spaces(&mut self, mut n: usize) -> PrintResult<()> {
        const SPACES: &str = "                                                                ";
        while n >= SPACES.len() {
            self.raw(SPACES)?;
            n -= SPACES.len();
        }
        self.raw(&SPACES[..n])
    }

    fn begin_line(&mut self) -> PrintResult<()> {
        Self::write(
            &mut self.output,
            self.state.indent_prefix.as_deref().unwrap_or(""),
        )?;
        self.spaces(self.state.indent)?;
        Self::write(&mut self.output, self.state.prefix.as_deref().unwrap_or(""))
    }

    fn finish_line(&mut self) -> PrintResult<()> {
        Self::write(&mut self.output, self.state.suffix.as_deref().unwrap_or(""))?;
        self.raw("\n")
    }

    fn text(&mut self, value: &str) -> PrintResult<()> {
        self.enter_yaml(false)?;
        self.raw(value)
    }

    fn small_int(&mut self, value: i32) -> PrintResult<()> {
        self.text(&value.to_string())
    }

    fn integer(&mut self, value: &crate::int::Int) -> PrintResult<()> {
        let number = value.to_string();
        self.enter_yaml(false)?;
        self.spaces(self.state.int_width.saturating_sub(number.len()))?;
        self.raw(&number)
    }

    fn double(&mut self, value: f64) -> PrintResult<()> {
        self.text(&format_double(value))
    }

    fn flush_output(&mut self) -> PrintResult<()> {
        self.output.flush_sink()
    }
    fn unsupported(&self, object: &'static str) -> PrintError {
        PrintError::UnsupportedFormat {
            format: self.state.format,
            object,
        }
    }
}

fn write_error(error: &std::io::Error) -> PrintError {
    PrintError::Io(error.to_string())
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
