use crate::{Context, Id};
use std::collections::HashMap;
use std::convert::Infallible;
use std::error::Error;
use std::fmt;
use std::io;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum Format {
    #[default]
    Isl,
    C,
    Latex,
    Omega,
    Polylib,
    PolylibConstraints,
    ExtPolylib,
    Yaml,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum YamlStyle {
    #[default]
    Block,
    Flow,
}

#[derive(Debug)]
pub enum PrintError<E> {
    Write(E),
    UnsupportedFormat(Format),
}

impl<E: fmt::Display> fmt::Display for PrintError<E> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            PrintError::Write(error) => write!(formatter, "printer output failed: {error}"),
            PrintError::UnsupportedFormat(format) => {
                write!(formatter, "{format:?} output is unsupported for this value")
            }
        }
    }
}

impl<E: Error + 'static> Error for PrintError<E> {}

pub struct StringTarget(String);

pub struct WriterTarget<W>(W);

#[must_use]
pub struct Printer<T = StringTarget> {
    ctx: Context,
    target: T,
    format: Format,
    yaml_style: YamlStyle,
    indent: usize,
    indent_prefix: String,
    prefix: String,
    suffix: String,
    int_width: Option<usize>,
    notes: HashMap<Id, Id>,
}

impl Printer<StringTarget> {
    pub fn to_string(ctx: &Context) -> Self {
        Self {
            ctx: ctx.clone(),
            target: StringTarget(String::new()),
            format: Format::Isl,
            yaml_style: YamlStyle::Block,
            indent: 0,
            indent_prefix: String::new(),
            prefix: String::new(),
            suffix: String::new(),
            int_width: None,
            notes: HashMap::new(),
        }
    }

    pub fn to_writer<W: io::Write>(ctx: &Context, writer: W) -> Printer<WriterTarget<W>> {
        Printer {
            ctx: ctx.clone(),
            target: WriterTarget(writer),
            format: Format::Isl,
            yaml_style: YamlStyle::Block,
            indent: 0,
            indent_prefix: String::new(),
            prefix: String::new(),
            suffix: String::new(),
            int_width: None,
            notes: HashMap::new(),
        }
    }

    pub fn print<T: fmt::Display + ?Sized>(
        mut self,
        value: &T,
    ) -> Result<Self, PrintError<Infallible>> {
        let text = decorate(
            &render(value, self.format, self.yaml_style)?,
            &self.prefix,
            &self.suffix,
        );
        append_indented(&mut self.target.0, &text, self.indent, &self.indent_prefix);
        Ok(self)
    }

    #[must_use]
    pub fn output(&self) -> &str {
        &self.target.0
    }

    pub fn write_str(mut self, value: &str) -> Self {
        let text = decorate(value, &self.prefix, &self.suffix);
        append_indented(&mut self.target.0, &text, self.indent, &self.indent_prefix);
        self
    }

    pub fn print_int(self, value: i64) -> Self {
        let text = self
            .int_width
            .map_or_else(|| value.to_string(), |width| format!("{value:width$}"));
        self.write_str(&text)
    }

    pub fn print_double(self, value: f64) -> Self {
        self.write_str(&value.to_string())
    }

    pub fn start_line(self) -> Self {
        self
    }

    pub fn end_line(mut self) -> Self {
        self.target.0.push('\n');
        self
    }

    pub fn finish(self) -> Result<String, PrintError<Infallible>> {
        Ok(self.target.0)
    }
}

impl<T> Printer<T> {
    pub fn ctx(&self) -> &Context {
        &self.ctx
    }
    #[must_use]
    pub fn output_format(&self) -> Format {
        self.format
    }

    #[must_use]
    pub fn current_yaml_style(&self) -> YamlStyle {
        self.yaml_style
    }

    #[must_use]
    pub fn indentation(&self) -> usize {
        self.indent
    }

    #[must_use]
    pub fn note(&self, id: &Id) -> Option<&Id> {
        self.notes.get(id)
    }

    #[must_use]
    pub fn has_note(&self, id: &Id) -> bool {
        self.notes.contains_key(id)
    }

    pub fn set_note(mut self, id: Id, note: Id) -> Self {
        self.ctx.assert_same(id.ctx());
        self.ctx.assert_same(note.ctx());
        self.notes.insert(id, note);
        self
    }

    pub fn format(mut self, format: Format) -> Self {
        self.format = format;
        self
    }

    pub fn yaml_style(mut self, style: YamlStyle) -> Self {
        self.yaml_style = style;
        self
    }

    pub fn indent(mut self, spaces: usize) -> Self {
        self.indent = spaces;
        self
    }

    pub fn indented_by(mut self, spaces: isize) -> Self {
        self.indent = self
            .indent
            .checked_add_signed(spaces)
            .expect("printer indentation cannot be negative or overflow");
        self
    }

    pub fn with_indent_prefix(mut self, prefix: impl Into<String>) -> Self {
        self.indent_prefix = prefix.into();
        self
    }

    pub fn with_prefix(mut self, prefix: impl Into<String>) -> Self {
        self.prefix = prefix.into();
        self
    }

    pub fn with_suffix(mut self, suffix: impl Into<String>) -> Self {
        self.suffix = suffix.into();
        self
    }

    pub fn int_width(mut self, width: usize) -> Self {
        self.int_width = Some(width);
        self
    }
}

impl<W: io::Write> Printer<WriterTarget<W>> {
    pub fn print<T: fmt::Display + ?Sized>(
        mut self,
        value: &T,
    ) -> Result<Self, PrintError<io::Error>> {
        let text = render(value, self.format, self.yaml_style).map_err(|error| match error {
            PrintError::UnsupportedFormat(format) => PrintError::UnsupportedFormat(format),
            PrintError::Write(never) => match never {},
        })?;
        let text = decorate(&text, &self.prefix, &self.suffix);
        let mut indented = String::new();
        append_indented(&mut indented, &text, self.indent, &self.indent_prefix);
        self.target
            .0
            .write_all(indented.as_bytes())
            .map_err(PrintError::Write)?;
        Ok(self)
    }

    #[must_use]
    pub fn writer(&self) -> &W {
        &self.target.0
    }

    pub fn finish(mut self) -> Result<W, PrintError<io::Error>> {
        self.target.0.flush().map_err(PrintError::Write)?;
        Ok(self.target.0)
    }
}

pub trait WriteTo: fmt::Display {
    fn write_to<W: io::Write>(
        &self,
        writer: W,
        format: Format,
    ) -> Result<W, PrintError<io::Error>> {
        let context = Context::new();
        Printer::to_writer(&context, writer)
            .format(format)
            .print(self)?
            .finish()
    }
}

impl<T: fmt::Display> WriteTo for T {}

fn render<T: fmt::Display + ?Sized>(
    value: &T,
    format: Format,
    yaml_style: YamlStyle,
) -> Result<String, PrintError<Infallible>> {
    let isl = value.to_string();
    match format {
        Format::Isl => Ok(isl),
        Format::C => Ok(isl),
        Format::Latex => Ok(isl
            .replace("->", "\\to")
            .replace(" <= ", " \\leq ")
            .replace(" >= ", " \\geq ")
            .replace(" and ", " \\land ")
            .replace(" or ", " \\lor ")),
        Format::Yaml => match yaml_style {
            YamlStyle::Block => Ok(format!("value: {:?}\n", isl)),
            YamlStyle::Flow => Ok(format!("{{ value: {:?} }}", isl)),
        },
        format => Err(PrintError::UnsupportedFormat(format)),
    }
}

fn decorate(text: &str, prefix: &str, suffix: &str) -> String {
    if prefix.is_empty() && suffix.is_empty() {
        return text.to_owned();
    }
    format!("{prefix}{text}{suffix}")
}

fn append_indented(output: &mut String, text: &str, indent: usize, indent_prefix: &str) {
    if indent == 0 && indent_prefix.is_empty() {
        output.push_str(text);
        return;
    }
    let prefix = format!("{indent_prefix}{}", " ".repeat(indent));
    for (index, line) in text.split_inclusive('\n').enumerate() {
        if index > 0 || !line.is_empty() {
            output.push_str(&prefix);
        }
        output.push_str(line);
    }
}
