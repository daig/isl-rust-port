//! Canonical ISL formatting substrate.

use std::fmt::{self, Write};

const INDENT_CHUNK: &str = "                                ";

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum DelimiterState {
    Outside,
    First,
    Rest,
}

/// A borrowed canonical-format target with lexical indentation and delimiter state.
pub(crate) struct FormatSink<'target, W: fmt::Write + ?Sized> {
    target: &'target mut W,
    indentation: usize,
    line_start: bool,
    indentation_written: usize,
    delimiter: DelimiterState,
}

/// Writes one value in its canonical ISL syntax.
pub(crate) trait DefaultFormat {
    /// Writes `self` without selecting any of the late multi-format Printer policies.
    fn write_isl<W: fmt::Write + ?Sized>(&self, sink: &mut FormatSink<'_, W>) -> fmt::Result;
}

/// Adapts a canonical formatter to a standard [`fmt::Display`] implementation.
pub(crate) fn write_default<T: DefaultFormat + ?Sized>(
    value: &T,
    formatter: &mut fmt::Formatter<'_>,
) -> fmt::Result {
    value.write_isl(&mut FormatSink::new(formatter))
}

impl<'target, W: fmt::Write + ?Sized> FormatSink<'target, W> {
    /// Borrows a formatting target with empty lexical state.
    #[inline]
    pub(crate) fn new(target: &'target mut W) -> Self {
        Self {
            target,
            indentation: 0,
            line_start: true,
            indentation_written: 0,
            delimiter: DelimiterState::Outside,
        }
    }

    /// Writes a display value through this sink.
    #[inline]
    pub(crate) fn write_display<T: fmt::Display + ?Sized>(&mut self, value: &T) -> fmt::Result {
        write!(self, "{value}")
    }

    /// Starts the next line without emitting indentation on an otherwise empty line.
    #[inline]
    pub(crate) fn newline(&mut self) -> fmt::Result {
        self.write_str("\n")
    }

    /// Runs `body` with `additional` more spaces of indentation.
    ///
    /// Output already accepted by the target remains accepted. The parent's indentation is restored
    /// even when `body` returns [`fmt::Error`].
    pub(crate) fn indented<R>(
        &mut self,
        additional: usize,
        body: impl FnOnce(&mut FormatSink<'_, W>) -> Result<R, fmt::Error>,
    ) -> Result<R, fmt::Error> {
        let indentation = self
            .indentation
            .checked_add(additional)
            .expect("format indentation overflow");
        let mut child = FormatSink {
            target: &mut *self.target,
            indentation,
            line_start: self.line_start,
            indentation_written: self.indentation_written,
            delimiter: self.delimiter,
        };
        let result = body(&mut child);
        self.line_start = child.line_start;
        self.indentation_written = child.indentation_written;
        self.delimiter = child.delimiter;
        result
    }

    /// Writes one nested delimited region.
    ///
    /// Calls to [`Self::separate`] inside `body` use an independent first-item state. The enclosing
    /// delimiter state is restored before this method returns, including its error path.
    pub(crate) fn delimited<R>(
        &mut self,
        open: &str,
        close: &str,
        body: impl FnOnce(&mut FormatSink<'_, W>) -> Result<R, fmt::Error>,
    ) -> Result<R, fmt::Error> {
        self.write_str(open)?;
        let mut child = FormatSink {
            target: &mut *self.target,
            indentation: self.indentation,
            line_start: self.line_start,
            indentation_written: self.indentation_written,
            delimiter: DelimiterState::First,
        };
        let result = body(&mut child);
        self.line_start = child.line_start;
        self.indentation_written = child.indentation_written;
        let result = result?;
        self.write_str(close)?;
        Ok(result)
    }

    /// Writes `separator` before every item except the first in the current delimited region.
    pub(crate) fn separate(&mut self, separator: &str) -> fmt::Result {
        match self.delimiter {
            DelimiterState::Outside => {
                panic!("format separator used outside a delimited region")
            }
            DelimiterState::First => {
                self.delimiter = DelimiterState::Rest;
                Ok(())
            }
            DelimiterState::Rest => self.write_str(separator),
        }
    }

    fn write_indentation(&mut self) -> fmt::Result {
        while self.indentation_written < self.indentation {
            let remaining = self.indentation - self.indentation_written;
            let count = remaining.min(INDENT_CHUNK.len());
            self.target.write_str(&INDENT_CHUNK[..count])?;
            self.indentation_written += count;
        }
        self.line_start = false;
        Ok(())
    }
}

impl<W: fmt::Write + ?Sized> fmt::Write for FormatSink<'_, W> {
    fn write_str(&mut self, mut text: &str) -> fmt::Result {
        if text.is_empty() {
            return Ok(());
        }

        while let Some(newline) = text.find('\n') {
            let line = &text[..newline];
            if !line.is_empty() {
                if self.line_start {
                    self.write_indentation()?;
                }
                self.target.write_str(line)?;
                self.line_start = false;
            }
            self.target.write_str("\n")?;
            self.line_start = true;
            self.indentation_written = 0;
            text = &text[newline + 1..];
        }

        if !text.is_empty() {
            if self.line_start {
                self.write_indentation()?;
            }
            self.target.write_str(text)?;
            self.line_start = false;
        }
        Ok(())
    }

    fn write_char(&mut self, character: char) -> fmt::Result {
        let mut buffer = [0; 4];
        self.write_str(character.encode_utf8(&mut buffer))
    }
}

#[cfg(test)]
mod tests {
    use std::fmt::{self, Write};
    use std::hint::black_box;

    use allocation_counter::measure;

    use super::{DefaultFormat, FormatSink, write_default};

    struct FailsOnce {
        output: String,
        calls: usize,
        fail_on: usize,
    }

    impl FailsOnce {
        fn new(fail_on: usize) -> Self {
            Self {
                output: String::new(),
                calls: 0,
                fail_on,
            }
        }
    }

    impl fmt::Write for FailsOnce {
        fn write_str(&mut self, text: &str) -> fmt::Result {
            self.calls += 1;
            if self.calls == self.fail_on {
                return Err(fmt::Error);
            }
            self.output.push_str(text);
            Ok(())
        }
    }

    struct FixedTarget {
        bytes: [u8; 128],
        len: usize,
    }

    impl FixedTarget {
        fn new() -> Self {
            Self {
                bytes: [0; 128],
                len: 0,
            }
        }
    }

    impl fmt::Write for FixedTarget {
        fn write_str(&mut self, text: &str) -> fmt::Result {
            let end = self.len.checked_add(text.len()).ok_or(fmt::Error)?;
            let destination = self.bytes.get_mut(self.len..end).ok_or(fmt::Error)?;
            destination.copy_from_slice(text.as_bytes());
            self.len = end;
            Ok(())
        }
    }

    #[test]
    fn nested_delimiters_and_indentation_are_canonical() {
        let mut output = String::new();
        let mut sink = FormatSink::new(&mut output);
        sink.delimited("{", "}", |sink| {
            sink.separate(", ")?;
            sink.write_str("a")?;
            sink.separate(", ")?;
            sink.delimited("[", "]", |sink| {
                sink.separate("; ")?;
                sink.write_display(&1)?;
                sink.separate("; ")?;
                sink.write_display(&2)
            })?;
            sink.newline()?;
            sink.indented(2, |sink| {
                sink.write_str("x\n")?;
                sink.write_str("y")
            })
        })
        .unwrap();
        assert_eq!(output, "{a, [1; 2]\n  x\n  y}");
    }

    #[test]
    fn delimiter_state_is_restored_after_target_error() {
        let mut target = FailsOnce::new(3);
        let mut sink = FormatSink::new(&mut target);
        sink.delimited("{", "}", |sink| {
            let error = sink.delimited("[", "]", |sink| {
                sink.separate(", ")?;
                sink.write_str("failed")
            });
            assert_eq!(error, Err(fmt::Error));
            sink.separate(", ")?;
            sink.write_str("b")
        })
        .unwrap();
        assert_eq!(target.output, "{[b}");
    }

    #[test]
    fn indentation_is_restored_after_target_error() {
        let mut target = FailsOnce::new(2);
        let mut sink = FormatSink::new(&mut target);
        let error = sink.indented(4, |sink| sink.write_str("failed"));
        assert_eq!(error, Err(fmt::Error));
        sink.newline().unwrap();
        sink.write_str("next").unwrap();
        assert_eq!(target.output, "    \nnext");
    }

    #[test]
    fn unsized_fmt_write_targets_are_supported() {
        let mut output = String::new();
        let target: &mut dyn fmt::Write = &mut output;
        let mut sink = FormatSink::new(target);
        write!(sink, "{} {}", "exact", 17).unwrap();
        assert_eq!(output, "exact 17");
    }

    #[test]
    fn sink_state_and_nested_output_do_not_allocate() {
        let allocations = measure(|| {
            let mut target = FixedTarget::new();
            let mut sink = FormatSink::new(&mut target);
            sink.delimited("{", "}", |sink| {
                sink.separate(", ")?;
                sink.write_display(&17)?;
                sink.separate(", ")?;
                sink.indented(2, |sink| sink.write_str("exact"))
            })
            .unwrap();
            black_box(target.len);
        });
        assert_eq!(allocations.count_total, 0);
    }

    struct Example;

    impl DefaultFormat for Example {
        fn write_isl<W: fmt::Write + ?Sized>(&self, sink: &mut FormatSink<'_, W>) -> fmt::Result {
            sink.delimited("[", "]", |sink| {
                sink.separate(", ")?;
                sink.write_str("canonical")?;
                sink.separate(", ")?;
                sink.write_display(&23)
            })
        }
    }

    struct DisplayExample;

    impl fmt::Display for DisplayExample {
        fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
            write_default(&Example, formatter)
        }
    }

    #[test]
    fn default_format_trait_adapts_to_display() {
        assert_eq!(DisplayExample.to_string(), "[canonical, 23]");
    }

    #[test]
    fn display_adapter_propagates_the_target_error() {
        let mut target = FailsOnce::new(2);
        assert_eq!(write!(target, "{DisplayExample}"), Err(fmt::Error));
        assert_eq!(target.output, "[");
    }
}
