use super::Printer;
use crate::{Id, IntVec, PrintResult, Val};

macro_rules! printable {
    ($type:ty, $print:ident, $write:ident $(, $style:expr)?) => {
        impl<S: crate::printer::sealed::Sink> Printer<S> {
            /// Prints the object in the selected format.
            ///
            /// # Errors
            ///
            /// Returns an error on unsupported output, cancellation, quota exhaustion, or write failure.
            ///
            /// # Panics
            ///
            /// Panics if the object belongs to a different context.
            #[track_caller]
            pub fn $print(&mut self, value: &$type) -> PrintResult<&mut Self> {
                self.ctx().assert_same(value.ctx());
                self.ctx().check_tick()?;
                self.$write(value)?;
                Ok(self)
            }

        }

        impl $type {
            /// Returns the isl representation of this object.
            ///
            /// # Errors
            ///
            /// Returns an error if printing fails or the operation is interrupted.
            #[track_caller]
            pub fn to_str(&self) -> crate::LimitResult<String> {
                let mut printer = Printer::to_str(self.ctx());
                $(printer.set_yaml_style($style);)?
                printer.$print(self).map_err(|error| match error {
                    crate::PrintError::Limit(e) => e,
                    _ => unreachable!("default string formatting failed: {error}"),
                })?;
                Ok(printer.into_string())
            }
        }

        impl std::fmt::Display for $type {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                let text = self.ctx().structural(|| self.to_str()).map_err(|_| std::fmt::Error)?;
                f.write_str(&text)
            }
        }
    };
}

pub(super) use printable;

printable!(Id, print_id, write_id);
printable!(Val, print_val, write_val);
printable!(IntVec, print_int_vec, write_int_vec);

impl<S: crate::printer::sealed::Sink> Printer<S> {
    /// Prints a vector of isl integers.
    ///
    /// # Errors
    ///
    /// Returns an error if printing fails or the operation is interrupted.
    ///
    /// # Panics
    ///
    /// Panics if the vector belongs to a different context.
    #[track_caller]
    pub fn print_vec(&mut self, value: &IntVec) -> PrintResult<&mut Self> {
        self.print_int_vec(value)
    }

    // Owner tokens have no portable pointer representation.
    pub(super) fn write_id(&mut self, value: &Id) -> PrintResult<()> {
        if let Some(name) = value.name() {
            self.text(name)?;
        }
        Ok(())
    }

    pub(super) fn write_val(&mut self, value: &Val) -> PrintResult<()> {
        if let Some((numerator, denominator)) = value.finite_parts() {
            if numerator < &0 {
                self.text("-")?;
                self.integer(&numerator.abs())?;
            } else {
                self.integer(numerator)?;
            }
            if denominator != &1 {
                self.text("/")?;
                self.integer(denominator)?;
            }
            Ok(())
        } else if value.is_nan() {
            self.text("NaN")
        } else if value.is_negative() {
            self.text("-infty")
        } else {
            self.text("infty")
        }
    }

    fn write_int_vec(&mut self, vec: &IntVec) -> PrintResult<()> {
        self.text("[")?;
        for (i, value) in vec.values().iter().enumerate() {
            self.ctx().check_tick()?;
            if i != 0 {
                self.text(",")?;
            }
            self.integer(value)?;
        }
        self.text("]")
    }
}
