use super::Printer;
use crate::{Id, IntVec, IslResult, Val};

macro_rules! printable {
    ($type:ty, $try:ident, $print:ident, $write:ident, owned) => {
        printable!(@impl $type, $try, $print, $write, owned);
    };
    ($type:ty, $try:ident, $print:ident, $write:ident $(, $style:expr)?) => {
        printable!(@impl $type, $try, $print, $write, borrowed $(, $style)?);
    };
    (@call $printer:ident, $write:ident, $value:ident, owned) => {
        $printer.$write($value)
    };
    (@call $printer:ident, $write:ident, $value:ident, borrowed) => {{
        $printer.$write($value)?;
        Ok($printer)
    }};
    (@impl $type:ty, $try:ident, $print:ident, $write:ident, $mode:ident $(, $style:expr)?) => {
        impl Printer {
            /// Prints the object in the selected format.
            ///
            /// # Errors
            ///
            /// Returns an error on unsupported output, cancellation, quota exhaustion, or write failure.
            ///
            /// # Panics
            ///
            /// Panics if the object belongs to a different context.
            #[allow(unused_mut)]
            pub fn $try(mut self, value: &$type) -> IslResult<Self> {
                self.ctx().assert_same(value.ctx());
                self.ctx().check_tick()?;
                printable!(@call self, $write, value, $mode)
            }

            /// Prints the object in the selected format.
            ///
            /// # Panics
            ///
            /// Panics if the object belongs to a different context or printing fails.
            pub fn $print(self, value: &$type) -> Self {
                self.$try(value).expect("printing isl object")
            }
        }

        impl $type {
            /// Returns the isl representation of this object.
            ///
            /// # Errors
            ///
            /// Returns an error if printing fails or the operation is interrupted.
            pub fn try_to_str(&self) -> IslResult<String> {
                let printer = Printer::to_str(self.ctx());
                $(let printer = printer.set_yaml_style($style);)?
                printer.$try(self)?.try_get_str()
            }
        }

        impl std::fmt::Display for $type {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                let text = self.try_to_str().map_err(|_| std::fmt::Error)?;
                f.write_str(&text)
            }
        }
    };
}

pub(super) use printable;

printable!(Id, try_print_id, print_id, write_id);
printable!(Val, try_print_val, print_val, write_val);
printable!(IntVec, try_print_int_vec, print_int_vec, write_int_vec);

impl Printer {
    /// Prints a vector of isl integers.
    ///
    /// # Errors
    ///
    /// Returns an error if printing fails or the operation is interrupted.
    ///
    /// # Panics
    ///
    /// Panics if the vector belongs to a different context.
    pub fn try_print_vec(self, value: &IntVec) -> IslResult<Self> {
        self.try_print_int_vec(value)
    }

    /// Prints a vector of isl integers.
    ///
    /// # Panics
    ///
    /// Panics if the vector belongs to a different context or printing fails.
    pub fn print_vec(self, value: &IntVec) -> Self {
        self.print_int_vec(value)
    }

    // Owner tokens have no portable pointer representation.
    pub(super) fn write_id(&mut self, value: &Id) -> IslResult<()> {
        if let Some(name) = value.name() {
            self.text(name)?;
        }
        Ok(())
    }

    pub(super) fn write_val(&mut self, value: &Val) -> IslResult<()> {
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

    fn write_int_vec(&mut self, vec: &IntVec) -> IslResult<()> {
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
