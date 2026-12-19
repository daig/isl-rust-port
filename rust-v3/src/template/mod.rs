//! Internal storage and operations for the concrete container families.

pub(crate) mod multi;
pub(crate) mod pw;
pub(crate) mod union;

// The forwarding macros in each family list concrete inherent signatures.
macro_rules! forward_methods {
    ($( $(#[$attr:meta])* fn $name:ident $(<$lt:lifetime>)? ($($args:tt)*) -> $ret:ty => $body:expr; )*) => {
        $(
            $(#[$attr])*
            #[must_use]
            pub fn $name $(<$lt>)? ($($args)*) -> $ret {
                $body
            }
        )*
    };
}
pub(crate) use forward_methods;
