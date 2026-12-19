use core::fmt;

/// Algebraic failure categories for integer matrix operations.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum MatrixError {
    Singular,
    RankDeficient,
    NonPrimitive,
}

impl fmt::Display for MatrixError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Singular => f.write_str("matrix is singular"),
            Self::RankDeficient => f.write_str("matrix is rank-deficient"),
            Self::NonPrimitive => f.write_str("matrix prefix is full-rank but non-primitive"),
        }
    }
}

impl std::error::Error for MatrixError {}
