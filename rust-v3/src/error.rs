use core::fmt;

/// Errors reported by fallible isl operations.
#[non_exhaustive]
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum IslError {
    /// Context was aborted via `Context::abort()` or an active `CancelToken`.
    Aborted,
    /// Context exceeded its configured operation budget.
    QuotaExceeded { max_operations: u64 },
    /// Invalid input or domain argument.
    Invalid(String),
    /// Unsupported feature or non-affine construct.
    Unsupported(String),
    /// Internal invariant failure.
    Internal(String),
    /// Textual parsing failure.
    Parse {
        message: String,
        offset: Option<usize>,
    },
    /// Algebraic integer matrix failure.
    Matrix(MatrixError),
}

pub type IslResult<T> = Result<T, IslError>;

impl fmt::Display for IslError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Aborted => f.write_str("context is aborted"),
            Self::QuotaExceeded { max_operations } => {
                write!(f, "operation quota of {max_operations} exceeded")
            }
            Self::Invalid(message) => write!(f, "invalid input: {message}"),
            Self::Unsupported(message) => write!(f, "unsupported: {message}"),
            Self::Internal(message) => write!(f, "internal error: {message}"),
            Self::Parse {
                message,
                offset: Some(offset),
            } => {
                write!(f, "parse error at byte {offset}: {message}")
            }
            Self::Parse {
                message,
                offset: None,
            } => write!(f, "parse error: {message}"),
            Self::Matrix(error) => error.fmt(f),
        }
    }
}

impl std::error::Error for IslError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Matrix(error) => Some(error),
            _ => None,
        }
    }
}

impl From<MatrixError> for IslError {
    fn from(error: MatrixError) -> Self {
        Self::Matrix(error)
    }
}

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
