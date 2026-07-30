use crate::space::Space;
use core::fmt;

/// A failed owned kind refinement that preserves the original value.
#[derive(Clone, Debug)]
pub struct KindDowncastError<T, K> {
    value: T,
    expected: K,
    actual: K,
}

impl<T, K> KindDowncastError<T, K> {
    pub(crate) fn new(value: T, expected: K, actual: K) -> Self {
        Self {
            value,
            expected,
            actual,
        }
    }

    #[must_use]
    pub fn value(&self) -> &T {
        &self.value
    }

    #[must_use]
    pub fn expected(&self) -> &K {
        &self.expected
    }

    #[must_use]
    pub fn actual(&self) -> &K {
        &self.actual
    }

    #[must_use]
    pub fn into_value(self) -> T {
        self.value
    }

    #[must_use]
    pub fn into_parts(self) -> (T, K, K) {
        (self.value, self.expected, self.actual)
    }
}

impl<T, K: fmt::Debug> fmt::Display for KindDowncastError<T, K> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "kind mismatch: expected {:?}, found {:?}",
            self.expected, self.actual
        )
    }
}

impl<T: fmt::Debug, K: fmt::Debug> std::error::Error for KindDowncastError<T, K> {}

/// Why two context-branded runtime spaces cannot participate in one operation.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum CompatibilityKind {
    /// Named parameters cannot be placed in one unambiguous common order.
    ParameterAlignment,
    /// Endpoint or nested tuple shapes do not satisfy the operation equation.
    Space,
    /// The operation requires local-division rows that cannot be merged or matched.
    LocalSpace,
}

/// A failed dynamic-space compatibility check.
///
/// The original runtime spaces are retained as cheap owned handles so callers can
/// diagnose the mismatch without parsing an error message.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompatibilityError<'id> {
    kind: CompatibilityKind,
    left: Space<'id>,
    right: Space<'id>,
}

impl<'id> CompatibilityError<'id> {
    pub(crate) fn new(kind: CompatibilityKind, left: Space<'id>, right: Space<'id>) -> Self {
        Self { kind, left, right }
    }

    /// Returns the failed compatibility class.
    #[must_use]
    pub fn kind(&self) -> CompatibilityKind {
        self.kind
    }

    /// Returns the left runtime space.
    #[must_use]
    pub fn left_space(&self) -> &Space<'id> {
        &self.left
    }

    /// Returns the right runtime space.
    #[must_use]
    pub fn right_space(&self) -> &Space<'id> {
        &self.right
    }

    /// Consumes the error and returns both diagnostic spaces.
    #[must_use]
    pub fn into_spaces(self) -> (Space<'id>, Space<'id>) {
        (self.left, self.right)
    }
}

impl fmt::Display for CompatibilityError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mismatch = match self.kind {
            CompatibilityKind::ParameterAlignment => "parameter alignment mismatch",
            CompatibilityKind::Space => "runtime space mismatch",
            CompatibilityKind::LocalSpace => "local space mismatch",
        };
        write!(
            f,
            "{mismatch}: left {:?}, right {:?}",
            self.left, self.right
        )
    }
}

impl std::error::Error for CompatibilityError<'_> {}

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
