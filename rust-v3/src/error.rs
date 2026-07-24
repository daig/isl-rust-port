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
