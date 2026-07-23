//! Private storage shared by concrete composite families.

use crate::Space;
use crate::private::shared::CloneForWrite;

pub(crate) mod multi;

/// Immutable storage for a pair of completed semantic results.
pub(crate) struct StoredResult2<A, B> {
    pub(crate) first: A,
    pub(crate) second: B,
}

impl<A: Clone, B: Clone> Clone for StoredResult2<A, B> {
    fn clone(&self) -> Self {
        Self {
            first: self.first.clone(),
            second: self.second.clone(),
        }
    }
}

/// Component storage for families whose zero-result value needs an explicit domain.
pub(crate) enum ExplicitDomain<E> {
    /// At least one result component, with its domain carried by every element.
    Components(Vec<E>),
    /// No result components, with the otherwise-unrecoverable domain.
    EmptyResult {
        /// Complete domain space.
        domain: Space,
    },
}

impl<E: Clone> CloneForWrite for ExplicitDomain<E> {
    fn clone_for_write(&self) -> Self {
        match self {
            Self::Components(elements) => Self::Components(elements.clone()),
            Self::EmptyResult { domain } => Self::EmptyResult {
                domain: domain.clone(),
            },
        }
    }
}
