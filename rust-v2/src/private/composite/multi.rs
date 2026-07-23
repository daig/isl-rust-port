//! Ordered component vectors for concrete multi-expression families.

use crate::private::shared::CloneForWrite;

/// Descriptor-erased ordered component storage.
pub(crate) struct MultiData<E> {
    elements: Vec<E>,
}

impl<E> MultiData<E> {
    pub(crate) fn new(elements: Vec<E>) -> Self {
        Self { elements }
    }

    pub(crate) fn elements(&self) -> &[E] {
        &self.elements
    }

    pub(crate) fn elements_mut(&mut self) -> &mut Vec<E> {
        &mut self.elements
    }

    pub(crate) fn into_elements(self) -> Vec<E> {
        self.elements
    }
}

impl<E: Clone> CloneForWrite for MultiData<E> {
    fn clone_for_write(&self) -> Self {
        Self {
            elements: self.elements.clone(),
        }
    }
}
