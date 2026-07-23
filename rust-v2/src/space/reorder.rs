//! Validated parameter and coefficient reordering plans.

use std::collections::HashSet;

use super::Space;

/// An immutable total mapping from source coefficient positions to a target space.
pub(crate) struct ReorderingPlan {
    target: Space,
    src_len: usize,
    dst_len: usize,
    positions: Vec<usize>,
}

impl ReorderingPlan {
    pub(crate) fn for_parameter_alignment(alignee: Space, model: &Space) -> Self {
        assert!(
            alignee.ctx().same_context(model.ctx()),
            "parameter alignment requires one Context"
        );
        let operation = alignee.ctx().operation();
        let alignee_params = alignee.parameter_ids().to_vec();
        let model_params = model.parameter_ids();
        assert!(
            alignee_params.iter().all(Option::is_some) && model_params.iter().all(Option::is_some),
            "parameter alignment requires named parameters"
        );

        let mut target_params = model_params.to_vec();
        let unique_model: HashSet<_> = model_params
            .iter()
            .map(|parameter| {
                parameter
                    .as_ref()
                    .expect("named-parameter check must hold")
                    .clone()
            })
            .collect();
        assert_eq!(
            unique_model.len(),
            model_params.len(),
            "parameter alignment model contains duplicate identifiers"
        );
        for parameter in &alignee_params {
            operation.checkpoint();
            let id = parameter.as_ref().expect("named-parameter check must hold");
            if !target_params
                .iter()
                .any(|candidate| candidate.as_ref() == Some(id))
            {
                target_params.push(Some(id.clone()));
            }
        }

        let source_len = alignee.total_dim();
        let destination_len = source_len + target_params.len() - alignee_params.len();
        let mut positions = Vec::with_capacity(source_len);
        for parameter in &alignee_params {
            operation.checkpoint();
            let position = target_params
                .iter()
                .position(|candidate| candidate == parameter)
                .expect("every source parameter must occur in the target");
            positions.push(position);
        }
        let non_params = source_len - alignee_params.len();
        positions.extend((0..non_params).map(|index| target_params.len() + index));

        let plan = Self {
            target: alignee.replace_parameters(target_params),
            src_len: source_len,
            dst_len: destination_len,
            positions,
        };
        plan.validate();
        plan
    }

    pub(crate) fn into_target(self) -> Space {
        self.target
    }

    pub(crate) fn target(&self) -> &Space {
        &self.target
    }

    pub(crate) fn source_len(&self) -> usize {
        self.src_len
    }

    pub(crate) fn destination_len(&self) -> usize {
        self.dst_len
    }

    pub(crate) fn destination(&self, source: usize) -> usize {
        *self
            .positions
            .get(source)
            .unwrap_or_else(|| panic!("source coefficient {source} is out of bounds"))
    }

    pub(crate) fn reorder_cloned<T: Clone>(&self, source: &[T], fill: T) -> Vec<T> {
        assert_eq!(
            source.len(),
            self.src_len,
            "source coefficient length does not match reordering plan"
        );
        let mut destination = vec![fill; self.dst_len];
        for (source_position, value) in source.iter().enumerate() {
            destination[self.positions[source_position]] = value.clone();
        }
        destination
    }

    fn validate(&self) {
        assert_eq!(
            self.positions.len(),
            self.src_len,
            "reordering must map every source position"
        );
        assert_eq!(
            self.target.total_dim(),
            self.dst_len,
            "target space and reordering destination length disagree"
        );
        assert!(
            self.positions
                .iter()
                .all(|&position| position < self.dst_len),
            "reordering destination is out of bounds"
        );
        let unique: HashSet<_> = self.positions.iter().copied().collect();
        assert_eq!(
            unique.len(),
            self.positions.len(),
            "reordering source positions must map injectively"
        );
    }
}

#[cfg(test)]
mod tests {
    use crate::{Context, Id, MapSpace, SpaceDim};

    use super::*;

    #[test]
    fn parameter_alignment_is_total_injective_and_model_first() {
        let context = Context::new();
        let a = Id::new(&context, "A");
        let b = Id::new(&context, "B");
        let c = Id::new(&context, "C");
        let source = MapSpace::anonymous(&context, 2, 1, 1)
            .into_space()
            .set_dim_id(SpaceDim::Param, 0, &a)
            .set_dim_id(SpaceDim::Param, 1, &c);
        let model = MapSpace::anonymous(&context, 2, 1, 1)
            .into_space()
            .set_dim_id(SpaceDim::Param, 0, &b)
            .set_dim_id(SpaceDim::Param, 1, &a);

        let plan = ReorderingPlan::for_parameter_alignment(source, &model);
        assert_eq!(plan.source_len(), 4);
        assert_eq!(plan.destination_len(), 5);
        assert_eq!(
            (0..4)
                .map(|position| plan.destination(position))
                .collect::<Vec<_>>(),
            [1, 2, 3, 4]
        );
        assert_eq!(plan.target().dim_name(crate::SpaceDim::Param, 0), Some("B"));
        assert_eq!(
            plan.reorder_cloned(&[10, 20, 30, 40], 0),
            [0, 10, 20, 30, 40]
        );
    }
}
