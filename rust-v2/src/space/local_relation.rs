//! Relation-producing local-space operations.

use crate::private::int::Integer;
use crate::{
    Aff, BasicMap, Constraint, ConstraintDim, Dyn, LocalSpace, LocalSpaceDim, MapSpace, SetSpace,
    SpaceDim,
};

impl LocalSpace {
    /// Returns one known local division as an affine expression.
    pub(crate) fn div(&self, pos: usize) -> Aff<Dyn> {
        assert!(
            self.is_set(),
            "local divisions of a map space cannot be represented as Aff"
        );
        assert!(
            pos < self.dim(LocalSpaceDim::Div),
            "local division position is out of bounds"
        );
        assert!(
            !self.division_is_marked_unknown(pos),
            "local division expression is unknown"
        );
        let mut local = self.clone();
        let mut retained = pos;
        for candidate in (0..local.dim(LocalSpaceDim::Div)).rev() {
            if !local.division_is_marked_unknown(candidate) {
                continue;
            }
            local = local.drop_dims(LocalSpaceDim::Div, candidate..candidate + 1);
            if retained > candidate {
                retained -= 1;
            }
        }
        let row = local.division_table().row(retained).to_vec();
        Aff::from_local_row(local, row)
    }

    /// Maps a set into the corresponding tuple extended by its local divisions.
    pub(crate) fn lifting(self) -> BasicMap<Dyn, Dyn> {
        assert!(self.is_set(), "lifting requires a set-shaped local space");
        let domain = SetSpace::<Dyn>::from_valid_space(self.space());
        let params = domain
            .as_space()
            .clone()
            .params()
            .set_from_params()
            .into_space();
        let locals = SetSpace::<Dyn>::from_valid_space(params.insert_dims(
            SpaceDim::Set,
            0,
            self.dim(LocalSpaceDim::Div),
        ));
        let lifted = domain.clone().product(locals);
        let space = MapSpace::from_domain_and_range(domain, lifted).erase();
        let n_input = space.as_space().dim(SpaceDim::In);
        let n_div = self.dim(LocalSpaceDim::Div);
        let mut result = BasicMap::universe(space);
        for pos in 0..n_input {
            let constraint = Constraint::equality(result.local_space())
                .set_coefficient(ConstraintDim::In, pos, 1)
                .set_coefficient(ConstraintDim::Out, pos, -1);
            result = result.add_constraint(constraint);
        }
        for div in 0..n_div {
            let definition = self.division_table().row(div);
            assert!(
                !definition[0].is_zero(),
                "lifting requires known local divisions"
            );
            let output = n_input + div;
            let mut lower = Constraint::inequality(result.local_space()).set_coefficient(
                ConstraintDim::Out,
                output,
                -crate::low_level::vec::integer_to_val(self.ctx(), &definition[0]),
            );
            let mut upper = Constraint::inequality(result.local_space()).set_coefficient(
                ConstraintDim::Out,
                output,
                crate::low_level::vec::integer_to_val(self.ctx(), &definition[0]),
            );
            lower = add_definition(lower, definition, &self, div);
            upper = add_negated_definition(upper, definition, &self, div);
            result = result.add_constraint(lower).add_constraint(upper);
        }
        result
    }
}

fn add_definition(
    mut constraint: Constraint,
    definition: &[Integer],
    local: &LocalSpace,
    dependency_count: usize,
) -> Constraint {
    constraint = constraint.set_constant(crate::low_level::vec::integer_to_val(
        local.ctx(),
        &definition[1],
    ));
    let n_param = local.dim(LocalSpaceDim::Param);
    let n_set = local.dim(LocalSpaceDim::Set);
    for pos in 0..n_param {
        constraint = constraint.set_coefficient(
            ConstraintDim::Param,
            pos,
            crate::low_level::vec::integer_to_val(local.ctx(), &definition[2 + pos]),
        );
    }
    for pos in 0..n_set {
        constraint = constraint.set_coefficient(
            ConstraintDim::In,
            pos,
            crate::low_level::vec::integer_to_val(local.ctx(), &definition[2 + n_param + pos]),
        );
    }
    for pos in 0..dependency_count {
        constraint = constraint.set_coefficient(
            ConstraintDim::Out,
            n_set + pos,
            crate::low_level::vec::integer_to_val(
                local.ctx(),
                &definition[2 + n_param + n_set + pos],
            ),
        );
    }
    constraint
}

fn add_negated_definition(
    mut constraint: Constraint,
    definition: &[Integer],
    local: &LocalSpace,
    dependency_count: usize,
) -> Constraint {
    let mut constant = definition[0].clone();
    constant.add_i64_assign(-1);
    constant.sub_assign(&definition[1]);
    constraint = constraint.set_constant(crate::low_level::vec::integer_to_val(
        local.ctx(),
        &constant,
    ));
    let n_param = local.dim(LocalSpaceDim::Param);
    let n_set = local.dim(LocalSpaceDim::Set);
    for pos in 0..n_param {
        let mut value = definition[2 + pos].clone();
        value.neg_assign();
        constraint = constraint.set_coefficient(
            ConstraintDim::Param,
            pos,
            crate::low_level::vec::integer_to_val(local.ctx(), &value),
        );
    }
    for pos in 0..n_set {
        let mut value = definition[2 + n_param + pos].clone();
        value.neg_assign();
        constraint = constraint.set_coefficient(
            ConstraintDim::In,
            pos,
            crate::low_level::vec::integer_to_val(local.ctx(), &value),
        );
    }
    for pos in 0..dependency_count {
        let mut value = definition[2 + n_param + n_set + pos].clone();
        value.neg_assign();
        constraint = constraint.set_coefficient(
            ConstraintDim::Out,
            n_set + pos,
            crate::low_level::vec::integer_to_val(local.ctx(), &value),
        );
    }
    constraint
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::private::coeff::DenseMatrix;
    use crate::{AffCoeffDim, Context, Parse, Space, Val};

    fn integers(values: &[i64]) -> Vec<Integer> {
        values.iter().copied().map(Integer::from).collect()
    }

    #[test]
    fn div_drops_other_unknowns_and_lifting_uses_exact_floor_bounds() {
        let context = Context::new();
        let space = Space::parse(&context, "{ [i] }").unwrap();
        let mixed = LocalSpace::from_divisions(
            space.clone(),
            DenseMatrix::from_data(2, 5, integers(&[0, 0, 0, 0, 0, 2, 0, 1, 0, 0])),
        );
        let known = mixed.div(1);
        assert_eq!(known.dim(AffCoeffDim::Div), 1);
        assert!(!known.domain_local_space().division_is_marked_unknown(0));

        let local = LocalSpace::from_divisions(
            space,
            DenseMatrix::from_data(1, 4, integers(&[2, 1, 1, 0])),
        );
        assert_eq!(local.div(0).to_string(), "{ [i] -> [(1 + i)/2] }");
        let lifting = local.lifting();
        assert_eq!(lifting.dim(crate::BasicMapDim::In), 1);
        assert_eq!(lifting.dim(crate::BasicMapDim::Out), 2);
        let constraints = lifting.constraints().collect::<Vec<_>>();
        assert_eq!(constraints.len(), 3);

        let lower = constraints
            .iter()
            .find(|constraint| {
                !constraint.is_equality()
                    && constraint.coefficient(ConstraintDim::Out, 1) == Val::from_i64(&context, -2)
            })
            .unwrap_or_else(|| panic!("{constraints:?}"));
        assert_eq!(lower.constant(), Val::one(&context));
        assert_eq!(lower.coefficient(ConstraintDim::In, 0), Val::one(&context));

        let upper = constraints
            .iter()
            .find(|constraint| {
                !constraint.is_equality()
                    && constraint.coefficient(ConstraintDim::Out, 1) == Val::from_i64(&context, 2)
            })
            .unwrap_or_else(|| panic!("{constraints:?}"));
        assert_eq!(upper.constant(), Val::zero(&context));
        assert_eq!(
            upper.coefficient(ConstraintDim::In, 0),
            Val::from_i64(&context, -1)
        );
    }
}
