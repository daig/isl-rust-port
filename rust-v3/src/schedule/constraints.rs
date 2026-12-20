use super::{ScheduleConstraints, ScheduleConstraintsData};
use crate::relation::check_named_alignment;
use crate::{IslResult, Space, UnionMap};

impl ScheduleConstraints {
    /// Set the relations of a conditional validity constraint together.
    #[must_use]
    pub fn set_conditional_validity_pair(
        self,
        condition: impl std::borrow::Borrow<UnionMap>,
        validity: impl std::borrow::Borrow<UnionMap>,
    ) -> Self {
        let condition = condition.borrow().clone();
        let validity = validity.borrow().clone();
        self.ctx().assert_same(condition.ctx());
        self.ctx().assert_same(validity.ctx());
        self.set_condition(condition)
            .set_conditional_validity(validity)
    }

    /// Align all constraints to a shared parameter order.
    ///
    /// # Panics
    ///
    /// Panics if parameter alignment fails or the computation is interrupted.
    #[must_use]
    pub fn align_params(self) -> Self {
        self.try_align_params()
            .expect("cannot align schedule constraints")
    }

    /// Find and apply the common parameter order of the domain and constraints.
    ///
    /// # Errors
    ///
    /// Returns an error if the operands are invalid or the computation is interrupted.
    pub fn try_align_params(self) -> IslResult<Self> {
        let ctx = self.ctx();
        ctx.check_tick()?;
        let mut parameters = self.domain().parameter_space().clone();
        for space in [
            self.context().space(),
            self.validity().parameter_space(),
            self.coincidence().parameter_space(),
            self.condition().parameter_space(),
            self.conditional_validity().parameter_space(),
            self.proximity().parameter_space(),
        ] {
            ctx.check_tick()?;
            check_named_alignment(space, &parameters)?;
            parameters = parameters.align_params_to_owned(space).0;
        }
        self.try_align_to(&parameters)
    }

    fn try_align_to(self, model: &Space) -> IslResult<Self> {
        let ctx = self.ctx();
        ctx.check_tick()?;
        let align = |relation: &UnionMap| -> IslResult<UnionMap> {
            ctx.check_tick()?;
            Ok(relation.clone().align_params(model))
        };
        Ok(Self::new(ScheduleConstraintsData {
            domain: self.domain().clone().align_params(model),
            context: self.context().clone().align_params_to(model),
            validity: align(self.validity())?,
            coincidence: align(self.coincidence())?,
            condition: align(self.condition())?,
            conditional_validity: align(self.conditional_validity())?,
            proximity: align(self.proximity())?,
        }))
    }

    /// Apply a relation to the domain and both ends of each dependence.
    ///
    /// # Panics
    ///
    /// Panics if the mapping belongs to another context or the computation fails.
    #[must_use]
    pub fn apply(self, mapping: impl std::borrow::Borrow<UnionMap>) -> Self {
        self.try_apply(mapping)
            .expect("cannot apply schedule constraints")
    }

    /// Apply a relation to the domain and both ends of each dependence, preserving tags.
    ///
    /// # Errors
    ///
    /// Returns an error if the operands are invalid or the computation is interrupted.
    ///
    /// # Panics
    ///
    /// Panics if any operand belongs to another context.
    pub fn try_apply(self, mapping: impl std::borrow::Borrow<UnionMap>) -> IslResult<Self> {
        let mapping = mapping.borrow().clone();
        self.ctx().assert_same(mapping.ctx());
        let ctx = self.ctx();
        ctx.check_tick()?;
        let apply = |relation: &UnionMap, tagged: bool| {
            ctx.check_tick()?;
            let direct = relation
                .clone()
                .try_apply_domain(mapping.clone())?
                .try_apply_range(mapping.clone())?;
            if !tagged {
                return Ok(direct);
            }
            let nested = relation
                .clone()
                .try_curry()?
                .try_apply_domain(mapping.clone())?
                .try_uncurry()?
                .try_reverse()?
                .try_curry()?
                .try_apply_domain(mapping.clone())?
                .try_uncurry()?
                .try_reverse()?;
            direct.try_union(nested)
        };
        let validity = apply(self.validity(), false)?;
        let coincidence = apply(self.coincidence(), false)?;
        let condition = apply(self.condition(), true)?;
        let conditional_validity = apply(self.conditional_validity(), true)?;
        let proximity = apply(self.proximity(), false)?;
        let domain = self.domain().clone().try_apply(mapping)?;
        Ok(Self::new(ScheduleConstraintsData {
            domain,
            context: self.context().clone(),
            validity,
            proximity,
            coincidence,
            condition,
            conditional_validity,
        }))
    }
}
