//! Typed context-local options.

use std::cell::{Cell, RefCell};

use super::Context;

/// Selects the scheduler implementation.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ScheduleAlgorithm {
    /// Use isl's default scheduler.
    Isl,
    /// Use Feautrier's scheduling algorithm.
    Feautrier,
}

/// Selects the polynomial bound algorithm.
#[cfg(feature = "polynomial")]
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum BoundAlgorithm {
    /// Use Bernstein expansion.
    Bernstein,
    /// Use range propagation.
    Range,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum SeparationBoundsOption {
    Explicit,
    Implicit,
}

pub(super) struct ContextOptions {
    pub(super) ast_always_print_block: Cell<bool>,
    pub(super) ast_build_allow_else: Cell<bool>,
    pub(super) ast_build_allow_or: Cell<bool>,
    pub(super) ast_build_atomic_upper_bound: Cell<bool>,
    pub(super) ast_build_detect_min_max: Cell<bool>,
    pub(super) ast_build_exploit_nested_bounds: Cell<bool>,
    pub(super) ast_build_group_coscheduled: Cell<bool>,
    pub(super) ast_build_prefer_pdiv: Cell<bool>,
    pub(super) ast_build_scale_strides: Cell<bool>,
    pub(super) ast_build_separation_bounds: Cell<SeparationBoundsOption>,
    pub(super) ast_iterator_type: RefCell<String>,
    pub(super) ast_print_macro_once: Cell<bool>,
    pub(super) ast_print_outermost_block: Cell<bool>,
    #[cfg(feature = "polynomial")]
    pub(super) bound_algorithm: Cell<BoundAlgorithm>,
    pub(super) coalesce_bounded_wrapping: Cell<bool>,
    pub(super) coalesce_preserve_locals: Cell<bool>,
    pub(super) gbr_only_first: Cell<bool>,
    pub(super) pip_symmetry: Cell<bool>,
    pub(super) schedule_algorithm: Cell<ScheduleAlgorithm>,
    pub(super) schedule_carry_self_first: Cell<bool>,
    pub(super) schedule_max_coefficient: Cell<i32>,
    pub(super) schedule_max_constant_term: Cell<i32>,
    pub(super) schedule_maximize_band_depth: Cell<bool>,
    pub(super) schedule_maximize_coincidence: Cell<bool>,
    pub(super) schedule_outer_coincidence: Cell<bool>,
    pub(super) schedule_separate_components: Cell<bool>,
    pub(super) schedule_serialize_sccs: Cell<bool>,
    pub(super) schedule_split_scaled: Cell<bool>,
    pub(super) schedule_treat_coalescing: Cell<bool>,
    pub(super) schedule_whole_component: Cell<bool>,
    pub(super) tile_scale_tile_loops: Cell<bool>,
    pub(super) tile_shift_point_loops: Cell<bool>,
}

impl ContextOptions {
    pub(super) fn new() -> Self {
        Self {
            ast_always_print_block: Cell::new(false),
            ast_build_allow_else: Cell::new(true),
            ast_build_allow_or: Cell::new(true),
            ast_build_atomic_upper_bound: Cell::new(true),
            ast_build_detect_min_max: Cell::new(false),
            ast_build_exploit_nested_bounds: Cell::new(true),
            ast_build_group_coscheduled: Cell::new(false),
            ast_build_prefer_pdiv: Cell::new(true),
            ast_build_scale_strides: Cell::new(true),
            ast_build_separation_bounds: Cell::new(SeparationBoundsOption::Explicit),
            ast_iterator_type: RefCell::new(String::from("int")),
            ast_print_macro_once: Cell::new(false),
            ast_print_outermost_block: Cell::new(true),
            #[cfg(feature = "polynomial")]
            bound_algorithm: Cell::new(BoundAlgorithm::Bernstein),
            coalesce_bounded_wrapping: Cell::new(true),
            coalesce_preserve_locals: Cell::new(false),
            gbr_only_first: Cell::new(false),
            pip_symmetry: Cell::new(true),
            schedule_algorithm: Cell::new(ScheduleAlgorithm::Isl),
            schedule_carry_self_first: Cell::new(true),
            schedule_max_coefficient: Cell::new(-1),
            schedule_max_constant_term: Cell::new(-1),
            schedule_maximize_band_depth: Cell::new(false),
            schedule_maximize_coincidence: Cell::new(false),
            schedule_outer_coincidence: Cell::new(false),
            schedule_separate_components: Cell::new(true),
            schedule_serialize_sccs: Cell::new(false),
            schedule_split_scaled: Cell::new(true),
            schedule_treat_coalescing: Cell::new(true),
            schedule_whole_component: Cell::new(false),
            tile_scale_tile_loops: Cell::new(true),
            tile_shift_point_loops: Cell::new(true),
        }
    }
}

impl Context {
    /// Returns whether coalescing detects bounded wrapping.
    #[inline]
    pub fn coalesce_bounded_wrapping(&self) -> bool {
        self.inner.options.coalesce_bounded_wrapping.get()
    }

    /// Sets whether coalescing detects bounded wrapping.
    #[inline]
    pub fn set_coalesce_bounded_wrapping(&self, value: bool) {
        self.inner.options.coalesce_bounded_wrapping.set(value);
    }

    /// Returns whether coalescing preserves local variables.
    #[inline]
    pub fn coalesce_preserve_locals(&self) -> bool {
        self.inner.options.coalesce_preserve_locals.get()
    }

    /// Sets whether coalescing preserves local variables.
    #[inline]
    pub fn set_coalesce_preserve_locals(&self, value: bool) {
        self.inner.options.coalesce_preserve_locals.set(value);
    }

    /// Returns whether generalized basis reduction only considers the first candidate.
    #[inline]
    pub fn gbr_only_first(&self) -> bool {
        self.inner.options.gbr_only_first.get()
    }

    /// Sets whether generalized basis reduction only considers the first candidate.
    #[inline]
    pub fn set_gbr_only_first(&self, value: bool) {
        self.inner.options.gbr_only_first.set(value);
    }

    /// Returns whether the parametric integer-programming solver exploits symmetry.
    #[inline]
    pub fn pip_symmetry(&self) -> bool {
        self.inner.options.pip_symmetry.get()
    }

    /// Sets whether the parametric integer-programming solver exploits symmetry.
    #[inline]
    pub fn set_pip_symmetry(&self, value: bool) {
        self.inner.options.pip_symmetry.set(value);
    }

    /// Returns the selected scheduling algorithm.
    #[inline]
    pub fn schedule_algorithm(&self) -> ScheduleAlgorithm {
        self.inner.options.schedule_algorithm.get()
    }

    /// Selects the scheduling algorithm.
    #[inline]
    pub fn set_schedule_algorithm(&self, value: ScheduleAlgorithm) {
        self.inner.options.schedule_algorithm.set(value);
    }

    /// Returns the polynomial bound algorithm.
    #[cfg(feature = "polynomial")]
    #[inline]
    pub fn bound_algorithm(&self) -> BoundAlgorithm {
        self.inner.options.bound_algorithm.get()
    }

    /// Selects the polynomial bound algorithm.
    #[cfg(feature = "polynomial")]
    #[inline]
    pub fn set_bound_algorithm(&self, value: BoundAlgorithm) {
        self.inner.options.bound_algorithm.set(value);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_option_uses_the_c_default() {
        let options = ContextOptions::new();
        assert!(!options.ast_always_print_block.get());
        assert!(options.ast_build_allow_else.get());
        assert!(options.ast_build_allow_or.get());
        assert!(options.ast_build_atomic_upper_bound.get());
        assert!(!options.ast_build_detect_min_max.get());
        assert!(options.ast_build_exploit_nested_bounds.get());
        assert!(!options.ast_build_group_coscheduled.get());
        assert!(options.ast_build_prefer_pdiv.get());
        assert!(options.ast_build_scale_strides.get());
        assert!(options.ast_build_separation_bounds.get() == SeparationBoundsOption::Explicit);
        assert_eq!(&*options.ast_iterator_type.borrow(), "int");
        assert!(!options.ast_print_macro_once.get());
        assert!(options.ast_print_outermost_block.get());
        #[cfg(feature = "polynomial")]
        assert!(options.bound_algorithm.get() == BoundAlgorithm::Bernstein);
        assert!(options.coalesce_bounded_wrapping.get());
        assert!(!options.coalesce_preserve_locals.get());
        assert!(!options.gbr_only_first.get());
        assert!(options.pip_symmetry.get());
        assert!(options.schedule_algorithm.get() == ScheduleAlgorithm::Isl);
        assert!(options.schedule_carry_self_first.get());
        assert_eq!(options.schedule_max_coefficient.get(), -1);
        assert_eq!(options.schedule_max_constant_term.get(), -1);
        assert!(!options.schedule_maximize_band_depth.get());
        assert!(!options.schedule_maximize_coincidence.get());
        assert!(!options.schedule_outer_coincidence.get());
        assert!(options.schedule_separate_components.get());
        assert!(!options.schedule_serialize_sccs.get());
        assert!(options.schedule_split_scaled.get());
        assert!(options.schedule_treat_coalescing.get());
        assert!(!options.schedule_whole_component.get());
        assert!(options.tile_scale_tile_loops.get());
        assert!(options.tile_shift_point_loops.get());
    }

    #[test]
    fn public_slots_mutate_independently_per_context() {
        let first = Context::new();
        let second = Context::new();

        first.set_coalesce_bounded_wrapping(false);
        first.set_coalesce_preserve_locals(true);
        first.set_gbr_only_first(true);
        first.set_pip_symmetry(false);
        first.set_schedule_algorithm(ScheduleAlgorithm::Feautrier);

        assert!(!first.coalesce_bounded_wrapping());
        assert!(first.coalesce_preserve_locals());
        assert!(first.gbr_only_first());
        assert!(!first.pip_symmetry());
        assert!(first.schedule_algorithm() == ScheduleAlgorithm::Feautrier);
        assert!(second.coalesce_bounded_wrapping());
        assert!(!second.coalesce_preserve_locals());
        assert!(!second.gbr_only_first());
        assert!(second.pip_symmetry());
        assert!(second.schedule_algorithm() == ScheduleAlgorithm::Isl);

        #[cfg(feature = "polynomial")]
        {
            first.set_bound_algorithm(BoundAlgorithm::Range);
            assert!(first.bound_algorithm() == BoundAlgorithm::Range);
            assert!(second.bound_algorithm() == BoundAlgorithm::Bernstein);
        }
    }

    #[test]
    fn private_non_copy_slots_are_dedicated() {
        let options = ContextOptions::new();
        *options.ast_iterator_type.borrow_mut() = String::from("iterator");
        options
            .ast_build_separation_bounds
            .set(SeparationBoundsOption::Implicit);
        assert_eq!(&*options.ast_iterator_type.borrow(), "iterator");
        assert!(options.ast_build_separation_bounds.get() == SeparationBoundsOption::Implicit);
        assert!(options.ast_build_allow_else.get());
    }
}
