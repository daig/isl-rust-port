use std::rc::Rc;

#[cfg(test)]
use std::cell::Cell;

#[cfg(test)]
thread_local! {
    static OUTER_ALLOCATIONS: Cell<usize> = const { Cell::new(0) };
}

#[cfg(test)]
fn record_outer_allocation() {
    OUTER_ALLOCATIONS.with(|allocations| allocations.set(allocations.get() + 1));
}

#[cfg(not(test))]
fn record_outer_allocation() {}

/// Allocate persistent outer storage through a single test-instrumentable point.
#[inline]
pub(crate) fn new<T>(value: T) -> Rc<T> {
    record_outer_allocation();
    Rc::new(value)
}

/// Apply `Rc` copy-on-write and count only operations that need new outer storage.
#[inline]
pub(crate) fn make_mut<T: Clone>(value: &mut Rc<T>) -> &mut T {
    if Rc::strong_count(value) != 1 || Rc::weak_count(value) != 0 {
        record_outer_allocation();
    }
    Rc::make_mut(value)
}

#[cfg(test)]
fn reset_outer_allocations() {
    OUTER_ALLOCATIONS.with(|allocations| allocations.set(0));
}

#[cfg(test)]
fn outer_allocations() -> usize {
    OUTER_ALLOCATIONS.with(Cell::get)
}

#[cfg(test)]
mod tests {
    use super::{outer_allocations, reset_outer_allocations};
    use crate::{BasicSet, Context, Dyn, Set, SetSpace};

    struct Statement;

    fn set_space<'id>(ctx: &Context<'id>) -> SetSpace<'id, Dyn> {
        SetSpace::try_from_space(ctx.set_space(1, 2)).expect("set-shaped space")
    }

    #[test]
    fn clone_under_sharing_allocates_one_outer_core_and_preserves_the_clone() {
        Context::with(|ctx| {
            let original = BasicSet::universe(set_space(&ctx));
            let preserved = original.clone();

            reset_outer_allocations();
            let changed = original.set_rational(true);

            assert_eq!(outer_allocations(), 1);
            assert!(changed.is_rational());
            assert!(!preserved.is_rational());
            assert!(preserved.is_universe());
        });
    }

    #[test]
    fn repeated_unique_mutation_allocates_no_additional_outer_core_storage() {
        Context::with(|ctx| {
            let unique = BasicSet::universe(set_space(&ctx));

            reset_outer_allocations();
            let unique = unique
                .set_rational(true)
                .set_rational(false)
                .set_rational(true);

            assert!(unique.is_rational());
            assert_eq!(outer_allocations(), 0);
        });
    }

    #[test]
    fn immutable_views_and_marker_conversions_allocate_no_outer_core_storage() {
        Context::with(|ctx| {
            let checked = set_space(&ctx);
            let set = Set::universe(checked.clone());
            let uncached_views = set.clone();

            reset_outer_allocations();
            let role = checked.clone().assume_role::<Statement>();
            let fixed = role
                .try_fix_arity::<2>()
                .expect("known two-dimensional role");
            let dynamic = fixed.erase();
            let borrowed = uncached_views.basic_set(0);

            assert_eq!(dynamic.as_space(), checked.as_space());
            assert_eq!(borrowed.space(), checked.as_space());
            assert_eq!(uncached_views.basic_sets().len(), 1);
            assert_eq!(outer_allocations(), 0);
        });
    }
}
