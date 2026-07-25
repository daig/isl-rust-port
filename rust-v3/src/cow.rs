use std::rc::Rc;

#[cfg(test)]
use std::cell::Cell;

#[cfg(test)]
thread_local! {
    static OUTER_ALLOCATIONS: Cell<usize> = const { Cell::new(0) };
    static ITERATOR_ITEMS: Cell<usize> = const { Cell::new(0) };
}

#[cfg(test)]
fn record_outer_allocation() {
    OUTER_ALLOCATIONS.with(|allocations| allocations.set(allocations.get() + 1));
}

#[cfg(not(test))]
fn record_outer_allocation() {}

#[inline]
pub(crate) fn record_iterator_item() {
    #[cfg(test)]
    ITERATOR_ITEMS.with(|items| items.set(items.get() + 1));
}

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
pub(crate) fn reset_outer_allocations() {
    OUTER_ALLOCATIONS.with(|allocations| allocations.set(0));
}

#[cfg(test)]
pub(crate) fn outer_allocations() -> usize {
    OUTER_ALLOCATIONS.with(Cell::get)
}

#[cfg(test)]
pub(crate) fn reset_iterator_items() {
    ITERATOR_ITEMS.with(|items| items.set(0));
}

#[cfg(test)]
pub(crate) fn iterator_items() -> usize {
    ITERATOR_ITEMS.with(Cell::get)
}

#[cfg(test)]
mod tests {
    use super::{outer_allocations, reset_outer_allocations};
    use crate::{
        Aff, BasicSet, Context, Dyn, LocalSpace, MapSpace, MultiAff, PwAff, PwMultiAff, Set,
        SetSpace, SpaceDim, SpaceTuple,
    };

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
    fn unique_dimension_mutations_reuse_nested_outer_storage() {
        Context::with(|ctx| {
            let space = ctx
                .set_space(1, 2)
                .set_nested(SpaceTuple::Set, ctx.map_space(1, 1, 1));
            reset_outer_allocations();
            let space = space
                .insert_dims(SpaceDim::Param, 1, 1)
                .drop_dims(SpaceDim::Param, 1, 1);
            assert_eq!(space.n_param(), 1);
            assert_eq!(outer_allocations(), 0, "unique nested space");

            let local = LocalSpace::from_space(ctx.set_space(1, 1))
                .add_division(1_i64, ctx.int_vec([0, 0, 1]));
            reset_outer_allocations();
            let local = local
                .insert_dims(SpaceDim::Param, 1, 1)
                .drop_dims(SpaceDim::Param, 1, 1);
            assert_eq!(local.space().n_param(), 1);
            assert_eq!(outer_allocations(), 0, "unique local space");

            let affine = Aff::<Dyn>::zero_on_domain(LocalSpace::from_space(ctx.set_space(1, 1)));
            reset_outer_allocations();
            let affine = affine.insert_params(1, 1).drop_params(1..2);
            assert_eq!(affine.local_space().space().n_param(), 1);
            assert_eq!(outer_allocations(), 0, "unique affine");

            let basic = BasicSet::universe(set_space(&ctx));
            reset_outer_allocations();
            let basic = basic.insert_params(1, 1).remove_params(1..2);
            assert_eq!(basic.space().n_param(), 1);
            assert_eq!(outer_allocations(), 0, "unique basic relation");

            let set = Set::universe(set_space(&ctx));
            reset_outer_allocations();
            let set = set.insert_params(1, 1).remove_params(1..2);
            assert_eq!(set.space().n_param(), 1);
            assert_eq!(
                outer_allocations(),
                1,
                "only the set's internally shared space witness forks"
            );

            let multi = MultiAff::<Dyn, Dyn>::new(
                MapSpace::try_from_space(ctx.map_space(1, 1, 1)).expect("map space"),
                vec![Aff::zero_on_domain(LocalSpace::from_space(
                    ctx.set_space(1, 1),
                ))],
            );
            reset_outer_allocations();
            let multi = multi.insert_params(1, 1).drop_params(1..2);
            assert_eq!(multi.space().n_param(), 1);
            assert_eq!(outer_allocations(), 0, "unique multi-affine");

            let piecewise = PwAff::<Dyn>::empty(set_space(&ctx)).add_piece(
                Set::universe(set_space(&ctx)),
                Aff::zero_on_domain(LocalSpace::from_space(ctx.set_space(1, 2))),
            );
            reset_outer_allocations();
            let piecewise = piecewise.insert_params(1, 1).drop_params(1..2);
            assert_eq!(piecewise.domain_space().n_param(), 1);
            assert_eq!(
                outer_allocations(),
                1,
                "only the piece domain's internally shared space witness forks"
            );

            let piecewise_multi = PwMultiAff::<Dyn, Dyn>::empty(
                MapSpace::try_from_space(ctx.map_space(1, 2, 1)).expect("map space"),
                None,
            )
            .add_piece(
                Set::universe(set_space(&ctx)),
                MultiAff::new(
                    MapSpace::try_from_space(ctx.map_space(1, 2, 1)).expect("map space"),
                    vec![Aff::zero_on_domain(LocalSpace::from_space(
                        ctx.set_space(1, 2),
                    ))],
                ),
            );
            reset_outer_allocations();
            let piecewise_multi = piecewise_multi.drop_params(0..1);
            assert_eq!(piecewise_multi.space().n_param(), 0);
            assert_eq!(
                outer_allocations(),
                1,
                "only the piece domain's internally shared space witness forks"
            );
        });
    }

    #[test]
    fn shared_nested_space_mutation_forks_only_the_changed_path() {
        Context::with(|ctx| {
            let original = ctx
                .set_space(1, 2)
                .set_nested(SpaceTuple::Set, ctx.map_space(1, 1, 1));
            let preserved = original.clone();

            reset_outer_allocations();
            let changed = original.insert_dims(SpaceDim::Param, 1, 1);

            assert_eq!(outer_allocations(), 2, "outer space plus nested space");
            assert_eq!(preserved.n_param(), 1);
            assert_eq!(
                preserved
                    .nested(SpaceTuple::Set)
                    .expect("preserved nested space")
                    .n_param(),
                1
            );
            assert_eq!(changed.n_param(), 2);
            assert_eq!(
                changed
                    .nested(SpaceTuple::Set)
                    .expect("changed nested space")
                    .n_param(),
                2
            );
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
            let borrowed = uncached_views
                .basic_sets()
                .next()
                .expect("universe disjunct");

            assert_eq!(dynamic.as_space(), checked.as_space());
            assert_eq!(borrowed.space(), checked.as_space());
            assert_eq!(uncached_views.basic_sets().len(), 1);
            assert_eq!(outer_allocations(), 0);
        });
    }
}
