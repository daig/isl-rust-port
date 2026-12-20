use crate::{IslError, IslResult, SetDim, SetSpace, Space, SpaceDim};
use core::ops::RangeBounds;

fn invalid(reason: &str) -> IslError {
    IslError::__Bridge(reason.into())
}

fn space_dim(dim: SetDim) -> SpaceDim {
    match dim {
        SetDim::Param => SpaceDim::Param,
        SetDim::Set => SpaceDim::Set,
    }
}

fn dim_size(space: &Space, dim: SetDim) -> usize {
    space.dim(space_dim(dim)).unwrap_or(0)
}

fn dim_offset(space: &Space, dim: SetDim) -> usize {
    match dim {
        SetDim::Param => 0,
        SetDim::Set => space.n_param(),
    }
}

fn normalize_range(size: usize, range: impl RangeBounds<usize>) -> IslResult<(usize, usize)> {
    use core::ops::Bound;

    let start = match range.start_bound() {
        Bound::Included(&position) => Some(position),
        Bound::Excluded(&position) => position.checked_add(1),
        Bound::Unbounded => Some(0),
    };
    let end = match range.end_bound() {
        Bound::Included(&position) => position.checked_add(1),
        Bound::Excluded(&position) => Some(position),
        Bound::Unbounded => Some(size),
    };
    match (start, end) {
        (Some(start), Some(end)) if start <= end && end <= size => Ok((start, end - start)),
        _ => Err(invalid("dimension range out of bounds")),
    }
}

fn set_space(space: Space) -> SetSpace {
    SetSpace::try_from_space(space).expect("polynomial set domain")
}

mod bernstein;
mod bound;
mod fold;
mod poly;
mod pw;
mod range;

pub use fold::{FoldKind, PwQPolynomialFold, QPolynomialFold, UnionPwQPolynomialFold};
macro_rules! operation {
    ($name:ident, $fallible:ident, $result:ty, $pos:ident : usize, $other:ident : $ty:ty; $assert:ident) => {
        #[doc = concat!("Panicking form of [`Self::", stringify!($fallible), "`].")]
        ///
        /// # Panics
        ///
        /// Panics if the operation fails or is interrupted.
        #[must_use]
        #[track_caller]
        pub fn $name(self, $pos: usize, $other: $ty) -> $result {
            self.ctx().assert_same($assert.ctx());
            self.$fallible($pos, $other).expect(concat!(stringify!($name), " failed"))
        }
    };
    ($name:ident, $fallible:ident, $result:ty $(, $other:ident : $ty:ty)?) => {
        #[doc = concat!("Panicking form of [`Self::", stringify!($fallible), "`].")]
        ///
        /// # Panics
        ///
        /// Panics if the operation fails or is interrupted.
        #[must_use]
        #[track_caller]
        #[allow(clippy::should_implement_trait)]
        pub fn $name(self $(, $other: $ty)?) -> $result {
            $(self.ctx().assert_same(std::borrow::Borrow::borrow(&$other).ctx());)?
            self.$fallible($($other)?).expect(concat!(stringify!($name), " failed"))
        }
    };
}
pub(crate) use operation;
#[cfg(test)]
use poly::QPolynomialNodeKind;
pub use poly::{QPolynomial, Term};
pub use pw::{PwQPolynomial, UnionPwQPolynomial};

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cow::{
        iterator_items, outer_allocations, reset_iterator_items, reset_outer_allocations,
    };
    use crate::space::{reset_tuple_key_costs, tuple_key_costs, with_forced_tuple_key_collisions};
    use crate::test_support::assert_panics;
    use crate::{BasicSet, Constraint, Context, LocalSpace, Point, Set, SpaceTuple};
    use std::panic::{AssertUnwindSafe, catch_unwind};
    use std::rc::Rc;

    fn set_space(ctx: &Context, dimensions: usize) -> SetSpace {
        ctx.set_space(0, dimensions)
    }
    fn piecewise_polynomial(space: Space, constant: i64) -> PwQPolynomial {
        let value = space.ctx().val(constant);
        let polynomial = QPolynomial::constant(LocalSpace::from(space.clone()), value);
        let checked = SetSpace::try_from_space(space).expect("set space");
        let domain = Set::universe(checked.clone());
        PwQPolynomial::empty(checked).add_piece(domain, polynomial)
    }

    fn piecewise_fold(space: Space, constant: i64) -> PwQPolynomialFold {
        let value = space.ctx().val(constant);
        let polynomial = QPolynomial::constant(LocalSpace::from(space.clone()), value);
        let checked = SetSpace::try_from_space(space).expect("set space");
        let domain = Set::universe(checked.clone());
        let fold = QPolynomialFold::empty(FoldKind::Max, checked.clone()).add_piece(polynomial);
        PwQPolynomialFold::empty(FoldKind::Max, checked).add_piece(domain, fold)
    }

    fn singleton_domain(ctx: &Context, space: Space, point: i64) -> Set {
        let local = LocalSpace::from(space);
        let equality = Constraint::equality(local.clone(), ctx.int_vec([-point, 1]));
        Set::from_basic_set(BasicSet::from_constraints(local, vec![equality]))
    }

    fn piecewise_polynomial_on_point(
        ctx: &Context,
        space: Space,
        point: i64,
        constant: i64,
    ) -> PwQPolynomial {
        let domain = singleton_domain(ctx, space.clone(), point);
        let polynomial = QPolynomial::constant(LocalSpace::from(space.clone()), ctx.val(constant));
        PwQPolynomial::empty(SetSpace::try_from_space(space).expect("set space"))
            .add_piece(domain, polynomial)
    }

    #[test]
    fn recursive_polynomials_and_terms_are_reconstructable() {
        Context::with(|ctx| {
            let local = LocalSpace::from(ctx.set_space(0, 2));
            let constant = QPolynomial::constant(local.clone(), ctx.val_fraction(3, 2));
            assert_eq!(constant.node_kind(), QPolynomialNodeKind::Constant);
            assert_eq!(constant.constant_value(), Some(ctx.val_fraction(3, 2)));
            assert_eq!(constant.variable_position(), None);
            assert_eq!(constant.coefficient_count(), 0);

            let variable = QPolynomial::variable(local.clone(), 0);
            assert_eq!(variable.node_kind(), QPolynomialNodeKind::Polynomial);
            assert_eq!(variable.variable_position(), Some(0));
            assert_eq!(variable.coefficient_count(), 2);
            assert_eq!(variable.coefficient(0).constant_value(), Some(ctx.val(0)));
            assert_eq!(variable.coefficient(1).constant_value(), Some(ctx.val(1)));

            let zero = QPolynomial::constant(local.clone(), ctx.val(0));
            assert!(zero.is_zero());

            let recursive = QPolynomial::from_coefficients(
                local.clone(),
                1,
                vec![constant.clone(), variable.clone()],
            );
            assert_eq!(recursive.variable_position(), Some(1));
            assert!(recursive.coefficient(0).plain_is_equal(&constant));
            assert!(recursive.coefficient(1).plain_is_equal(&variable));

            let term = Term::new(local.clone(), ctx.val_fraction(-5, 7), vec![2, 3]);
            assert_eq!(term.coefficient(), ctx.val_fraction(-5, 7));
            assert_eq!(term.exponents(), &[2, 3]);
            assert!(term.clone().plain_is_equal(&term));

            assert_panics(|| {
                let _ = Term::new(local.clone(), ctx.val(1), vec![1]);
            });
            let nan = QPolynomial::constant(local.clone(), ctx.val_nan());
            let infinity = QPolynomial::constant(local.clone(), ctx.val_infty());
            let negative_infinity = QPolynomial::constant(local, ctx.val_neg_infty());
            assert!(nan.is_nan());
            assert!(!nan.plain_is_equal(&nan));
            assert!(infinity.is_infinite());
            assert!(negative_infinity.is_negative_infinite());

            assert_panics(|| {
                let map_local = LocalSpace::from(ctx.map_space(0, 1, 1));
                let _ = QPolynomial::constant(map_local, ctx.val(0));
            });
        });
    }

    #[test]
    fn polynomial_coefficient_extraction_shares_subtrees() {
        Context::with(|ctx| {
            let local = LocalSpace::from(ctx.set_space(0, 3));
            let coefficient = QPolynomial::from_coefficients(
                local.clone(),
                1,
                vec![
                    QPolynomial::constant(local.clone(), ctx.val_fraction(7, 3)),
                    QPolynomial::variable(local.clone(), 0),
                ],
            );
            let parent = QPolynomial::from_coefficients(
                local,
                2,
                vec![coefficient.clone(), coefficient.clone()],
            );
            crate::storage::reset_int_clones();
            let extracted = parent.coefficient(1);
            assert_eq!(crate::storage::int_clones(), 0);
            assert!(Rc::ptr_eq(&extracted.core.node, &coefficient.core.node));
            assert!(Rc::ptr_eq(
                &parent.coefficient(0).core.node,
                &extracted.core.node
            ));
            assert!(extracted.plain_is_equal(&coefficient));
        });
    }

    #[test]
    fn nonfinite_polynomial_constants_remain_root_constants_after_alignment() {
        Context::with(|ctx| {
            let original = ctx
                .set_space(2, 1)
                .into_space()
                .set_dim_name(crate::SpaceDim::Param, 0, "a")
                .set_dim_name(crate::SpaceDim::Param, 1, "b");
            let model = ctx
                .params_space(2)
                .set_dim_name(crate::SpaceDim::Param, 0, "b")
                .set_dim_name(crate::SpaceDim::Param, 1, "a");
            let local = LocalSpace::from(original);
            let finite = QPolynomial::constant(local.clone(), ctx.val(1));
            for value in [ctx.val_nan(), ctx.val_infty(), ctx.val_neg_infty()] {
                let root = QPolynomial::constant(local.clone(), value.clone());
                for coefficients in [
                    vec![root.clone(), finite.clone()],
                    vec![finite.clone(), root.clone()],
                ] {
                    assert!(
                        catch_unwind(AssertUnwindSafe(|| QPolynomial::from_coefficients(
                            local.clone(),
                            2,
                            coefficients
                        )))
                        .is_err()
                    );
                }
                let mut aligned = root.clone();
                aligned.align_params_to_mut(&model);
                assert!(Rc::ptr_eq(&root.core.node, &aligned.core.node));
                assert_eq!(aligned.node_kind(), QPolynomialNodeKind::Constant);
                assert_eq!(aligned.coefficient_count(), 0);
                assert_eq!(aligned.is_nan(), value.is_nan());
                assert_eq!(aligned.is_infinite(), value.is_pos_infinity());
                assert_eq!(aligned.is_negative_infinite(), value.is_neg_infinity());
                assert_eq!(
                    aligned
                        .local_space()
                        .space()
                        .dim_name(crate::SpaceDim::Param, 0),
                    Some("b")
                );
            }
        });
    }

    #[test]
    fn fold_equality_sorts_elements_and_preserves_duplicates() {
        Context::with(|ctx| {
            let space = set_space(&ctx, 1);
            let local = LocalSpace::from(space.as_space().clone());
            let one = QPolynomial::constant(local.clone(), ctx.val(1));
            let variable = QPolynomial::variable(local.clone(), 0);
            let div_two =
                QPolynomial::variable(local.clone().add_division(2, ctx.int_vec([0, 1])), 1);
            let div_three = QPolynomial::variable(local.add_division(3, ctx.int_vec([0, 1])), 1);
            let left = QPolynomialFold::empty(FoldKind::Max, space.clone())
                .add_piece(one.clone())
                .add_piece(variable.clone())
                .add_piece(div_two.clone())
                .add_piece(div_three.clone())
                .add_piece(one.clone());
            let right = QPolynomialFold::empty(FoldKind::Max, space.clone())
                .add_piece(div_three)
                .add_piece(one.clone())
                .add_piece(div_two.clone())
                .add_piece(one)
                .add_piece(variable);
            assert!(left.plain_is_equal(&right));
            let changed = right.clone().add_piece(div_two);
            assert!(!left.plain_is_equal(&changed));
        });
    }

    #[test]
    fn nan_fold_is_a_single_absorbing_element() {
        Context::with(|ctx| {
            let space = set_space(&ctx, 1);
            let local = LocalSpace::from(space.as_space().clone());
            let finite = QPolynomial::variable(local.clone(), 0);
            let nan = QPolynomial::constant(local, ctx.val_nan());
            let finite_fold =
                QPolynomialFold::empty(FoldKind::Max, space.clone()).add_piece(finite.clone());
            let nan_fold = finite_fold.clone().add_piece(nan.clone()).add_piece(finite);
            assert_eq!(finite_fold.len(), 1);
            assert!(!finite_fold.involves_nan());
            assert_eq!(nan_fold.len(), 1);
            assert!(nan_fold.iter().next().unwrap().is_nan());
            assert!(!nan_fold.plain_is_equal(&nan_fold));
            let domain = Set::universe(space);
            let merged = finite_fold
                .clone()
                .fold_on_domain(&domain, nan_fold.clone());
            assert_eq!(merged.len(), 1);
            assert!(merged.involves_nan());
            let merged = merged.fold_on_domain(&domain, finite_fold);
            assert_eq!(merged.len(), 1);
            assert!(merged.iter().next().unwrap().is_nan());
        });
    }

    #[test]
    fn polynomial_folds_piecewise_forms_and_unions_retain_semantic_state() {
        Context::with(|ctx| {
            let local = LocalSpace::from(ctx.set_space(0, 1));
            let value = QPolynomial::variable(local.clone(), 0);
            let fold = QPolynomialFold::empty(FoldKind::Max, set_space(&ctx, 1))
                .add_piece(value.clone())
                .add_piece(QPolynomial::constant(local.clone(), ctx.val(4)));
            assert_eq!(fold.kind(), FoldKind::Max);
            assert_eq!(fold.len(), 2);
            assert!(
                fold.iter()
                    .next()
                    .expect("first fold polynomial")
                    .plain_is_equal(&value)
            );

            let positive = BasicSet::from_constraints(
                local.clone(),
                vec![Constraint::inequality(local.clone(), ctx.int_vec([0, 1]))],
            );
            let domain = Set::from_basic_set(positive);
            let piecewise =
                PwQPolynomial::empty(set_space(&ctx, 1)).add_piece(domain.clone(), value);
            assert_eq!(piecewise.len(), 1);
            assert!(piecewise.is_disjoint().unwrap());
            assert_eq!(piecewise.pieces().count(), 1);
            assert!(piecewise.clone().plain_is_equal(&piecewise));

            let piecewise_fold =
                PwQPolynomialFold::empty(FoldKind::Max, set_space(&ctx, 1)).add_piece(domain, fold);
            assert_eq!(piecewise_fold.kind(), FoldKind::Max);
            assert!(piecewise_fold.is_disjoint().unwrap());
            assert!(piecewise_fold.clone().plain_is_equal(&piecewise_fold));

            assert_panics(|| {
                let _ = UnionPwQPolynomial::empty(ctx.params_space(1)).add_piece(piecewise.clone());
            });

            let union = UnionPwQPolynomial::empty(ctx.params_space(0)).add_piece(piecewise);
            assert_eq!(union.len(), 1);
            assert_eq!(union.entries().count(), 1);
            assert!(union.clone().plain_is_equal(&union));

            let union_fold = UnionPwQPolynomialFold::empty(FoldKind::Max, ctx.params_space(0))
                .add_piece(piecewise_fold);
            assert_eq!(union_fold.kind(), FoldKind::Max);
            assert_eq!(union_fold.entries().count(), 1);
            assert!(union_fold.clone().plain_is_equal(&union_fold));
        });
    }
    #[test]
    fn piecewise_polynomial_normalization_matches_c_fixture() {
        let fixture = include_str!("../tests/fixtures/piecewise_semantics.txt");
        Context::with(|ctx| {
            let runtime = ctx.set_space(0, 1).into_space();
            let space = SetSpace::try_from_space(runtime.clone()).unwrap();
            let p0 = singleton_domain(&ctx, runtime.clone(), 0);
            let p2 = singleton_domain(&ctx, runtime.clone(), 2);
            let merged = p0.clone().append_same_space(p2.clone());
            let local = LocalSpace::from(runtime);
            let value = QPolynomial::constant(local.clone(), ctx.val(3));
            let split = PwQPolynomial::empty(space.clone())
                .add_piece(p0.clone(), value.clone())
                .add_piece(p2.clone(), value.clone());
            let reverse = PwQPolynomial::empty(space.clone())
                .add_piece(p2.clone(), value.clone())
                .add_piece(p0.clone(), value.clone());
            let combined =
                PwQPolynomial::empty(space.clone()).add_piece(merged.clone(), value.clone());
            let skipped = PwQPolynomial::empty(space.clone())
                .add_piece(Set::empty(space.clone()), value.clone());
            let zero = PwQPolynomial::empty(space.clone()).add_piece(
                Set::universe(space.clone()),
                QPolynomial::constant(local, ctx.val(0)),
            );
            assert!(split.is_disjoint().unwrap());
            assert_eq!(split.len(), 2);
            assert_eq!(combined.len(), 1);
            assert_eq!(
                format!(
                    "POLY|{},{},{},{}",
                    u8::from(split.plain_is_equal(&reverse)),
                    u8::from(split.plain_is_equal(&combined)),
                    skipped.len(),
                    zero.len()
                ),
                fixture.lines().nth(2).unwrap(),
            );

            let fold = QPolynomialFold::empty(FoldKind::Max, space.clone()).add_piece(value);
            let split = PwQPolynomialFold::empty(FoldKind::Max, space.clone())
                .add_piece(p0.clone(), fold.clone())
                .add_piece(p2.clone(), fold.clone());
            let reverse = PwQPolynomialFold::empty(FoldKind::Max, space.clone())
                .add_piece(p2, fold.clone())
                .add_piece(p0, fold.clone());
            let combined = PwQPolynomialFold::empty(FoldKind::Max, space.clone())
                .add_piece(merged, fold.clone());
            let skipped = PwQPolynomialFold::empty(FoldKind::Max, space.clone())
                .add_piece(Set::empty(space.clone()), fold);
            let empty_value = PwQPolynomialFold::empty(FoldKind::Max, space.clone()).add_piece(
                Set::universe(space.clone()),
                QPolynomialFold::empty(FoldKind::Max, space),
            );
            assert!(split.is_disjoint().unwrap());
            assert_eq!(
                format!(
                    "FOLD|{},{},{},{}",
                    u8::from(split.plain_is_equal(&reverse)),
                    u8::from(split.plain_is_equal(&combined)),
                    skipped.len(),
                    empty_value.len()
                ),
                fixture.lines().nth(3).unwrap(),
            );
        });
    }

    #[test]
    fn owned_polynomial_iterators_construct_only_yielded_handles() {
        Context::with(|ctx| {
            let local = LocalSpace::from(ctx.set_space(0, 1));
            let values = (0..3)
                .map(|value| QPolynomial::constant(local.clone(), ctx.val(value)))
                .collect::<Vec<_>>();
            let fold = QPolynomialFold::empty(FoldKind::Max, set_space(&ctx, 1))
                .add_piece(values[0].clone())
                .add_piece(values[1].clone())
                .add_piece(values[2].clone());

            reset_iterator_items();
            let mut elements = fold.iter();
            assert_eq!(iterator_items(), 0);
            assert_eq!(elements.len(), 3);
            assert_eq!(
                elements
                    .next()
                    .expect("first fold element")
                    .constant_value(),
                Some(ctx.val(0))
            );
            assert_eq!(iterator_items(), 1);
            assert_eq!(elements.count(), 2);
            assert_eq!(iterator_items(), 3);

            let domain = Set::universe(set_space(&ctx, 1));
            let piecewise = PwQPolynomial::empty(set_space(&ctx, 1))
                .add_piece(domain.clone(), values[0].clone())
                .add_piece(domain.clone(), values[1].clone())
                .add_piece(domain.clone(), values[2].clone());

            reset_iterator_items();
            let mut pieces = piecewise.pieces();
            assert_eq!(iterator_items(), 0);
            assert_eq!(pieces.len(), 2);
            assert_eq!(
                pieces
                    .next()
                    .expect("first polynomial piece")
                    .1
                    .constant_value(),
                Some(ctx.val(1))
            );
            assert_eq!(iterator_items(), 1);
            assert_eq!(pieces.count(), 1);
            assert_eq!(iterator_items(), 2);

            let piecewise_fold = PwQPolynomialFold::empty(FoldKind::Max, set_space(&ctx, 1))
                .add_piece(domain.clone(), fold.clone())
                .add_piece(domain.clone(), fold.clone())
                .add_piece(domain, fold);

            reset_iterator_items();
            let mut fold_pieces = piecewise_fold.pieces();
            assert_eq!(iterator_items(), 0);
            assert_eq!(fold_pieces.len(), 3);
            assert_eq!(fold_pieces.next().expect("first fold piece").1.len(), 3);
            assert_eq!(iterator_items(), 1);
            assert_eq!(fold_pieces.count(), 2);
            assert_eq!(iterator_items(), 3);

            reset_iterator_items();
            assert!(piecewise.clone().plain_is_equal(&piecewise));
            assert!(piecewise_fold.clone().plain_is_equal(&piecewise_fold));
            assert_eq!(iterator_items(), 0);
        });
    }

    #[test]
    fn owned_polynomial_union_iterators_construct_only_yielded_handles() {
        Context::with(|ctx| {
            let make_union_values = |name, constant| {
                let runtime = ctx
                    .set_space(0, 1)
                    .into_space()
                    .set_tuple_name(SpaceTuple::Set, name);
                let typed = SetSpace::try_from_space(runtime.clone()).expect("set space");
                let polynomial =
                    QPolynomial::constant(LocalSpace::from(runtime), ctx.val(constant));
                let domain = Set::universe(typed.clone());
                let piecewise = PwQPolynomial::empty(typed.clone())
                    .add_piece(domain.clone(), polynomial.clone());
                let fold =
                    QPolynomialFold::empty(FoldKind::Max, typed.clone()).add_piece(polynomial);
                let piecewise_fold =
                    PwQPolynomialFold::empty(FoldKind::Max, typed).add_piece(domain, fold);
                (piecewise, piecewise_fold)
            };
            let mut union_polynomials = UnionPwQPolynomial::empty(ctx.params_space(0));
            let mut union_folds = UnionPwQPolynomialFold::empty(FoldKind::Max, ctx.params_space(0));
            for (name, constant) in [("A", 1), ("B", 2), ("C", 3)] {
                let (polynomial, fold) = make_union_values(name, constant);
                union_polynomials = union_polynomials.add_piece(polynomial);
                union_folds = union_folds.add_piece(fold);
            }

            reset_iterator_items();
            let mut union_polynomial_entries = union_polynomials.entries();
            assert_eq!(iterator_items(), 0);
            assert_eq!(union_polynomial_entries.len(), 3);
            assert_eq!(
                union_polynomial_entries
                    .next()
                    .expect("first union polynomial")
                    .len(),
                1
            );
            assert_eq!(iterator_items(), 1);
            assert_eq!(union_polynomial_entries.count(), 2);
            assert_eq!(iterator_items(), 3);

            reset_iterator_items();
            let mut union_fold_entries = union_folds.entries();
            assert_eq!(iterator_items(), 0);
            assert_eq!(union_fold_entries.len(), 3);
            assert_eq!(
                union_fold_entries.next().expect("first union fold").len(),
                1
            );
            assert_eq!(iterator_items(), 1);
            assert_eq!(union_fold_entries.count(), 2);
            assert_eq!(iterator_items(), 3);

            reset_iterator_items();
            assert!(union_polynomials.clone().plain_is_equal(&union_polynomials));
            assert!(union_folds.clone().plain_is_equal(&union_folds));
            assert_eq!(iterator_items(), 0);
        });
    }

    #[test]
    fn polynomial_union_equality_ignores_entry_order_and_aligns_parameters() {
        Context::with(|ctx| {
            let space = |names: [&str; 2], name: &str| {
                ctx.set_space(2, 1)
                    .into_space()
                    .set_dim_name(crate::SpaceDim::Param, 0, names[0])
                    .set_dim_name(crate::SpaceDim::Param, 1, names[1])
                    .set_tuple_name(SpaceTuple::Set, name)
            };
            let left = UnionPwQPolynomial::empty(ctx.params_space(0))
                .add_piece(piecewise_polynomial(space(["p", "q"], "A"), 3))
                .add_piece(piecewise_polynomial(space(["p", "q"], "B"), 5));
            let right = UnionPwQPolynomial::empty(ctx.params_space(0))
                .add_piece(piecewise_polynomial(space(["q", "p"], "B"), 5))
                .add_piece(piecewise_polynomial(space(["q", "p"], "A"), 3));
            assert!(left.plain_is_equal(&right));
            assert!(right.plain_is_equal(&left));
            let left = UnionPwQPolynomialFold::empty(FoldKind::Max, ctx.params_space(0))
                .add_piece(piecewise_fold(space(["p", "q"], "A"), 3))
                .add_piece(piecewise_fold(space(["p", "q"], "B"), 5));
            let right = UnionPwQPolynomialFold::empty(FoldKind::Max, ctx.params_space(0))
                .add_piece(piecewise_fold(space(["q", "p"], "B"), 5))
                .add_piece(piecewise_fold(space(["q", "p"], "A"), 3));
            assert!(left.plain_is_equal(&right));
            assert!(right.plain_is_equal(&left));
        });
    }

    #[test]
    fn polynomial_union_same_key_insertion_uses_family_merge_policy() {
        Context::with(|ctx| {
            let runtime = ctx
                .set_space(0, 1)
                .into_space()
                .set_tuple_name(SpaceTuple::Set, "S");
            let polynomial_union = UnionPwQPolynomial::empty(ctx.params_space(0))
                .add_piece(piecewise_polynomial_on_point(&ctx, runtime.clone(), 0, 3));
            assert!(
                catch_unwind(AssertUnwindSafe(|| {
                    polynomial_union
                        .clone()
                        .add_piece(piecewise_polynomial_on_point(&ctx, runtime.clone(), 1, 5))
                }))
                .is_err()
            );
            assert_eq!(polynomial_union.len(), 1);

            assert_panics(|| {
                let _ = UnionPwQPolynomial::empty(ctx.params_space(0))
                    .add_piece(piecewise_polynomial(runtime.clone(), 3))
                    .add_piece(piecewise_polynomial(runtime.clone(), 5));
            });

            let checked = SetSpace::try_from_space(runtime.clone()).expect("set space");
            let domain = Set::universe(checked.clone());
            let make_fold = |constant| {
                let polynomial =
                    QPolynomial::constant(LocalSpace::from(runtime.clone()), ctx.val(constant));
                let fold =
                    QPolynomialFold::empty(FoldKind::Max, checked.clone()).add_piece(polynomial);
                PwQPolynomialFold::empty(FoldKind::Max, checked.clone())
                    .add_piece(domain.clone(), fold)
            };
            let fold_union = UnionPwQPolynomialFold::empty(FoldKind::Max, ctx.params_space(0))
                .add_piece(make_fold(3))
                .add_piece(make_fold(5));
            assert_eq!(fold_union.len(), 1);
            let merged_fold = fold_union.entries().next().expect("merged fold entry");
            let (_, fold) = merged_fold.pieces().next().expect("merged fold piece");
            assert_eq!(fold.len(), 1);
            assert_eq!(fold.iter().next().unwrap().constant_val(), ctx.val(5));

            let variable = QPolynomial::var_on_domain(checked.clone(), SetDim::Set, 0);
            let variable = PwQPolynomialFold::from_piece(
                domain.clone(),
                QPolynomialFold::from_qpolynomial(FoldKind::Max, variable),
            );
            let incomparable = UnionPwQPolynomialFold::empty(FoldKind::Max, ctx.params_space(0))
                .add_piece(variable)
                .add_piece(make_fold(5));
            assert_eq!(incomparable.entries().next().unwrap().size(), 2);
        });
    }

    #[test]
    fn polynomial_union_hash_indexes_are_linear_and_collision_safe() {
        Context::with(|ctx| {
            const COUNT: usize = 256;
            let polynomials = (0..COUNT)
                .map(|position| {
                    piecewise_polynomial(
                        ctx.set_space(0, 1).into_space().set_tuple_id(
                            SpaceTuple::Set,
                            ctx.id(format!("polynomial-{position}")),
                        ),
                        1,
                    )
                })
                .collect::<Vec<_>>();
            reset_tuple_key_costs();
            let union = polynomials.into_iter().fold(
                UnionPwQPolynomial::empty(ctx.params_space(0)),
                UnionPwQPolynomial::add_piece,
            );
            assert_eq!(union.len(), COUNT);
            let (hashes, equalities) = tuple_key_costs();
            assert!(
                hashes + equalities <= 8 * COUNT,
                "polynomial union lookup cost was hashes={hashes}, equalities={equalities}"
            );

            let folds = (0..COUNT)
                .map(|position| {
                    piecewise_fold(
                        ctx.set_space(0, 1)
                            .into_space()
                            .set_tuple_id(SpaceTuple::Set, ctx.id(format!("fold-{position}"))),
                        1,
                    )
                })
                .collect::<Vec<_>>();
            reset_tuple_key_costs();
            let union_fold = folds.into_iter().fold(
                UnionPwQPolynomialFold::empty(FoldKind::Max, ctx.params_space(0)),
                UnionPwQPolynomialFold::add_piece,
            );
            assert_eq!(union_fold.len(), COUNT);
            let (hashes, equalities) = tuple_key_costs();
            assert!(
                hashes + equalities <= 8 * COUNT,
                "polynomial fold union lookup cost was hashes={hashes}, equalities={equalities}"
            );

            with_forced_tuple_key_collisions(|| {
                let first = piecewise_polynomial(
                    ctx.set_space(0, 1)
                        .into_space()
                        .set_tuple_id(SpaceTuple::Set, ctx.id("collision-a")),
                    1,
                );
                let second = piecewise_polynomial(
                    ctx.set_space(0, 2)
                        .into_space()
                        .set_tuple_id(SpaceTuple::Set, ctx.id("collision-b")),
                    2,
                );
                let collision_union = UnionPwQPolynomial::empty(ctx.params_space(0))
                    .add_piece(first)
                    .add_piece(second);
                assert_eq!(collision_union.len(), 2);

                let first_fold = piecewise_fold(
                    ctx.set_space(0, 1)
                        .into_space()
                        .set_tuple_id(SpaceTuple::Set, ctx.id("fold-collision-a")),
                    1,
                );
                let second_fold = piecewise_fold(
                    ctx.set_space(0, 2)
                        .into_space()
                        .set_tuple_id(SpaceTuple::Set, ctx.id("fold-collision-b")),
                    2,
                );
                let collision_fold =
                    UnionPwQPolynomialFold::empty(FoldKind::Max, ctx.params_space(0))
                        .add_piece(first_fold)
                        .add_piece(second_fold);
                assert_eq!(collision_fold.len(), 2);
            });
        });
    }

    #[test]
    fn polynomial_union_empty_insertion_is_cow_neutral() {
        Context::with(|ctx| {
            let witness = ctx
                .params_space(1)
                .set_dim_id(crate::SpaceDim::Param, 0, ctx.id("p"));
            let empty = PwQPolynomial::empty(ctx.set_space(2, 1));
            let union = UnionPwQPolynomial::empty(witness.clone());
            let sibling = union.clone();
            reset_outer_allocations();
            let unchanged = union.add_piece(empty);
            assert_eq!(outer_allocations(), 0);
            assert!(unchanged.plain_is_equal(&sibling));

            let empty_wrong_kind = PwQPolynomialFold::empty(FoldKind::Min, ctx.set_space(2, 1));
            let fold_union = UnionPwQPolynomialFold::empty(FoldKind::Max, witness);
            let fold_sibling = fold_union.clone();
            reset_outer_allocations();
            let fold_unchanged = fold_union.add_piece(empty_wrong_kind);
            assert_eq!(outer_allocations(), 0);
            assert!(fold_unchanged.plain_is_equal(&fold_sibling));

            let first = piecewise_polynomial(
                ctx.set_space(0, 1)
                    .into_space()
                    .set_tuple_id(SpaceTuple::Set, ctx.id("first")),
                1,
            );
            let second = piecewise_polynomial(
                ctx.set_space(0, 1)
                    .into_space()
                    .set_tuple_id(SpaceTuple::Set, ctx.id("second")),
                2,
            );
            let shared = UnionPwQPolynomial::empty(ctx.params_space(0)).add_piece(first);
            let preserved = shared.clone();
            reset_outer_allocations();
            let changed = shared.add_piece(second);
            assert_eq!(outer_allocations(), 1);
            assert_eq!(preserved.len(), 1);
            assert_eq!(changed.len(), 2);
        });
    }

    #[test]
    fn union_parameter_drop_shifts_recursive_variables_and_preserves_folds() {
        Context::with(|ctx| {
            let before = ctx
                .set_space(2, 1)
                .into_space()
                .set_dim_name(SpaceDim::Param, 0, "q")
                .set_dim_name(SpaceDim::Param, 1, "p");
            let after = before.clone().drop_dims(SpaceDim::Param, 1, 1);
            let make = |space: &Space, with_p| {
                let local = LocalSpace::from(space.clone()).add_division(
                    2,
                    if with_p {
                        ctx.int_vec([0, 1, 0, 1])
                    } else {
                        ctx.int_vec([0, 1, 1])
                    },
                );
                let q = QPolynomial::variable(local.clone(), 0);
                let coefficient = if with_p {
                    QPolynomial::from_coefficients(
                        local.clone(),
                        1,
                        vec![q, QPolynomial::constant(local.clone(), ctx.val(3))],
                    )
                } else {
                    q
                };
                let value = QPolynomial::from_coefficients(
                    local.clone(),
                    space.total_dim(),
                    vec![coefficient, QPolynomial::constant(local, ctx.val(1))],
                );
                let set = SetSpace::try_from_space(space.clone()).unwrap();
                let domain = Set::universe(set.clone());
                let part =
                    PwQPolynomial::empty(set.clone()).add_piece(domain.clone(), value.clone());
                let kind = FoldKind::Max;
                let fold = QPolynomialFold::empty(kind, set.clone()).add_piece(value);
                let folded = PwQPolynomialFold::empty(kind, set).add_piece(domain, fold);
                let params = space.clone().params();
                (
                    UnionPwQPolynomial::empty(params.clone()).add_piece(part),
                    UnionPwQPolynomialFold::empty(kind, params).add_piece(folded),
                )
            };
            let (polynomial, fold) = make(&before, true);
            let (expected, expected_fold) = make(&after, false);
            let dropped = polynomial.clone().drop_params(1..);
            let dropped_fold = fold.clone().drop_params(1..);
            assert_eq!(polynomial.parameter_space().n_param(), 2);
            assert_eq!(fold.parameter_space().n_param(), 2);
            assert_eq!(dropped.parameter_space(), &after.clone().params());
            assert_eq!(dropped_fold.parameter_space(), &after.params());
            assert!(dropped.plain_is_equal(&expected));
            assert!(dropped_fold.plain_is_equal(&expected_fold));
            assert_eq!(dropped_fold.kind(), FoldKind::Max);
        });
    }

    #[test]
    fn polynomial_union_alignment_reorders_recursive_variables() {
        Context::with(|ctx| {
            let p = ctx.id("p");
            let q = ctx.id("q");
            let tuple = ctx.id("S");
            let witness = ctx
                .params_space(1)
                .set_dim_id(crate::SpaceDim::Param, 0, p.clone());
            let source = ctx
                .set_space(2, 1)
                .into_space()
                .set_dim_id(crate::SpaceDim::Param, 0, q.clone())
                .set_dim_id(crate::SpaceDim::Param, 1, p.clone())
                .set_tuple_id(SpaceTuple::Set, tuple);
            let local = LocalSpace::from(source.clone());
            let zero = QPolynomial::constant(local.clone(), ctx.val(0));
            let q_variable = QPolynomial::variable(local.clone(), 0);
            let product = QPolynomial::from_coefficients(local, 1, vec![zero, q_variable]);
            let checked = SetSpace::try_from_space(source).expect("set-shaped polynomial domain");
            let domain = Set::universe(checked.clone());
            let piecewise =
                PwQPolynomial::empty(checked.clone()).add_piece(domain.clone(), product.clone());
            let union = UnionPwQPolynomial::empty(witness.clone()).add_piece(piecewise);
            let aligned_piecewise = union.entries().next().expect("aligned polynomial entry");
            let (_, aligned) = aligned_piecewise
                .pieces()
                .next()
                .expect("aligned polynomial piece");
            assert_eq!(aligned.variable_position(), Some(1));
            assert_eq!(aligned.coefficient(1).variable_position(), Some(0));
            assert_eq!(aligned.coefficient(0).constant_value(), Some(ctx.val(0)));
            assert_eq!(
                union.parameter_space().dim_id(crate::SpaceDim::Param, 0),
                Some(&q)
            );
            assert_eq!(
                union.parameter_space().dim_id(crate::SpaceDim::Param, 1),
                Some(&p)
            );

            let fold = QPolynomialFold::empty(FoldKind::Max, checked.clone()).add_piece(product);
            let piecewise_fold =
                PwQPolynomialFold::empty(FoldKind::Max, checked).add_piece(domain, fold);
            let fold_union =
                UnionPwQPolynomialFold::empty(FoldKind::Max, witness).add_piece(piecewise_fold);
            let aligned_piecewise = fold_union.entries().next().expect("aligned fold entry");
            let (_, aligned_fold) = aligned_piecewise
                .pieces()
                .next()
                .expect("aligned fold piece");
            let aligned_fold_polynomial = aligned_fold
                .iter()
                .next()
                .expect("aligned folded polynomial");
            assert_eq!(aligned_fold_polynomial.variable_position(), Some(1));
            assert_eq!(
                aligned_fold_polynomial.coefficient(1).variable_position(),
                Some(0)
            );
        });
    }

    #[test]
    fn nan_bearing_polynomial_union_alias_equality_matches_c() {
        Context::with(|ctx| {
            let checked = set_space(&ctx, 1);
            let runtime = checked.as_space().clone();
            let domain = Set::universe(checked.clone());
            let nan = QPolynomial::constant(LocalSpace::from(runtime.clone()), ctx.val_nan());
            let fold =
                QPolynomialFold::empty(FoldKind::Max, checked.clone()).add_piece(nan.clone());
            let piecewise =
                PwQPolynomial::empty(checked.clone()).add_piece(domain.clone(), nan.clone());
            let piecewise_fold =
                PwQPolynomialFold::empty(FoldKind::Max, checked).add_piece(domain, fold.clone());
            let union = UnionPwQPolynomial::empty(ctx.params_space(0)).add_piece(piecewise.clone());
            let fold_union = UnionPwQPolynomialFold::empty(FoldKind::Max, ctx.params_space(0))
                .add_piece(piecewise_fold.clone());

            assert!(!nan.plain_is_equal(nan.clone()));
            assert!(!fold.plain_is_equal(fold.clone()));
            assert!(!piecewise.plain_is_equal(&piecewise.clone()));
            assert!(!piecewise_fold.plain_is_equal(&piecewise_fold.clone()));
            assert!(union.plain_is_equal(&union.clone()));
            assert!(fold_union.plain_is_equal(&fold_union.clone()));
            assert!(!union.plain_is_equal(
                &UnionPwQPolynomial::empty(ctx.params_space(0)).add_piece(piecewise)
            ));
            assert!(
                !fold_union.plain_is_equal(
                    &UnionPwQPolynomialFold::empty(FoldKind::Max, ctx.params_space(0))
                        .add_piece(piecewise_fold)
                )
            );

            let equal_left = QPolynomial::constant(LocalSpace::from(runtime.clone()), ctx.val(7));
            let equal_right = QPolynomial::constant(LocalSpace::from(runtime), ctx.val(7));
            assert!(equal_left.plain_is_equal(&equal_right));
        });
    }

    #[test]
    fn polynomial_eval_and_extract_edge_cases_match_c() {
        Context::with(|ctx| {
            let s1 = set_space(&ctx, 1);
            let s2 = set_space(&ctx, 2);
            let void_s2 = Point::void(s2);
            let qp = QPolynomial::var_on_domain(s1.clone(), crate::SetDim::Set, 0);
            assert!(qp.try_eval(&void_s2).is_err());

            let max_fold = QPolynomialFold::empty(FoldKind::Max, s1.clone()).add_piece(qp.clone());
            assert!(max_fold.try_eval(&void_s2).is_err());
            let list_fold =
                QPolynomialFold::empty(FoldKind::List, s1.clone()).add_piece(qp.clone());
            let pt_s1 = Point::new(s1, 1, ctx.int_vec([3]));
            assert!(list_fold.try_eval(&pt_s1).is_err());

            let pw = PwQPolynomial::from_qpolynomial(qp);
            let pw_fold = PwQPolynomialFold::from_pw_qpolynomial(FoldKind::Max, pw.clone());
            assert!(pw.try_eval(&void_s2).is_err());
            assert!(pw_fold.try_eval(&void_s2).is_err());

            let param_p = ctx.id("p");
            let param_q = ctx.id("q");
            let tuple_a = ctx.id("A");
            let single_param = ctx
                .set_space(1, 1)
                .set_dim_id(SetDim::Param, 0, param_p.clone())
                .set_tuple_id(tuple_a.clone());
            let p_var = QPolynomial::var_on_domain(single_param.clone(), crate::SetDim::Param, 0);
            let x_var = QPolynomial::var_on_domain(single_param, crate::SetDim::Set, 0);
            let pw_p = PwQPolynomial::from_qpolynomial(p_var + x_var);
            let pw_fold_p = PwQPolynomialFold::from_pw_qpolynomial(FoldKind::Max, pw_p.clone());
            let union_p = UnionPwQPolynomial::from_pw_qpolynomial(pw_p.clone());
            let union_fold_p = UnionPwQPolynomialFold::from_pw_qpolynomial_fold(pw_fold_p.clone());

            let two_params = ctx
                .set_space(2, 1)
                .set_dim_id(SetDim::Param, 0, param_q)
                .set_dim_id(SetDim::Param, 1, param_p)
                .set_tuple_id(tuple_a.clone());
            let pt_extra = Point::new(two_params, 1, ctx.int_vec([100, 4, 6]));
            assert_eq!(pw_p.eval(&pt_extra), ctx.val(10));
            assert_eq!(pw_fold_p.eval(&pt_extra), ctx.val(10));
            assert_eq!(union_p.eval(&pt_extra), ctx.val(10));
            assert_eq!(union_fold_p.eval(&pt_extra), ctx.val(10));

            let no_params = ctx.set_space(0, 1).set_tuple_id(tuple_a.clone());
            let pt_missing = Point::new(no_params, 1, ctx.int_vec([6]));
            assert!(pw_p.try_eval(&pt_missing).is_err());
            assert!(pw_fold_p.try_eval(&pt_missing).is_err());
            assert!(union_p.try_eval(&pt_missing).is_err());
            assert!(union_fold_p.try_eval(&pt_missing).is_err());

            let bad_arity = ctx
                .map_space(0, 1, 2)
                .into_space()
                .set_tuple_id(SpaceTuple::In, tuple_a.clone());
            assert!(
                union_p
                    .try_extract_pw_qpolynomial(bad_arity.clone())
                    .is_err()
            );
            assert!(
                union_fold_p
                    .try_extract_pw_qpolynomial_fold(bad_arity)
                    .is_err()
            );
            let named_range = ctx
                .map_space(0, 1, 1)
                .into_space()
                .set_tuple_id(SpaceTuple::In, tuple_a)
                .set_tuple_name(SpaceTuple::Out, "V");
            assert!(
                union_p
                    .extract_pw_qpolynomial(named_range.clone())
                    .is_empty()
            );
            assert!(
                union_fold_p
                    .extract_pw_qpolynomial_fold(named_range)
                    .is_empty()
            );
        });
    }

    #[test]
    fn polynomial_fold_covers_checks_semantic_integer_emptiness() {
        Context::with(|ctx| {
            let s1 = set_space(&ctx, 1);
            let parity_set = |offset: i64| {
                let ls =
                    LocalSpace::from(s1.as_space().clone()).add_division(2, ctx.int_vec([0, 1]));
                Set::from_basic_set(BasicSet::from_constraints(
                    ls.clone(),
                    vec![
                        Constraint::equality(ls.clone(), ctx.int_vec([offset, 1, -2])),
                        Constraint::inequality(ls.clone(), ctx.int_vec([0, 1, 0])),
                        Constraint::inequality(ls, ctx.int_vec([4, -1, 0])),
                    ],
                ))
            };
            let even = parity_set(0);
            let odd = parity_set(-1);
            let const_fold = |val: i64| {
                QPolynomialFold::from_qpolynomial(
                    FoldKind::Max,
                    QPolynomial::val_on_domain(s1.clone(), val),
                )
            };
            let combined = PwQPolynomialFold::from_piece(even.clone(), const_fold(1))
                .add_disjoint(PwQPolynomialFold::from_piece(odd, const_fold(10)));
            let sub_even = PwQPolynomialFold::from_piece(even, const_fold(1));
            assert!(combined.covers(&sub_even));
        });
    }
}

#[cfg(test)]
#[path = "../tests/support/polynomial_coalesce.rs"]
mod coalesce_tests;
