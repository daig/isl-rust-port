/*
 * Copyright 2010 INRIA Saclay
 *
 * Use of this software is governed by the MIT license.
 * Based on isl_farkas.c by Sven Verdoolaege.
 */

//! Farkas duality for valid affine inequalities and their solution sets.

use super::{BasicMapFlags as F, BasicRelationData as Data, BasicSet, RelationCore, Set, algebra};
use crate::int::Int;
use crate::math::morph::{Factorizer, factorize_basic_set};

use crate::math::{Tick, equalities, simplify};
use crate::storage::{DenseRows, RowLayout};
use crate::{LimitResult, Space, SpaceDim, SpaceTuple, UnionSet};

#[derive(Clone, Copy)]
enum Dual {
    Coefficients,
    Solutions,
}

fn rename_dims(
    mut space: Space,
    dim: SpaceDim,
    rename: impl Fn(&str) -> Option<String>,
    tick: &mut Tick<'_>,
) -> LimitResult<Space> {
    for i in 0..space.dim(dim).expect("dimension category") {
        tick()?;
        if let Some(name) = space.dim_name(dim, i).and_then(&rename) {
            space = space.set_dim_name(dim, i, name);
        }
    }
    Ok(space)
}

fn space_coefficients(space: &Space, tick: &mut Tick<'_>) -> LimitResult<Space> {
    assert!(space.is_proper_set(), "not a proper set space");
    let n_param = space.n_param();
    let mut domain = space.ctx().set_space(0, 1 + n_param).into_space();
    domain = domain.set_dim_name(SpaceDim::Set, 0, "c_cst");
    for i in 0..n_param {
        tick()?;
        if let Some(name) = space.dim_name(SpaceDim::Param, i) {
            domain = domain.set_dim_name(SpaceDim::Set, i + 1, format!("c_{name}"));
        }
    }
    let range = space.clone().drop_dims(SpaceDim::Param, 0, n_param);
    let range = rename_dims(range, SpaceDim::Set, |name| Some(format!("c_{name}")), tick)?;
    Ok(domain
        .into_domain_map_raw()
        .join_raw(&range.into_range_map_raw())
        .wrap()
        .set_tuple_name(SpaceTuple::Set, "coefficients"))
}

fn space_solutions(space: &Space, tick: &mut Tick<'_>) -> LimitResult<Space> {
    assert!(
        space.is_proper_set() && space.is_wrapping(),
        "expected a wrapped coefficient space"
    );
    let map = space.clone().unwrap();
    let inputs = map.dim(SpaceDim::In).expect("wrapped input dimensions");
    assert!(inputs != 0, "coefficient space has no constant dimension");
    let mut map = map.drop_dims(SpaceDim::In, 0, 1);
    for dim in [SpaceDim::In, SpaceDim::Out] {
        map = rename_dims(
            map,
            dim,
            |name| name.strip_prefix("c_").map(str::to_owned),
            tick,
        )?;
    }
    Ok(map
        .move_dims(SpaceDim::Param, 0, SpaceDim::In, 0, inputs - 1)
        .range_raw())
}

fn rational_data(dim: usize, locals: usize, tick: &mut Tick<'_>) -> LimitResult<Data> {
    let layout = RowLayout::for_set(0, dim, locals);
    let mut divs = DenseRows::empty(layout.constraint_width() + 1);
    for _ in 0..locals {
        tick()?;
        divs.push_zero_row();
    }
    let data = Data::new(layout, divs);
    data.set_flags(F::RATIONAL);
    data.clear_flags(F::FINAL);
    Ok(data)
}

fn farkas(data: &Data, dual: Dual, tick: &mut Tick<'_>) -> LimitResult<Data> {
    let total = data.layout().variable_width();
    let output = match dual {
        Dual::Coefficients => total + 1,
        Dual::Solutions => total - 1,
    };
    if simplify::plain_is_empty(data) {
        return rational_data(output, 0, tick);
    }
    let n_eq = data.eq.rows();
    let n_ineq = data.ineq.rows();
    let mut result = rational_data(output, n_eq + n_ineq, tick)?;
    let first_multiplier = 1 + output;

    // The coefficient for the original constant is free in coefficient
    // space. In solution space it is fixed to 1 in the homogeneous system.
    for i in 0..total {
        tick()?;
        let mut row = vec![Int::zero(); result.eq.columns()];
        row[first_multiplier - total + i] = Int::from(-1);
        for (matrix, first) in [
            (&data.eq, first_multiplier),
            (&data.ineq, first_multiplier + n_eq),
        ] {
            for j in 0..matrix.rows() {
                tick()?;
                row[first + j] = matrix.row(j)[i + 1].clone();
            }
        }
        result.eq.prepend_row(row);
    }
    for i in 0..n_ineq {
        tick()?;
        let mut row = vec![Int::zero(); result.ineq.columns()];
        row[first_multiplier + n_eq + i] = Int::one();
        result.ineq.push(row);
    }
    if matches!(dual, Dual::Coefficients) {
        let mut row = vec![Int::zero(); result.ineq.columns()];
        row[1] = Int::one();
        for (matrix, first) in [
            (&data.eq, first_multiplier),
            (&data.ineq, first_multiplier + n_eq),
        ] {
            for j in 0..matrix.rows() {
                tick()?;
                row[first + j] = -&matrix.row(j)[0];
            }
        }
        result.ineq.push(row);
    }
    simplify::remove_divs(&mut result, tick)?;
    simplify::simplify(&mut result, tick)?;
    simplify::finalize(&mut result, tick)?;
    Ok(result)
}

struct Factor {
    columns: std::ops::Range<usize>,
    data: Data,
    vertices: Vec<usize>,
}

fn construct_product(factors: &[Factor], dim: usize, tick: &mut Tick<'_>) -> LimitResult<Data> {
    let mut product = rational_data(dim + 1, 0, tick)?;
    if factors.iter().any(|factor| factor.vertices.is_empty()) {
        return Ok(product);
    }
    for factor in factors {
        for (src, dst, equality) in [
            (&factor.data.eq, &mut product.eq, true),
            (&factor.data.ineq, &mut product.ineq, false),
        ] {
            for i in 0..src.rows() {
                tick()?;
                let src = src.row(i);
                if equality || src[1].is_zero() {
                    let mut row = vec![Int::zero(); dst.columns()];
                    row[factor.columns.clone()].clone_from_slice(&src[2..]);
                    dst.push(row);
                }
            }
        }
    }

    // Each vertex of the product uses one vertex from every factor.
    let mut positions = vec![0; factors.len()];
    loop {
        let mut denominator = Int::one();
        for (factor, &position) in factors.iter().zip(&positions) {
            tick()?;
            denominator = denominator.lcm(&factor.data.ineq.row(factor.vertices[position])[1]);
        }
        let mut row = vec![Int::zero(); product.ineq.columns()];
        row[1] = denominator.clone();
        for (factor, &position) in factors.iter().zip(&positions) {
            tick()?;
            let source = factor.data.ineq.row(factor.vertices[position]);
            let scale = denominator.div_exact(&source[1]);
            for (dst, coefficient) in row[factor.columns.clone()].iter_mut().zip(&source[2..]) {
                *dst = coefficient * &scale;
            }
        }
        product.ineq.push(row);

        let mut advanced = false;
        for (position, factor) in positions.iter_mut().zip(factors).rev() {
            *position += 1;
            if *position < factor.vertices.len() {
                advanced = true;
                break;
            }
            *position = 0;
        }
        if !advanced {
            return Ok(product);
        }
    }
}

fn coefficients_morphed_product(
    factorizer: &Factorizer,
    dim: usize,
    tick: &mut Tick<'_>,
) -> LimitResult<Data> {
    let mut factors = Vec::with_capacity(factorizer.groups.len());
    let mut first = 2;
    factorizer.every_factor_basic_set(
        |part, tick| {
            let width = part.data().layout().outputs;
            let data = farkas(part.data(), Dual::Coefficients, tick)?;
            let mut vertices = Vec::new();
            for i in 0..data.ineq.rows() {
                tick()?;
                if !data.ineq.row(i)[1].is_zero() {
                    vertices.push(i);
                }
            }
            let end = first + width;
            factors.push(Factor {
                columns: first..end,
                data,
                vertices,
            });
            first = end;
            Ok(true)
        },
        tick,
    )?;

    let mut product = construct_product(&factors, dim, tick)?;
    let inverse = &factorizer.morph.inv;
    let mut scaled_identity = true;
    for i in 0..inverse.rows() {
        tick()?;
        let row = inverse.row(i);
        scaled_identity &=
            row[i] == inverse.row(0)[0] && row[..i].iter().chain(&row[i + 1..]).all(Int::is_zero);
    }
    if !scaled_identity {
        // In the dual coordinates, the inverse primal basis acts by transpose.
        let transform = inverse
            .transpose(&mut *tick)?
            .linear_to_affine(&mut *tick)?;
        equalities::basic_set_preimage_mat(&mut product, &transform, tick)?;
    }
    Ok(product)
}

fn dual_space(space: &Space, dual: Dual, tick: &mut Tick<'_>) -> LimitResult<Space> {
    match dual {
        Dual::Coefficients => space_coefficients(space, tick),
        Dual::Solutions => space_solutions(space, tick),
    }
}

fn check_divs(data: &Data) {
    assert!(
        data.div.rows() == 0,
        "input set not allowed to have local variables"
    );
}

fn basic_dual(
    set: BasicSet,
    space: Space,
    dual: Dual,
    tick: &mut Tick<'_>,
) -> LimitResult<BasicSet> {
    tick()?;
    let mut data = match dual {
        Dual::Solutions => farkas(set.core.data(), dual, tick)?,
        Dual::Coefficients => {
            let n_param = set.space().n_param();
            let set = set.move_dims((crate::SetDim::Set, 0), (crate::SetDim::Param, 0), n_param);
            match factorize_basic_set(&set.core, tick)? {
                Some(factorizer) if factorizer.groups.len() > 1 => {
                    coefficients_morphed_product(&factorizer, set.space().total_dim(), tick)?
                }
                _ => farkas(set.core.data(), dual, tick)?,
            }
        }
    };
    simplify::finalize(&mut data, tick)?;
    data.update_layout(RowLayout::for_set(
        space.n_param(),
        space.total_dim() - space.n_param(),
        0,
    ));
    Ok(BasicSet::from_core(RelationCore::from_data(space, data)))
}

fn set_dual(set: &Set, dual: Dual) -> LimitResult<BasicSet> {
    let tick = &mut || set.ctx().check_tick();
    tick()?;
    for part in &set.core.disjuncts {
        tick()?;
        check_divs(part.data());
    }
    let space = dual_space(set.space(), dual, tick)?;
    let mut parts = set.basic_sets();
    let Some(first) = parts.next() else {
        let mut data = rational_data(space.total_dim(), 0, tick)?;
        let n_param = space.n_param();
        data.update_layout(RowLayout::for_set(n_param, space.total_dim() - n_param, 0));
        simplify::mark_final(&data);
        return Ok(BasicSet::from_core(RelationCore::from_data(space, data)));
    };
    let mut result = basic_dual(first, space.clone(), dual, tick)?.into_core();
    for part in parts {
        let part = basic_dual(part, space.clone(), dual, tick)?.into_core();
        result = algebra::intersect(result, part, None, tick)?;
    }
    Ok(BasicSet::from_core(result))
}

macro_rules! dual_methods {
    ($result:ty, $apply:ident $(, $borrow:tt)?) => {



        /// Compute the rational cone of coefficients of valid affine inequalities.
        ///
        /// # Errors
        ///
        /// Returns an error if the context is aborted or its operation quota is exceeded.
#[track_caller]
        pub fn coefficients(self) -> LimitResult<$result> {
            $apply($($borrow)?self, Dual::Coefficients)
        }

        /// Find the rational solutions to all inequalities in the coefficient set.
        ///
        /// # Errors
        ///
        /// Returns an error if the context is aborted or its operation quota is exceeded.
#[track_caller]
        pub fn solutions(self) -> LimitResult<$result> {
            $apply($($borrow)?self, Dual::Solutions)
        }
    };
}

fn single_dual(set: BasicSet, dual: Dual) -> LimitResult<BasicSet> {
    let ctx = set.ctx().clone();
    let tick = &mut || ctx.check_tick();
    tick()?;
    check_divs(set.core.data());
    let space = dual_space(set.space(), dual, tick)?;
    basic_dual(set, space, dual, tick)
}

fn union_dual(set: &UnionSet, dual: Dual) -> LimitResult<UnionSet> {
    set.ctx().check_tick()?;
    let mut members = set.entries();
    let mut result = match dual {
        Dual::Coefficients => UnionSet::empty(set.ctx().params_space(0)),
        Dual::Solutions => {
            let Some(first) = members.next() else {
                return Ok(UnionSet::empty(set.parameter_space().clone()));
            };
            UnionSet::from_basic_set(first.solutions()?)
        }
    };
    for member in members {
        let basic = set_dual(&member, dual)?;
        result = result.union(UnionSet::from_basic_set(basic))?;
    }
    Ok(result)
}

impl BasicSet {
    dual_methods!(BasicSet, single_dual);
}

impl Set {
    dual_methods!(BasicSet, set_dual, &);
}

impl UnionSet {
    dual_methods!(UnionSet, union_dual, &);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Constraint, Context, LocalSpace, MapSpace, SetSpace};

    #[test]
    fn coefficients_and_solutions_preserve_parametric_nested_space() {
        let ctx = Context::new();
        let space = ctx
            .map_space(1, 1, 1)
            .into_space()
            .set_dim_name(SpaceDim::Param, 0, "p")
            .set_dim_name(SpaceDim::In, 0, "x")
            .set_dim_name(SpaceDim::Out, 0, "y")
            .set_tuple_name(SpaceTuple::In, "A")
            .set_tuple_name(SpaceTuple::Out, "B")
            .wrap()
            .set_tuple_name(SpaceTuple::Set, "S");
        let local = LocalSpace::from(space.clone());
        let set = BasicSet::from_constraints(
            local.clone(),
            vec![
                Constraint::equality(local.clone(), ctx.int_vec([0, -1, 1, 0])),
                Constraint::inequality(local.clone(), ctx.int_vec([-1, 0, 0, 2])),
                Constraint::inequality(local, ctx.int_vec([9, 0, 0, -2])),
            ],
        )
        .set_rational(true);
        let coefficients = set.clone().coefficients();
        assert!(coefficients.clone().unwrap().is_rational());
        assert_eq!(
            coefficients
                .clone()
                .unwrap()
                .space()
                .tuple_name(SpaceTuple::Set),
            Some("coefficients")
        );
        let coefficient_map = coefficients.clone().unwrap().space().clone().unwrap();
        assert_eq!(coefficient_map.dim_name(SpaceDim::In, 0), Some("c_cst"));
        assert_eq!(coefficient_map.dim_name(SpaceDim::In, 1), Some("c_p"));
        assert_eq!(coefficient_map.dim_name(SpaceDim::Out, 0), Some("c_x"));
        assert_eq!(coefficient_map.dim_name(SpaceDim::Out, 1), Some("c_y"));
        assert!(coefficient_map.range_is_wrapping());
        assert_eq!(coefficient_map.tuple_name(SpaceTuple::Out), Some("S"));

        let solutions = coefficients.unwrap().solutions();
        assert!(solutions.clone().unwrap().space().has_equal_ids(&space));
        assert!(solutions.clone().unwrap().is_rational());
        assert!(solutions.unwrap().is_equal(&set).unwrap());
    }

    #[test]
    fn duals_validate_spaces_and_reject_locals() {
        let ctx = Context::new();
        let params = BasicSet::universe(SetSpace::try_from_space(ctx.params_space(1)).unwrap());
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| params.coefficients()))
                .is_err()
        );
        let unwrapped = BasicSet::universe(SetSpace::anonymous(&ctx, 0, 1));
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| unwrapped.solutions()))
                .is_err()
        );
        let no_constant = BasicSet::universe(MapSpace::anonymous(&ctx, 0, 0, 1).wrap());
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| no_constant.solutions()))
                .is_err()
        );

        let wrapped = MapSpace::anonymous(&ctx, 0, 1, 1).wrap();
        let local = LocalSpace::from(wrapped.clone().into_space()).add_unknown();
        let divided = BasicSet::from_local_space(local);
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| divided
                .clone()
                .coefficients()))
            .is_err()
        );
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| divided.clone().solutions()))
                .is_err()
        );
        let parts = Set::from_basic_set(BasicSet::universe(wrapped.clone())).add_basic_set(divided);
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| parts
                .clone()
                .coefficients()))
            .is_err()
        );
        assert!(
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| parts.solutions())).is_err()
        );
        assert!(Set::empty(wrapped).solutions().unwrap().plain_is_universe());
        let space = ctx.params_space(1).set_dim_name(SpaceDim::Param, 0, "p");
        let empty = UnionSet::empty(space.clone());
        assert_eq!(
            empty
                .clone()
                .coefficients()
                .unwrap()
                .parameter_space()
                .n_param(),
            0
        );
        assert!(
            empty
                .solutions()
                .unwrap()
                .parameter_space()
                .has_equal_ids(&space)
        );

        let coeff_a = ctx
            .map_space(0, 1, 1)
            .into_space()
            .set_dim_name(SpaceDim::In, 0, "c_cst")
            .set_tuple_name(SpaceTuple::Out, "A")
            .wrap()
            .set_tuple_name(SpaceTuple::Set, "coefficients");
        let coeff_b = ctx
            .map_space(0, 2, 1)
            .into_space()
            .set_dim_name(SpaceDim::In, 0, "c_cst")
            .set_dim_name(SpaceDim::In, 1, "c_q")
            .set_tuple_name(SpaceTuple::Out, "B")
            .wrap()
            .set_tuple_name(SpaceTuple::Set, "coefficients");
        let set_a = Set::from_basic_set(
            BasicSet::from_constraints(
                LocalSpace::from(coeff_a.clone()),
                vec![Constraint::inequality(
                    LocalSpace::from(coeff_a),
                    ctx.int_vec([0, 1, 0]),
                )],
            )
            .set_rational(true),
        );
        let set_b = Set::from_basic_set(
            BasicSet::universe(SetSpace::try_from_space(coeff_b).unwrap()).set_rational(true),
        );
        let forward = UnionSet::from_set(set_a.clone())
            .add_set(set_b.clone())
            .solutions();
        let reverse = UnionSet::from_set(set_b).add_set(set_a).solutions();
        assert_eq!(forward.clone().unwrap().parameter_space().n_param(), 1);
        assert!(forward.unwrap().plain_is_equal(&reverse.unwrap()));
    }

    #[test]
    fn coefficients_honor_quota_and_active_cancellation() {
        let ctx = Context::new();
        let other = Context::new();
        let set = BasicSet::universe(SetSpace::anonymous(&ctx, 0, 4));
        assert!(matches!(
            ctx.with_max_operations(6, |_| set.clone().coefficients()),
            Err(crate::LimitError::QuotaExceeded { .. })
        ));
        ctx.cancel_token().cancel();
        assert_eq!(
            set.clone().coefficients().unwrap_err(),
            crate::LimitError::Aborted
        );
        let unaffected = BasicSet::universe(SetSpace::anonymous(&other, 0, 4)).coefficients();
        assert!(other.same_context(unaffected.unwrap().ctx()));
        ctx.resume();
        assert!(set.coefficients().is_ok());
    }
}
