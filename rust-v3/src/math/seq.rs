//! Slice operations corresponding to `isl_seq.c`.
//!
//! Operations on mutable slices work in place, including when C permits the
//! destination to alias the first source.

use crate::int::Int;
use core::cmp::Ordering;

pub(crate) fn clr(dst: &mut [Int]) {
    for value in dst {
        *value = Int::zero();
    }
}

// The math seam includes primitives used by future equality/tableau code.
pub(crate) fn set(dst: &mut [Int], value: &Int) {
    for slot in dst {
        slot.clone_from(value);
    }
}

pub(crate) fn neg(dst: &mut [Int]) {
    for value in dst {
        value.neg_assign();
    }
}

pub(crate) fn cpy(dst: &mut [Int], src: &[Int]) {
    dst.clone_from_slice(src);
}

#[allow(dead_code)]
pub(crate) fn sub(dst: &mut [Int], src: &[Int]) {
    assert_eq!(dst.len(), src.len());
    for (dst, src) in dst.iter_mut().zip(src) {
        *dst -= src;
    }
}

pub(crate) fn addmul(dst: &mut [Int], factor: &Int, src: &[Int]) {
    assert_eq!(dst.len(), src.len());
    if factor.is_zero() {
        return;
    }
    for (dst, src) in dst.iter_mut().zip(src) {
        dst.addmul(factor, src);
    }
}

pub(crate) fn submul(dst: &mut [Int], factor: &Int, src: &[Int]) {
    assert_eq!(dst.len(), src.len());
    if factor.is_zero() {
        return;
    }
    for (dst, src) in dst.iter_mut().zip(src) {
        dst.submul(factor, src);
    }
}

pub(crate) fn scale(dst: &mut [Int], factor: &Int) {
    for value in dst {
        *value *= factor;
    }
}

pub(crate) fn scale_down(dst: &mut [Int], factor: &Int) {
    assert!(!factor.is_zero());
    for value in dst {
        value.div_exact_assign(factor);
    }
}

pub(crate) fn cdiv_q(dst: &mut [Int], divisor: &Int) {
    for value in dst {
        *value = value.div_ceil(divisor);
    }
}

pub(crate) fn fdiv_q(dst: &mut [Int], divisor: &Int) {
    for value in dst {
        *value = value.div_floor(divisor);
    }
}

#[allow(dead_code)]
pub(crate) fn fdiv_r(dst: &mut [Int], divisor: &Int) {
    for value in dst {
        *value = value.mod_floor(divisor);
    }
}

/// dst := a * dst + b * src
pub(crate) fn combine(dst: &mut [Int], a: &Int, src: &[Int], b: &Int) {
    assert_eq!(dst.len(), src.len());
    if *a == 1 {
        addmul(dst, b, src);
    } else if b.is_zero() {
        scale(dst, a);
    } else {
        for (dst, src) in dst.iter_mut().zip(src) {
            *dst = Int::sum_products(a, dst, b, src);
        }
    }
}

/// Eliminate `pos` from `dst` using the corresponding nonzero entry of `src`.
pub(crate) fn elim(dst: &mut [Int], src: &[Int], pos: usize, multiplier: Option<&mut Int>) {
    assert_eq!(dst.len(), src.len());
    if dst[pos].is_zero() {
        return;
    }
    assert!(!src[pos].is_zero());
    let gcd = src[pos].gcd(&dst[pos]);
    let mut b = dst[pos].div_exact(&gcd);
    if src[pos] > 0 {
        b.neg_assign();
    }
    let mut a = src[pos].div_exact(&gcd);
    if a < 0 {
        a.neg_assign();
    }
    combine(dst, &a, src, &b);
    if let Some(multiplier) = multiplier {
        *multiplier *= &a;
    }
}

#[allow(dead_code)]
pub(crate) fn abs_max(values: &[Int]) -> Int {
    let mut maximum = Int::zero();
    for value in values {
        if value.cmp_abs(&maximum).is_gt() {
            maximum = value.abs();
        }
    }
    maximum
}

/// GCD including one additional value (normally an initial denominator).
pub(crate) fn gcd_with(initial: &Int, values: &[Int]) -> Int {
    let mut result = initial.abs();
    for value in values {
        if result == 1 {
            break;
        }
        result = result.gcd(value);
    }
    result
}

pub(crate) fn gcd(values: &[Int]) -> Int {
    gcd_with(&Int::zero(), values)
}

pub(crate) fn lcm<'a>(values: impl IntoIterator<Item = &'a Int>) -> Int {
    let mut values = values.into_iter();
    let Some(first) = values.next() else {
        return Int::one();
    };
    // Match the C sequence primitive, including the singleton case.
    let mut result = first.clone();
    for value in values {
        result = result.lcm(value);
    }
    result
}

pub(crate) fn normalize(values: &mut [Int]) {
    let divisor = gcd(values);
    if divisor > 1 {
        scale_down(values, &divisor);
    }
}

pub(crate) fn inner_product(left: &[Int], right: &[Int]) -> Int {
    assert_eq!(left.len(), right.len());
    let mut product = Int::zero();
    for (a, b) in left.iter().zip(right) {
        if !a.is_zero() && !b.is_zero() {
            product.addmul(a, b);
        }
    }
    product
}

pub(crate) fn any_non_zero(values: &[Int]) -> bool {
    first_non_zero(values).is_some()
}

pub(crate) fn first_non_zero(values: &[Int]) -> Option<usize> {
    values.iter().position(|v| !v.is_zero())
}

#[allow(dead_code)]
pub(crate) fn last_non_zero(values: &[Int]) -> Option<usize> {
    values.iter().rposition(|v| !v.is_zero())
}

pub(crate) fn abs_min_non_zero(values: &[Int]) -> Option<usize> {
    let first = first_non_zero(values)?;
    let mut best = first;
    for index in first + 1..values.len() {
        if !values[index].is_zero() && values[index].cmp_abs(&values[best]).is_lt() {
            best = index;
        }
    }
    Some(best)
}

#[allow(dead_code)]
pub(crate) fn cmp(left: &[Int], right: &[Int]) -> Ordering {
    assert_eq!(left.len(), right.len());
    left.cmp(right)
}

/// Is the first sequence the elementwise negative of the second?
#[allow(dead_code)]
pub(crate) fn is_neg(left: &[Int], right: &[Int]) -> bool {
    assert_eq!(left.len(), right.len());
    left.iter()
        .zip(right)
        .all(|(a, b)| a.cmp_abs(b).is_eq() && (a.is_zero() || a != b))
}

/// Substitute an affine expression in place. Both rows have a denominator,
/// constant coefficient, then variable coefficients. `pos` indexes the
/// coefficients starting at the constant, as in C.
#[allow(dead_code)]
pub(crate) fn substitute(values: &mut [Int], pos: usize, replacement: &[Int]) {
    assert!(replacement.len() >= 2 && replacement.len() <= values.len());
    let (denominator, coefficients) = values.split_first_mut().expect("affine denominator");
    let coefficient = core::mem::replace(&mut coefficients[pos], Int::zero());
    let (replacement_denominator, replacement_coefficients) = replacement.split_first().unwrap();
    let (prefix, suffix) = coefficients.split_at_mut(replacement_coefficients.len());
    combine(
        prefix,
        replacement_denominator,
        replacement_coefficients,
        &coefficient,
    );
    scale(suffix, replacement_denominator);
    *denominator *= replacement_denominator;
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fmt::Write;

    fn ints(values: &[i64]) -> Vec<Int> {
        values.iter().copied().map(Int::from_i64).collect()
    }

    fn render(result: &mut String, name: &str, values: &[Int]) {
        write!(result, "{name}|").unwrap();
        for (i, value) in values.iter().enumerate() {
            if i != 0 {
                result.push(',');
            }
            write!(result, "{value}").unwrap();
        }
        result.push('\n');
    }

    #[test]
    fn sequence_primitives_match_c_fixture() {
        let a = ints(&[-12, 0, 18, -6]);
        let b = ints(&[3, -2, 3, 0]);
        let mut dst = vec![Int::zero(); a.len()];
        let two = Int::from_i64(2);
        let six = Int::from_i64(6);
        let negative_five = Int::from_i64(-5);
        let mut result = String::new();

        set(&mut dst, &two);
        render(&mut result, "set", &dst);
        clr(&mut dst);
        render(&mut result, "clr", &dst);
        cpy(&mut dst, &a);
        neg(&mut dst);
        render(&mut result, "neg", &dst);
        assert!(is_neg(&a, &dst));
        cpy(&mut dst, &a);
        sub(&mut dst, &b);
        render(&mut result, "sub", &dst);
        cpy(&mut dst, &a);
        addmul(&mut dst, &two, &b);
        render(&mut result, "addmul", &dst);
        cpy(&mut dst, &a);
        submul(&mut dst, &two, &b);
        render(&mut result, "submul", &dst);
        cpy(&mut dst, &a);
        scale(&mut dst, &two);
        render(&mut result, "scale", &dst);
        cpy(&mut dst, &a);
        scale_down(&mut dst, &six);
        render(&mut result, "scale_down", &dst);
        cpy(&mut dst, &a);
        cdiv_q(&mut dst, &negative_five);
        render(&mut result, "ceil", &dst);
        cpy(&mut dst, &a);
        fdiv_q(&mut dst, &negative_five);
        render(&mut result, "floor", &dst);
        cpy(&mut dst, &a);
        fdiv_r(&mut dst, &negative_five);
        render(&mut result, "remainder", &dst);
        cpy(&mut dst, &a);
        combine(&mut dst, &Int::from_i64(-3), &b, &two);
        render(&mut result, "combine", &dst);
        cpy(&mut dst, &a);
        let mut factor = Int::from_i64(3);
        elim(&mut dst, &b, 0, Some(&mut factor));
        render(&mut result, "elim", &dst);
        render(&mut result, "factor", &[factor]);
        cpy(&mut dst, &a);
        normalize(&mut dst);
        render(&mut result, "normalize", &dst);
        render(&mut result, "gcd", &[gcd(&a)]);
        render(&mut result, "lcm", &[lcm(&ints(&[6, -9, 15]))]);
        render(&mut result, "max", &[abs_max(&a)]);
        render(&mut result, "product", &[inner_product(&a, &b)]);
        writeln!(
            result,
            "positions|{},{},{},{}",
            first_non_zero(&a).unwrap(),
            last_non_zero(&a).unwrap(),
            abs_min_non_zero(&a).unwrap(),
            u8::from(any_non_zero(&a))
        )
        .unwrap();
        writeln!(result, "cmp|{}", if cmp(&a, &b).is_lt() { -1 } else { 0 }).unwrap();
        let mut affine = ints(&[3, 5, 2, -4, 7]);
        substitute(&mut affine, 2, &ints(&[2, 6, 1]));
        render(&mut result, "substitute", &affine);
        assert_eq!(result, include_str!("../../tests/fixtures/seq_core.txt"));
    }

    #[test]
    fn empty_zero_and_large_sequences_preserve_exact_arithmetic() {
        let zero = ints(&[0, 0]);
        assert_eq!(gcd(&[]), Int::zero());
        assert_eq!(lcm(&[]), Int::one());
        assert_eq!(lcm(&ints(&[-7])), Int::from_i64(-7));
        assert_eq!(abs_max(&zero), Int::zero());
        assert_eq!(first_non_zero(&zero), None);
        assert_eq!(last_non_zero(&[]), None);
        assert_eq!(abs_min_non_zero(&zero), None);
        assert!(is_neg(&zero, &zero));
        assert!(cmp(&[], &[]).is_eq());
        assert_eq!(inner_product(&[], &[]), Int::zero());
        let big = Int::one().shl_u32(180);
        let mut row = vec![big.clone(), big.clone()];
        let other = vec![big.clone(), Int::zero()];
        addmul(&mut row, &big, &other);
        submul(&mut row, &big, &other);
        assert_eq!(row, vec![big.clone(), big]);
    }

    #[test]
    fn combine_keeps_cancelling_inline_products_allocation_free() {
        let mut row = [Int::from(i64::MAX)];
        let factor = Int::from(i64::MAX - 1);
        let other = [factor.clone()];
        let negative = Int::from(-i64::MAX);

        crate::int::reset_int_heap_allocations();
        combine(&mut row, &factor, &other, &negative);
        assert_eq!(row, [Int::zero()]);
        assert_eq!(crate::int::int_heap_allocations(), 0);
    }
}
