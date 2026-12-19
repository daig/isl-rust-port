// Copyright 2006-2007 Universiteit Leiden
// Copyright 2008-2009 Katholieke Universiteit Leuven
// MIT-licensed algorithm from basis_reduction_tab.c and basis_reduction_templ.c.

use super::{
    Tick, seq,
    tab::{Tab, TabLpResult, TabSnap},
};
use crate::int::Int;
use crate::{IslError, IslResult};

#[derive(Clone)]
struct GbrRat {
    num: Int,
    den: Int,
}

impl GbrRat {
    fn zero() -> Self {
        Self::from_u32(0)
    }

    fn from_u32(value: u32) -> Self {
        Self {
            num: Int::from(value),
            den: Int::one(),
        }
    }

    fn from_neg_num_den(neg_num: &Int, den: &Int) -> Self {
        let gcd = neg_num.gcd(den);
        let mut num = -neg_num.div_exact(&gcd);
        let mut den = den.div_exact(&gcd);
        if den < 0 {
            num = -num;
            den = -den;
        }
        Self { num, den }
    }

    fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    fn mul(&self, other: &Self) -> Self {
        Self::from_neg_num_den(&(-(&self.num * &other.num)), &(&self.den * &other.den))
    }

    fn lt(&self, other: &Self) -> bool {
        &self.num * &other.den < &other.num * &self.den
    }

    fn floor(&self) -> Int {
        self.num.div_floor(&self.den)
    }

    fn ceil(&self) -> Int {
        self.num.div_ceil(&self.den)
    }
}

struct TabLp {
    tab: Tab,
    stack: Vec<TabSnap>,
    con_offset: usize,
}

fn difference(row: &[Int]) -> Vec<Int> {
    std::iter::once(Int::zero())
        .chain(row.iter().cloned())
        .chain(row.iter().map(core::ops::Neg::neg))
        .collect()
}

impl TabLp {
    fn new(tab: &Tab) -> Self {
        let mut product = tab.product(tab);
        product.extend_cons(3 * tab.var.len() + 1);
        Self {
            con_offset: product.con.len(),
            stack: Vec::new(),
            tab: product,
        }
    }

    fn solve_lp(&mut self, obj: &[Int], tick: &mut Tick<'_>) -> IslResult<(GbrRat, bool)> {
        tick()?;
        let TabLpResult::Optimal {
            numerator,
            denominator,
        } = self.tab.min(
            &difference(obj),
            &Int::one(),
            !self.stack.is_empty(),
            true,
            tick,
        )?
        else {
            return Err(IslError::Internal("expected bounded GBR objective".into()));
        };
        let dim = obj.len();
        let fixed = if numerator.cmp_abs(&(&denominator * &Int::from(2))).is_lt() {
            let sample = self.tab.get_sample_value();
            let low = seq::inner_product(obj, &sample[1..=dim]).div_ceil(&sample[0]);
            let high = seq::inner_product(obj, &sample[1 + dim..]).div_floor(&sample[0]);
            low >= high
        } else {
            false
        };
        Ok((GbrRat::from_neg_num_den(&numerator, &denominator), fixed))
    }

    fn cut_lp_to_hyperplane(&mut self, row: &[Int], tick: &mut Tick<'_>) -> IslResult<bool> {
        let dim = row.len();
        let mut eq = vec![Int::zero(); 1 + 2 * dim];
        eq[1..=dim].clone_from_slice(row);
        let TabLpResult::Optimal { numerator, .. } =
            self.tab.min(&eq, &Int::one(), false, false, tick)?
        else {
            return Err(IslError::Internal("expected bounded GBR cut".into()));
        };
        eq[0] = -numerator;
        self.tab.tab_add_eq(&eq, tick)?;
        seq::clr(&mut eq[1..=dim]);
        eq[1 + dim..].clone_from_slice(row);
        self.tab.tab_add_eq(&eq, tick)?;
        self.con_offset += 2;
        Ok(self.tab.empty)
    }

    fn add_lp_row(&mut self, row: &[Int], tick: &mut Tick<'_>) -> IslResult<usize> {
        let index = self.stack.len();
        let snap = self.tab.snap();
        self.tab.add_valid_eq(&difference(row), tick)?;
        self.stack.push(snap);
        Ok(index)
    }

    fn get_alpha(&self, row: usize) -> GbrRat {
        let dual = self.tab.dual.as_ref().expect("GBR dual");
        GbrRat::from_neg_num_den(&dual[1 + row], &dual[0])
    }

    fn save_alpha(&self, row: usize, alpha: &mut [GbrRat]) {
        let first = self.con_offset + row - alpha.len();
        for (i, value) in alpha.iter_mut().enumerate() {
            *value = self.get_alpha(first + i);
        }
    }

    fn del_lp_row(&mut self, tick: &mut Tick<'_>) -> IslResult<()> {
        self.tab
            .rollback(self.stack.pop().expect("GBR equality snapshot"), tick)
    }
}

pub(crate) fn compute_reduced_basis(
    tab: &mut Tab,
    gbr_only_first: bool,
    tick: &mut Tick<'_>,
) -> IslResult<()> {
    let n_bounded = tab.var.len() - tab.n_unbounded;
    if tab.empty || tab.basis.is_none() || n_bounded <= tab.n_zero + 1 {
        return Ok(());
    }

    let mut lp = TabLp::new(tab);
    let basis = tab.basis.as_mut().expect("GBR basis");
    let mut widths = vec![GbrRat::zero(); n_bounded];
    let mut alpha_buffer = [widths.clone(), widths.clone()];
    let mut saved_buffer = 0;
    let mut saved = None;
    let mut i = tab.n_zero;
    let one = GbrRat::from_u32(1);
    let two = GbrRat::from_u32(2);
    let three = GbrRat::from_u32(3);
    let four = GbrRat::from_u32(4);

    (widths[i], _) = lp.solve_lp(&basis.row(1 + i)[1..], tick)?;
    if widths[i].lt(&one) {
        if !widths[i].is_zero() {
            if lp.cut_lp_to_hyperplane(&basis.row(1 + i)[1..], tick)? {
                return Ok(());
            }
            widths[i] = GbrRat::zero();
        }
        tab.n_zero += 1;
    }

    while i < n_bounded - 1 {
        tick()?;
        let row = lp.stack.len();
        let (mut width, mut fixed, alpha) = if i + 1 == tab.n_zero {
            let (width, fixed) = lp.solve_lp(&basis.row(2 + i)[1..], tick)?;
            (width, fixed, GbrRat::zero())
        } else if let Some((width, fixed)) = saved.take() {
            (width, fixed, alpha_buffer[saved_buffer][i].clone())
        } else {
            lp.add_lp_row(&basis.row(1 + i)[1..], tick)?;
            let (width, fixed) = lp.solve_lp(&basis.row(2 + i)[1..], tick)?;
            let alpha = lp.get_alpha(lp.con_offset + row);
            lp.save_alpha(row, &mut alpha_buffer[saved_buffer][..i]);
            lp.del_lp_row(tick)?;
            (width, fixed, alpha)
        };
        widths[i + 1] = width.clone();
        let mu = [alpha.floor(), alpha.ceil()];
        let chosen = if mu[0] == mu[1] {
            0
        } else {
            let mut candidates = [(GbrRat::zero(), false), (GbrRat::zero(), false)];
            for j in 0..2 {
                let mut objective = basis.row(2 + i)[1..].to_vec();
                seq::addmul(&mut objective, &mu[j], &basis.row(1 + i)[1..]);
                candidates[j] = lp.solve_lp(&objective, tick)?;
                lp.save_alpha(row, &mut alpha_buffer[j][..i]);
            }
            let j = usize::from(!candidates[0].0.lt(&candidates[1].0));
            (width, fixed) = candidates[j].clone();
            saved_buffer = j;
            j
        };
        let previous = basis.row(1 + i)[1..].to_vec();
        seq::addmul(&mut basis.row_mut(2 + i)[1..], &mu[chosen], &previous);

        if i + 1 == tab.n_zero && fixed {
            if !widths[i + 1].is_zero() {
                if lp.cut_lp_to_hyperplane(&basis.row(2 + i)[1..], tick)? {
                    return Ok(());
                }
                widths[i + 1] = GbrRat::zero();
            }
            tab.n_zero += 1;
        }

        if four.mul(&width).lt(&three.mul(&widths[i])) {
            basis.swap_rows(1 + i, 2 + i);
            if i > tab.n_zero {
                saved = Some((width, fixed));
                lp.del_lp_row(tick)?;
                i -= 1;
            } else {
                widths[tab.n_zero] = width;
                if gbr_only_first && widths[tab.n_zero].lt(&two) {
                    break;
                }
                if fixed {
                    if !widths[tab.n_zero].is_zero() {
                        if lp.cut_lp_to_hyperplane(&basis.row(1 + tab.n_zero)[1..], tick)? {
                            return Ok(());
                        }
                        widths[tab.n_zero] = GbrRat::zero();
                    }
                    tab.n_zero += 1;
                }
            }
        } else {
            lp.add_lp_row(&basis.row(1 + i)[1..], tick)?;
            i += 1;
        }
    }
    Ok(())
}
