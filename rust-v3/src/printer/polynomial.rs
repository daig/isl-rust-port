use super::{OutputFormat, Printer, objects::printable};
use crate::int::Int;
use crate::{
    FoldKind, IslResult, LocalSpace, PwQPolynomial, PwQPolynomialFold, QPolynomial,
    QPolynomialFold, Set, Space, Term, UnionPwQPolynomial, UnionPwQPolynomialFold, Val,
};

printable!(Term, try_print_term, print_term, write_term);
printable!(
    QPolynomial,
    try_print_qpolynomial,
    print_qpolynomial,
    write_qpolynomial
);
printable!(
    QPolynomialFold,
    try_print_qpolynomial_fold,
    print_qpolynomial_fold,
    write_qpolynomial_fold
);
printable!(
    PwQPolynomial,
    try_print_pw_qpolynomial,
    print_pw_qpolynomial,
    write_pw_qpolynomial
);
printable!(
    PwQPolynomialFold,
    try_print_pw_qpolynomial_fold,
    print_pw_qpolynomial_fold,
    write_pw_qpolynomial_fold
);
printable!(
    UnionPwQPolynomial,
    try_print_union_pw_qpolynomial,
    print_union_pw_qpolynomial,
    write_union_pw_qpolynomial
);
printable!(
    UnionPwQPolynomialFold,
    try_print_union_pw_qpolynomial_fold,
    print_union_pw_qpolynomial_fold,
    write_union_pw_qpolynomial_fold
);

fn denominator(poly: &QPolynomial) -> IslResult<Int> {
    poly.ctx().check_tick()?;
    if let Some(value) = poly.constant_value() {
        return Ok(value
            .finite_parts()
            .map_or_else(Int::zero, |(_, den)| den.clone()));
    }
    (0..poly.coefficient_count()).try_fold(Int::one(), |lc, pos| {
        Ok(lc.lcm(&denominator(&poly.coefficient(pos))?))
    })
}

impl<S: crate::printer::sealed::Sink> Printer<S> {
    // isl has no standalone term printer. Use its polynomial syntax for a monomial.
    fn write_term(&mut self, term: &Term) -> IslResult<()> {
        let coefficient = term.coefficient();
        let space = term.local_space().space();
        match self.state.format {
            OutputFormat::Isl => {
                self.parameters(space, false)?;
                self.text("{ ")?;
                self.polynomial_domain(space)?;
                self.term_product(term, &coefficient)?;
                self.text(" }")
            }
            OutputFormat::C => {
                let (num, den) = coefficient.finite_parts().expect("finite term coefficient");
                if den == &1 {
                    return self.term_product(term, &coefficient);
                }
                self.text("(")?;
                let numerator = Val::from_integer(self.ctx(), num.clone());
                self.term_product(term, &numerator)?;
                self.text(")/")?;
                self.integer(den)
            }
            _ => Err(self.unsupported("term")),
        }
    }

    fn term_product(&mut self, term: &Term, coefficient: &Val) -> IslResult<()> {
        let mut powers = term
            .exponents()
            .iter()
            .enumerate()
            .filter(|(_, exp)| **exp != 0)
            .peekable();
        if coefficient.is_zero() || powers.peek().is_none() {
            return self.poly_constant(coefficient, true);
        }
        if coefficient.is_neg_one() {
            self.text("-")?;
        } else if !coefficient.is_one() {
            self.poly_constant(coefficient, true)?;
            self.text(" * ")?;
        }
        let local = term.local_space();
        for (i, (var, &exp)) in powers.enumerate() {
            self.ctx().check_tick()?;
            if i != 0 {
                self.text(" * ")?;
            }
            self.power(local.space(), local, var, exp as usize)?;
        }
        Ok(())
    }

    fn write_qpolynomial(&mut self, poly: &QPolynomial) -> IslResult<()> {
        let space = poly.domain_space();
        match self.state.format {
            OutputFormat::Isl => {
                self.parameters(space, false)?;
                self.text("{ ")?;
                self.polynomial_domain(space)?;
                self.poly(poly, space)?;
                self.text(" }")
            }
            OutputFormat::C => self.poly_c(poly, space),
            _ => Err(self.unsupported("qpolynomial")),
        }
    }

    fn polynomial_domain(&mut self, space: &Space) -> IslResult<()> {
        if !space.is_params() {
            self.named_space_body(space, false, false)?;
            self.text(" -> ")?;
        }
        Ok(())
    }

    fn poly_c(&mut self, poly: &QPolynomial, space: &Space) -> IslResult<()> {
        let den = denominator(poly)?;
        if den == 1 {
            return self.poly(poly, space);
        }
        let den = Val::from_integer(self.ctx(), den);
        let scaled = poly.clone().try_scale_val(den.clone())?;
        self.text("(")?;
        self.poly(&scaled, space)?;
        self.text(")/")?;
        self.write_val(&den)
    }

    fn poly_constant(&mut self, value: &Val, first: bool) -> IslResult<()> {
        let negative = value.is_negative();
        if !first {
            self.text(if negative { " - " } else { " + " })?;
        }
        if let Some((num, den)) = value.finite_parts() {
            if !first && negative {
                self.integer(&num.abs())?;
            } else {
                self.integer(num)?;
            }
            if den != &1 {
                self.text("/")?;
                self.integer(den)?;
            }
            Ok(())
        } else {
            self.write_val(value)
        }
    }

    fn poly(&mut self, poly: &QPolynomial, space: &Space) -> IslResult<()> {
        self.ctx().check_tick()?;
        let Some(var) = poly.variable_position() else {
            return self.poly_constant(&poly.constant_value().expect("constant"), true);
        };
        let terms: Vec<_> = (0..poly.coefficient_count())
            .map(|i| (i, poly.coefficient(i)))
            .filter(|(_, coeff)| !coeff.is_zero())
            .collect();
        let wrap = terms.len() > 1;
        if wrap {
            self.text("(")?;
        }
        for (j, (exp, coeff)) in terms.into_iter().enumerate() {
            let constant = coeff.constant_value();
            let one = constant.as_ref().is_some_and(Val::is_one);
            let neg_one = constant.as_ref().is_some_and(Val::is_neg_one);
            if neg_one {
                if exp == 0 {
                    self.text("-1")?;
                } else {
                    self.text(if j == 0 { "-" } else { " - " })?;
                }
            } else if let Some(value) = constant.as_ref().filter(|_| !one) {
                self.poly_constant(value, j == 0)?;
            } else {
                if j != 0 {
                    self.text(" + ")?;
                }
                if exp == 0 || !one {
                    self.poly(&coeff, space)?;
                }
            }
            if exp != 0 {
                if !one && !neg_one {
                    self.text(" * ")?;
                }
                self.power(space, poly.local_space(), var, exp)?;
            }
        }
        if wrap {
            self.text(")")?;
        }
        Ok(())
    }

    fn power(
        &mut self,
        space: &Space,
        local: &LocalSpace,
        var: usize,
        exp: usize,
    ) -> IslResult<()> {
        let base = |p: &mut Self| {
            if var < space.total_dim() {
                p.term(space, None, &Int::one(), var + 1, false)
            } else {
                p.division(space, local.divisions(), var - space.total_dim())
            }
        };
        base(self)?;
        if exp == 1 {
            return Ok(());
        }
        if self.state.format == OutputFormat::C {
            for _ in 1..exp {
                self.ctx().check_tick()?;
                self.text("*")?;
                base(self)?;
            }
            Ok(())
        } else {
            self.text("^")?;
            self.text(&exp.to_string())
        }
    }

    fn fold_body(&mut self, fold: &QPolynomialFold, space: &Space) -> IslResult<()> {
        let name = match fold.kind() {
            FoldKind::Min => "min",
            FoldKind::Max => "max",
            FoldKind::List => "",
        };
        if self.state.format == OutputFormat::C {
            for _ in 1..fold.len() {
                if !name.is_empty() {
                    self.text(name)?;
                    self.text("(")?;
                }
            }
            for (i, poly) in fold.iter().enumerate() {
                if i != 0 {
                    self.text(", ")?;
                }
                self.poly_c(&poly, space)?;
                if i != 0 {
                    self.text(")")?;
                }
            }
            return Ok(());
        }

        self.text(name)?;
        self.text("(")?;
        for (i, poly) in fold.iter().enumerate() {
            if i != 0 {
                self.text(", ")?;
            }
            self.poly(&poly, space)?;
        }
        self.text(")")
    }

    fn write_qpolynomial_fold(&mut self, fold: &QPolynomialFold) -> IslResult<()> {
        match self.state.format {
            OutputFormat::Isl | OutputFormat::C => self.fold_body(fold, fold.domain_space()),
            _ => Err(self.unsupported("qpolynomial_fold")),
        }
    }

    fn write_pw_qpolynomial(&mut self, pw: &PwQPolynomial) -> IslResult<()> {
        let space = pw.domain_space();
        match self.state.format {
            OutputFormat::Isl => self.piecewise_polynomial(space, pw.pieces(), Self::poly),
            OutputFormat::C => self.piecewise_polynomial_c(space, pw.pieces(), Self::poly_c),
            _ => Err(self.unsupported("pw_qpolynomial")),
        }
    }

    fn write_pw_qpolynomial_fold(&mut self, pw: &PwQPolynomialFold) -> IslResult<()> {
        let space = pw.domain_space();
        match self.state.format {
            OutputFormat::Isl => self.piecewise_polynomial(space, pw.pieces(), Self::fold_body),
            OutputFormat::C => self.piecewise_polynomial_c(space, pw.pieces(), Self::fold_body),
            _ => Err(self.unsupported("pw_qpolynomial_fold")),
        }
    }

    fn piecewise_polynomial<T>(
        &mut self,
        space: &Space,
        pieces: impl ExactSizeIterator<Item = (Set, T)>,
        body: fn(&mut Self, &T, &Space) -> IslResult<()>,
    ) -> IslResult<()> {
        self.parameters(space, false)?;
        self.text("{ ")?;
        if pieces.len() == 0 {
            self.polynomial_domain(space)?;
            self.text("0")?;
        }
        self.polynomial_pieces(pieces, body)?;
        self.text(" }")
    }

    fn polynomial_pieces<T>(
        &mut self,
        pieces: impl Iterator<Item = (Set, T)>,
        body: fn(&mut Self, &T, &Space) -> IslResult<()>,
    ) -> IslResult<()> {
        for (i, (set, value)) in pieces.enumerate() {
            if i != 0 {
                self.text("; ")?;
            }
            let space = set.space();
            self.polynomial_domain(space)?;
            body(self, &value, space)?;
            self.set_conditions(space, &set, false)?;
        }
        Ok(())
    }

    fn piecewise_polynomial_c<T>(
        &mut self,
        space: &Space,
        pieces: impl ExactSizeIterator<Item = (Set, T)>,
        body: fn(&mut Self, &T, &Space) -> IslResult<()>,
    ) -> IslResult<()> {
        let single = pieces.len() == 1;
        for (set, value) in pieces {
            if single && set.plain_is_universe() {
                return body(self, &value, space);
            }
            self.text("(")?;
            self.set_c(space, &set)?;
            self.text(") ? (")?;
            body(self, &value, space)?;
            self.text(") : ")?;
        }
        self.text("0")
    }

    fn write_union_pw_qpolynomial(&mut self, union: &UnionPwQPolynomial) -> IslResult<()> {
        self.require_isl("union_pw_qpolynomial")?;
        self.parameters(union.parameter_space(), false)?;
        self.text("{ ")?;
        self.polynomial_pieces(
            union
                .entries()
                .flat_map(|entry| entry.pieces().collect::<Vec<_>>()),
            Self::poly,
        )?;
        self.text(" }")
    }

    fn write_union_pw_qpolynomial_fold(&mut self, union: &UnionPwQPolynomialFold) -> IslResult<()> {
        self.require_isl("union_pw_qpolynomial_fold")?;
        self.parameters(union.parameter_space(), false)?;
        self.text("{ ")?;
        self.polynomial_pieces(
            union
                .entries()
                .flat_map(|entry| entry.pieces().collect::<Vec<_>>()),
            Self::fold_body,
        )?;
        self.text(" }")
    }
}
