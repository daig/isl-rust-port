use super::{
    OutputFormat, Printer,
    objects::printable,
    space::{dim, dimensions, offset},
};
use crate::aff::{expression_domain_space, multi_result_dim};
use crate::int::Int;
use crate::math::{seq, simplify};
use crate::storage::DenseRows;
use crate::{
    Aff, AstBuild, IslResult, MultiAff, MultiId, MultiPwAff, MultiUnionPwAff, MultiVal, PwAff,
    PwMultiAff, Set, Space, SpaceDim, UnionPwAff, UnionPwMultiAff,
};

printable!(Aff, try_print_aff, print_aff, write_aff);
printable!(PwAff, try_print_pw_aff, print_pw_aff, write_pw_aff);
printable!(
    MultiAff,
    try_print_multi_aff,
    print_multi_aff,
    write_multi_aff
);
printable!(
    PwMultiAff,
    try_print_pw_multi_aff,
    print_pw_multi_aff,
    write_pw_multi_aff
);
printable!(
    MultiPwAff,
    try_print_multi_pw_aff,
    print_multi_pw_aff,
    write_multi_pw_aff
);
printable!(
    UnionPwAff,
    try_print_union_pw_aff,
    print_union_pw_aff,
    write_union_pw_aff
);
printable!(
    UnionPwMultiAff,
    try_print_union_pw_multi_aff,
    print_union_pw_multi_aff,
    write_union_pw_multi_aff
);
printable!(
    MultiUnionPwAff,
    try_print_multi_union_pw_aff,
    print_multi_union_pw_aff,
    write_multi_union_pw_aff
);
printable!(MultiId, try_print_multi_id, print_multi_id, write_multi_id);
printable!(
    MultiVal,
    try_print_multi_val,
    print_multi_val,
    write_multi_val
);

impl<S: crate::printer::sealed::Sink> Printer<S> {
    pub(super) fn require_isl(&self, object: &str) -> IslResult<()> {
        if self.state.format == OutputFormat::Isl {
            Ok(())
        } else {
            Err(self.unsupported(object))
        }
    }

    fn write_aff(&mut self, aff: &Aff) -> IslResult<()> {
        match self.state.format {
            OutputFormat::Isl => {
                self.parameters(aff.local_space().space(), false)?;
                self.text("{ ")?;
                self.aff_body(aff)?;
                self.text(" }")
            }
            OutputFormat::C => self.aff_c(aff),
            _ => Err(self.unsupported("aff")),
        }
    }

    fn aff_body(&mut self, value: &Aff) -> IslResult<()> {
        let space = value.local_space().space();
        if !space.is_params() {
            self.named_space_body(space, false, false)?;
            self.text(" -> ")?;
        }
        self.text("[")?;
        self.aff_value(space, value)?;
        self.text("]")
    }

    fn aff_value(&mut self, space: &Space, value: &Aff) -> IslResult<()> {
        let Some((denom, numerator)) = value.finite_parts() else {
            return self.text("NaN");
        };
        self.text("(")?;
        self.aff_numerator(space, value.local_space().divisions(), numerator)?;
        self.text(")")?;
        if denom != &1 {
            self.text("/")?;
            self.integer(denom)?;
        }
        Ok(())
    }

    fn aff_numerator(&mut self, space: &Space, div: &DenseRows, coeff: &[Int]) -> IslResult<()> {
        let start = 1 + space.total_dim();
        let modulo = (0..div.rows()).rev().find(|&i| {
            let v = &coeff[start + i];
            !v.is_zero() && self.division_known(div, i) && v.is_divisible_by(&div.row(i)[0])
        });
        let Some(i) = modulo else {
            return self.affine(space, Some(div), coeff);
        };
        let (m, g) = div.row(i).split_first().expect("division denominator");
        let a = coeff[start + i].div_exact(m);
        let mut plain: Vec<_> = coeff.iter().zip(g).map(|(f, g)| f + &(&a * g)).collect();
        plain[start + i] = Int::zero();
        let first = !seq::any_non_zero(&plain);
        let mut scale = -a;
        if !first {
            self.aff_numerator(space, div, &plain)?;
            if scale < 0 {
                self.text(" - ")?;
                scale.neg_assign();
            } else {
                self.text(" + ")?;
            }
        }
        if scale != 1 {
            self.write_val(&crate::Val::from_integer(self.ctx(), scale.clone()))?;
            self.text("*(")?;
        }
        self.text("(")?;
        self.aff_numerator(space, div, g)?;
        self.text(") mod ")?;
        self.integer(m)?;
        if scale != 1 {
            self.text(")")?;
        }
        Ok(())
    }

    fn aff_c(&mut self, value: &Aff) -> IslResult<()> {
        let Some((den, coeff)) = value.finite_parts() else {
            self.text("(")?;
            self.text("0")?;
            self.text(")/")?;
            return self.integer(&Int::zero());
        };
        if den != &1 {
            self.text("(")?;
        }
        let local = value.local_space();
        self.affine_c(local.space(), local.divisions(), coeff)?;
        if den != &1 {
            self.text(")/")?;
            self.integer(den)?;
        }
        Ok(())
    }

    pub(super) fn affine_c(
        &mut self,
        space: &Space,
        div: &DenseRows,
        coeff: &[Int],
    ) -> IslResult<()> {
        let mut first = true;
        for (pos, input) in coeff.iter().enumerate() {
            if input.is_zero() {
                continue;
            }
            self.ctx().check_tick()?;
            let value = if first {
                input.clone()
            } else if input < &0 {
                self.text(" - ")?;
                input.abs()
            } else {
                self.text(" + ")?;
                input.clone()
            };
            first = false;
            if pos == 0 {
                self.integer(&value)?;
                continue;
            }
            if value == -1 {
                self.text("-")?;
            } else if value != 1 {
                self.integer(&value)?;
                self.text("*")?;
            }
            self.affine_name_c(space, div, pos - 1)?;
        }
        if first {
            self.text("0")?;
        }
        Ok(())
    }

    fn affine_name_c(&mut self, space: &Space, div: &DenseRows, pos: usize) -> IslResult<()> {
        if pos >= space.total_dim() {
            let (den, coeff) = div
                .row(pos - space.total_dim())
                .split_first()
                .expect("division denominator");
            if den.is_zero() {
                return Err(self.unsupported("unknown local division"));
            }
            self.text("floord(")?;
            self.affine_c(space, div, coeff)?;
            self.text(", ")?;
            self.integer(den)?;
            return self.text(")");
        }
        for &t in dimensions(space) {
            let off = offset(space, t);
            if pos < off + dim(space, t) {
                return self.text(space.dim_name(t, pos - off).unwrap_or("UNNAMED"));
            }
        }
        unreachable!("valid coordinate");
    }

    fn write_pw_aff(&mut self, pw: &PwAff) -> IslResult<()> {
        match self.state.format {
            OutputFormat::Isl => {
                self.parameters(pw.space(), false)?;
                self.text("{ ")?;
                self.pw_aff_body(pw)?;
                self.text(" }")
            }
            OutputFormat::C if !pw.plain_is_empty() => {
                let build = AstBuild::try_from_context(pw.domain()?)?;
                let expr = build.try_expr_from_pw_aff(pw.clone())?;
                self.write_ast_expr(&expr)
            }
            _ => Err(self.unsupported("pw_aff")),
        }
    }

    fn empty_pw_body(&mut self, space: &Space) -> IslResult<()> {
        self.space_body(space, false, false, &mut |p, _, _| p.text("0"))?;
        self.text(" : false")
    }

    fn pw_aff_body(&mut self, pw: &PwAff) -> IslResult<()> {
        if pw.plain_is_empty() {
            return self.empty_pw_body(pw.space());
        }
        for (i, (domain, aff)) in pw.pieces().enumerate() {
            if i != 0 {
                self.text("; ")?;
            }
            self.aff_body(&aff)?;
            self.set_conditions(aff.local_space().space(), &domain, false)?;
        }
        Ok(())
    }

    pub(super) fn write_multi_aff(&mut self, ma: &MultiAff) -> IslResult<()> {
        self.require_isl("multi_aff")?;
        self.parameters(ma.space(), false)?;
        self.text("{ ")?;
        self.multi_aff_body(ma)?;
        self.text(" }")
    }

    fn multi_aff_body(&mut self, ma: &MultiAff) -> IslResult<()> {
        let domain = expression_domain_space(ma.space());
        let result = multi_result_dim(ma.space());
        self.space_body(ma.space(), false, false, &mut |p, t, i| {
            if t == result {
                p.aff_value(&domain, ma.at(i))
            } else {
                p.name(&domain, SpaceDim::Set, i, false)
            }
        })
    }

    fn write_pw_multi_aff(&mut self, pw: &PwMultiAff) -> IslResult<()> {
        match self.state.format {
            OutputFormat::Isl => {
                self.parameters(pw.space(), false)?;
                self.text("{ ")?;
                self.pw_multi_aff_body(pw)?;
                self.text(" }")
            }
            OutputFormat::C if !pw.plain_is_empty() => self.pw_multi_aff_c(pw),
            _ => Err(self.unsupported("pw_multi_aff")),
        }
    }

    fn pw_multi_aff_body(&mut self, pw: &PwMultiAff) -> IslResult<()> {
        if pw.plain_is_empty() {
            return self.empty_pw_body(pw.space());
        }
        let space = expression_domain_space(pw.space());
        for (i, (domain, ma)) in pw.pieces().enumerate() {
            if i != 0 {
                self.text("; ")?;
            }
            self.multi_aff_body(&ma)?;
            self.set_conditions(&space, &domain, false)?;
        }
        Ok(())
    }

    fn pw_multi_aff_c(&mut self, pw: &PwMultiAff) -> IslResult<()> {
        let space = pw.space();
        let name = space.range_tuple_id().and_then(crate::Id::name);
        match (name, dim(space, multi_result_dim(space))) {
            (Some(name), 0) => self.text(name),
            (None, 1) => {
                let dom_space = expression_domain_space(space);
                for (i, (domain, ma)) in pw.pieces().enumerate() {
                    if i + 1 < pw.len() {
                        self.text("(")?;
                        self.set_c(&dom_space, &domain)?;
                        self.text(") ? (")?;
                        self.aff_c(ma.at(0))?;
                        self.text(") : ")?;
                    } else {
                        self.aff_c(ma.at(0))?;
                    }
                }
                Ok(())
            }
            _ => Err(self.unsupported("pw_multi_aff result shape")),
        }
    }

    pub(super) fn set_c(&mut self, space: &Space, set: &Set) -> IslResult<()> {
        if set.n_basic_set() == 0 {
            return self.text("0");
        }
        let wrap = set.n_basic_set() > 1;
        for (i, basic) in set.basic_sets().enumerate() {
            if i != 0 {
                self.text(" || ")?;
            }
            if wrap {
                self.text("(")?;
            }
            let data = basic.relation_data();
            let mut first = true;
            for (rows, operator) in [(&data.eq, " == 0"), (&data.ineq, " >= 0")] {
                for i in 0..rows.rows() {
                    self.ctx().check_tick()?;
                    let row = rows.row(i);
                    let start = 1 + space.total_dim();
                    let div_pos = seq::last_non_zero(&row[start..]);
                    if div_pos.is_some_and(|j| simplify::is_div_constraint(data, row, j)) {
                        continue;
                    }
                    if !first {
                        self.text(" && ")?;
                    }
                    first = false;
                    if operator == " == 0"
                        && let Some(j) = div_pos
                    {
                        self.text("(")?;
                        self.affine_c(space, &data.div, &row[..start + j])?;
                        self.text(") % ")?;
                        self.integer(&row[start + j])?;
                    } else {
                        self.affine_c(space, &data.div, row)?;
                    }
                    self.text(operator)?;
                }
            }
            if wrap {
                self.text(")")?;
            }
        }
        Ok(())
    }

    fn write_multi_pw_aff(&mut self, value: &MultiPwAff) -> IslResult<()> {
        self.require_isl("multi_pw_aff")?;
        let space = value.space();
        let domain = expression_domain_space(space);
        self.parameters(space, false)?;
        self.text("{ ")?;
        self.space_body(space, false, false, &mut |p, t, i| {
            if t != multi_result_dim(space) {
                return p.name(&domain, SpaceDim::Set, i, false);
            }
            let entry = value.at(i);
            if entry.plain_is_empty() {
                return p.text("(0 : false)");
            }
            let wrap = entry.len() != 1
                || entry
                    .pieces()
                    .next()
                    .is_some_and(|(set, _)| !set.plain_is_universe());
            if wrap {
                p.text("(")?;
            }
            for (i, (set, aff)) in entry.pieces().enumerate() {
                if i != 0 {
                    p.text("; ")?;
                }
                p.aff_value(&domain, &aff)?;
                p.set_conditions(&domain, &set, false)?;
            }
            if wrap {
                p.text(")")?;
            }
            Ok(())
        })?;
        if let Some(set) = value.explicit_domain() {
            self.set_conditions(&domain, set, false)?;
        }
        self.text(" }")
    }

    fn write_union_pw_aff(&mut self, value: &UnionPwAff) -> IslResult<()> {
        self.require_isl("union_pw_aff")?;
        self.parameters(value.parameter_space(), false)?;
        self.union_pw_aff_body(value)
    }

    fn union_pw_aff_body(&mut self, value: &UnionPwAff) -> IslResult<()> {
        self.text("{ ")?;
        for (i, pw) in value.entries().enumerate() {
            if i != 0 {
                self.text("; ")?;
            }
            self.pw_aff_body(&pw)?;
        }
        self.text(" }")
    }

    pub(super) fn write_union_pw_multi_aff(&mut self, value: &UnionPwMultiAff) -> IslResult<()> {
        self.require_isl("union_pw_multi_aff")?;
        self.parameters(value.parameter_space(), false)?;
        self.text("{ ")?;
        for (i, pw) in value.entries().enumerate() {
            if i != 0 {
                self.text("; ")?;
            }
            self.pw_multi_aff_body(&pw)?;
        }
        self.text(" }")
    }

    pub(super) fn write_multi_union_pw_aff(&mut self, value: &MultiUnionPwAff) -> IslResult<()> {
        self.require_isl("multi_union_pw_aff")?;
        let space = value.space();
        self.parameters(space, false)?;
        let explicit = value.explicit_domain().filter(|set| {
            set.len() != 1
                || !set
                    .entries()
                    .any(|part| part.space().is_params() && part.plain_is_universe())
        });
        if explicit.is_some() {
            self.text("(")?;
        }
        self.space_body(space, false, false, &mut |p, _, i| {
            p.union_pw_aff_body(&value.at(i))
        })?;
        if let Some(set) = explicit {
            self.text(" : ")?;
            self.union_map_body(set.entries().map(Set::into_map))?;
            self.text(")")?;
        }
        Ok(())
    }

    pub(super) fn write_multi_val(&mut self, value: &MultiVal) -> IslResult<()> {
        self.require_isl("multi_val")?;
        let space = value.space();
        self.parameters(space, false)?;
        self.text("{ ")?;
        self.space_body(space, false, false, &mut |p, _, i| {
            p.write_val(&value.at(i))
        })?;
        self.text(" }")
    }

    fn write_multi_id(&mut self, value: &MultiId) -> IslResult<()> {
        self.require_isl("multi_id")?;
        let space = value.space();
        self.parameters(space, false)?;
        self.text("{ ")?;
        self.space_body(space, false, false, &mut |p, _, i| p.write_id(&value.at(i)))?;
        self.text(" }")
    }
}
