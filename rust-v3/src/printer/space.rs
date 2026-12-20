use super::{OutputFormat, Printer, objects::printable};
use crate::int::Int;
use crate::storage::DenseRows;
use crate::{
    Constraint, ConstraintKind, IslResult, LocalSpace, MapSpace, Point, SetSpace, Space, SpaceDim,
    SpaceTuple,
};

printable!(Space, try_print_space, print_space, write_space);
printable!(
    SetSpace,
    try_print_set_space,
    print_set_space,
    write_set_space
);
printable!(
    MapSpace,
    try_print_map_space,
    print_map_space,
    write_map_space
);
printable!(
    LocalSpace,
    try_print_local_space,
    print_local_space,
    write_local_space
);
printable!(Point, try_print_point, print_point, write_point);
printable!(
    Constraint,
    try_print_constraint,
    print_constraint,
    write_constraint
);

pub(super) fn dim(space: &Space, dimension: SpaceDim) -> usize {
    space.dim(dimension).unwrap_or(0)
}

pub(super) fn offset(space: &Space, dimension: SpaceDim) -> usize {
    match dimension {
        SpaceDim::Param => 0,
        SpaceDim::In | SpaceDim::Set => dim(space, SpaceDim::Param),
        SpaceDim::Out => dim(space, SpaceDim::Param) + dim(space, SpaceDim::In),
    }
}

pub(super) fn dimensions(space: &Space) -> &'static [SpaceDim] {
    if space.is_map() {
        &[SpaceDim::Param, SpaceDim::In, SpaceDim::Out]
    } else {
        &[SpaceDim::Param, SpaceDim::Set]
    }
}

fn tuple(dimension: SpaceDim) -> Option<SpaceTuple> {
    match dimension {
        SpaceDim::Param => None,
        SpaceDim::In => Some(SpaceTuple::In),
        SpaceDim::Out => Some(SpaceTuple::Out),
        SpaceDim::Set => Some(SpaceTuple::Set),
    }
}

pub(super) type Coordinate<'a, S> =
    dyn FnMut(&mut Printer<S>, SpaceDim, usize) -> IslResult<()> + 'a;

impl<S: crate::printer::sealed::Sink> Printer<S> {
    pub(super) fn name(
        &mut self,
        space: &Space,
        dimension: SpaceDim,
        pos: usize,
        latex: bool,
    ) -> IslResult<()> {
        if let Some(name) = space.dim_name(dimension, pos) {
            self.text(name)?;
            let start = offset(space, dimension);
            for &part in dimensions(space) {
                for i in 0..dim(space, part) {
                    if offset(space, part) + i < start + pos
                        && space.dim_name(part, i) == Some(name)
                    {
                        self.text("'")?;
                    }
                }
                if part == dimension {
                    break;
                }
            }
            return Ok(());
        }
        let prefix = match dimension {
            SpaceDim::Param => "p",
            SpaceDim::In | SpaceDim::Set => "i",
            SpaceDim::Out => "o",
        };
        self.generated_name(space, prefix, pos, latex)
    }

    fn generated_name(
        &mut self,
        space: &Space,
        prefix: &str,
        pos: usize,
        latex: bool,
    ) -> IslResult<()> {
        let separator = if latex && prefix != "\\alpha_" {
            "_"
        } else {
            ""
        };
        let name = format!("{prefix}{separator}{pos}");
        self.text(&name)?;
        for &dim_type in dimensions(space) {
            for i in 0..dim(space, dim_type) {
                if space.dim_name(dim_type, i) == Some(name.as_str()) {
                    self.text("'")?;
                }
            }
        }
        Ok(())
    }

    fn div_name(&mut self, space: &Space, pos: usize, latex: bool) -> IslResult<()> {
        self.generated_name(space, if latex { "\\alpha_" } else { "e" }, pos, latex)
    }

    fn tuple_at(
        &mut self,
        space: &Space,
        dimension: SpaceDim,
        base: usize,
        latex: bool,
        coord: &mut Coordinate<'_, S>,
    ) -> IslResult<()> {
        let name = tuple(dimension).and_then(|t| space.tuple_name(t));
        if let Some(name) = name {
            if latex {
                self.text("\\mathrm{")?;
            }
            self.text(name)?;
            if latex {
                self.text("}")?;
            }
        }
        let count = dim(space, dimension);
        let delimit = !latex || count != 1 || name.is_some();
        if delimit {
            self.text(if latex { "(" } else { "[" })?;
        }
        if let Some(nested) = tuple(dimension).and_then(|t| space.nested(t)) {
            let outer = &mut |p: &mut Self, inner, pos| {
                let shift = if inner == SpaceDim::Out {
                    dim(nested, SpaceDim::In)
                } else {
                    0
                };
                coord(p, dimension, base + shift + pos)
            };
            self.space_body(nested, false, latex, outer)?;
        } else {
            for i in 0..count {
                if i != 0 {
                    self.text(", ")?;
                }
                coord(self, dimension, base + i)?;
            }
        }
        if delimit {
            self.text(if latex { ")" } else { "]" })?;
        }
        Ok(())
    }

    pub(super) fn space_body(
        &mut self,
        space: &Space,
        rational: bool,
        latex: bool,
        coord: &mut Coordinate<'_, S>,
    ) -> IslResult<()> {
        if rational && !latex {
            self.text("rat: ")?;
        }
        if space.is_params() {
            return Ok(());
        }
        if space.is_set() {
            return self.tuple_at(space, SpaceDim::Set, 0, latex, coord);
        }
        self.tuple_at(space, SpaceDim::In, 0, latex, coord)?;
        self.text(if latex { " \\to " } else { " -> " })?;
        self.tuple_at(space, SpaceDim::Out, 0, latex, coord)
    }

    pub(super) fn named_space_body(
        &mut self,
        space: &Space,
        rational: bool,
        latex: bool,
    ) -> IslResult<()> {
        self.space_body(space, rational, latex, &mut |p, t, i| {
            p.name(space, t, i, latex)
        })
    }

    pub(super) fn parameters(&mut self, space: &Space, latex: bool) -> IslResult<()> {
        if dim(space, SpaceDim::Param) == 0 {
            return Ok(());
        }
        self.tuple_at(space, SpaceDim::Param, 0, latex, &mut |p, t, i| {
            p.name(space, t, i, latex)
        })?;
        self.text(if latex { " \\to " } else { " -> " })
    }

    pub(super) fn var_list(&mut self, space: &Space, dimension: SpaceDim) -> IslResult<()> {
        for i in 0..dim(space, dimension) {
            if i != 0 {
                self.text(", ")?;
            }
            self.name(space, dimension, i, false)?;
        }
        Ok(())
    }

    fn write_space(&mut self, space: &Space) -> IslResult<()> {
        match self.state.format {
            OutputFormat::Isl => {
                self.parameters(space, false)?;
                self.text("{ ")?;
                if space.is_params() {
                    self.text(" : ")?;
                } else {
                    self.named_space_body(space, false, false)?;
                }
                self.text(" }")
            }
            OutputFormat::Omega if dim(space, SpaceDim::Param) > 0 => {
                self.begin_line()?;
                self.text("symbolic ")?;
                self.var_list(space, SpaceDim::Param)?;
                self.text(";")?;
                self.finish_line()
            }
            OutputFormat::Omega => Ok(()),
            _ => Err(self.unsupported("space")),
        }
    }

    fn write_set_space(&mut self, space: &SetSpace) -> IslResult<()> {
        self.write_space(space.as_space())
    }

    fn write_map_space(&mut self, space: &MapSpace) -> IslResult<()> {
        self.write_space(space.as_space())
    }

    fn write_local_space(&mut self, value: &LocalSpace) -> IslResult<()> {
        let space = value.space();
        self.parameters(space, false)?;
        self.text("{ ")?;
        self.named_space_body(space, false, false)?;
        if value.n_div() != 0 {
            self.text(" : exists (")?;
            self.div_list(space, value.divisions(), false, true)?;
            self.text(")")?;
        } else if space.is_params() {
            self.text(" : ")?;
        }
        self.text(" }")
    }

    fn write_constraint(&mut self, value: &Constraint) -> IslResult<()> {
        let local = value.local_space();
        let space = local.space();
        self.parameters(space, false)?;
        self.text("{ ")?;
        self.named_space_body(space, false, false)?;
        self.text(" : ")?;
        let exists = self.open_exists(space, local.divisions(), false)?;
        self.affine(
            space,
            Some(local.divisions()),
            value.coefficients().values(),
        )?;
        self.text(match value.kind() {
            ConstraintKind::Equality => " = 0",
            ConstraintKind::Inequality => " >= 0",
        })?;
        if exists {
            self.text(")")?;
        }
        self.text(" }")
    }

    fn write_point(&mut self, value: &Point) -> IslResult<()> {
        let Some((den, nums)) = value.rational_coordinates() else {
            return self.text("void");
        };
        let space = value.space();
        let n_param = dim(space, SpaceDim::Param);
        if n_param != 0 {
            self.text("[")?;
            for (i, num) in nums[..n_param].iter().enumerate() {
                if i != 0 {
                    self.text(", ")?;
                }
                if let Some(name) = space.dim_name(SpaceDim::Param, i) {
                    self.text(name)?;
                    self.text(" = ")?;
                }
                self.fraction(num, den)?;
            }
            self.text("] -> ")?;
        }
        self.text("{ ")?;
        self.space_body(space, false, false, &mut |p, t, i| {
            p.fraction(&nums[offset(space, t) + i], den)
        })?;
        self.text(" }")
    }

    fn fraction(&mut self, numerator: &Int, denominator: &Int) -> IslResult<()> {
        self.integer(numerator)?;
        if denominator != &1 {
            self.text("/")?;
            self.integer(denominator)?;
        }
        Ok(())
    }

    pub(super) fn division_known(&self, div: &DenseRows, pos: usize) -> bool {
        self.state.format != OutputFormat::Omega && !div.row(pos)[0].is_zero()
    }

    pub(super) fn division(&mut self, space: &Space, div: &DenseRows, pos: usize) -> IslResult<()> {
        let c = self.state.format == OutputFormat::C;
        self.text(if c { "floord(" } else { "floor((" })?;
        self.affine(space, Some(div), &div.row(pos)[1..])?;
        self.text(if c { ", " } else { ")/" })?;
        self.integer(&div.row(pos)[0])?;
        self.text(")")
    }

    fn div_list(
        &mut self,
        space: &Space,
        div: &DenseRows,
        latex: bool,
        all: bool,
    ) -> IslResult<()> {
        let mut first = true;
        for i in 0..div.rows() {
            let known = self.division_known(div, i);
            if !all && known {
                continue;
            }
            if !first {
                self.text(", ")?;
            }
            first = false;
            self.div_name(space, i, latex)?;
            if known {
                self.text(" = ")?;
                self.division(space, div, i)?;
            }
        }
        Ok(())
    }

    pub(super) fn open_exists(
        &mut self,
        space: &Space,
        div: &DenseRows,
        latex: bool,
    ) -> IslResult<bool> {
        let exists = (0..div.rows()).any(|i| !self.division_known(div, i));
        if exists {
            self.text(if latex { "\\exists \\, " } else { "exists (" })?;
            self.div_list(space, div, latex, false)?;
            self.text(": ")?;
        }
        Ok(exists)
    }

    pub(super) fn term(
        &mut self,
        space: &Space,
        div: Option<&DenseRows>,
        coeff: &Int,
        pos: usize,
        latex: bool,
    ) -> IslResult<()> {
        if pos == 0 {
            return self.integer(coeff);
        }
        let var = pos - 1;
        let is_div = var >= space.total_dim();
        let local = var.saturating_sub(space.total_dim());
        let div_def = div.filter(|d| is_div && self.division_known(d, local));
        if coeff == &-1 {
            self.text("-")?;
        } else if coeff != &1 {
            self.integer(coeff)?;
            if self.state.format == OutputFormat::C || div_def.is_some() {
                self.text("*")?;
            }
        }
        if is_div {
            if let Some(def) = div_def {
                return self.division(space, def, local);
            }
            return self.div_name(space, local, latex);
        }
        for &t in dimensions(space) {
            let off = offset(space, t);
            if var < off + dim(space, t) {
                return self.name(space, t, var - off, latex);
            }
        }
        unreachable!("coefficient position has a dimension");
    }

    pub(super) fn affine(
        &mut self,
        space: &Space,
        div: Option<&DenseRows>,
        coefficients: &[Int],
    ) -> IslResult<()> {
        let mut first = true;
        for (i, c) in coefficients.iter().enumerate() {
            if c.is_zero() {
                continue;
            }
            self.ctx().check_tick()?;
            if first {
                self.term(space, div, c, i, false)?;
            } else if c < &0 {
                self.text(" - ")?;
                self.term(space, div, &c.abs(), i, false)?;
            } else {
                self.text(" + ")?;
                self.term(space, div, c, i, false)?;
            }
            first = false;
        }
        if first {
            self.text("0")?;
        }
        Ok(())
    }

    pub(super) fn modulo(
        &mut self,
        space: &Space,
        div: &DenseRows,
        pos: usize,
        latex: bool,
    ) -> IslResult<()> {
        self.text("(")?;
        self.affine(space, Some(div), &div.row(pos)[1..])?;
        self.text(if latex { ") \\bmod " } else { ") mod " })?;
        self.integer(&div.row(pos)[0])
    }
}
