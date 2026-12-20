use super::{
    OutputFormat, Printer,
    objects::printable,
    space::{dim, offset},
};
use crate::int::Int;
use crate::math::{seq, simplify};
use crate::relation::{BasicMapFlags, BasicRelationData};
use crate::{BasicMap, BasicSet, IslResult, Map, Set, Space, SpaceDim, UnionMap, UnionSet};

printable!(
    BasicMap,
    try_print_basic_map,
    print_basic_map,
    write_basic_map
);
printable!(
    BasicSet,
    try_print_basic_set,
    print_basic_set,
    write_basic_set
);
printable!(Map, try_print_map, print_map, write_map);
printable!(Set, try_print_set, print_set, write_set);
printable!(
    UnionMap,
    try_print_union_map,
    print_union_map,
    write_union_map
);
printable!(
    UnionSet,
    try_print_union_set,
    print_union_set,
    write_union_set
);

const fn conjunction(latex: bool) -> &'static str {
    if latex { " \\wedge " } else { " and " }
}

const fn such_that(latex: bool) -> &'static str {
    if latex { " \\mid " } else { " : " }
}

fn is_rational(data: &BasicRelationData) -> bool {
    data.flags.get().contains(BasicMapFlags::RATIONAL)
}

fn order_eq(rows: &[Vec<Int>], other: &[Vec<Int>]) -> std::cmp::Ordering {
    rows.len().cmp(&other.len()).then_with(|| {
        rows.iter()
            .zip(other)
            .map(|(a, b)| seq::cmp(a, b))
            .find(|cmp| cmp.is_ne())
            .unwrap_or(std::cmp::Ordering::Equal)
    })
}

struct AffinePart {
    equalities: Vec<Vec<Int>>,
    rational: bool,
    data: Vec<BasicRelationData>,
}

impl AffinePart {
    fn new(space: &Space, data: &BasicRelationData) -> Self {
        let mut data = data.clone();
        let mut equalities = Vec::new();
        let n_param = dim(space, SpaceDim::Param);
        for i in (0..data.eq.rows()).rev() {
            let row = data.eq.row(i);
            if let Some(last) = seq::last_non_zero(row)
                && last > n_param
                && last <= space.total_dim()
                && (row[last] == 1 || row[last] == -1)
            {
                let mut row = data.eq.swap_remove_row(i);
                row.truncate(1 + space.total_dim());
                equalities.push(row);
            }
        }
        equalities.reverse();
        Self {
            equalities,
            rational: is_rational(&data),
            data: vec![data],
        }
    }
}

impl<S: crate::printer::sealed::Sink> Printer<S> {
    fn write_basic_map(&mut self, map: &BasicMap) -> IslResult<()> {
        self.basic(map.space(), map.relation_data(), false)
    }

    fn write_basic_set(&mut self, set: &BasicSet) -> IslResult<()> {
        self.basic(set.space(), set.relation_data(), true)
    }

    pub(super) fn write_set(&mut self, set: &Set) -> IslResult<()> {
        self.write_map(&set.clone().into_map())
    }

    fn write_map(&mut self, map: &Map) -> IslResult<()> {
        match self.state.format {
            OutputFormat::Isl => {
                self.parameters(map.space(), false)?;
                self.text("{ ")?;
                self.map_body(map)?;
                self.text(" }")
            }
            OutputFormat::Latex => self.map_body(map),
            OutputFormat::Omega => {
                for (i, part) in map.basic_maps().enumerate() {
                    if i != 0 {
                        self.text(" union ")?;
                    }
                    self.omega(part.space(), part.relation_data())?;
                }
                Ok(())
            }
            OutputFormat::Polylib | OutputFormat::ExtPolylib => {
                self.begin_line()?;
                self.text(&map.n_basic_map().to_string())?;
                self.finish_line()?;
                for part in map.basic_maps() {
                    self.begin_line()?;
                    self.finish_line()?;
                    self.polylib(part.relation_data(), true)?;
                }
                Ok(())
            }
            _ => Err(self.unsupported("map or set")),
        }
    }

    pub(super) fn write_union_set(&mut self, union: &UnionSet) -> IslResult<()> {
        self.union_relation(union.parameter_space(), union.entries().map(Set::into_map))
    }

    pub(super) fn write_union_map(&mut self, union: &UnionMap) -> IslResult<()> {
        self.union_relation(union.parameter_space(), union.entries())
    }

    fn union_relation(&mut self, space: &Space, iter: impl Iterator<Item = Map>) -> IslResult<()> {
        match self.state.format {
            OutputFormat::Isl => {
                self.parameters(space, false)?;
                self.union_map_body(iter)
            }
            OutputFormat::Latex => {
                for (i, map) in iter.enumerate() {
                    if i != 0 {
                        self.text(" \\cup ")?;
                    }
                    self.map_body(&map)?;
                }
                Ok(())
            }
            _ => Err(self.unsupported("union map or union set")),
        }
    }

    pub(super) fn union_map_body(&mut self, iter: impl Iterator<Item = Map>) -> IslResult<()> {
        self.text("{ ")?;
        for (i, map) in iter.enumerate() {
            if i != 0 {
                self.text("; ")?;
            }
            self.map_body(&map)?;
        }
        self.text(" }")
    }

    fn basic(&mut self, space: &Space, data: &BasicRelationData, set: bool) -> IslResult<()> {
        match self.state.format {
            OutputFormat::Isl => {
                self.parameters(space, false)?;
                self.text("{ ")?;
                self.named_space_body(space, is_rational(data), false)?;
                self.text(" : ")?;
                self.disjunct(space, data, false)?;
                self.text(" }")
            }
            OutputFormat::Omega => self.omega(space, data),
            OutputFormat::Polylib | OutputFormat::ExtPolylib if set => self.polylib(data, true),
            OutputFormat::PolylibConstraints if set => self.polylib(data, false),
            _ => Err(self.unsupported("basic map or basic set")),
        }
    }

    fn omega(&mut self, space: &Space, data: &BasicRelationData) -> IslResult<()> {
        self.text("{ [")?;
        if space.is_map() {
            self.var_list(space, SpaceDim::In)?;
            self.text("] -> [")?;
            self.var_list(space, SpaceDim::Out)?;
        } else {
            self.var_list(space, SpaceDim::Set)?;
        }
        self.text("] ")?;
        if !simplify::plain_is_universe(data) {
            self.text(": ")?;
            self.disjunct(space, data, false)?;
        }
        self.text(" }")
    }

    fn polylib(&mut self, data: &BasicRelationData, header: bool) -> IslResult<()> {
        self.ctx().check_tick()?;
        let layout = data.layout();
        let (params, inputs, outputs) = (layout.parameters, layout.inputs, layout.outputs);
        let locals = data.div.rows();
        let width = data.eq.columns();
        if header {
            self.begin_line()?;
            self.text(&format!(
                "{} {}",
                data.eq.rows() + data.ineq.rows(),
                1 + width
            ))?;
            if self.state.format == OutputFormat::ExtPolylib {
                self.text(&format!(" {outputs} {inputs} {locals} {params}"))?;
            }
            self.finish_line()?;
        }
        self.state.int_width = 5;
        for (kind, rows) in [(0, &data.eq), (1, &data.ineq)] {
            for i in 0..rows.rows() {
                self.ctx().check_tick()?;
                let row = rows.row(i);
                self.begin_line()?;
                self.small_int(kind)?;
                let indices = (1 + params + inputs..1 + params + inputs + outputs)
                    .chain(1 + params..1 + params + inputs)
                    .chain(1 + params + inputs + outputs..width)
                    .chain(1..=params)
                    .chain(std::iter::once(0));
                for j in indices {
                    self.text(" ")?;
                    self.integer(&row[j])?;
                }
                self.finish_line()?;
            }
        }
        Ok(())
    }

    pub(super) fn map_body(&mut self, map: &Map) -> IslResult<()> {
        let space = map.space();
        let latex = self.state.format == OutputFormat::Latex;
        let mut split = Vec::new();
        for part in map.basic_maps() {
            self.ctx().check_tick()?;
            split.push(AffinePart::new(space, part.relation_data()));
        }
        if split.is_empty() {
            return self.affine_group(space, &[], false, &[], latex);
        }
        split.sort_by(|a, b| {
            b.rational
                .cmp(&a.rational)
                .then_with(|| order_eq(&a.equalities, &b.equalities))
        });
        for i in (1..split.len()).rev() {
            if split[i - 1].rational == split[i].rational
                && order_eq(&split[i - 1].equalities, &split[i].equalities).is_eq()
            {
                let same = split.swap_remove(i);
                split[i - 1].data.extend(same.data);
            }
        }
        for (i, part) in split.iter().enumerate() {
            if i != 0 {
                self.text(if latex { " \\cup " } else { "; " })?;
            }
            self.affine_group(space, &part.equalities, part.rational, &part.data, latex)?;
        }
        Ok(())
    }

    fn affine_group(
        &mut self,
        space: &Space,
        eq: &[Vec<Int>],
        rational: bool,
        group: &[BasicRelationData],
        latex: bool,
    ) -> IslResult<()> {
        if latex {
            self.parameters(space, true)?;
            self.text("\\{\\, ")?;
        }
        self.space_body(space, rational, latex, &mut |p, t, pos| {
            let index = 1 + offset(space, t) + pos;
            if let Some(row) = eq.iter().find(|row| seq::last_non_zero(row) == Some(index)) {
                if space.dim_name(t, pos).is_some() {
                    p.name(space, t, pos, latex)?;
                    p.text(" = ")?;
                }
                if row[index] == 1 {
                    let coeffs: Vec<_> = row[..index].iter().map(|x| -x).collect();
                    p.affine(space, None, &coeffs)
                } else {
                    p.affine(space, None, &row[..index])
                }
            } else {
                p.name(space, t, pos, latex)
            }
        })?;
        self.groups_disjuncts(space, group, latex)?;
        if latex {
            self.text(" \\,\\}")?;
        }
        Ok(())
    }

    fn groups_disjuncts(
        &mut self,
        space: &Space,
        group: &[BasicRelationData],
        latex: bool,
    ) -> IslResult<()> {
        if group.iter().any(simplify::plain_is_universe) {
            if space.is_params() {
                self.text(such_that(latex))?;
            }
            return Ok(());
        }
        self.text(such_that(latex))?;
        if group.is_empty() {
            return self.text("false");
        }
        if group.len() == 1 {
            return self.disjunct(space, &group[0], latex);
        }

        let first = &group[0];
        let mut map = Map::from_basic_map(BasicMap::from_core(
            crate::relation::RelationCore::from_data(space.clone(), first.clone()),
        ));
        for part in &group[1..] {
            map = map.add_basic_map(BasicMap::from_core(
                crate::relation::RelationCore::from_data(space.clone(), part.clone()),
            ));
        }
        self.disjuncts_with_hull(space, map, latex)
    }

    pub(super) fn set_conditions(
        &mut self,
        space: &Space,
        set: &Set,
        params_colon: bool,
    ) -> IslResult<()> {
        if set.plain_is_universe() {
            if params_colon && space.is_params() {
                self.text(" : ")?;
            }
            return Ok(());
        }
        self.text(" : ")?;
        self.disjuncts_with_hull(space, set.clone().into_map(), false)
    }

    fn disjuncts_with_hull(&mut self, space: &Space, mut map: Map, latex: bool) -> IslResult<()> {
        if map.n_basic_map() < 2 {
            return self.disjuncts(space, &map, latex);
        }
        let hull = map.clone().try_plain_unshifted_simple_hull()?;
        if !hull.plain_is_universe() {
            self.disjunct(space, hull.relation_data(), latex)?;
            map = map.try_plain_gist_basic_map(hull)?;
            if map.plain_is_universe() {
                return Ok(());
            }
            self.text(conjunction(latex))?;
            self.text("(")?;
            self.disjuncts(space, &map, latex)?;
            return self.text(")");
        }
        self.disjuncts(space, &map, latex)
    }

    fn disjuncts(&mut self, space: &Space, map: &Map, latex: bool) -> IslResult<()> {
        if map.n_basic_map() == 0 {
            return self.text("false");
        }
        for (i, part) in map.basic_maps().enumerate() {
            if i != 0 {
                self.text(if latex { " \\vee " } else { " or " })?;
            }
            let data = part.relation_data();
            let parens = map.n_basic_map() > 1 && data.eq.rows() + data.ineq.rows() > 1;
            if parens {
                self.text("(")?;
            }
            self.disjunct(space, data, latex)?;
            if parens {
                self.text(")")?;
            }
        }
        Ok(())
    }

    fn disjunct(&mut self, space: &Space, data: &BasicRelationData, latex: bool) -> IslResult<()> {
        self.ctx().check_tick()?;
        let mut data = data.clone();
        simplify::sort_constraints(&mut data);
        let div = &data.div;
        let exists = self.open_exists(space, div, latex)?;
        let mut first = true;
        for i in (0..data.eq.rows()).rev() {
            if !first {
                self.text(conjunction(latex))?;
            }
            first = false;
            self.equality(space, &data, data.eq.row(i), latex)?;
        }
        for i in 0..data.ineq.rows() {
            let row = data.ineq.row(i);
            let Some(last) = seq::last_non_zero(row) else {
                continue;
            };
            if self.skip_div_constraint(space, &data, row, last) {
                continue;
            }
            if !first {
                self.text(conjunction(latex))?;
            }
            let next = (i + 1 < data.ineq.rows()).then(|| data.ineq.row(i + 1));
            first = self.inequality(space, &data, row, next, last, latex)?;
        }
        if exists && !latex {
            self.text(")")?;
        }
        Ok(())
    }

    fn skip_div_constraint(
        &self,
        space: &Space,
        data: &BasicRelationData,
        row: &[Int],
        last: usize,
    ) -> bool {
        last.checked_sub(1 + space.total_dim()).is_some_and(|i| {
            self.division_known(&data.div, i) && simplify::is_div_constraint(data, row, i)
        })
    }

    fn equality(
        &mut self,
        space: &Space,
        data: &BasicRelationData,
        row: &[Int],
        latex: bool,
    ) -> IslResult<()> {
        let Some(last) = seq::last_non_zero(row) else {
            return self.text("0 = 0");
        };
        let negative = row[last] < 0;
        let div = &data.div;
        if let Some(pos) = last.checked_sub(1 + space.total_dim())
            && self.state.format != OutputFormat::C
            && self.division_known(div, pos)
            && row[last].is_divisible_by(&div.row(pos)[0])
        {
            let multiple = row[last].abs().div_exact(&div.row(pos)[0]);
            if multiple != 1 {
                self.integer(&multiple)?;
                self.text("*(")?;
            }
            self.modulo(space, div, pos, latex)?;
            if multiple != 1 {
                self.text(")")?;
            }
            self.text(" = ")?;
            let rhs: Vec<_> = row[..last]
                .iter()
                .zip(&div.row(pos)[1..])
                .map(|(r, d)| {
                    let scaled = &multiple * d;
                    if negative { &scaled - r } else { &scaled + r }
                })
                .collect();
            return self.affine(space, Some(div), &rhs);
        }
        self.term(space, Some(div), &row[last].abs(), last, latex)?;
        self.text(" = ")?;
        self.affine(space, Some(div), &oriented(row, last, negative, false))
    }

    fn inequality(
        &mut self,
        space: &Space,
        data: &BasicRelationData,
        row: &[Int],
        next: Option<&[Int]>,
        last: usize,
        latex: bool,
    ) -> IslResult<bool> {
        let div = Some(&data.div);
        let strict = !is_rational(data) && row[0] == -1;
        let negative = row[last] < 0;
        let rhs = oriented(row, last, negative, strict);
        let combine = next.is_some_and(|next| {
            seq::last_non_zero(next) == Some(last)
                && row[last] == -&next[last]
                && !last
                    .checked_sub(1 + space.total_dim())
                    .is_some_and(|pos| simplify::is_div_constraint(data, next, pos))
        });
        if combine {
            self.affine(space, div, &rhs)?;
        } else {
            self.term(space, div, &row[last].abs(), last, latex)?;
        }
        self.text(match (negative != combine, strict, latex) {
            (true, true, _) => " < ",
            (false, true, _) => " > ",
            (true, false, false) => " <= ",
            (false, false, false) => " >= ",
            (true, false, true) => " \\le ",
            (false, false, true) => " \\ge ",
        })?;
        if !combine {
            self.affine(space, div, &rhs)?;
        }
        Ok(combine)
    }
}

fn oriented(row: &[Int], last: usize, negative: bool, strict: bool) -> Vec<Int> {
    let mut result: Vec<_> = row[..last]
        .iter()
        .map(|c| if negative { c.clone() } else { -c })
        .collect();
    if strict && let Some(constant) = result.first_mut() {
        *constant = Int::zero();
    }
    result
}
