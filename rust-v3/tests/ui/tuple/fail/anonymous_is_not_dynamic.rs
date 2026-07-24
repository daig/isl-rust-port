use isl::{Anonymous, Dyn, SetSpace};

fn accepts_dynamic<'id>(_: SetSpace<'id, Dyn>) {}

fn anonymous_is_not_a_wildcard<'id>(value: SetSpace<'id, Anonymous>) {
    accepts_dynamic(value);
}

fn main() {}
