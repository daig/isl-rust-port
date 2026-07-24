use isl::{Anonymous, Dyn, SetSpace};

fn accepts_dynamic(_: SetSpace<Dyn>) {}

fn anonymous_is_not_a_wildcard(value: SetSpace<Anonymous>) {
    accepts_dynamic(value);
}

fn main() {}
