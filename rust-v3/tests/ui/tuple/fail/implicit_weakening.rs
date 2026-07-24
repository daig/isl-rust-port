use isl::{Exact, Role, SetSpace, Space, SpaceTuple, TupleSchema};

struct Statement;
struct StatementSchema;

impl TupleSchema for StatementSchema {
    type Role = Statement;

    fn matches(_: &Space<'_>, _: SpaceTuple) -> bool {
        true
    }
}

fn accepts_role<'id>(_: SetSpace<'id, Role<Statement>>) {}

fn implicit_weakening<'id>(value: SetSpace<'id, Exact<StatementSchema>>) {
    accepts_role(value);
}

fn main() {}
