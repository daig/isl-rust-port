use isl::{Exact, Role, SetSpace, Space, SpaceTuple, TupleSchema};

struct Statement;
struct StatementSchema;

impl TupleSchema for StatementSchema {
    type Role = Statement;

    fn matches(_: &Space, _: SpaceTuple) -> bool {
        true
    }
}

fn accepts_role(_: SetSpace<Role<Statement>>) {}

fn implicit_weakening(value: SetSpace<Exact<StatementSchema>>) {
    accepts_role(value);
}

fn main() {}
