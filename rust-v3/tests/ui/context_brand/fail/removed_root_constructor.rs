use isl::{Context, Val};

fn old<'id>(ctx: &Context<'id>) {
    let _ = Val::from_i64(ctx, 1);
}

fn main() {}
