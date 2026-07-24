use isl::{AstExpr, Context};

fn main() {
    let _escaped = Context::with(|ctx| AstExpr::integer(ctx.val(1)).into_owned());
}
