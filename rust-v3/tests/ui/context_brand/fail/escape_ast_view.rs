use isl::{AstExpr, Context};

fn main() {
    let _escaped = Context::with(|ctx| {
        let expression = AstExpr::integer(ctx.val(1));
        expression.view()
    });
}
