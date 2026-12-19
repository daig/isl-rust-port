use isl::{AstExpr, AstOp, Context};

fn main() {
    let _escaped = Context::with(|ctx| {
        let expr = AstExpr::integer(ctx.val(1));
        AstExpr::operation(AstOp::Minus, vec![expr.clone()]).replace_argument(0, expr)
    });
}
