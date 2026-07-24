use isl::{AstExpr, AstOp, Context};

fn main() {
    Context::with(|left| {
        let lhs = AstExpr::integer(left.val(1));
        Context::with(|right| {
            let rhs = AstExpr::integer(right.val(2));
            let _ = AstExpr::operation(AstOp::Add, vec![lhs, rhs]);
        });
    });
}
