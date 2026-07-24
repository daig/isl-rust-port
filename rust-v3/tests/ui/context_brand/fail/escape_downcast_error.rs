use isl::{AstExpr, AstNode, Context};

fn main() {
    let _escaped = Context::with(|ctx| {
        let node = AstNode::user(AstExpr::integer(ctx.val(1)));
        match node.try_into_mark() {
            Ok(_) => unreachable!(),
            Err(error) => error,
        }
    });
}
