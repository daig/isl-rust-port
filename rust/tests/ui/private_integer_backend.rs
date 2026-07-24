use isl::{Context, Val};

fn main() {
    let ctx = Context::new();
    let value = Val::one(&ctx);
    let _ = value.value;
}
