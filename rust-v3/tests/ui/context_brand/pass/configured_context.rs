use isl::{Context, ContextOptions};

fn main() {
    let enabled = Context::with_options(
        ContextOptions::default().with_schedule_serialize_sccs(true),
        |ctx| {
            let value = ctx.val(1);
            assert_eq!(value.to_i64(), Some(1));
            ctx.schedule_serialize_sccs()
        },
    );
    assert!(enabled);
}
