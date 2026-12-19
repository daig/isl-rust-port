use isl::{Context, ContextOptions, OnError};

fn main() {
    let options = ContextOptions::default()
        .with_schedule_serialize_sccs(true)
        .with_on_error(OnError::Continue)
        .with_ast_iterator_type("long");

    let value = Context::with_configured(options, |ctx| {
        let value = ctx.val(1);
        assert_eq!(value.to_i64(), Some(1));
        assert!(ctx.schedule_serialize_sccs());
        assert_eq!(ctx.on_error(), OnError::Continue);
        assert_eq!(ctx.ast_iterator_type(), "long");
        ctx.set_schedule_serialize_sccs(false);
        ctx.set_max_operations(100);
        assert!(!value.ctx().schedule_serialize_sccs());
        assert_eq!(value.ctx().max_operations(), 100);
        value
    });
    assert_eq!(value.to_i64(), Some(1));
}
