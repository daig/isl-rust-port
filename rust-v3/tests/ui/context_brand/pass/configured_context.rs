use isl::{Context, ContextOptions};

fn main() {
    let error = ContextOptions::default()
        .with_schedule_serialize_sccs(true)
        .unwrap_err();
    assert_eq!(error.setter(), "with_schedule_serialize_sccs");

    let enabled = Context::with_options(ContextOptions::default(), |ctx| {
        let value = ctx.val(1);
        assert_eq!(value.to_i64(), Some(1));
        ctx.schedule_separate_components()
    });
    assert!(enabled);
}
