use isl::{CancelKind, Context, Format, Id, Printer, Value, WriteTo, YamlStyle};
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};

#[test]
fn context_abort_resume_and_scoped_budgets_are_observable() {
    let ctx = Context::new();
    ctx.abort();
    assert!(ctx.is_aborted());
    let aborted = ctx
        .with_max_operations(10, |scope| scope.check())
        .expect_err("aborted context must stop work");
    assert_eq!(aborted.kind, CancelKind::ContextAborted);

    ctx.resume();
    assert!(!ctx.is_aborted());
    let quota = ctx
        .with_max_operations(5, |scope| {
            scope.consume(3);
            scope.consume(3);
        })
        .expect_err("operation limit must stop work");
    assert_eq!(quota.kind, CancelKind::QuotaExceeded { limit: 5 });

    let token = ctx.cancel_token();
    token.cancel();
    assert!(token.is_cancelled());
    let cancelled = ctx
        .with_cancellation(&token, |scope| scope.check())
        .expect_err("cancelled token must stop work");
    assert_eq!(cancelled.kind, CancelKind::TokenCancelled);
}

#[test]
fn context_options_and_parse_errors_have_typed_owners() {
    let ctx = Context::new();
    assert!(!ctx.schedule_serialize_sccs());
    assert!(ctx.schedule_whole_component());
    ctx.set_schedule_serialize_sccs(true);
    ctx.set_schedule_whole_component(false);
    let clone = ctx.clone();
    assert!(clone.schedule_serialize_sccs());
    assert!(!clone.schedule_whole_component());

    assert!(ctx.ast_build_allow_else());
    assert_eq!(&*ctx.ast_iterator_type(), "int");
    assert_eq!(ctx.schedule_max_coefficient(), -1);
    assert!(ctx.tile_scale_tile_loops());
    ctx.set_ast_build_allow_else(false);
    ctx.set_ast_iterator_type("long");
    ctx.set_schedule_max_coefficient(32);
    ctx.set_tile_scale_tile_loops(false);
    assert!(!clone.ast_build_allow_else());
    assert_eq!(&*clone.ast_iterator_type(), "long");
    assert_eq!(clone.schedule_max_coefficient(), 32);
    assert!(!clone.tile_scale_tile_loops());

    let error = ctx.parse::<Id>("not an id!").expect_err("invalid id");
    assert_eq!(error.offset, 0);
    assert!(error.message.contains("invalid identifier"));
}

#[test]
fn ids_are_context_owned_interned_hashable_and_drop_user_payloads() {
    let ctx = Context::new();
    let first = Id::new(&ctx, "statement");
    let second: Id = ctx.parse("statement").unwrap();
    assert_eq!(first, second);
    assert_eq!(
        first.ctx().schedule_whole_component(),
        ctx.schedule_whole_component()
    );

    let mut left = DefaultHasher::new();
    let mut right = DefaultHasher::new();
    first.hash(&mut left);
    second.hash(&mut right);
    assert_eq!(left.finish(), right.finish());
    assert_eq!(first.to_string(), "statement");

    let tagged = Id::with_user(&ctx, "tagged", String::from("payload"));
    assert!(tagged.has_user());
    assert_eq!(tagged.user::<String>().map(String::as_str), Some("payload"));
}

#[test]
fn printer_configuration_notes_and_targets_are_observable() {
    let ctx = Context::new();
    let key = Id::new(&ctx, "key");
    let note = Id::new(&ctx, "note");
    let printer = Printer::to_string(&ctx)
        .format(Format::Isl)
        .yaml_style(YamlStyle::Flow)
        .indent(2)
        .indented_by(1)
        .with_indent_prefix("|")
        .with_prefix("<")
        .with_suffix(">")
        .int_width(4)
        .set_note(key.clone(), note.clone());
    assert_eq!(printer.output_format(), Format::Isl);
    assert_eq!(printer.current_yaml_style(), YamlStyle::Flow);
    assert_eq!(printer.indentation(), 3);
    assert!(printer.has_note(&key));
    assert_eq!(printer.note(&key), Some(&note));

    let output = printer
        .start_line()
        .print_int(7)
        .end_line()
        .write_str("done")
        .finish()
        .unwrap();
    assert_eq!(output, "|   <   7>\n|   <done>");

    let yaml = Printer::to_string(&ctx)
        .format(Format::Yaml)
        .yaml_style(YamlStyle::Flow)
        .print(&key)
        .unwrap()
        .finish()
        .unwrap();
    assert_eq!(yaml, "{ value: \"key\" }");

    let writer = Printer::to_writer(&ctx, Vec::<u8>::new())
        .print(&key)
        .unwrap()
        .finish()
        .unwrap();
    assert_eq!(writer, b"key");
    assert_eq!(key.write_to(Vec::new(), Format::Isl).unwrap(), b"key");
}

#[test]
fn value_parse_is_the_stream_object_dispatch_owner() {
    let ctx = Context::new();
    let set = Value::parse(&ctx, "{ A[i] : i >= 0 }").unwrap();
    assert!(matches!(set, Value::Set(_)));
    assert_eq!(
        set.ctx().schedule_whole_component(),
        ctx.schedule_whole_component()
    );

    let map = Value::parse(&ctx, "{ A[i] -> B[j] : j = i + 1 }").unwrap();
    assert!(matches!(map, Value::Map(_)));
    assert!(Value::parse(&ctx, "{ A[i]; A[i] -> B[j] }").is_err());
}
