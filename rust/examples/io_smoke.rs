use isl::{Context, Format, Printer, Set, Value};

fn main() {
    let ctx = Context::new();
    let set: Set = ctx.parse("[N] -> { A[i] : 0 <= i < N }").unwrap();
    let text = Printer::to_string(&ctx)
        .format(Format::Isl)
        .print(&set)
        .unwrap()
        .finish()
        .unwrap();
    let reparsed: Set = ctx.parse(&text).unwrap();
    assert!(set.is_equal(&reparsed));

    let dynamic = Value::parse(&ctx, "{ A[i] -> B[j] : j = i + 1 }").unwrap();
    assert!(matches!(dynamic, Value::Map(_)));

    let mut output = Vec::new();
    output = Printer::to_writer(&ctx, output)
        .format(Format::Latex)
        .print(&set)
        .unwrap()
        .finish()
        .unwrap();
    assert!(String::from_utf8(output).unwrap().contains("\\leq"));
}
