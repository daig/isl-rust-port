use isl::{Context, Printer};

fn main() {
    let ctx = Context::new();
    let mut buf = Vec::new();
    let printer = Printer::to_writer(&ctx, &mut buf);
    let _ = printer.get_str();
    let _ = printer.into_string();
}
