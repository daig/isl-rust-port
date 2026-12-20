use isl::Context;

fn main() {
    let ctx = Context::new();
    let set = ctx.read_set("{ [i] }").unwrap();
    let other = set.clone();
    let _ = set.try_intersect(&other);
    let _ = ctx.try_read_set("{ [i] }");
}
