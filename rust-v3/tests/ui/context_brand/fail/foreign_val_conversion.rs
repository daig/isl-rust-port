use isl::Context;

fn main() {
    Context::with(|left| {
        Context::with(|right| {
            let foreign = right.val(1);
            let _ = left.val(foreign);
        });
    });
}
