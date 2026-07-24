use isl::Context;

fn main() {
    Context::with(|left| {
        Context::with(|right| {
            let _ = left.val(1) + right.val(2);
        });
    });
}
