use isl::Context;

fn main() {
    Context::with(|outer| {
        let outer_value = outer.val_fraction(1, 2);
        let outer_id = outer.id("S");
        let outer_space = outer.set_space(0, 2);

        Context::with(|inner| {
            assert_eq!(outer_value, inner.val_fraction(1, 2));
            assert_ne!(outer_id, inner.id("S"));
            assert_eq!(outer_space, inner.set_space(0, 2));
        });

        assert_eq!(outer_value.to_i64(), None);
    });
}
