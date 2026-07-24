use isl::Val;

fn shorten<'short, 'long: 'short>(value: Val<'long>, _: &'short ()) -> Val<'short> {
    value
}

fn main() {}
