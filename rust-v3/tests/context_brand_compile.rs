#[test]
fn context_brand_contracts() {
    let tests = trybuild::TestCases::new();
    tests.pass("tests/ui/context_brand/pass/*.rs");
    tests.compile_fail("tests/ui/context_brand/fail/*.rs");
}

#[cfg(feature = "polynomial")]
#[test]
fn polynomial_context_brand_contracts() {
    let tests = trybuild::TestCases::new();
    tests.pass("tests/ui/context_brand/polynomial/pass/*.rs");
    tests.compile_fail("tests/ui/context_brand/polynomial/fail/*.rs");
}
