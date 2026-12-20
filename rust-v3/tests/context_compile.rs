#[test]
fn context_contracts() {
    let tests = trybuild::TestCases::new();
    tests.pass("tests/ui/context/pass/*.rs");
    tests.compile_fail("tests/ui/context/fail/*.rs");
}

#[cfg(not(feature = "polynomial"))]
#[test]
fn no_polynomial_option_surface_contracts() {
    let tests = trybuild::TestCases::new();
    tests.compile_fail("tests/ui/context/no_polynomial/fail/*.rs");
}

#[cfg(not(feature = "stream"))]
#[test]
fn no_stream_export() {
    trybuild::TestCases::new().compile_fail("tests/ui/context/no_stream/fail/*.rs");
}
