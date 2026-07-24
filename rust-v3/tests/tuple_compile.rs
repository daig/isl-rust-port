#[test]
fn tuple_type_contracts() {
    let tests = trybuild::TestCases::new();
    tests.pass("tests/ui/tuple/pass/*.rs");
    tests.compile_fail("tests/ui/tuple/fail/*.rs");
}
