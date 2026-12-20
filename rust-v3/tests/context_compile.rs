#[test]
fn context_contracts() {
    let tests = trybuild::TestCases::new();
    tests.pass("tests/ui/context/pass/*.rs");
    tests.compile_fail("tests/ui/context/fail/*.rs");
    #[cfg(feature = "polynomial")]
    tests.compile_fail("tests/ui/context/polynomial/fail/*.rs");
}

// trybuild can miss Cargo's feature fingerprint with nonstandard build paths.
// Check an explicit path dependency and require every expected diagnostic, so
// one missing export can't hide a leaked method or an unrelated build error.
#[cfg(not(all(feature = "polynomial", feature = "stream")))]
fn check_disabled_feature(case: &str) {
    use std::{fs, path::Path, process::Command};

    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let source = root.join("tests/ui/context").join(case);
    let dir = root.join("target/feature-contracts").join(case);
    fs::create_dir_all(&dir).unwrap();
    let features: Vec<_> = [
        ("stream", cfg!(feature = "stream")),
        ("polynomial", cfg!(feature = "polynomial")),
    ]
    .into_iter()
    .filter_map(|(name, enabled)| enabled.then_some(name))
    .collect();
    fs::write(
        dir.join("Cargo.toml"),
        format!(
            r#"
[workspace]
[package]
name = "feature-check"
version = "0.0.0"
edition = "2024"
[dependencies]
isl = {{ path = {root:?}, default-features = false, features = {features:?} }}
[[bin]]
name = "probe"
path = {:?}
"#,
            source.with_extension("rs")
        ),
    )
    .unwrap();
    let output = Command::new(env!("CARGO"))
        .current_dir(dir)
        .args(["check", "--offline", "--quiet", "--color=never"])
        .output()
        .unwrap();
    let errors = String::from_utf8(output.stderr).unwrap();
    assert!(!output.status.success(), "{case} unexpectedly compiled");
    let expected = fs::read_to_string(source.with_extension("stderr")).unwrap();
    let headings = |text: &str| {
        text.lines()
            .filter(|line| line.starts_with("error["))
            .map(|line| line.replace("isl::Context", "Context"))
            .collect::<Vec<_>>()
    };
    let required = headings(&expected);
    assert_ne!(required.len(), 0);
    assert_eq!(headings(&errors), required, "{errors}");
}

#[cfg(not(feature = "polynomial"))]
#[test]
fn no_polynomial_option_surface_contracts() {
    check_disabled_feature("no_polynomial/fail/bound_algorithm");
}

#[cfg(not(feature = "stream"))]
#[test]
fn no_stream_export() {
    check_disabled_feature("no_stream/fail/stream");
}
