#![cfg(all(feature = "polynomial", feature = "stream"))]

use std::path::Path;
use std::process::Command;

#[test]
fn api_ledger_matches_current_rustdoc_surface() {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let target_dir = manifest_dir.join("target/ledger-doc");

    let doc_status = Command::new(env!("CARGO"))
        .current_dir(manifest_dir)
        .args([
            "doc",
            "--offline",
            "--no-deps",
            "--all-features",
            "--quiet",
            "--target-dir",
        ])
        .arg(&target_dir)
        .status()
        .expect("spawn cargo doc for ledger check");
    assert!(doc_status.success(), "cargo doc failed during ledger check");

    let script = manifest_dir.join("scripts/gen_api_ledger.py");
    let doc_dir = target_dir.join("doc/isl");
    let ledger = manifest_dir.join("docs/api-ledger.md");

    let output = Command::new("python3")
        .arg(&script)
        .arg("--doc-dir")
        .arg(&doc_dir)
        .arg("--out")
        .arg(&ledger)
        .arg("--check")
        .output()
        .expect("spawn gen_api_ledger.py");

    assert!(
        output.status.success(),
        "API ledger drift detected:\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
}
