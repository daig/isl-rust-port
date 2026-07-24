#!/usr/bin/env python3
"""Run durable C/Rust regressions for previously disproved exact-now rows."""

from __future__ import annotations

import os
import json
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
REFERENCE = ROOT / ".rust-port-completion" / "reference-build"
RUST_MANIFEST = ROOT / "rust-v2" / "Cargo.toml"
OUTPUT_BEGIN = b"__ISL_PHASE012_AUDIT_BEGIN__\n"
OUTPUT_END = b"__ISL_PHASE012_AUDIT_END__"


def run(argv: list[str | Path], *, env: dict[str, str] | None = None) -> bytes:
    result = subprocess.run(
        [os.fspath(part) for part in argv],
        cwd=ROOT,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        timeout=120,
        check=False,
    )
    if result.returncode:
        sys.stderr.buffer.write(result.stderr)
        raise SystemExit(f"command failed with {result.returncode}: {argv[0]}")
    return result.stdout


def run_streams(
    argv: list[str | Path], *, env: dict[str, str] | None = None
) -> tuple[bytes, bytes]:
    result = subprocess.run(
        [os.fspath(part) for part in argv],
        cwd=ROOT,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        timeout=120,
        check=False,
    )
    if result.returncode:
        sys.stderr.buffer.write(result.stderr)
        raise SystemExit(f"command failed with {result.returncode}: {argv[0]}")
    return result.stdout, result.stderr


def prove_downstream_quarantine(
    temporary: Path, *, env: dict[str, str], rust_target: Path
) -> None:
    project = temporary / "downstream-quarantine"
    source = project / "src" / "main.rs"
    source.parent.mkdir(parents=True)
    manifest = (
        "[package]\n"
        'name = "phase012-downstream-quarantine"\n'
        'version = "0.0.0"\n'
        'edition = "2024"\n'
        "publish = false\n\n"
        "[dependencies]\n"
        f"isl = {{ path = {json.dumps(os.fspath(ROOT / 'rust-v2'))} }}\n"
    )
    (project / "Cargo.toml").write_text(manifest, encoding="utf-8")

    def reject(label: str, text: str, required: tuple[str, ...]) -> None:
        source.write_text(text, encoding="utf-8")
        result = subprocess.run(
            [
                "cargo",
                "check",
                "--quiet",
                "--offline",
                "--manifest-path",
                project / "Cargo.toml",
            ],
            cwd=ROOT,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            timeout=120,
            check=False,
        )
        if result.returncode == 0:
            raise SystemExit(f"downstream quarantine probe unexpectedly compiled: {label}")
        diagnostic = result.stderr.decode("utf-8", errors="replace")
        missing = [fragment for fragment in required if fragment not in diagnostic]
        if missing:
            sys.stderr.buffer.write(result.stderr)
            raise SystemExit(
                f"downstream quarantine probe {label} lacked diagnostics for "
                + ", ".join(missing)
            )

    phase2_types = (
        "Aff",
        "MultiAff",
        "Constraint",
        "BasicMap",
        "Map",
        "BasicSet",
        "FixedBox",
        "Point",
        "Set",
        "StrideInfo",
    )
    reject(
        "Phase-2 root exports",
        "use isl::{"
        + ", ".join(phase2_types)
        + "};\nfn main() {}\n",
        phase2_types,
    )
    reject(
        "checkpoint budget",
        "use isl::Context;\n"
        "fn probe(ctx: &Context) {\n"
        "    let _ = ctx.with_checkpoint_budget(1, |_| ());\n"
        "    let _ = ctx.try_with_checkpoint_budget(1, |_| Ok::<(), ()>(()));\n"
        "}\nfn main() {}\n",
        ("with_checkpoint_budget", "try_with_checkpoint_budget", "private"),
    )
    reject(
        "LocalSpace relation methods",
        "use isl::LocalSpace;\n"
        "fn probe(local: LocalSpace) {\n"
        "    let _ = local.div(0);\n"
        "    let _ = local.lifting();\n"
        "}\nfn main() {}\n",
        ("div", "lifting", "private"),
    )

    feature_probe = subprocess.run(
        [
            "cargo",
            "check",
            "--quiet",
            "--offline",
            "--manifest-path",
            RUST_MANIFEST,
            "--features",
            "audit-internals",
        ],
        cwd=ROOT,
        env={**env, "CARGO_TARGET_DIR": os.fspath(rust_target)},
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        timeout=120,
        check=False,
    )
    if (
        feature_probe.returncode == 0
        or b"does not contain this feature: audit-internals"
        not in feature_probe.stderr
    ):
        sys.stderr.buffer.write(feature_probe.stderr)
        raise SystemExit("downstream-enableable audit-internals feature still exists")


def main() -> None:
    with tempfile.TemporaryDirectory(prefix="isl-phase012-regressions-") as raw:
        temporary = Path(raw)
        c_binary = temporary / "reference"
        rust_target = temporary / "cargo-target"
        gmp_cflags = (
            subprocess.check_output(["pkg-config", "--cflags", "gmp"], text=True)
            .strip()
            .split()
        )
        run(
            [
                REFERENCE / "libtool",
                "--mode=link",
                "--tag=CC",
                "cc",
                "-std=c11",
                "-I",
                ROOT / ".rust-port-completion" / "reference-src" / "include",
                "-I",
                ROOT / ".rust-port-completion" / "reference-src",
                "-I",
                REFERENCE,
                "-I",
                REFERENCE / "include",
                *gmp_cflags,
                HERE / "reference.c",
                HERE / "raw_basic.c",
                REFERENCE / "libisl.la",
                "-o",
                c_binary,
            ]
        )
        c_output = run([c_binary])

        env = os.environ.copy()
        env["CARGO_TARGET_DIR"] = os.fspath(rust_target)
        env["LC_ALL"] = "C"
        env["LANG"] = "C"
        env["RUSTFLAGS"] = "-Awarnings"
        prove_downstream_quarantine(temporary, env=env, rust_target=rust_target)
        test_output = run(
            [
                "cargo",
                "test",
                "--quiet",
                "--offline",
                "--manifest-path",
                RUST_MANIFEST,
                "--features",
                "polynomial",
                "--lib",
                "phase012_audit_stdout",
                "--",
                "--exact",
                "--ignored",
                "--nocapture",
            ],
            env=env,
        )
        start = test_output.find(OUTPUT_BEGIN)
        end = test_output.find(OUTPUT_END, start + len(OUTPUT_BEGIN))
        if start < 0 or end < 0:
            raise SystemExit("Rust audit output markers are missing")
        rust_output = test_output[start + len(OUTPUT_BEGIN) : end]

        if c_output != rust_output:
            (temporary / "c.out").write_bytes(c_output)
            (temporary / "rust.out").write_bytes(rust_output)
            diff = subprocess.run(
                ["diff", "-u", temporary / "c.out", temporary / "rust.out"],
                cwd=ROOT,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                check=False,
            )
            sys.stdout.buffer.write(diff.stdout)
            raise SystemExit("C/Rust regression output differs")

        c_dump = run_streams([c_binary, "dump"])
        _, rust_dump_stderr = run_streams(
            [
                "cargo",
                "test",
                "--quiet",
                "--offline",
                "--manifest-path",
                RUST_MANIFEST,
                "--features",
                "polynomial",
                "--lib",
                "phase012_audit_dump",
                "--",
                "--exact",
                "--ignored",
                "--nocapture",
            ],
            env=env,
        )
        rust_dump = (b"", rust_dump_stderr)
        if c_dump != rust_dump:
            (temporary / "c-dump.out").write_bytes(c_dump[0] + c_dump[1])
            (temporary / "rust-dump.out").write_bytes(
                rust_dump[0] + rust_dump[1]
            )
            diff = subprocess.run(
                [
                    "diff",
                    "-u",
                    temporary / "c-dump.out",
                    temporary / "rust-dump.out",
                ],
                cwd=ROOT,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                check=False,
            )
            sys.stdout.buffer.write(diff.stdout)
            raise SystemExit("C/Rust dump output differs")

    print(
        "phase012 regressions: PASS "
        "(downstream Phase-2/checkpoint/LocalSpace quarantine, "
        "isl_ctx allocation/abort/options, "
        "isl_id_alloc/get_hash/get_user/to_str, "
        "isl_id_list_foreach_scc, "
        "isl_val_eq/ne/pow2/get_d/chunks, "
        "isl_id/val/space/multi prefix parsing, "
        "isl_multi_val_plain_is_equal/is_equal, "
        "isl_multi_id_plain_is_equal, "
        "isl_space_add_dims/insert_dims/drop_dims/move_dims, "
        "complete Phase-1 isl_vec/isl_mat supported surfaces, "
        "isl_local_space/isl_multi_val dimension surgery, "
        "complete retained Phase-2 Aff/Constraint/Point/MultiAff/BasicSet/"
        "BasicMap/Set/Map intrinsic surfaces and dump rows)"
    )


if __name__ == "__main__":
    main()
