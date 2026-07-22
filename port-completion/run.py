#!/usr/bin/env python3
"""Independent completion gate for the Rust isl port."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
HARNESS = ROOT / "port-completion"
EXPECTED_API_COUNT = 2593
EXPECTED_API_SHA256 = "7ee9c0d750c9bed17bc00b8c692d3316acb071c8cc0c84c30757ccd64c451653"
DEPRECATED_API = {
    "isl_map_align_divs",
    "isl_set_align_divs",
    "isl_space_drop_inputs",
    "isl_space_drop_outputs",
    "isl_space_extend",
    "isl_space_match",
}
CXX_HEADERS = {
    "cpp.h",
    "cpp-checked.h",
    "cpp-checked-conversion.h",
    "typed_cpp.h",
}
REQUIRED_BINS = (
    "isl_port_parity",
    "isl_codegen",
    "isl_flow",
    "isl_schedule",
    "isl_pip",
    "isl_bound",
    "isl_cat",
    "isl_closure",
)
REQUIRED_CONTRACT_TESTS = (
    "cow_clone_isolation",
    "context_is_thread_confined",
    "cancel_token_cross_thread",
    "operation_quota_cancels",
    "parse_error_is_result",
    "space_mismatch_panics",
    "fallible_callback_error_roundtrips",
    "borrowed_callback_needs_no_static",
    "iterator_early_exit",
    "space_equality_matches_reference",
    "typed_tuple_mismatch_compile_fail",
    "typed_widening_is_explicit",
    "dimension_selectors_preserve_other_tuple",
    "printer_io_error_roundtrips",
    "integer_backend_is_private",
    "rug_large_coefficients",
    "heterogeneous_union_arities",
    "reference_parse_corpus",
    "ported_reference_regressions",
)
PIP_INPUTS = (
    "boulet.pip", "brisebarre.pip", "cg1.pip", "esced.pip", "ex2.pip",
    "ex.pip", "exist.pip", "exist2.pip", "fimmel.pip", "max.pip",
    "negative.pip", "seghir-vd.pip", "small.pip", "sor1d.pip",
    "square.pip", "sven.pip", "tobi.pip",
)
BOUND_INPUTS = (
    "basicLinear2.pwqp", "basicLinear.pwqp",
    "basicTestParameterPosNeg.pwqp", "basicTest.pwqp", "devos.pwqp",
    "equality1.pwqp", "equality2.pwqp", "equality3.pwqp",
    "equality4.pwqp", "equality5.pwqp", "faddeev.pwqp",
    "linearExample.pwqp", "neg.pwqp", "philippe3vars3pars.pwqp",
    "philippe3vars.pwqp", "philippeNeg.pwqp",
    "philippePolynomialCoeff1P.pwqp", "philippePolynomialCoeff.pwqp",
    "philippe.pwqp", "product.pwqp", "split.pwqp", "test3Deg3Var.pwqp",
    "toplas.pwqp", "unexpanded.pwqp",
)


class GateFailure(RuntimeError):
    pass


def log(message: str) -> None:
    print(f"[completion] {message}", flush=True)


def command(
    argv: list[str | os.PathLike[str]],
    *,
    cwd: Path | None = None,
    input_bytes: bytes | None = None,
    capture: bool = False,
    check: bool = True,
    env: dict[str, str] | None = None,
    timeout: int = 600,
) -> subprocess.CompletedProcess[bytes]:
    rendered = [os.fspath(part) for part in argv]
    result = subprocess.run(
        rendered,
        cwd=cwd,
        input=input_bytes,
        env=env,
        stdout=subprocess.PIPE if capture else None,
        stderr=subprocess.PIPE if capture else None,
        timeout=timeout,
    )
    if check and result.returncode:
        detail = ""
        if capture:
            detail = (
                "\nstdout:\n" + result.stdout.decode(errors="replace")[-8000:]
                + "\nstderr:\n" + result.stderr.decode(errors="replace")[-8000:]
            )
        raise GateFailure(
            f"command failed ({result.returncode}): {shlex.join(rendered)}{detail}"
        )
    return result


def c_api_inventory() -> tuple[list[str], set[str]]:
    headers = sorted(
        path
        for path in (ROOT / "include" / "isl").glob("*.h")
        if path.name not in CXX_HEADERS
    )
    text = "\n".join(path.read_text() for path in headers)
    text = re.sub(r"/\*.*?\*/", " ", text, flags=re.S)
    text = re.sub(r"//.*", " ", text)
    symbols = sorted(set(re.findall(r"\b(isl_[A-Za-z0-9_]+)\s*\(", text)))
    exported = set(
        re.findall(
            r"__isl_export[^;{}]*?\b(isl_[A-Za-z0-9_]+)\s*\(",
            text,
            flags=re.S,
        )
    )
    digest = hashlib.sha256(("\n".join(symbols) + "\n").encode()).hexdigest()
    if len(symbols) != EXPECTED_API_COUNT or digest != EXPECTED_API_SHA256:
        raise GateFailure(
            "C API baseline drifted: "
            f"found {len(symbols)} symbols with sha256 {digest}; expected "
            f"{EXPECTED_API_COUNT} and {EXPECTED_API_SHA256}"
        )
    return symbols, exported


def source_fingerprint() -> str:
    digest = hashlib.sha256()
    paths = [ROOT / "configure.ac", ROOT / "Makefile.am"]
    paths.extend(sorted(ROOT.glob("*.c")))
    paths.extend(sorted(ROOT.glob("*.h")))
    paths.extend(sorted((ROOT / "include" / "isl").glob("*.h")))
    paths.append(HARNESS / "reference_oracle.c")
    paths.append(HARNESS / "reference_oracle_capabilities.h")
    for path in paths:
        digest.update(path.relative_to(ROOT).as_posix().encode())
        digest.update(b"\0")
        digest.update(path.read_bytes())
        digest.update(b"\0")
    return digest.hexdigest()


def reference_configure_env() -> dict[str, str]:
    env = os.environ.copy()
    for prefix in (Path("/opt/homebrew"), Path("/usr/local")):
        if not (prefix / "include" / "gmp.h").is_file():
            continue
        include = f"-I{prefix / 'include'}"
        library = f"-L{prefix / 'lib'}"
        env["CPPFLAGS"] = f"{include} {env.get('CPPFLAGS', '')}".strip()
        env["LDFLAGS"] = f"{library} {env.get('LDFLAGS', '')}".strip()
        break
    return env


def prepare_reference(explicit_build: Path | None) -> Path:
    if explicit_build is not None:
        build = explicit_build.resolve()
        require_reference_binaries(build)
        return build

    fingerprint = source_fingerprint()
    cache = ROOT / ".rust-port-completion"
    source = cache / "reference-src"
    build = cache / "reference-build"
    stamp = cache / "reference-stamp"
    oracle = build / executable_name("isl_port_reference_oracle")
    if stamp.is_file() and stamp.read_text().strip() == fingerprint and oracle.is_file():
        log(f"using cached C reference build at {build}")
        require_reference_binaries(build)
        return build

    log("building and validating isolated C reference implementation")
    if cache.exists():
        shutil.rmtree(cache)
    cache.mkdir(parents=True)
    ignore = shutil.ignore_patterns(
        ".git", ".rust-port-completion", "rust", "target", "*.o", "*.lo",
        "*.la", ".deps", ".libs", "autom4te.cache",
    )
    shutil.copytree(ROOT, source, ignore=ignore)
    makefile = source / "Makefile.am"
    with makefile.open("a") as output:
        output.write(
            "\nnoinst_PROGRAMS += isl_port_reference_oracle\n"
            "isl_port_reference_oracle_SOURCES = "
            "port-completion/reference_oracle.c\n"
            "isl_port_reference_oracle_LDFLAGS = @MP_LDFLAGS@\n"
            "isl_port_reference_oracle_LDADD = libisl.la @MP_LIBS@\n"
        )
    command(["autoreconf", "-i"], cwd=source, timeout=300)
    build.mkdir()
    configured = command(
        [source / "configure", "--with-int=gmp"],
        cwd=build,
        capture=True,
        check=False,
        env=reference_configure_env(),
        timeout=300,
    )
    if configured.returncode:
        log("system GMP headers unavailable; using bundled imath for the C oracle")
        shutil.rmtree(build)
        build.mkdir()
        command(
            [source / "configure", "--with-int=imath"],
            cwd=build,
            timeout=300,
        )
    jobs = str(max(1, os.cpu_count() or 1))
    command([os.environ.get("MAKE", "make"), "-j", jobs], cwd=build, timeout=1200)
    command(
        [os.environ.get("MAKE", "make"), "-j", jobs, "check"],
        cwd=build,
        timeout=1800,
    )
    require_reference_binaries(build)
    stamp.write_text(fingerprint + "\n")
    return build


def executable_name(name: str) -> str:
    return name + (".exe" if os.name == "nt" else "")


def require_reference_binaries(build: Path) -> None:
    required = (
        "isl_port_reference_oracle", "isl_flow_cmp", "isl_schedule_cmp",
        "isl_cat", "isl_closure",
    )
    missing = [name for name in required if not (build / executable_name(name)).is_file()]
    if missing:
        raise GateFailure(
            f"reference build {build} lacks binaries: {', '.join(missing)}"
        )


def load_cases() -> list[dict[str, object]]:
    document = json.loads((HARNESS / "cases.json").read_text())
    if document.get("schema") != 1 or not isinstance(document.get("cases"), list):
        raise GateFailure("port-completion/cases.json has an unsupported schema")
    cases = document["cases"]
    names = [case.get("name") for case in cases]
    if len(names) != len(set(names)) or any(not isinstance(name, str) for name in names):
        raise GateFailure("differential case names must be unique strings")
    operations = {case.get("op") for case in cases}
    required_operations = {
        "aff.eval",
        "map.project_out",
        "map.transitive_closure",
        "multi_aff.add",
        "pw_aff.cond",
        "pw_multi_aff.add",
        "pw_qpolynomial.bound_max",
        "pw_qpolynomial.bound_min",
        "qpolynomial.identity",
        "set.affine_hull",
        "set.coalesce",
        "set.convex_hull",
        "set.count_val",
        "set.detect_equalities",
        "set.identity",
        "set.is_disjoint",
        "set.is_equal",
        "set.is_subset",
        "set.lexmax",
        "set.lexmin",
        "set.project_out",
        "set.remove_redundancies",
        "set.sample_valid",
        "union_pw_aff.add",
        "union_pw_multi_aff.add",
    }
    missing_operations = sorted(required_operations - operations)
    if missing_operations:
        raise GateFailure(
            "differential matrix lacks required operations: "
            + ", ".join(missing_operations)
        )
    required_edges = {
        "cancellation": "context-cancellation-state",
        "context option": "context-option-state",
        "disjunction": "pw-qpolynomial-disjunctive-add",
        "empty": "set-empty-query",
        "high dimension": "set-high-dimensional-normalization",
        "local division": "set-sample-local-division",
        "malformed input": "invalid-set-syntax",
        "NaN": "qpolynomial-nan",
        "negative infinity": "val-negative-infinity",
        "parameter": "pw-qpolynomial-parametric-affine-bound-min",
        "positive infinity": "val-positive-infinity",
        "rational": "qpolynomial-term-evaluation-parametric-rational",
        "space mismatch": "aff-eval-space-mismatch",
        "unbounded": "pw-qpolynomial-unbounded-min",
    }
    case_names = set(names)
    missing_edges = [
        edge for edge, case_name in required_edges.items()
        if case_name not in case_names
    ]
    if missing_edges:
        raise GateFailure(
            "differential matrix lacks required edge classes: "
            + ", ".join(missing_edges)
        )
    return cases


def materialize_case(case: dict[str, object], directory: Path) -> list[Path]:
    args = case.get("args")
    if not isinstance(args, list) or any(not isinstance(arg, str) for arg in args):
        raise GateFailure(f"case {case.get('name')} has invalid args")
    paths = []
    for index, value in enumerate(args):
        path = directory / f"arg-{index}"
        path.write_text(value)
        paths.append(path)
    return paths


def invoke_oracle(binary: Path, case: dict[str, object], args: list[Path]) -> subprocess.CompletedProcess[bytes]:
    op = case.get("op")
    if not isinstance(op, str):
        raise GateFailure(f"case {case.get('name')} has no operation")
    return command(
        [binary, "eval", op, *args], capture=True, check=False, timeout=60
    )


def verify_reference_cases(build: Path, cases: list[dict[str, object]]) -> None:
    log(f"validating {len(cases)} independent oracle cases against C isl")
    oracle = build / executable_name("isl_port_reference_oracle")
    with tempfile.TemporaryDirectory(prefix="isl-reference-cases-") as temporary:
        root = Path(temporary)
        for index, case in enumerate(cases):
            case_dir = root / str(index)
            case_dir.mkdir()
            args = materialize_case(case, case_dir)
            result = invoke_oracle(oracle, case, args)
            expected = case.get("result")
            name = case["name"]
            if expected == "error":
                if result.returncode == 0:
                    raise GateFailure(f"oracle case {name} was expected to fail")
                continue
            if result.returncode:
                raise GateFailure(
                    f"oracle case {name} failed ({result.returncode}): "
                    + result.stderr.decode(errors="replace")
                )
            if expected == "bool":
                if result.stdout.strip() not in (b"true", b"false"):
                    raise GateFailure(f"oracle case {name} returned an invalid bool")
                continue
            result_file = case_dir / "result"
            result_file.write_bytes(result.stdout)
            compared = command(
                [oracle, "compare", str(expected), result_file, result_file],
                capture=True,
                check=False,
                timeout=60,
            )
            if compared.returncode:
                raise GateFailure(f"oracle case {name} produced an unparsable result")


def cargo_metadata(rust_root: Path) -> dict[str, object]:
    result = command(
        ["cargo", "metadata", "--format-version", "1", "--no-deps"],
        cwd=rust_root,
        capture=True,
        timeout=120,
    )
    return json.loads(result.stdout)


def verify_pure_rust(rust_root: Path, metadata: dict[str, object]) -> None:
    forbidden_sources = []
    for path in rust_root.rglob("*"):
        if "target" in path.parts or not path.is_file():
            continue
        if path.suffix.lower() in {".c", ".cc", ".cpp", ".cxx"}:
            forbidden_sources.append(path.relative_to(rust_root).as_posix())
    if forbidden_sources:
        raise GateFailure(
            "Rust port contains C/C++ implementation sources: "
            + ", ".join(forbidden_sources[:20])
        )

    packages = metadata.get("packages", [])
    package_names = {str(package.get("name", "")).lower() for package in packages}
    forbidden_packages = sorted(
        name for name in package_names
        if name in {"isl-sys", "libisl", "isl-sys2"} or name.startswith("isl-sys-")
    )
    if forbidden_packages:
        raise GateFailure(
            "Rust port depends on a C isl binding package: "
            + ", ".join(forbidden_packages)
        )

    forbidden_patterns = (
        re.compile(r"extern\s+\"C\""),
        re.compile(r"#\s*\[\s*link\s*\([^]]*\bisl\b", re.I),
        re.compile(r"(?:pkg[_-]?config|vcpkg)[^\n]*\bisl\b", re.I),
    )
    for path in rust_root.rglob("*"):
        if "target" in path.parts or not path.is_file():
            continue
        if path.suffix not in {".rs", ".toml"}:
            continue
        text = path.read_text(errors="replace")
        if any(pattern.search(text) for pattern in forbidden_patterns):
            raise GateFailure(
                f"Rust port contains a forbidden C-isl integration pattern in "
                f"{path.relative_to(rust_root)}"
            )

    forbidden_engine_patterns = (
        re.compile(r"\bz3(?:rs)?\b", re.I),
        re.compile(r"\b(?:struct|enum|type)\s+Formula\b"),
        re.compile(r"\b(?:from_formula|to_formula)\b"),
    )
    for path in rust_root.rglob("*"):
        if "target" in path.parts or not path.is_file():
            continue
        if path.suffix not in {".rs", ".toml", ".lock"}:
            continue
        text = path.read_text(errors="replace")
        if any(pattern.search(text) for pattern in forbidden_engine_patterns):
            raise GateFailure(
                "Rust port retains a forbidden solver or semantic Formula engine in "
                f"{path.relative_to(rust_root)}"
            )



def rust_test_names(rust_root: Path) -> set[str]:
    log("collecting Rust contract tests")
    result = command(
        [
            "cargo", "test", "--workspace", "--all-features", "--",
            "--list", "--format", "terse",
        ],
        cwd=rust_root,
        capture=True,
        timeout=1200,
    )
    text = result.stdout.decode(errors="replace")
    return {
        match.group(1).strip()
        for line in text.splitlines()
        if (match := re.match(r"^(.*): test$", line.strip()))
    }


def resolve_test(name: str, available: set[str]) -> bool:
    return name in available or any(test.endswith("::" + name) for test in available)

def rust_test_bodies(rust_root: Path) -> dict[str, str]:
    """Return source regions for named #[test] functions."""
    bodies: dict[str, str] = {}
    pattern = re.compile(
        r"(?m)^\s*#\[test\]\s*\n"
        r"(?:\s*#\[[^\n]+\]\s*\n)*"
        r"\s*fn\s+([A-Za-z_]\w*)\s*\("
    )
    for path in rust_root.rglob("*.rs"):
        if "target" in path.parts:
            continue
        source = path.read_text()
        matches = list(pattern.finditer(source))
        for position, match in enumerate(matches):
            end = matches[position + 1].start() if position + 1 < len(matches) else len(source)
            bodies[match.group(1)] = source[match.start():end]
    return bodies


def test_exercises_path(rust_path: str, body: str) -> bool:
    """Reject a symbol-name match unless its mapped Rust operation occurs in the test."""
    methods = [
        method
        for method in re.findall(r"::([a-z][A-Za-z0-9_]*)", rust_path)
        if method != "ops"
    ]
    if any(
        not re.search(r"(?:\.|::)" + re.escape(method) + r"\b", body)
        for method in methods
    ):
        return False
    for operator, token in {"Add": "+", "Sub": "-", "Mul": "*", "Neg": "-"}.items():
        if f"std::ops::{operator}" in rust_path and token not in body:
            return False
    variants = re.findall(r"isl::Value::([A-Z][A-Za-z0-9_]*)", rust_path)
    return all(f"Value::{variant}" in body for variant in variants)


def verify_api_coverage(
    rust_root: Path,
    symbols: list[str],
    exported: set[str],
    tests: set[str],
) -> None:
    path = rust_root / "api-coverage.tsv"
    if not path.is_file():
        raise GateFailure(
            "missing rust/api-coverage.tsv; every C header symbol needs a disposition, "
            "Rust path, and exercising test"
        )
    lines = path.read_text().splitlines()
    expected_header = "c_symbol\tdisposition\trust_path\ttest"
    if not lines or lines[0] != expected_header:
        raise GateFailure(f"{path} must start with {expected_header!r}")
    rows: dict[str, tuple[str, str, str]] = {}
    order = []
    for number, line in enumerate(lines[1:], 2):
        if not line or line.startswith("#"):
            continue
        fields = line.split("\t")
        if len(fields) != 4:
            raise GateFailure(f"{path}:{number}: expected four tab-separated fields")
        symbol, disposition, rust_path, test = fields
        if symbol in rows:
            raise GateFailure(f"{path}:{number}: duplicate symbol {symbol}")
        rows[symbol] = (disposition, rust_path, test)
        order.append(symbol)
    missing = sorted(set(symbols) - rows.keys())
    extra = sorted(rows.keys() - set(symbols))
    if missing or extra:
        raise GateFailure(
            f"API coverage mismatch: {len(missing)} missing, {len(extra)} extra"
            + (f"; first missing: {', '.join(missing[:10])}" if missing else "")
            + (f"; first extra: {', '.join(extra[:10])}" if extra else "")
        )
    if order != sorted(order):
        raise GateFailure("rust/api-coverage.tsv rows must be sorted by C symbol")

    allowed = {"proven", "transformed", "omitted", "missing", "deprecated"}
    test_bodies = rust_test_bodies(rust_root)
    bad_tests = set()
    bad_evidence = []
    for symbol in symbols:
        disposition, rust_path, test = rows[symbol]
        if disposition not in allowed:
            raise GateFailure(f"{symbol}: invalid disposition {disposition!r}")
        if disposition == "deprecated":
            if symbol not in DEPRECATED_API:
                raise GateFailure(f"{symbol}: only C-deprecated APIs may be marked deprecated")
            if rust_path != "-" or test != "-":
                raise GateFailure(f"{symbol}: deprecated rows must use '-' for path and test")
            continue
        if symbol in DEPRECATED_API:
            raise GateFailure(f"{symbol}: deprecated C API must use disposition 'deprecated'")
        if disposition in {"omitted", "missing"}:
            if rust_path != "-" or test != "-":
                raise GateFailure(
                    f"{symbol}: {disposition} rows must use '-' for path and test"
                )
            continue
        if not rust_path or rust_path == "-" or not test or test == "-":
            raise GateFailure(f"{symbol}: proven/transformed rows require a path and test")
        if not rust_path.startswith("isl::"):
            raise GateFailure(f"{symbol}: Rust path must start with isl::")
        if not resolve_test(test, tests):
            bad_tests.add(test)
        elif not test_exercises_path(rust_path, test_bodies.get(test, "")):
            bad_evidence.append((symbol, rust_path, test))
    if bad_tests:
        raise GateFailure(
            "API coverage references tests not reported by cargo test -- --list: "
            + ", ".join(sorted(bad_tests)[:20])
        )
    if bad_evidence:
        symbol, rust_path, test = bad_evidence[0]
        raise GateFailure(
            f"{symbol}: {test!r} does not directly exercise mapped Rust path {rust_path!r}"
        )

    missing_contracts = [
        name for name in REQUIRED_CONTRACT_TESTS if not resolve_test(name, tests)
    ]
    if missing_contracts:
        raise GateFailure(
            "missing required architecture contract tests: "
            + ", ".join(missing_contracts)
        )
    log(f"API gate covers all {len(symbols)} C header symbols")

def verify_core_provenance(rust_root: Path) -> None:
    path = rust_root / "core-provenance.tsv"
    if not path.is_file():
        raise GateFailure("missing rust/core-provenance.tsv")
    lines = [
        line for line in path.read_text().splitlines()
        if line and not line.startswith("#")
    ]
    expected_header = (
        "rust_operation\tc_authority\tc_entry_points_or_templates\t"
        "retained_invariant\tcontract_evidence"
    )
    if not lines or lines[0] != expected_header:
        raise GateFailure("rust/core-provenance.tsv has an invalid header")
    rows = [line.split("\t") for line in lines[1:]]
    if any(len(row) != 5 or any(not field or field == "-" for field in row) for row in rows):
        raise GateFailure("every core provenance row requires all five evidence fields")
    operations = [row[0] for row in rows]
    if len(operations) != len(set(operations)):
        raise GateFailure("rust/core-provenance.tsv contains duplicate Rust operations")
    required_families = {
        "int::", "IntVec::", "IntMatrix::", "merge_div_matrices",
        "BasicMapData::", "Tableau::", "integer_sample", "integer_optimize",
        "RelationData::", "Map::transitive_closure", "NativeAff::", "PwAff::",
        "MultiAff_", "UnionPwAff_", "NativePoly::", "NativeQPolynomial::",
        "QPolynomial::", "PwQPolynomial::", "QPolynomialFold_",
        "UnionPwQPolynomial_",
    }
    missing = sorted(
        family for family in required_families
        if not any(operation.startswith(family) for operation in operations)
    )
    if missing:
        raise GateFailure(
            "core provenance lacks native operation families: " + ", ".join(missing)
        )
    log(f"core provenance records {len(rows)} native operation families")



def target_directory(metadata: dict[str, object]) -> Path:
    value = metadata.get("target_directory")
    if not isinstance(value, str):
        raise GateFailure("cargo metadata did not report target_directory")
    return Path(value)


def rust_binaries(target: Path) -> dict[str, Path]:
    binaries = {
        name: target / "release" / executable_name(name) for name in REQUIRED_BINS
    }
    missing = [name for name, path in binaries.items() if not path.is_file()]
    if missing:
        raise GateFailure("Rust release build lacks binaries: " + ", ".join(missing))
    return binaries


def verify_rust_cases(
    build: Path,
    parity: Path,
    cases: list[dict[str, object]],
) -> None:
    log(f"differential-testing {len(cases)} core algebra and error cases")
    oracle = build / executable_name("isl_port_reference_oracle")
    with tempfile.TemporaryDirectory(prefix="isl-rust-cases-") as temporary:
        root = Path(temporary)
        for index, case in enumerate(cases):
            case_dir = root / str(index)
            case_dir.mkdir()
            args = materialize_case(case, case_dir)
            reference = invoke_oracle(oracle, case, args)
            rust = invoke_oracle(parity, case, args)
            expected = case["result"]
            name = case["name"]
            if expected == "error":
                if reference.returncode == 0:
                    raise GateFailure(f"reference unexpectedly accepted error case {name}")
                if rust.returncode == 0:
                    raise GateFailure(f"Rust unexpectedly accepted error case {name}")
                continue
            if reference.returncode:
                raise GateFailure(f"reference failed valid case {name}")
            if rust.returncode:
                raise GateFailure(
                    f"Rust failed valid case {name} ({rust.returncode}): "
                    + rust.stderr.decode(errors="replace")
                )
            if expected == "bool":
                if rust.stdout.strip() != reference.stdout.strip():
                    raise GateFailure(
                        f"case {name}: Rust returned {rust.stdout.strip()!r}, "
                        f"reference returned {reference.stdout.strip()!r}"
                    )
                continue
            reference_file = case_dir / "reference"
            rust_file = case_dir / "rust"
            reference_file.write_bytes(reference.stdout)
            rust_file.write_bytes(rust.stdout)
            compared = command(
                [oracle, "compare", str(expected), reference_file, rust_file],
                capture=True,
                check=False,
                timeout=60,
            )
            if compared.returncode:
                raise GateFailure(
                    f"case {name}: semantic mismatch\nreference: "
                    + reference.stdout.decode(errors="replace")
                    + "Rust: " + rust.stdout.decode(errors="replace")
                )


def normalized_whitespace(data: bytes) -> bytes:
    return re.sub(rb"\s+", b" ", data).strip()


def first_printed_object(data: bytes) -> bytes:
    return next(
        (line.strip() for line in data.splitlines() if line.strip() and not line.lstrip().startswith(b"#")),
        b"",
    )


def run_with_input(binary: Path, args: list[str], source: Path | bytes) -> subprocess.CompletedProcess[bytes]:
    data = source.read_bytes() if isinstance(source, Path) else source
    return command([binary, *args], input_bytes=data, capture=True, check=False, timeout=120)


def require_success(result: subprocess.CompletedProcess[bytes], label: str) -> None:
    if result.returncode:
        raise GateFailure(
            f"{label} failed ({result.returncode})\nstdout:\n"
            + result.stdout.decode(errors="replace")[-4000:]
            + "\nstderr:\n" + result.stderr.decode(errors="replace")[-4000:]
        )


def verify_codegen(binary: Path) -> None:
    inputs = [ROOT / "test_inputs" / "codegen" / "atomic.st"]
    log("smoke-checking code generation after the core cutover")
    for source in inputs:
        expected = source.with_suffix(".c")
        result = run_with_input(binary, [], source)
        require_success(result, f"isl_codegen on {source.relative_to(ROOT)}")
        if normalized_whitespace(result.stdout) != normalized_whitespace(expected.read_bytes()):
            raise GateFailure(f"isl_codegen differs from {expected.relative_to(ROOT)}")


def verify_flow(binary: Path, build: Path) -> None:
    inputs = [ROOT / "test_inputs" / "flow" / "single_source.ai"]
    comparator = build / executable_name("isl_flow_cmp")
    log("smoke-checking flow analysis after the core cutover")
    with tempfile.TemporaryDirectory(prefix="isl-flow-") as temporary:
        output = Path(temporary) / "actual.flow"
        for source in inputs:
            result = run_with_input(binary, [], source)
            require_success(result, f"isl_flow on {source.relative_to(ROOT)}")
            output.write_bytes(result.stdout)
            expected = source.with_suffix(".flow")
            compared = command(
                [comparator, expected, output], capture=True, check=False, timeout=60
            )
            if compared.returncode:
                raise GateFailure(f"isl_flow differs from {expected.relative_to(ROOT)}")


def schedule_options(source: Path) -> list[str]:
    for line in source.read_text().splitlines():
        if "OPTIONS:" in line:
            return shlex.split(line.split("OPTIONS:", 1)[1])
    return []


def verify_schedule(binary: Path, _build: Path) -> None:
    inputs = [ROOT / "test_inputs" / "schedule" / "flat1.sc"]
    log("smoke-checking scheduling after the core cutover in both component modes")
    for source in inputs:
        options = schedule_options(source)
        for mode in ("--schedule-whole-component", "--no-schedule-whole-component"):
            result = run_with_input(binary, [mode, *options], source)
            require_success(result, f"isl_schedule {mode} on {source.relative_to(ROOT)}")


def verify_pip(binary: Path) -> None:
    inputs = ("brisebarre.pip",)
    log("smoke-checking PIP in each output and context mode")
    for name in inputs:
        source = ROOT / "test_inputs" / name
        for output_format in ("set", "affine"):
            for context in ("gbr", "lexmin"):
                args = [f"--format={output_format}", f"--context={context}", "-T"]
                result = run_with_input(binary, args, source)
                require_success(result, f"isl_pip {' '.join(args)} on {name}")


def verify_bound(binary: Path) -> None:
    log(f"running {len(BOUND_INPUTS) * 2} polynomial-bound self-checks")
    for name in BOUND_INPUTS:
        source = ROOT / "test_inputs" / name
        for method in ("bernstein", "range"):
            args = ["-T", f"--bound={method}"]
            result = run_with_input(binary, args, source)
            require_success(result, f"isl_bound {' '.join(args)} on {name}")


def verify_small_clis(binaries: dict[str, Path], build: Path) -> None:
    samples = (
        b"{ S[i] : 0 <= i <= 10 and i % 2 = 0 }\n",
        b"{ A[i] -> B[j] : j = 2i + 1 }\n",
        b"[n] -> { [i] -> [i + n] : 0 <= i <= n }\n",
    )
    reference_cat = build / executable_name("isl_cat")
    for index, sample in enumerate(samples):
        reference = run_with_input(reference_cat, [], sample)
        rust = run_with_input(binaries["isl_cat"], [], sample)
        require_success(reference, f"reference isl_cat sample {index}")
        require_success(rust, f"Rust isl_cat sample {index}")
        if normalized_whitespace(reference.stdout) != normalized_whitespace(rust.stdout):
            raise GateFailure(f"Rust isl_cat differs on sample {index}")

    closure_input = b"{ A[i] -> A[j] : 0 <= i <= 12 and j = i + 1 }\n"
    reference = run_with_input(build / executable_name("isl_closure"), [], closure_input)
    rust = run_with_input(binaries["isl_closure"], [], closure_input)
    require_success(reference, "reference isl_closure")
    require_success(rust, "Rust isl_closure")
    with tempfile.TemporaryDirectory(prefix="isl-closure-") as temporary:
        temporary = Path(temporary)
        reference_file = temporary / "reference.map"
        rust_file = temporary / "rust.map"
        reference_file.write_bytes(first_printed_object(reference.stdout))
        rust_file.write_bytes(first_printed_object(rust.stdout))
        compared = command(
            [
                build / executable_name("isl_port_reference_oracle"),
                "compare",
                "map",
                reference_file,
                rust_file,
            ],
            capture=True,
            check=False,
            timeout=60,
        )
        if compared.returncode:
            raise GateFailure("Rust isl_closure differs semantically from the C reference")


def verify_cli_parity(binaries: dict[str, Path], build: Path) -> None:
    verify_codegen(binaries["isl_codegen"])
    verify_flow(binaries["isl_flow"], build)
    verify_schedule(binaries["isl_schedule"], build)
    verify_pip(binaries["isl_pip"])
    verify_bound(binaries["isl_bound"])
    verify_small_clis(binaries, build)


def verify_rust_port(
    rust_root: Path,
    build: Path,
    cases: list[dict[str, object]],
    symbols: list[str],
    exported: set[str],
) -> None:
    manifest = rust_root / "Cargo.toml"
    if not manifest.is_file():
        raise GateFailure(f"missing Rust workspace manifest: {manifest}")
    metadata = cargo_metadata(rust_root)
    verify_pure_rust(rust_root, metadata)
    tests = rust_test_names(rust_root)
    verify_api_coverage(rust_root, symbols, exported, tests)
    verify_core_provenance(rust_root)

    log("running complete Rust workspace test suite")
    command(
        ["cargo", "test", "--workspace", "--all-features"],
        cwd=rust_root,
        timeout=1800,
    )
    log("building all Rust CLI and parity binaries in release mode")
    command(
        ["cargo", "build", "--workspace", "--all-features", "--release", "--bins"],
        cwd=rust_root,
        timeout=1800,
    )
    binaries = rust_binaries(target_directory(metadata))
    verify_rust_cases(build, binaries["isl_port_parity"], cases)
    verify_cli_parity(binaries, build)


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Validate a pure-Rust isl port against isl 0.27 and its fixtures."
    )
    parser.add_argument(
        "--reference-only",
        action="store_true",
        help="build/check C isl and validate the independent differential corpus",
    )
    parser.add_argument(
        "--reference-build",
        type=Path,
        help="use an existing configured C reference build",
    )
    parser.add_argument(
        "--rust-root",
        type=Path,
        default=ROOT / "rust",
        help="Rust workspace to validate (default: rust/)",
    )
    return parser.parse_args()


def main() -> int:
    args = parse_args()
    try:
        symbols, exported = c_api_inventory()
        log(
            f"locked C API baseline: {len(symbols)} header symbols, "
            f"{len(exported)} curated exports"
        )
        build = prepare_reference(args.reference_build)
        cases = load_cases()
        verify_reference_cases(build, cases)
        if args.reference_only:
            log("reference harness passed")
            return 0
        verify_rust_port(args.rust_root.resolve(), build, cases, symbols, exported)
        log("PASS: Rust port satisfies API, architecture, differential, and CLI parity gates")
        return 0
    except (GateFailure, subprocess.TimeoutExpired, OSError, json.JSONDecodeError) as error:
        print(f"[completion] FAIL: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
