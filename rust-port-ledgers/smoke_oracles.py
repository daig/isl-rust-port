#!/usr/bin/env python3
"""Smoke-test the frozen external C-oracle process protocol."""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_BUILD = ROOT / ".rust-port-completion" / "reference-build"
CASES = ROOT / "port-completion" / "cases.json"
MANIFEST = ROOT / "rust-port-ledgers" / "oracle_cases.json"
GENERATORS = ROOT / "rust-port-ledgers" / "oracle_generators.py"
SCHEDULE_SET = ROOT / "test_inputs" / "codegen" / "component3.st"
SCHEDULE_SEQUENCE = ROOT / "test_inputs" / "codegen" / "atomic.st"
FLOW_RESULT = ROOT / "test_inputs" / "flow" / "single_source.flow"
TIMEOUT = 60
OUTPUT_LIMIT = 1024 * 1024


class SmokeFailure(RuntimeError):
    pass


def executable(build: Path, name: str) -> Path:
    suffix = ".exe" if os.name == "nt" else ""
    wrapper = build / f"{name}{suffix}"
    if wrapper.is_file():
        return wrapper.resolve()
    direct = build / ".libs" / f"{name}{suffix}"
    if direct.is_file():
        return direct.resolve()
    raise SmokeFailure(f"reference build lacks {name}: {build}")


def run(
    argv: list[Path | str], *, cwd: Path, stdin: bytes | None = None
) -> subprocess.CompletedProcess[bytes]:
    env = os.environ.copy()
    env["LC_ALL"] = "C"
    env["LANG"] = "C"
    result = subprocess.run(
        [os.fspath(part) for part in argv],
        cwd=cwd,
        input=stdin,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        env=env,
        timeout=TIMEOUT,
        check=False,
    )
    if len(result.stdout) > OUTPUT_LIMIT or len(result.stderr) > OUTPUT_LIMIT:
        raise SmokeFailure(f"oracle output exceeded {OUTPUT_LIMIT} bytes: {argv[0]}")
    for label, stream in (("stdout", result.stdout), ("stderr", result.stderr)):
        try:
            stream.decode("utf-8")
        except UnicodeDecodeError as error:
            raise SmokeFailure(f"oracle {label} is not UTF-8: {argv[0]}") from error
    return result


def require_success(result: subprocess.CompletedProcess[bytes], label: str) -> None:
    if result.returncode:
        raise SmokeFailure(
            f"{label} failed with {result.returncode}: "
            f"{result.stderr.decode('utf-8', errors='replace')}"
        )


def require_difference(result: subprocess.CompletedProcess[bytes], label: str) -> None:
    if result.returncode != 1:
        raise SmokeFailure(
            f"{label} returned {result.returncode}, expected semantic difference: "
            f"{result.stderr.decode('utf-8', errors='replace')}"
        )


def reference_capabilities(oracle: Path, *, cwd: Path) -> tuple[set[str], set[str]]:
    result = run([oracle, "list"], cwd=cwd)
    require_success(result, "reference capability discovery")
    operations: set[str] = set()
    comparators: set[str] = set()
    protocol = 0
    for line in result.stdout.decode("utf-8").splitlines():
        kind, separator, value = line.partition("\t")
        if not separator or not value:
            raise SmokeFailure(f"malformed reference capability line: {line!r}")
        if kind == "protocol" and value == "oracle-protocol-v1":
            protocol += 1
        elif kind == "operation":
            operations.add(value)
        elif kind == "comparator":
            comparators.add(value)
        else:
            raise SmokeFailure(f"unknown reference capability: {line!r}")
    if protocol != 1:
        raise SmokeFailure("reference capability discovery lacks protocol v1")
    case_document = json.loads(CASES.read_text(encoding="utf-8"))
    required_operations = {str(case["op"]) for case in case_document["cases"]}
    if not required_operations <= operations:
        raise SmokeFailure(
            "reference discovery misses corpus operations: "
            + ", ".join(sorted(required_operations - operations))
        )
    required_comparators = {
        "val", "set", "map", "union_set", "union_map",
        "qpolynomial", "pw_qpolynomial", "pw_qpolynomial_fold",
        "schedule_structural",
    }
    if not required_comparators <= comparators:
        raise SmokeFailure(
            "reference discovery misses comparators: "
            + ", ".join(sorted(required_comparators - comparators))
        )
    return operations, comparators


def smoke_generated_templates(*, cwd: Path) -> tuple[int, int]:
    listed = run([sys.executable, GENERATORS, "list"], cwd=cwd)
    require_success(listed, "oracle generator discovery")
    capabilities = json.loads(listed.stdout)
    for field in ("generators", "operations", "comparators"):
        if not isinstance(capabilities.get(field), list) or not capabilities[field]:
            raise SmokeFailure(f"oracle generator discovery lacks {field}")
    tested = run([sys.executable, GENERATORS, "self-test"], cwd=cwd)
    require_success(tested, "structured semantic comparator self-test")
    document = json.loads(MANIFEST.read_text(encoding="utf-8"))
    templates = document.get("templates")
    if not isinstance(templates, list):
        raise SmokeFailure("oracle_cases.json has no templates")
    by_strategy: dict[str, list[dict[str, object]]] = {}
    for template in templates:
        strategy = template.get("transport_strategy")
        if isinstance(strategy, str):
            by_strategy.setdefault(strategy, []).append(template)
    expected = {"eval-compare", "cli", "hybrid", "rust-property"}
    if set(by_strategy) != expected:
        raise SmokeFailure(
            f"oracle templates have strategies {sorted(by_strategy)}, expected {sorted(expected)}"
        )
    emitted = 0
    for strategy in sorted(expected):
        template = min(
            by_strategy[strategy],
            key=lambda item: len(item["covered_api_ids"]) + len(item["covered_rust_ids"]),
        )
        result = run(
            [sys.executable, GENERATORS, "emit", str(template["case_id"])],
            cwd=cwd,
        )
        require_success(result, f"emit {strategy} template")
        expanded = json.loads(result.stdout)
        if not expanded.get("invocations"):
            raise SmokeFailure(f"{strategy} template expanded to no invocations")
        for invocation in expanded["invocations"]:
            steps = invocation.get("driver_steps")
            cases = invocation.get("generated_cases")
            if not isinstance(steps, list) or not steps:
                raise SmokeFailure(
                    f"{strategy} invocation lacks executable driver steps"
                )
            if not isinstance(cases, list) or not cases:
                raise SmokeFailure(
                    f"{strategy} invocation lacks generated boundary cases"
                )
            if any(not case.get("bindings") for case in cases):
                raise SmokeFailure(
                    f"{strategy} invocation has an unbound generated case"
                )
        emitted += 1
    return emitted, len(capabilities["comparators"])

def materialize(directory: Path, values: list[str], prefix: str) -> list[Path]:
    paths: list[Path] = []
    for index, value in enumerate(values):
        path = directory / f"{prefix}-{index}.txt"
        path.write_text(value, encoding="utf-8")
        paths.append(path)
    return paths


def compare(oracle: Path, kind: str, left: Path, right: Path, *, cwd: Path) -> None:
    for candidate in (left, right):
        require_success(
            run([oracle, "compare", kind, candidate, candidate], cwd=cwd),
            f"self-compare {kind} {candidate.name}",
        )
    require_success(
        run([oracle, "compare", kind, left, right], cwd=cwd),
        f"semantic compare {kind}",
    )


def load_smoke_cases() -> list[dict[str, object]]:
    document = json.loads(CASES.read_text(encoding="utf-8"))
    if document.get("schema") != 1 or not isinstance(document.get("cases"), list):
        raise SmokeFailure(f"unsupported case corpus: {CASES}")
    wanted = {
        "val-large-add",
        "set-union-param-alignment",
        "map-transitive-closure",
        "context-cancellation-state",
        "invalid-space-union",
    }
    selected = [case for case in document["cases"] if case.get("name") in wanted]
    found = {case.get("name") for case in selected}
    if found != wanted:
        raise SmokeFailure(f"smoke cases missing: {sorted(wanted - found)}")
    return selected


def smoke(build: Path) -> None:
    oracle = executable(build, "isl_port_reference_oracle")
    cat = executable(build, "isl_cat")
    comparisons = 0
    flow_comparator = executable(build, "isl_flow_cmp")
    expected_errors = 0

    with tempfile.TemporaryDirectory(prefix="isl-oracle-smoke-") as temporary:
        directory = Path(temporary)
        operations, c_comparators = reference_capabilities(oracle, cwd=directory)
        strategy_templates, semantic_comparators = smoke_generated_templates(cwd=directory)
        for index, case in enumerate(load_smoke_cases()):
            case_root = directory / f"case-{index}"
            input_directory = case_root / "input"
            work_directory = case_root / "work"
            input_directory.mkdir(parents=True)
            work_directory.mkdir()
            args = case.get("args")
            if not isinstance(args, list) or any(not isinstance(arg, str) for arg in args):
                raise SmokeFailure(f"invalid args in case {case.get('name')}")
            arg_paths = materialize(input_directory, args, "arg")
            result = run(
                [oracle, "eval", str(case["op"]), *arg_paths], cwd=work_directory
            )
            kind = case["result"]
            if kind == "error":
                if result.returncode == 0:
                    raise SmokeFailure(f"case {case['name']} unexpectedly succeeded")
                expected_errors += 1
                continue
            require_success(result, f"case {case['name']}")
            if kind == "bool":
                if result.stdout.strip() not in (b"true", b"false"):
                    raise SmokeFailure(f"case {case['name']} returned invalid bool")
                continue
            output = input_directory / "result.txt"
            output.write_bytes(result.stdout)
            compare(oracle, str(kind), output, output, cwd=work_directory)
            comparisons += 1

        union_root = directory / "unordered-union"
        union_inputs = union_root / "input"
        union_work = union_root / "work"
        union_inputs.mkdir(parents=True)
        union_work.mkdir()
        left = union_inputs / "left.txt"
        right = union_inputs / "right.txt"
        left.write_text(
            "[n] -> { A[i] : 0 <= i < n; B[j] : n <= j <= 2n }\n",
            encoding="utf-8",
        )
        right.write_text(
            "[n] -> { B[j] : n <= j <= 2n; A[i] : 0 <= i < n }\n",
            encoding="utf-8",
        )
        compare(oracle, "union_set", left, right, cwd=union_work)


        schedule_root = directory / "schedule-structural"
        schedule_root.mkdir()
        set_left = schedule_root / "set-left.st"
        set_right = schedule_root / "set-right.st"
        set_text = SCHEDULE_SET.read_text(encoding="utf-8")
        set_left.write_text(set_text, encoding="utf-8")
        set_right.write_text(
            set_text.replace(
                '    - filter: "{ B[i] }"\n    - filter: "{ A[] }"',
                '    - filter: "{ A[] }"\n    - filter: "{ B[i] }"',
            ),
            encoding="utf-8",
        )
        compare(
            oracle,
            "schedule_structural",
            set_left,
            set_right,
            cwd=schedule_root,
        )

        sequence_left = schedule_root / "sequence-left.st"
        sequence_right = schedule_root / "sequence-right.st"
        sequence_text = SCHEDULE_SEQUENCE.read_text(encoding="utf-8")
        sequence_left.write_text(sequence_text, encoding="utf-8")
        sequence_right.write_text(
            sequence_text.replace(
                '    - filter: "{ a[i] }"\n    - filter: "{ b[i] }"',
                '    - filter: "{ b[i] }"\n    - filter: "{ a[i] }"',
            ),
            encoding="utf-8",
        )
        for candidate in (sequence_left, sequence_right):
            require_success(
                run(
                    [
                        oracle,
                        "compare",
                        "schedule_structural",
                        candidate,
                        candidate,
                    ],
                    cwd=schedule_root,
                ),
                f"schedule Sequence self-compare {candidate.name}",
            )
        require_difference(
            run(
                [
                    oracle,
                    "compare",
                    "schedule_structural",
                    sequence_left,
                    sequence_right,
                ],
                cwd=schedule_root,
            ),
            "reversed schedule Sequence",
        )
        flow_root = directory / "flow-result"
        flow_root.mkdir()
        flow_original = flow_root / "original.flow"
        flow_renamed = flow_root / "renamed.flow"
        flow_text = FLOW_RESULT.read_text(encoding="utf-8")
        flow_original.write_text(flow_text, encoding="utf-8")
        flow_renamed.write_text(
            flow_text.replace("must_dependence:", "renamed_dependence:", 1),
            encoding="utf-8",
        )
        require_success(
            run([flow_comparator, flow_original, flow_original], cwd=flow_root),
            "flow field-aware self-compare",
        )
        require_difference(
            run([flow_comparator, flow_original, flow_renamed], cwd=flow_root),
            "renamed flow field",
        )
        cli_root = directory / "stdin-cli"
        cli_inputs = cli_root / "input"
        cli_work = cli_root / "work"
        cli_inputs.mkdir(parents=True)
        cli_work.mkdir()
        cat_result = run([cat], cwd=cli_work, stdin=b"{ S[i] : 0 <= i < 4 }\n")
        require_success(cat_result, "isl_cat stdin")
        cat_output = cli_inputs / "cat-output.txt"
        cat_output.write_bytes(cat_result.stdout)
        require_success(
            run(
                [oracle, "compare", "set", cat_output, cat_output], cwd=cli_work
            ),
            "isl_cat parse and self-compare",
        )

    print(
        "oracle protocol smoke passed "
        f"(corpus_cases=5, semantic_results={comparisons}, expected_errors={expected_errors}, "
        f"unordered_union=1, schedule_set_unordered=1, schedule_sequence_ordered=1, flow_field_names=1, "
        f"reference_operations={len(operations)}, c_comparators={len(c_comparators)}, "
        f"strategy_templates={strategy_templates}, semantic_comparators={semantic_comparators}, "
        "stdin_cli=1)"
    )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reference-build", type=Path, default=DEFAULT_BUILD)
    arguments = parser.parse_args()
    try:
        smoke(arguments.reference_build.resolve())
    except (OSError, subprocess.TimeoutExpired, SmokeFailure) as error:
        print(error, file=os.sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
