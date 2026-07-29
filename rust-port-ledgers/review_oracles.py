#!/usr/bin/env python3
"""Review the frozen API-to-oracle coverage and protocol classifications."""

from __future__ import annotations

import argparse
import csv
import json
import re
import sys
from collections import Counter, defaultdict
from copy import deepcopy
from pathlib import Path
from typing import Any

import oracle_generators

ROOT = Path(__file__).resolve().parent
API_PATH = ROOT / "api.tsv"
RUST_API_PATH = ROOT / "rust_api.tsv"
ORACLE_PATH = ROOT / "oracles.tsv"
PROTOCOL_PATH = ROOT / "oracle_protocol.md"
CASE_PATH = ROOT / "oracle_cases.json"

ORACLE_COLUMNS = (
    "oracle_id",
    "api_family",
    "api_rows",
    "rust_api_rows",
    "observable_contract",
    "strategy",
    "fixture_source",
    "protocol",
    "semantic_comparison",
    "error_comparison",
    "allocation_cow_check",
    "tuple_compile_check",
    "callback_panic_check",
    "cancellation_check",
    "feature",
    "status",
    "notes",
)

SPECIAL_COMPARISONS = {
    "runtime.parse": "parse-contract",
    "rust.language": "standard-contract",
    "runtime.scc": "graph-partition",
    "runtime.context": "context-state",
    "runtime.id": "identity-only",
    "runtime.val": "exact-value",
    "low-level.vertices": "vertex-geometry",
    "polynomial.algebra": "polynomial-semantic",
    "schedule.model": "schedule-structural",
    "schedule.compute": "schedule-validity",
    "ast.model": "ast-structural",
    "ast.codegen": "generated-code",
    "flow.union": "dependence-semantic",
    "io.ast-print": "formatted-round-trip",
    "io.printer": "formatted-round-trip",
    "io.stream-value": "stream-variant-round-trip",
}
STRUCTURAL_PREFIXES = ("space.", "low-level.structural")
CORPUS = {
    "runtime": "port-completion/cases.json;isl_test.c",
    "rust": "",
    "space": "test_inputs/;isl_test.c",
    "low-level": "test_inputs/;isl_test.c;isl_test_int.c",
    "core": "port-completion/cases.json;test_inputs/;isl_test.c",
    "presburger": "port-completion/cases.json;test_inputs/;pip_test.sh.in",
    "polynomial": "port-completion/cases.json;test_inputs/;bound_test.sh.in",
    "schedule": "test_inputs/;schedule_test.sh.in;isl_test.c",
    "ast": "test_inputs/;codegen_test.sh.in;isl_test.c",
    "flow": "test_inputs/;flow_test.sh.in;isl_test.c",
    "io": "test_inputs/;port-completion/cases.json;cat.c;codegen.c",
}

CLI_IDS = {
    "ast.codegen",
    "flow.union",
    "io.ast-print",
    "io.printer",
    "io.stream-value",
    "schedule.compute",
    "schedule.model",
}
HYBRID_IDS = {
    "ast.model",
    "low-level.vertices",
    "runtime.context",
    "runtime.id",
    "runtime.parse",
}

REQUIRED_PROTOCOL_PHRASES = (
    "Production code under `rust-v2/src/` must neither link to nor invoke C isl",
    "No pointer, context",
    "Text equality is never the default semantic oracle",
    "every frozen\n`rust_api.tsv` row",
    "Unions are unordered",
    "`isl_port_reference_oracle list`",
    "`oracle_cases.json` contains one executable parameterized template",
    "textual context-transfer boundary",
    "focused public error variant",
    "Allocation and COW profile v1",
    "Tuple compile profile v1",
    "standard-ownership-profile-v1",
    "standard-type-profile-v1",
    "callback-lifetime-profile-v1",
    "Cancellation and work-budget profiles",
    "Default, `polynomial`, and `stream` suites run independently",
)
PLACEHOLDER = re.compile(r"(?:\bTBD\b|\bTODO\b|\bplaceholder\b|\bunclassified\b)", re.I)


def read_tsv(path: Path) -> tuple[list[str], list[dict[str, str]]]:
    with path.open(encoding="utf-8", newline="") as source:
        reader = csv.DictReader(source, delimiter="\t")
        return list(reader.fieldnames or ()), list(reader)


def family(oracle_id: str) -> str:
    return oracle_id.split(".", 1)[0]


def observable_contract(oracle_id: str) -> str:
    special = {
        "runtime.parse": "context-bound Parse trait success, structured span/category failure, and cross-type dispatch",
        "rust.language": "standard collection, iterator, ownership, formatting, option, result, and operator replacement contracts",
        "runtime.scc": "deterministic SCC partition, callback exit, and exact user-error propagation",
        "runtime.context": "context options, operation scopes, cancellation, future work budgets, and restoration",
        "runtime.id": "context-local interning, allocation identity, opaque tokens, and owner-registry lifecycle",
        "runtime.val": "exact rational and non-finite value arithmetic, predicates, parse, and format",
        "polynomial.algebra": "polynomial, piecewise, union, fold, term, bound, and evaluation semantics",
        "schedule.model": "persistent schedule tree, cursor navigation, refinements, mutation, and parse semantics",
        "schedule.compute": "schedule validity under constraints, options, cancellation, and failure classification",
        "schedule.options": "typed scheduler option defaults, mutation, bounds, and context-local state",
        "ast.model": "AST expression/node structure, refinements, annotations, callbacks, parse, and format",
        "ast.codegen": "AST construction and code generation under options, callbacks, and cancellation",
        "flow.union": "must, may, full, false, and no-source dependence semantics",
        "io.ast-print": "AST formatting options, callback output, writer failure, and exact selected format",
        "io.printer": "printer target state, selected format, flush result, and writer failure",
        "io.stream-value": "dynamic parse variant, successful object value, EOF, and parse failure",
        "low-level.vertices": "vertex/chamber incidence, activity domains, expressions, and iteration",
    }
    if oracle_id in special:
        return special[oracle_id]
    subject = oracle_id.split(".", 1)[1].replace("_", " ").replace("-", " ")
    if oracle_id.startswith("space."):
        return f"{subject} space structure, tuple roles, dimensions, ids, and failure boundary"
    if oracle_id.startswith("low-level."):
        return f"{subject} low-level result, invariants, exact arithmetic, and failure boundary"
    if oracle_id.startswith("presburger."):
        return f"{subject} Presburger result, witness structure, exact values, and failure boundary"
    return f"{subject} result semantics, typed tuple equation, operand contract, and failure boundary"


def semantic_profile(oracle_id: str) -> str:
    if oracle_id in SPECIAL_COMPARISONS:
        return SPECIAL_COMPARISONS[oracle_id]
    if oracle_id.startswith(STRUCTURAL_PREFIXES):
        return "typed-structural"
    return "type-directed-semantic"

def fixture_source(oracle_id: str) -> str:
    sources = [CORPUS[family(oracle_id)], f"generator:{semantic_profile(oracle_id)}-cases-v1"]
    return ";".join(source for source in sources if source)


def strategy(oracle_id: str) -> str:
    if oracle_id in {"runtime.scc", "rust.language"}:
        return "rust-property"
    if oracle_id in CLI_IDS:
        return "cli"
    if oracle_id in HYBRID_IDS:
        return "hybrid"
    return "eval-compare"


def expected(
    api_rows: list[dict[str, str]],
    rust_rows: list[dict[str, str]],
) -> dict[str, dict[str, str]]:
    grouped_api: dict[str, list[dict[str, str]]] = defaultdict(list)
    grouped_rust: dict[str, list[dict[str, str]]] = defaultdict(list)
    for row in api_rows:
        if row["status"] == "SUPPORTED":
            grouped_api[row["oracle_id"]].append(row)
    for row in rust_rows:
        if row["status"] == "FROZEN":
            grouped_rust[row["oracle_id"]].append(row)
    result: dict[str, dict[str, str]] = {}
    for oracle_id in sorted(set(grouped_api) | set(grouped_rust)):
        api_group = grouped_api[oracle_id]
        rust_group = grouped_rust[oracle_id]
        all_rows = api_group + rust_group
        features = "+".join(sorted({row["feature"] for row in all_rows}))
        cancelled = any("cancel" in " ".join(row.values()).lower() for row in all_rows)
        callbacks = any(
            "callback" in " ".join(row.values()).lower()
            or "fnmut" in " ".join(row.values()).lower()
            for row in all_rows
        )
        row_strategy = strategy(oracle_id)
        rust_only = not api_group
        result[oracle_id] = {
            "oracle_id": oracle_id,
            "api_family": family(oracle_id),
            "api_rows": str(len(api_group)),
            "rust_api_rows": str(len(rust_group)),
            "observable_contract": observable_contract(oracle_id),
            "strategy": row_strategy,
            "fixture_source": fixture_source(oracle_id),
            "protocol": f"oracle-protocol-v1:{row_strategy}",
            "semantic_comparison": semantic_profile(oracle_id),
            "error_comparison": "focused-class-and-boundary-v1",
            "allocation_cow_check": (
                "standard-ownership-profile-v1"
                if oracle_id == "rust.language"
                else "representation-profile-v1"
            ),
            "tuple_compile_check": (
                "standard-type-profile-v1"
                if oracle_id == "rust.language"
                else "tuple-profile-v1"
            ),
            "callback_panic_check": (
                "callback-lifetime-profile-v1"
                if callbacks
                else "bounded-callback-free-v1"
            ),
            "cancellation_check": (
                "checkpoint-profile-v1" if cancelled else "bounded-structural-v1"
            ),
            "feature": features,
            "status": "FROZEN",
            "notes": (
                "Rust-only compile and deterministic property tests cover this language contract; "
                "no production or test linkage to C is needed."
                if rust_only and oracle_id == "rust.language"
                else "C source defines the algorithm; deterministic Rust properties cover the "
                "contract because no stable C executable surface exists."
                if oracle_id == "runtime.scc"
                else "C runs out of process only; Rust-only sidecars cover ownership, typing, "
                "allocation, callbacks, errors, and cancellation."
            ),
        }
    return result

MANIFEST_FIELDS = {
    "schema_version",
    "generator_executable",
    "templates",
}
TEMPLATE_FIELDS = {
    "case_id",
    "oracle_id",
    "covered_api_ids",
    "covered_rust_ids",
    "driver_kind",
    "driver_operation",
    "transport_strategy",
    "fixture_paths",
    "generator_id",
    "result_kind",
    "semantic_comparator",
    "expected_contract",
    "feature_set",
    "profiles",
}


def build_case_manifest(
    api_rows: list[dict[str, str]],
    rust_rows: list[dict[str, str]],
    oracle_rows: list[dict[str, str]],
) -> dict[str, Any]:
    api_by_oracle: dict[str, list[str]] = defaultdict(list)
    rust_by_oracle: dict[str, list[str]] = defaultdict(list)
    for row in api_rows:
        if row["status"] == "SUPPORTED":
            api_by_oracle[row["oracle_id"]].append(row["candidate_id"])
    for row in rust_rows:
        if row["status"] == "FROZEN":
            rust_by_oracle[row["oracle_id"]].append(row["rust_item_id"])
    templates = []
    for row in oracle_rows:
        sources = row["fixture_source"].split(";")
        generators = [item.removeprefix("generator:") for item in sources if item.startswith("generator:")]
        if len(generators) != 1:
            raise ValueError(f"{row['oracle_id']}: fixture_source must name exactly one generator")
        templates.append(
            {
                "case_id": f"{row['oracle_id']}.contract-v1",
                "oracle_id": row["oracle_id"],
                "covered_api_ids": sorted(api_by_oracle[row["oracle_id"]]),
                "covered_rust_ids": sorted(rust_by_oracle[row["oracle_id"]]),
                "driver_kind": "parameterized-template",
                "driver_operation": oracle_generators.STRATEGY_OPERATIONS[row["strategy"]],
                "transport_strategy": row["strategy"],
                "fixture_paths": [item for item in sources if not item.startswith("generator:")],
                "generator_id": generators[0],
                "result_kind": "semantic-value-or-structured-error",
                "semantic_comparator": row["semantic_comparison"],
                "expected_contract": "success-and-focused-error-boundaries",
                "feature_set": row["feature"].split("+"),
                "profiles": {
                    "allocation_cow": row["allocation_cow_check"],
                    "tuple_compile": row["tuple_compile_check"],
                    "callback_panic": row["callback_panic_check"],
                    "cancellation": row["cancellation_check"],
                    "error": row["error_comparison"],
                },
            }
        )
    return {
        "schema_version": 1,
        "generator_executable": "rust-port-ledgers/oracle_generators.py",
        "templates": templates,
    }


def validate_case_manifest(
    document: Any,
    api_rows: list[dict[str, str]],
    rust_rows: list[dict[str, str]],
    oracle_rows: list[dict[str, str]],
) -> list[str]:
    errors: list[str] = []
    if not isinstance(document, dict) or set(document) != MANIFEST_FIELDS:
        return ["oracle_cases.json has an invalid top-level field set"]
    if document.get("schema_version") != 1:
        errors.append("oracle_cases.json schema_version must be 1")
    executable = document.get("generator_executable")
    if executable != "rust-port-ledgers/oracle_generators.py":
        errors.append("oracle_cases.json has the wrong generator executable")
    elif not (ROOT.parent / executable).is_file():
        errors.append(f"oracle_cases.json generator does not exist: {executable}")
    templates = document.get("templates")
    if not isinstance(templates, list):
        return errors + ["oracle_cases.json templates must be an array"]
    api = {row["candidate_id"]: row for row in api_rows if row["status"] == "SUPPORTED"}
    rust = {row["rust_item_id"]: row for row in rust_rows if row["status"] == "FROZEN"}
    oracles = {row["oracle_id"]: row for row in oracle_rows}
    covered_api: Counter[str] = Counter()
    covered_rust: Counter[str] = Counter()
    covered_oracles: Counter[str] = Counter()
    case_ids: set[str] = set()
    for index, template in enumerate(templates):
        location = f"oracle_cases.json template {index}"
        if not isinstance(template, dict) or set(template) != TEMPLATE_FIELDS:
            errors.append(f"{location} has an invalid field set")
            continue
        case_id = template["case_id"]
        oracle_id = template["oracle_id"]
        if not isinstance(case_id, str) or not case_id:
            errors.append(f"{location} has an invalid case_id")
        elif case_id in case_ids:
            errors.append(f"{location} duplicates case_id {case_id}")
        case_ids.add(case_id)
        if oracle_id not in oracles:
            errors.append(f"{location} names unknown oracle {oracle_id}")
            continue
        covered_oracles[oracle_id] += 1
        oracle = oracles[oracle_id]
        if template["driver_kind"] != "parameterized-template":
            errors.append(f"{case_id}: unknown driver kind {template['driver_kind']!r}")
        operation = template["driver_operation"]
        if operation not in oracle_generators.STRATEGY_OPERATIONS.values():
            errors.append(f"{case_id}: unknown driver operation {operation!r}")
        expected_operation = oracle_generators.STRATEGY_OPERATIONS.get(oracle["strategy"])
        if operation != expected_operation:
            errors.append(f"{case_id}: driver operation does not match {oracle['strategy']}")
        if template["transport_strategy"] != oracle["strategy"]:
            errors.append(f"{case_id}: transport strategy differs from oracle summary")
        generator = template["generator_id"]
        if generator not in oracle_generators.GENERATOR_AXES:
            errors.append(f"{case_id}: unknown generator {generator!r}")
        comparator = template["semantic_comparator"]
        if comparator not in oracle_generators.COMPARATORS:
            errors.append(f"{case_id}: unknown semantic comparator {comparator!r}")
        if comparator != oracle["semantic_comparison"]:
            errors.append(f"{case_id}: semantic comparator differs from oracle summary")
        fixture_paths = template["fixture_paths"]
        if not isinstance(fixture_paths, list) or any(
            not isinstance(path, str) or not path for path in fixture_paths
        ):
            errors.append(f"{case_id}: fixture_paths must contain non-empty paths")
        else:
            for fixture in fixture_paths:
                if not (ROOT.parent / fixture).exists():
                    errors.append(f"{case_id}: fixture does not exist: {fixture}")
        if template["result_kind"] != "semantic-value-or-structured-error":
            errors.append(f"{case_id}: invalid result kind")
        if template["expected_contract"] != "success-and-focused-error-boundaries":
            errors.append(f"{case_id}: invalid expected contract")
        expected_features = oracle["feature"].split("+")
        if template["feature_set"] != expected_features:
            errors.append(f"{case_id}: feature set differs from oracle summary")
        expected_profiles = {
            "allocation_cow": oracle["allocation_cow_check"],
            "tuple_compile": oracle["tuple_compile_check"],
            "callback_panic": oracle["callback_panic_check"],
            "cancellation": oracle["cancellation_check"],
            "error": oracle["error_comparison"],
        }
        if template["profiles"] != expected_profiles:
            errors.append(f"{case_id}: sidecar profiles differ from oracle summary")
        try:
            expansion = oracle_generators.expand_case(document, case_id, api, rust)
        except (KeyError, TypeError, ValueError) as error:
            errors.append(f"{case_id}: generator expansion failed: {error}")
        else:
            invocations = expansion.get("invocations")
            expected_sources = Counter(
                [("c-api", identifier) for identifier in template["covered_api_ids"]]
                + [("rust-api", identifier) for identifier in template["covered_rust_ids"]]
            )
            actual_sources: Counter[tuple[str, str]] = Counter()
            if not isinstance(invocations, list) or not invocations:
                errors.append(f"{case_id}: generator emitted no invocations")
                invocations = []
            for invocation in invocations:
                if not isinstance(invocation, dict):
                    errors.append(f"{case_id}: generator emitted a non-object invocation")
                    continue
                source = (invocation.get("source_kind"), invocation.get("source_id"))
                if all(isinstance(item, str) for item in source):
                    actual_sources[source] += 1
                else:
                    errors.append(f"{case_id}: generated invocation has an invalid source")
                for field in ("target", "signature"):
                    if not isinstance(invocation.get(field), str) or not invocation[field]:
                        errors.append(f"{case_id}: generated {source[1]} has no {field}")
                expected_values = {
                    "driver_operation": operation,
                    "transport_strategy": template["transport_strategy"],
                    "semantic_comparator": comparator,
                    "generator_axes": list(oracle_generators.GENERATOR_AXES[generator]),
                    "fixture_paths": fixture_paths,
                    "expected_contract": template["expected_contract"],
                    "feature_set": template["feature_set"],
                    "sidecar_profiles": template["profiles"],
                }
                for field, value in expected_values.items():
                    if invocation.get(field) != value:
                        errors.append(
                            f"{case_id}: generated {source[1]} has wrong {field}"
                        )
            if actual_sources != expected_sources:
                errors.append(f"{case_id}: generator expansion source coverage differs")
        for identifier in template["covered_api_ids"]:
            row = api.get(identifier)
            if not row:
                errors.append(f"{case_id}: unknown supported API ID {identifier}")
            elif row["oracle_id"] != oracle_id:
                errors.append(f"{case_id}: API ID {identifier} belongs to {row['oracle_id']}")
            covered_api[identifier] += 1
        for identifier in template["covered_rust_ids"]:
            row = rust.get(identifier)
            if not row:
                errors.append(f"{case_id}: unknown frozen Rust API ID {identifier}")
            elif row["oracle_id"] != oracle_id:
                errors.append(f"{case_id}: Rust API ID {identifier} belongs to {row['oracle_id']}")
            covered_rust[identifier] += 1
    for label, required, covered in (
        ("supported API", api, covered_api),
        ("frozen Rust API", rust, covered_rust),
        ("oracle", oracles, covered_oracles),
    ):
        missing = sorted(set(required) - set(covered))
        duplicate = sorted(identifier for identifier, count in covered.items() if count != 1)
        if missing:
            errors.append(f"oracle cases miss {label} IDs: " + ", ".join(missing))
        if duplicate:
            errors.append(f"oracle cases cover {label} IDs other than once: " + ", ".join(duplicate))
    text = json.dumps(document, sort_keys=True)
    if re.search(r"generated .{0,40}edge matrix", text, re.I):
        errors.append("oracle_cases.json contains unresolved generated edge-matrix prose")
    return errors


def case_mutation_review(
    document: dict[str, Any],
    api_rows: list[dict[str, str]],
    rust_rows: list[dict[str, str]],
    oracle_rows: list[dict[str, str]],
) -> int:
    mutations: list[tuple[str, dict[str, Any]]] = []

    def mutate(label: str, transform: Any) -> None:
        candidate = deepcopy(document)
        transform(candidate)
        mutations.append((label, candidate))

    mutate(
        "missing coverage",
        lambda item: item["templates"][0]["covered_api_ids"].pop(),
    )
    mutate(
        "unknown operation",
        lambda item: item["templates"][0].update(driver_operation="missing-operation"),
    )
    mutate(
        "unknown comparator",
        lambda item: item["templates"][0].update(semantic_comparator="ordered-text"),
    )
    mutate(
        "missing fixture",
        lambda item: item["templates"][0]["fixture_paths"].append("missing-fixture.isl"),
    )
    mutate(
        "unknown generator",
        lambda item: item["templates"][0].update(generator_id="missing-generator"),
    )
    mutate(
        "wrong feature",
        lambda item: item["templates"][0].update(feature_set=["stream"]),
    )

    def collide(item: dict[str, Any]) -> None:
        source = next(template for template in item["templates"] if len(template["covered_api_ids"]) > 1)
        source["covered_api_ids"][0] = source["covered_api_ids"][1]

    mutate("count-preserving coverage collision", collide)
    missed = [
        label
        for label, candidate in mutations
        if not validate_case_manifest(candidate, api_rows, rust_rows, oracle_rows)
    ]
    if missed:
        raise RuntimeError("case reviewer accepted mutations: " + ", ".join(missed))
    return len(mutations)


def validate(
    api_rows: list[dict[str, str]],
    rust_rows: list[dict[str, str]],
    oracle_rows: list[dict[str, str]],
) -> list[str]:
    errors: list[str] = []
    expected_rows = expected(api_rows, rust_rows)
    actual: dict[str, dict[str, str]] = {}
    for line, row in enumerate(oracle_rows, start=2):
        oracle_id = row.get("oracle_id", "")
        if not oracle_id:
            errors.append(f"line {line}: empty oracle_id")
            continue
        if oracle_id in actual:
            errors.append(f"line {line}: duplicate oracle_id {oracle_id}")
        actual[oracle_id] = row
        for field in ORACLE_COLUMNS:
            if not row.get(field):
                errors.append(f"line {line}: {oracle_id} has empty {field}")
        for field, value in row.items():
            if value and PLACEHOLDER.search(value):
                errors.append(f"line {line}: {oracle_id} has placeholder text in {field}")

    missing = sorted(set(expected_rows) - set(actual))
    extra = sorted(set(actual) - set(expected_rows))
    if missing:
        errors.append("missing oracle rows: " + ", ".join(missing))
    if extra:
        errors.append("oracles without supported C or frozen Rust API rows: " + ", ".join(extra))
    for oracle_id in sorted(set(expected_rows) & set(actual)):
        for field, wanted in expected_rows[oracle_id].items():
            found = actual[oracle_id].get(field)
            if found != wanted:
                errors.append(
                    f"{oracle_id}: {field} must be {wanted!r}, found {found!r}"
                )

    supported = sum(row["status"] == "SUPPORTED" for row in api_rows)
    frozen_rust = sum(row["status"] == "FROZEN" for row in rust_rows)
    try:
        covered_api = sum(int(row.get("api_rows", "")) for row in oracle_rows)
        covered_rust = sum(int(row.get("rust_api_rows", "")) for row in oracle_rows)
    except ValueError:
        errors.append("api_rows and rust_api_rows must contain decimal counts")
    else:
        if covered_api != supported:
            errors.append(f"oracle rows cover {covered_api} API rows, expected {supported}")
        if covered_rust != frozen_rust:
            errors.append(f"oracle rows cover {covered_rust} Rust API rows, expected {frozen_rust}")
    return errors


def mutation_review(
    api_rows: list[dict[str, str]],
    rust_rows: list[dict[str, str]],
    oracle_rows: list[dict[str, str]],
) -> int:
    mutations: list[tuple[str, list[dict[str, str]]]] = []
    mutations.append(("missing family", deepcopy(oracle_rows[:-1])))
    for label, oracle_id, field, value in (
        ("wrong count", "runtime.val", "api_rows", "53"),
        ("wrong Rust count", "rust.language", "rust_api_rows", "11"),
        ("wrong feature", "runtime.context", "feature", "default"),
        ("text equality", "core.predicate", "semantic_comparison", "text-equality"),
        ("lost cancellation", "core.composition", "cancellation_check", "bounded-structural-v1"),
        ("wrong strategy", "runtime.scc", "strategy", "eval-compare"),
        ("placeholder", "space.dynamic", "notes", "TODO"),
        ("production C fallback", "flow.union", "notes", "invoke C from production"),
    ):
        mutated = deepcopy(oracle_rows)
        for row in mutated:
            if row["oracle_id"] == oracle_id:
                row[field] = value
                break
        mutations.append((label, mutated))
    missed = [label for label, rows in mutations if not validate(api_rows, rust_rows, rows)]
    if missed:
        raise RuntimeError("reviewer accepted mutations: " + ", ".join(missed))
    return len(mutations)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()

    api_header, api_rows = read_tsv(API_PATH)
    rust_header, rust_rows = read_tsv(RUST_API_PATH)
    if args.write:
        rows = list(expected(api_rows, rust_rows).values())
        with ORACLE_PATH.open("w", encoding="utf-8", newline="") as target:
            writer = csv.DictWriter(target, fieldnames=ORACLE_COLUMNS, delimiter="\t", lineterminator="\n")
            writer.writeheader()
            writer.writerows(rows)
    oracle_header, oracle_rows = read_tsv(ORACLE_PATH)
    if args.write:
        manifest = build_case_manifest(api_rows, rust_rows, oracle_rows)
        CASE_PATH.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    try:
        case_document: Any = json.loads(CASE_PATH.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as error:
        case_document = {}
        case_load_error = str(error)
    else:
        case_load_error = ""
    errors: list[str] = []
    if not api_header:
        errors.append("api.tsv has no header")
    if not rust_header:
        errors.append("rust_api.tsv has no header")
    if oracle_header != list(ORACLE_COLUMNS):
        errors.append(
            f"oracles.tsv header differs: expected {list(ORACLE_COLUMNS)!r}, "
            f"found {oracle_header!r}"
        )
    errors.extend(validate(api_rows, rust_rows, oracle_rows))
    if case_load_error:
        errors.append(f"cannot load oracle_cases.json: {case_load_error}")
    else:
        errors.extend(validate_case_manifest(case_document, api_rows, rust_rows, oracle_rows))

    protocol = PROTOCOL_PATH.read_text(encoding="utf-8")
    for phrase in REQUIRED_PROTOCOL_PHRASES:
        if phrase not in protocol:
            errors.append(f"oracle_protocol.md lacks required contract: {phrase}")
    if PLACEHOLDER.search(protocol):
        errors.append("oracle_protocol.md contains placeholder language")

    if errors:
        for error in errors:
            print(error, file=sys.stderr)
        return 1
    mutations = mutation_review(api_rows, rust_rows, oracle_rows)
    mutations += case_mutation_review(case_document, api_rows, rust_rows, oracle_rows)
    counts = Counter(row["api_family"] for row in oracle_rows)
    family_text = ", ".join(f"{name}={counts[name]}" for name in sorted(counts))
    mode = "wrote" if args.write else "verified"
    print(
        f"{mode} {len(oracle_rows)} frozen oracle families covering "
        f"{sum(int(row['api_rows']) for row in oracle_rows)} supported API rows and "
        f"{sum(int(row['rust_api_rows']) for row in oracle_rows)} Rust API rows in "
        f"{len(case_document['templates'])} executable templates "
        f"({family_text}); rejected {mutations} mutations"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
