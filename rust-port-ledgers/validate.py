#!/usr/bin/env python3
"""Validate the Rust port design ledgers against their frozen schemas."""

from __future__ import annotations

import argparse
import copy
import csv
import hashlib
import json
import re
import subprocess
import sys
from collections import Counter
from pathlib import Path
from typing import Any

import extract_api
import review_rust_api
import oracle_generators
import review_oracles
import review_phase012_exactness

ROOT = Path(__file__).resolve().parent
REPO_ROOT = ROOT.parent
RUST_V2 = REPO_ROOT / "rust-v2"
SCHEMA_PATH = ROOT / "schema.json"
MIGRATION_PATH = ROOT.parent / "rust-port-migration-phases.json"

EXPECTED_COMPLETE_LANES = {
    "API-runtime": Counter({"SUPPORTED": 279, "EXCLUDED": 152}),
    "API-core": Counter({"SUPPORTED": 1346, "EXCLUDED": 586}),
    "API-high": Counter({"SUPPORTED": 560, "EXCLUDED": 319}),
    "API-low": Counter({"SUPPORTED": 114, "EXCLUDED": 77}),
}
EXPECTED_COMPLETE_FEATURES = Counter({"default": 2034, "polynomial": 264, "stream": 1})
MODULE_FEATURES = {"default", "polynomial", "stream", "test-only"}
REPRESENTATION_FEATURES = {"default", "polynomial", "stream"}


PRODUCTION_FORBIDDEN_PATTERNS = {
    "C ABI declaration": re.compile(r"extern\s*\"C\""),
    "native link attribute": re.compile(r"#\s*\[\s*link\s*\("),
    "process spawning": re.compile(r"(?:std::)?process::Command|\bCommand::new\s*\("),
    "dynamic library loading": re.compile(r"\b(?:libloading|dlopen|dlsym)\b"),
    "C isl library": re.compile(r"\b(?:libisl|isl[_-]sys)\b", re.I),
    "reference executable": re.compile(r"isl_port_reference_oracle|\.rust-port-completion"),
    "old Rust tree path": re.compile(r"(?:\.\./)+rust(?:/|(?=[\"'\\s]))|/rust/"),
    "unimplemented macro": re.compile(r"\bunimplemented!\s*\("),
    "todo macro": re.compile(r"\btodo!\s*\("),
}
PAYLOAD_STANDARD_TYPE_TOKENS = {"Cell"}
PAYLOAD_AMBIGUOUS_TYPE_TOKENS = {
    "Space": {"Map", "Set"},
    "SetMatrixOrder / MapMatrixOrder": {"Set"},
}
DECISION_FIELDS = (
    "target_type",
    "target_item",
    "target_signature",
    "receiver",
    "ownership",
    "tuple_equation",
    "weakening",
    "fallibility",
    "error_type",
    "parameter_alignment",
    "callback_behavior",
    "user_error_behavior",
    "feature",
    "component",
    "phase",
    "oracle_id",
)


def load_schema() -> dict[str, Any]:
    document = json.loads(SCHEMA_PATH.read_text(encoding="utf-8"))
    if not isinstance(document, dict) or document.get("schema_version") != 1:
        raise ValueError(f"{SCHEMA_PATH}: schema_version must be 1")
    return document


def read_tsv(path: Path, columns: list[str]) -> tuple[list[str], list[dict[str, str]]]:
    errors: list[str] = []
    with path.open(encoding="utf-8", newline="") as source:
        reader = csv.reader(source, delimiter="\t")
        header = next(reader, None)
        if header != columns:
            return [
                f"{path}: header does not match schema; expected {columns!r}, found {header!r}"
            ], []
        rows: list[dict[str, str]] = []
        for line_number, values in enumerate(reader, start=2):
            if len(values) != len(columns):
                errors.append(
                    f"{path}:{line_number}: expected {len(columns)} columns, "
                    f"found {len(values)}"
                )
                continue
            rows.append(dict(zip(columns, values)))
    return errors, rows


def duplicate_errors(
    path: Path, rows: list[dict[str, str]], fields: tuple[str, ...]
) -> list[str]:
    errors: list[str] = []
    for field in fields:
        seen: dict[str, int] = {}
        duplicates: list[str] = []
        for line_number, row in enumerate(rows, start=2):
            value = row[field]
            if value in seen:
                duplicates.append(f"{value!r} (lines {seen[value]} and {line_number})")
            else:
                seen[value] = line_number
        if duplicates:
            errors.append(f"{path}: duplicate {field}: {', '.join(duplicates[:10])}")
    return errors


def validate_schema(schema: dict[str, Any]) -> list[str]:
    errors: list[str] = []
    inventory = schema["inventory"]
    api_headers = inventory["api_headers"]
    header_lanes = inventory["header_lanes"]
    if len(api_headers) != len(set(api_headers)):
        errors.append("schema.json: inventory.api_headers contains duplicates")
    if set(api_headers) != set(header_lanes):
        missing = sorted(set(api_headers) - set(header_lanes))
        extra = sorted(set(header_lanes) - set(api_headers))
        errors.append(
            f"schema.json: header_lanes differs from api_headers; missing={missing!r}, "
            f"extra={extra!r}"
        )
    if not set(header_lanes.values()) <= set(inventory["review_lanes"]):
        errors.append("schema.json: header_lanes contains an unknown review lane")
    ledger_files = [
        schema[name]["file"]
        for name in ("api", "rust_api", "representations", "modules", "oracles", "oracle_cases")
    ]
    if len(ledger_files) != len(set(ledger_files)):
        errors.append("schema.json: ledger file ownership is not unique")

    gate_counts = inventory.get("gate_a_counts")
    expected_gate_fields = {
        "supported_api", "excluded_api", "representations", "modules", "oracles",
        "oracle_templates", "oracle_generators", "oracle_comparators",
        "oracle_strategy_operations", "migration_components", "public_export_owners",
        "public_export_names", "api_target_handle_names", "rust_api_items",
        "excluded_api_with_replacements",
    }
    if not isinstance(gate_counts, dict) or set(gate_counts) != expected_gate_fields:
        errors.append("schema.json: inventory.gate_a_counts has an invalid field set")
    elif any(not isinstance(value, int) or value <= 0 for value in gate_counts.values()):
        errors.append("schema.json: all Gate A counts must be positive integers")
    else:
        if gate_counts["supported_api"] + gate_counts["excluded_api"] != inventory["expected_candidates"]:
            errors.append("schema.json: Gate A API counts do not sum to expected_candidates")
        if gate_counts["supported_api"] != sum(EXPECTED_COMPLETE_FEATURES.values()):
            errors.append("schema.json: Gate A supported count differs from feature totals")
        lane_total = sum(sum(counts.values()) for counts in EXPECTED_COMPLETE_LANES.values())
        if lane_total != inventory["expected_candidates"]:
            errors.append("schema.json: complete lane counts do not sum to expected_candidates")
        if gate_counts["public_export_owners"] < gate_counts["public_export_names"]:
            errors.append("schema.json: public owner count cannot be below distinct name count")
        if gate_counts["oracle_templates"] != gate_counts["oracles"]:
            errors.append("schema.json: every oracle family must own one executable template")
        if gate_counts["oracle_generators"] != len(oracle_generators.GENERATOR_AXES):
            errors.append("schema.json: oracle generator count differs from executable registry")
        if gate_counts["oracle_comparators"] != len(oracle_generators.COMPARATORS):
            errors.append("schema.json: oracle comparator count differs from executable registry")
        if gate_counts["oracle_strategy_operations"] != len(oracle_generators.STRATEGY_OPERATIONS):
            errors.append("schema.json: oracle operation count differs from executable registry")
    case_schema = schema.get("oracle_cases")
    if not isinstance(case_schema, dict):
        errors.append("schema.json: oracle_cases schema is missing")
    else:
        if set(case_schema.get("top_fields", [])) != review_oracles.MANIFEST_FIELDS:
            errors.append("schema.json: oracle case top fields differ from the reviewer")
        if set(case_schema.get("template_fields", [])) != review_oracles.TEMPLATE_FIELDS:
            errors.append("schema.json: oracle template fields differ from the reviewer")
        if set(case_schema.get("profile_fields", [])) != {
            "allocation_cow", "tuple_compile", "callback_panic", "cancellation", "error",
        }:
            errors.append("schema.json: oracle profile fields are invalid")

    reference = inventory.get("immutable_reference")
    if not isinstance(reference, dict):
        errors.append("schema.json: inventory.immutable_reference must be an object")
    else:
        if reference.get("path") != "rust":
            errors.append("schema.json: immutable reference path must remain rust")
        if reference.get("excluded_top_level_entries") != ["target"]:
            errors.append("schema.json: only rust/target may be excluded from the immutable fingerprint")
        if not isinstance(reference.get("expected_files"), int) or reference["expected_files"] <= 0:
            errors.append("schema.json: immutable reference file count must be positive")
        if not re.fullmatch(r"[0-9a-f]{64}", str(reference.get("sha256", ""))):
            errors.append("schema.json: immutable reference sha256 is invalid")
    return errors


def validate_api(
    schema: dict[str, Any], path: Path, *, allow_unclassified: bool
) -> tuple[list[str], int]:
    api_schema = schema["api"]
    errors, rows = read_tsv(path, api_schema["columns"])
    if errors:
        return errors, len(rows)

    errors.extend(duplicate_errors(path, rows, ("candidate_id", "c_symbol")))
    required_extracted = api_schema["required_extracted"]
    statuses = set(api_schema["statuses"])
    curations = set(schema["inventory"]["curation_values"])
    review_lanes = set(schema["inventory"]["review_lanes"])

    unclassified: list[str] = []
    for line_number, row in enumerate(rows, start=2):
        for field in required_extracted:
            if not row[field]:
                errors.append(f"{path}:{line_number}: extracted field {field} is empty")
        if row["candidate_id"] != row["c_symbol"]:
            errors.append(
                f"{path}:{line_number}: candidate_id must equal the unique C symbol"
            )
        if row["status"] not in statuses:
            errors.append(
                f"{path}:{line_number}: unknown status {row['status']!r}"
            )
        if row["curation"] not in curations:
            errors.append(
                f"{path}:{line_number}: unknown curation {row['curation']!r}"
            )
        if row["review_lane"] not in review_lanes:
            errors.append(
                f"{path}:{line_number}: unknown review_lane {row['review_lane']!r}"
            )

        if row["status"] == "UNCLASSIFIED":
            unclassified.append(row["candidate_id"])
        elif row["status"] == "SUPPORTED":
            for field in api_schema["required_supported"]:
                if not row[field]:
                    errors.append(
                        f"{path}:{line_number}: supported row requires {field}"
                    )
        elif row["status"] == "EXCLUDED":
            for field in api_schema["required_excluded"]:
                if not row[field]:
                    errors.append(
                        f"{path}:{line_number}: excluded row requires {field}"
                    )

    inventory = schema["inventory"]
    if len(rows) != inventory["expected_candidates"]:
        errors.append(
            f"{path}: expected {inventory['expected_candidates']} candidates, found {len(rows)}"
        )
    binding_exports = sum(row["curation"] == "binding_export" for row in rows)
    if binding_exports != inventory["expected_binding_exports"]:
        errors.append(
            f"{path}: expected {inventory['expected_binding_exports']} binding exports, "
            f"found {binding_exports}"
        )
    if unclassified and not allow_unclassified:
        sample = ", ".join(unclassified[:10])
        errors.append(
            f"{path}: {len(unclassified)} unclassified candidates; first: {sample}"
        )

    component_phases: dict[str, str] = {}
    migration = json.loads(MIGRATION_PATH.read_text(encoding="utf-8"))
    for component in migration["components"]:
        component_phases[component["id"]] = str(component["phase"])

    target_owners: dict[tuple[str, str], list[tuple[str, int]]] = {}
    forbidden_surface = (
        "isl_",
        "extern \"c\"",
        "unsafe",
        "*mut ",
        "*const ",
        "void *",
        "file *",
        "libc::",
        "std::ffi",
        "cstr",
        "cstring",
        "nonnull",
        "rug::",
        "gmp",
        "rc<",
        "refcell<",
        "arc<",
        "mutex<",
        "rwlock<",
    )
    generic_object = re.compile(
        r"(?:^|[^A-Za-z0-9_])(Object|Obj|IslObject|GenericObject|ObjectRef|List|HMap|Maybe)(?:\b|<)"
    )
    banned_compatibility_items = {
        "alloc",
        "copy",
        "free",
        "get_ctx",
        "get_space",
        "manage",
        "manage_copy",
        "read_from_file",
        "read_from_str",
        "to_str",
    }
    try_justifications = (
        "callback",
        "downcast",
        "refinement",
        "representability",
        "mismatch",
        "shape",
        "user",
        "scope",
        "non-lossily",
    )
    for line_number, row in enumerate(rows, start=2):
        status = row["status"]
        if status == "UNCLASSIFIED":
            populated = [field for field in DECISION_FIELDS if row[field]]
            if populated:
                errors.append(
                    f"{path}:{line_number}: unclassified row has partial decision fields {populated!r}"
                )
            continue
        if status == "EXCLUDED":
            populated = [field for field in DECISION_FIELDS if row[field]]
            if populated:
                errors.append(
                    f"{path}:{line_number}: excluded row has zombie target fields {populated!r}"
                )
            continue

        component = row["component"]
        if component_phases.get(component) != row["phase"]:
            errors.append(
                f"{path}:{line_number}: {row['c_symbol']} component/phase "
                f"{component!r}/{row['phase']!r} differs from migration DAG"
            )
        if row["feature"] not in ("default", "polynomial", "stream"):
            errors.append(
                f"{path}:{line_number}: {row['c_symbol']} has unknown feature {row['feature']!r}"
            )
        if (
            component == "polynomial"
            and row["feature"] != "polynomial"
            and row["c_family"] != "vertices"
        ):
            errors.append(
                f"{path}:{line_number}: {row['c_symbol']} non-vertex polynomial component must be feature-gated"
            )
        if row["feature"] == "polynomial" and component != "polynomial" and row["c_symbol"] not in (
            "isl_options_get_bound",
            "isl_options_set_bound",
        ):
            errors.append(
                f"{path}:{line_number}: {row['c_symbol']} unexpected non-polynomial owner for polynomial feature"
            )
        if row["feature"] == "stream" and row["c_symbol"] != "isl_stream_read_obj":
            errors.append(
                f"{path}:{line_number}: {row['c_symbol']} unexpected stream feature owner"
            )

        surface = " ".join((row["target_type"], row["target_item"], row["target_signature"]))
        lower_surface = surface.lower()
        for token in forbidden_surface:
            if token in lower_surface:
                errors.append(
                    f"{path}:{line_number}: {row['c_symbol']} exposes forbidden backend/ownership token {token!r}"
                )
        if generic_object.search(surface):
            errors.append(
                f"{path}:{line_number}: {row['c_symbol']} introduces a forbidden generic object/list lattice"
            )
        for token in ("/*", "*/", "...", "TODO", "placeholder", "corresponding", "equivalent"):
            if token.lower() in lower_surface:
                errors.append(
                    f"{path}:{line_number}: {row['c_symbol']} target surface contains prose/placeholder token {token!r}"
                )

        items = [item.strip() for item in row["target_item"].split(";")]
        for item in items:
            if item in banned_compatibility_items or item.endswith(("_copy", "_free", "_si", "_ui")):
                errors.append(
                    f"{path}:{line_number}: {row['c_symbol']} retains compatibility-style target item {item!r}"
                )
            target_owners.setdefault((row["target_type"], item), []).append(
                (row["c_symbol"], line_number)
            )
        if "Result<" in row["target_signature"] and row["fallibility"] == "infallible":
            errors.append(
                f"{path}:{line_number}: {row['c_symbol']} exposes Result but is classified infallible"
            )
        if row["receiver"] == "self" and "consume" not in row["ownership"].lower():
            errors.append(
                f"{path}:{line_number}: {row['c_symbol']} consuming receiver lacks consuming ownership semantics"
            )
        if row["receiver"] == "&self" and "borrow" not in row["ownership"].lower():
            errors.append(
                f"{path}:{line_number}: {row['c_symbol']} borrowed receiver lacks borrowing ownership semantics"
            )
        if "try_" in row["target_item"] or "try_" in row["target_signature"]:
            if "Result<" not in row["target_signature"]:
                errors.append(
                    f"{path}:{line_number}: {row['c_symbol']} try surface lacks a Result return"
                )
            fallibility = row["fallibility"].lower()
            if not any(reason in fallibility for reason in try_justifications):
                errors.append(
                    f"{path}:{line_number}: {row['c_symbol']} has a premature broad try surface without a focused failure domain"
                )

    for (target_type, target_item), owners in target_owners.items():
        if len(owners) <= 1:
            continue
        detail = ", ".join(f"{symbol}@{line}" for symbol, line in owners)
        errors.append(
            f"{path}: duplicate target ownership for {target_type}::{target_item}: {detail}"
        )

    for line_number, row in enumerate(rows, start=2):
        if "deprecated" in row["c_attributes"].split(",") and row["status"] != "EXCLUDED":
            errors.append(
                f"{path}:{line_number}: deprecated candidate {row['c_symbol']} must remain excluded"
            )
        if row["c_symbol"].endswith(("_copy", "_free")) and row["status"] == "SUPPORTED":
            errors.append(
                f"{path}:{line_number}: lifecycle candidate {row['c_symbol']} must map to Clone/Drop by exclusion"
            )

    if not allow_unclassified:
        for lane, expected in EXPECTED_COMPLETE_LANES.items():
            actual = Counter(row["status"] for row in rows if row["review_lane"] == lane)
            if actual != expected:
                errors.append(
                    f"{path}: complete {lane} status counts differ: expected {expected!r}, found {actual!r}"
                )
        features = Counter(row["feature"] for row in rows if row["status"] == "SUPPORTED")
        if features != EXPECTED_COMPLETE_FEATURES:
            errors.append(
                f"{path}: supported feature counts differ: expected {EXPECTED_COMPLETE_FEATURES!r}, found {features!r}"
            )
    return errors, len(rows)

def validate_candidate_universe(
    schema: dict[str, Any],
    api_rows: list[dict[str, str]],
    *,
    extracted_rows: list[dict[str, str]] | None = None,
) -> list[str]:
    errors: list[str] = []
    if extracted_rows is None:
        try:
            extracted_rows = extract_api.extract_rows(schema)
        except (OSError, RuntimeError, subprocess.SubprocessError) as error:
            return [f"cannot reproduce C candidate universe: {error}"]
    actual = {row["candidate_id"]: row for row in api_rows}
    reproduced = {row["candidate_id"]: row for row in extracted_rows}
    if len(actual) != len(api_rows):
        errors.append("api.tsv: duplicate candidate IDs prevent candidate-universe comparison")
    if len(reproduced) != len(extracted_rows):
        errors.append("reproduced C candidate universe contains duplicate candidate IDs")
    missing = sorted(set(reproduced) - set(actual))
    extra = sorted(set(actual) - set(reproduced))
    if missing or extra:
        errors.append(f"C candidate universe differs: missing={missing}, extra={extra}")
    for candidate_id in sorted(set(actual) & set(reproduced)):
        row = actual[candidate_id]
        extracted = reproduced[candidate_id]
        for field in extract_api.EXTRACTION_FIELDS:
            if row.get(field) != extracted.get(field):
                errors.append(
                    f"{candidate_id}: extracted {field} differs from configured headers"
                )
    try:
        installed_symbols = extract_api.configured_candidate_symbols(schema)
    except (OSError, RuntimeError, subprocess.SubprocessError) as error:
        errors.append(f"cannot reconstruct configured installed-header universe: {error}")
    else:
        installed_missing = sorted(installed_symbols - set(actual))
        installed_extra = sorted(set(actual) - installed_symbols)
        if installed_missing or installed_extra:
            errors.append(
                "configured installed-header universe differs: "
                f"missing={installed_missing}, extra={installed_extra}"
            )
    return errors



def validate_json_ledger(schema: dict[str, Any], ledger_name: str) -> tuple[list[str], int]:
    ledger_schema = schema[ledger_name]
    path = ROOT / ledger_schema["file"]
    errors: list[str] = []
    try:
        document: Any = json.loads(path.read_text(encoding="utf-8"))
    except json.JSONDecodeError as error:
        return [f"{path}:{error.lineno}:{error.colno}: {error.msg}"], 0

    if not isinstance(document, dict):
        return [f"{path}: top-level value must be an object"], 0
    entries_key = ledger_schema["entries_key"]
    expected_top_level = {"ledger", "schema_version", entries_key}
    if set(document) != expected_top_level:
        errors.append(
            f"{path}: top-level fields must be {sorted(expected_top_level)!r}, "
            f"found {sorted(document)!r}"
        )
    if document.get("ledger") != ledger_schema["ledger"]:
        errors.append(
            f"{path}: ledger must be {ledger_schema['ledger']!r}, "
            f"found {document.get('ledger')!r}"
        )
    if document.get("schema_version") != schema["schema_version"]:
        errors.append(
            f"{path}: schema_version must be {schema['schema_version']}"
        )

    entries = document.get(entries_key)
    if not isinstance(entries, list):
        errors.append(f"{path}: {entries_key} must be an array")
        return errors, 0

    expected_fields = set(ledger_schema["entry_fields"])
    statuses = set(ledger_schema["statuses"])
    identity = "type" if ledger_name == "representations" else "module"
    identities: dict[str, int] = {}
    for index, entry in enumerate(entries):
        location = f"{path}:{entries_key}[{index}]"
        if not isinstance(entry, dict):
            errors.append(f"{location}: entry must be an object")
            continue
        if set(entry) != expected_fields:
            errors.append(
                f"{location}: fields must be {sorted(expected_fields)!r}, "
                f"found {sorted(entry)!r}"
            )
            continue
        if entry["status"] not in statuses:
            errors.append(f"{location}: unknown status {entry['status']!r}")
        value = entry[identity]
        if not isinstance(value, str) or not value:
            errors.append(f"{location}: {identity} must be a non-empty string")
        elif value in identities:
            errors.append(
                f"{location}: duplicate {identity} {value!r}; first at index {identities[value]}"
            )
        else:
            identities[value] = index
    return errors, len(entries)


def load_json_entries(schema: dict[str, Any], ledger_name: str) -> list[dict[str, Any]]:
    ledger_schema = schema[ledger_name]
    document = json.loads((ROOT / ledger_schema["file"]).read_text(encoding="utf-8"))
    entries = document.get(ledger_schema["entries_key"])
    if not isinstance(entries, list):
        return []
    return [entry for entry in entries if isinstance(entry, dict)]


def migration_components(
    migration: dict[str, Any],
) -> tuple[list[str], dict[str, dict[str, Any]], dict[str, list[str]], list[str]]:
    errors: list[str] = []
    raw_components = migration.get("components")
    if migration.get("schema_version") != 1 or not isinstance(raw_components, list):
        return [], {}, {}, ["rust-port-migration-phases.json has an invalid schema"]
    order: list[str] = []
    components: dict[str, dict[str, Any]] = {}
    for index, item in enumerate(raw_components):
        if not isinstance(item, dict) or not isinstance(item.get("id"), str):
            errors.append(f"migration component {index} is invalid")
            continue
        name = item["id"]
        if name in components:
            errors.append(f"migration component {name!r} is duplicated")
            continue
        order.append(name)
        components[name] = item
    for name, item in components.items():
        dependencies = item.get("depends_on")
        phase = item.get("phase")
        if not isinstance(phase, int) or phase < 0:
            errors.append(f"migration component {name}: phase must be a non-negative integer")
        if not isinstance(dependencies, list) or any(
            not isinstance(dependency, str) for dependency in dependencies
        ):
            errors.append(f"migration component {name}: depends_on must be a string array")
            continue
        for dependency in dependencies:
            if dependency not in components:
                errors.append(f"migration component {name}: unknown dependency {dependency}")
            elif isinstance(phase, int) and components[dependency].get("phase", phase) > phase:
                errors.append(f"migration component {name}: depends on later-phase {dependency}")

    closures: dict[str, list[str]] = {}
    visiting: set[str] = set()
    visited: set[str] = set()

    def visit(name: str) -> set[str]:
        if name in visiting:
            errors.append(f"migration component dependency cycle includes {name}")
            return set()
        if name in visited:
            return set(closures[name])
        visiting.add(name)
        found: set[str] = set()
        for dependency in components[name].get("depends_on", []):
            if dependency not in components:
                continue
            found.add(dependency)
            found.update(visit(dependency))
        visiting.remove(name)
        visited.add(name)
        closures[name] = [candidate for candidate in order if candidate in found]
        return found

    for name in order:
        visit(name)
    return order, components, closures, errors


def validate_modules_cross(
    schema: dict[str, Any],
    api_rows: list[dict[str, str]],
    modules: list[dict[str, Any]],
    migration: dict[str, Any],
    *,
    allow_incomplete: bool,
) -> tuple[list[str], int, int]:
    errors: list[str] = []
    order, components, closures, graph_errors = migration_components(migration)
    errors.extend(graph_errors)
    paths: dict[str, str] = {}
    export_owners: dict[tuple[str, str], str] = {}
    export_names: set[str] = set()
    owned_components: set[str] = set()
    for index, item in enumerate(modules):
        location = f"modules.json:modules[{index}]"
        name = item.get("module")
        if not isinstance(name, str) or not name:
            errors.append(f"{location}: module must be non-empty text")
            continue
        if not allow_incomplete and item.get("status") != "FROZEN":
            errors.append(f"{location}: {name} is not FROZEN")
        component = item.get("component")
        if component not in components:
            errors.append(f"{location}: {name} has unknown component {component!r}")
            continue
        owned_components.add(component)
        if item.get("phase") != components[component].get("phase"):
            errors.append(f"{location}: {name} phase differs from component {component}")
        if item.get("allowed_dependencies") != closures.get(component):
            errors.append(f"{location}: {name} dependency closure differs from migration DAG")
        feature = item.get("feature")
        if feature not in MODULE_FEATURES:
            errors.append(f"{location}: {name} has unknown feature {feature!r}")
        path = item.get("path")
        if not isinstance(path, str) or not path.endswith(".rs"):
            errors.append(f"{location}: {name} path must be a final .rs path")
        else:
            parts = Path(path).parts
            if Path(path).is_absolute() or ".." in parts or parts[0] not in {"src", "tests"}:
                errors.append(f"{location}: {name} path escapes the final crate source roots")
            if path in paths:
                errors.append(f"{location}: path {path!r} is also owned by {paths[path]}")
            paths[path] = name
        exports = item.get("public_exports")
        export_fields = set(schema["modules"]["public_export_fields"])
        if not isinstance(exports, list):
            errors.append(f"{location}: {name} public_exports must be an array")
            continue
        namespace = name.split("::", 1)[0]
        local_exports: set[str] = set()
        for export in exports:
            if not isinstance(export, dict) or set(export) != export_fields:
                errors.append(f"{location}: {name} has a malformed public export")
                continue
            export_name = export.get("name")
            export_kind = export.get("kind")
            export_feature = export.get("feature")
            if not isinstance(export_name, str) or not export_name:
                errors.append(f"{location}: {name} has an empty public export name")
                continue
            if export_name in local_exports:
                errors.append(f"{location}: {name} repeats public export {export_name}")
            local_exports.add(export_name)
            if export_kind not in {"type", "trait", "function"}:
                errors.append(f"{location}: {name}::{export_name} has unknown kind {export_kind!r}")
            if export_feature not in REPRESENTATION_FEATURES:
                errors.append(f"{location}: {name}::{export_name} has unknown feature {export_feature!r}")
            if feature in {"polynomial", "stream"} and export_feature != feature:
                errors.append(f"{location}: {name}::{export_name} feature differs from its gated module")
            key = (namespace, export_name)
            if key in export_owners:
                errors.append(
                    f"{location}: {namespace}::{export_name} is also defined by {export_owners[key]}"
                )
            export_owners[key] = name
            export_names.add(export_name)

    supported_components = {row["component"] for row in api_rows if row["status"] == "SUPPORTED"}
    for row in api_rows:
        if row["status"] != "SUPPORTED":
            continue
        component = row["component"]
        if component not in components:
            errors.append(f"api.tsv: {row['c_symbol']} has unknown component {component}")
        elif row["phase"] != str(components[component]["phase"]):
            errors.append(f"api.tsv: {row['c_symbol']} phase differs from {component}")
    if not allow_incomplete:
        expected = schema["inventory"]["gate_a_counts"]
        if len(modules) != expected["modules"]:
            errors.append(f"modules.json: expected {expected['modules']} modules, found {len(modules)}")
        if len(order) != expected["migration_components"]:
            errors.append(
                f"migration graph: expected {expected['migration_components']} components, found {len(order)}"
            )
        missing_components = sorted(set(order) - owned_components)
        if missing_components:
            errors.append("migration components without modules: " + ", ".join(missing_components))
        uncovered = sorted(supported_components - owned_components)
        if uncovered:
            errors.append("supported API components without modules: " + ", ".join(uncovered))
        if len(export_owners) != expected["public_export_owners"]:
            errors.append(
                f"modules.json: expected {expected['public_export_owners']} public export owners, "
                f"found {len(export_owners)}"
            )
        if len(export_names) != expected["public_export_names"]:
            errors.append(
                f"modules.json: expected {expected['public_export_names']} public export names, "
                f"found {len(export_names)}"
            )
    return errors, len(export_owners), len(export_names)


def api_target_names(api_rows: list[dict[str, str]]) -> dict[str, set[str]]:
    names: dict[str, set[str]] = {}
    for row in api_rows:
        if row["status"] != "SUPPORTED":
            continue
        for part in re.split(r"\s*(?:/|;)\s*", row["target_type"]):
            if part == "crate":
                continue
            match = re.match(r"(?:[a-z_][a-z0-9_]*::)*([A-Z][A-Za-z0-9_]*)", part)
            if match:
                names.setdefault(match.group(1), set()).add(row["feature"])
    return names


def representation_mentions(item: dict[str, Any], name: str) -> bool:
    text = " ".join(
        str(item.get(field, ""))
        for field in ("type", "public_identity", "private_payload")
    )
    return re.search(rf"\b{re.escape(name)}\b", text) is not None


def validate_representation_coverage(
    schema: dict[str, Any],
    api_rows: list[dict[str, str]],
    representations: list[dict[str, Any]],
    modules: list[dict[str, Any]],
    *,
    allow_incomplete: bool,
) -> tuple[list[str], int]:
    errors: list[str] = []
    module_by_name = {
        item.get("module"): item
        for item in modules
        if isinstance(item.get("module"), str)
    }
    for index, item in enumerate(representations):
        location = f"representations.json:representations[{index}]"
        if not allow_incomplete and item.get("status") != "FROZEN":
            errors.append(f"{location}: representation is not FROZEN")
        feature = item.get("feature")
        if feature not in REPRESENTATION_FEATURES:
            errors.append(f"{location}: unknown feature {feature!r}")
        for field, value in item.items():
            if not isinstance(value, str) or not value:
                errors.append(f"{location}: {field} must be non-empty text")
        module_name = item.get("module")
        module = module_by_name.get(module_name)
        if module is None:
            errors.append(f"{location}: representation module {module_name!r} has no final file")
        elif "facade" in str(module.get("kind")):
            errors.append(f"{location}: representation cannot be owned by facade {module_name}")
        elif module.get("feature") in {"polynomial", "stream"} and feature != module.get("feature"):
            errors.append(f"{location}: representation feature differs from gated module {module_name}")
    if allow_incomplete:
        return errors, 0

    expected = schema["inventory"]["gate_a_counts"]
    if len(representations) != expected["representations"]:
        errors.append(
            f"representations.json: expected {expected['representations']} entries, "
            f"found {len(representations)}"
        )

    type_exports: list[tuple[str, dict[str, str]]] = []
    export_features: dict[str, set[str]] = {}
    for module in modules:
        module_name = module.get("module")
        if not isinstance(module_name, str):
            continue
        for export in module.get("public_exports", []):
            if not isinstance(export, dict):
                continue
            export_name = export.get("name")
            export_feature = export.get("feature")
            if isinstance(export_name, str) and isinstance(export_feature, str):
                export_features.setdefault(export_name, set()).add(export_feature)
            if export.get("kind") == "type":
                type_exports.append((module_name, export))

    for module_name, export in type_exports:
        export_name = export["name"]
        export_feature = export["feature"]
        candidates = [
            item
            for item in representations
            if item.get("module") == module_name
            and representation_mentions(item, export_name)
        ]
        if not candidates:
            errors.append(
                f"{module_name}::{export_name}: public type lacks a representation owned by its final module"
            )
            continue
        if export_feature not in {item.get("feature") for item in candidates}:
            errors.append(
                f"{module_name}::{export_name}: {export_feature} export lacks a matching representation feature"
            )

    targets = api_target_names(api_rows)
    if len(targets) != expected["api_target_handle_names"]:
        errors.append(
            f"api.tsv: expected {expected['api_target_handle_names']} target handle names, "
            f"found {len(targets)}"
        )
    missing_owners = sorted(set(targets) - set(export_features))
    if missing_owners:
        errors.append("API target handles without module owners: " + ", ".join(missing_owners))
    for name, api_features in targets.items():
        owned_features = export_features.get(name, set())
        missing_features = (
            ["default"] if "default" in api_features and "default" not in owned_features
            else sorted(api_features - owned_features) if "default" not in api_features
            else []
        )
        if missing_features:
            errors.append(
                f"{name}: API target features lack module ownership: {', '.join(missing_features)}"
            )
    return errors, len(targets)
def validate_signature_dependencies(
    api_rows: list[dict[str, str]],
    rust_rows: list[dict[str, str]],
    representations: list[dict[str, Any]],
    modules: list[dict[str, Any]],
    migration: dict[str, Any],
) -> list[str]:
    errors: list[str] = []
    _, _, closures, graph_errors = migration_components(migration)
    if graph_errors:
        return graph_errors
    owners: dict[str, list[tuple[str, str, str]]] = {}
    for module in modules:
        module_name = module.get("module")
        component = module.get("component")
        if not isinstance(module_name, str) or not isinstance(component, str):
            continue
        for export in module.get("public_exports", []):
            if not isinstance(export, dict):
                continue
            name = export.get("name")
            feature = export.get("feature")
            if isinstance(name, str) and isinstance(feature, str):
                owners.setdefault(name, []).append((module_name, component, feature))
    module_by_name = {
        module.get("module"): module
        for module in modules
        if isinstance(module.get("module"), str)
    }
    ignored_generics = review_rust_api.GENERIC_NAMES | {"Self"}
    for representation in representations:
        module_name = representation.get("module")
        module = module_by_name.get(module_name)
        feature = representation.get("feature")
        if module is None or not isinstance(feature, str):
            continue
        component = module.get("component")
        if not isinstance(component, str):
            continue
        for token in set(
            re.findall(r"\b[A-Z][A-Za-z0-9_]*\b", str(representation.get("type", "")))
        ) - ignored_generics:
            owner = (module_name, component, feature)
            if owner not in owners.setdefault(token, []):
                owners[token].append(owner)

    rows: list[tuple[str, str, str, str]] = [
        (
            row["candidate_id"],
            row["component"],
            row["feature"],
            f"{row['target_type']} {row['target_signature']}",
        )
        for row in api_rows
        if row["status"] == "SUPPORTED"
    ]
    rows.extend(
        (
            row["rust_item_id"],
            row["component"],
            row["feature"],
            row["signature"],
        )
        for row in rust_rows
        if row["surface_owner"] == "crate"
    )
    for row_id, component, feature, signature in rows:
        allowed_components = set(closures.get(component, [])) | {component}
        visible_features = {"default", feature}
        for token in sorted(set(re.findall(r"\b[A-Z][A-Za-z0-9_]*\b", signature))):
            candidates = owners.get(token)
            if not candidates:
                continue
            visible = [owner for owner in candidates if owner[2] in visible_features]
            if not visible:
                errors.append(
                    f"{row_id}: {feature} signature leaks feature-gated public type {token}"
                )
            elif not any(owner[1] in allowed_components for owner in visible):
                destinations = ", ".join(sorted({owner[1] for owner in visible}))
                errors.append(
                    f"{row_id}: signature type {token} creates a component back-edge to {destinations}"
                )
    for representation in representations:
        module = module_by_name.get(representation.get("module"))
        if module is None:
            continue
        component = module.get("component")
        feature = representation.get("feature")
        if not isinstance(component, str) or not isinstance(feature, str):
            continue
        allowed_components = set(closures.get(component, [])) | {component}
        visible_features = {"default", feature}
        payload = str(representation.get("private_payload", ""))
        if '#[cfg(feature = "polynomial")]' in payload:
            visible_features.add("polynomial")
        ignored_payload_tokens = (
            ignored_generics
            | PAYLOAD_STANDARD_TYPE_TOKENS
            | PAYLOAD_AMBIGUOUS_TYPE_TOKENS.get(str(representation.get("type")), set())
        )
        for token in sorted(
            set(re.findall(r"\b[A-Z][A-Za-z0-9_]*\b", payload))
            - ignored_payload_tokens
        ):
            candidates = owners.get(token)
            if not candidates:
                continue
            visible = [owner for owner in candidates if owner[2] in visible_features]
            if not visible:
                errors.append(
                    f"{representation.get('type')}: {feature} private payload leaks "
                    f"feature-gated type {token}"
                )
            elif not any(owner[1] in allowed_components for owner in visible):
                destinations = ", ".join(sorted({owner[1] for owner in visible}))
                errors.append(
                    f"{representation.get('type')}: private payload type {token} "
                    f"creates a component back-edge to {destinations}"
                )
    return errors




def validate_oracles(
    schema: dict[str, Any],
    api_rows: list[dict[str, str]],
    rust_rows: list[dict[str, str]],
    *,
    allow_incomplete: bool,
) -> tuple[list[str], int, int]:
    oracle_schema = schema["oracles"]
    path = ROOT / oracle_schema["file"]
    errors, rows = read_tsv(path, oracle_schema["columns"])
    if errors:
        return errors, len(rows), 0
    errors.extend(duplicate_errors(path, rows, ("oracle_id",)))
    statuses = set(oracle_schema["statuses"])
    for line_number, row in enumerate(rows, start=2):
        if row["status"] not in statuses:
            errors.append(f"{path}:{line_number}: unknown status {row['status']!r}")
        if not row["oracle_id"]:
            errors.append(f"{path}:{line_number}: oracle_id is empty")
        for field in oracle_schema["columns"]:
            if not row[field]:
                errors.append(f"{path}:{line_number}: {row['oracle_id']} has empty {field}")
        if not allow_incomplete and row["status"] != "FROZEN":
            errors.append(f"{path}:{line_number}: {row['oracle_id']} is not FROZEN")
    if allow_incomplete:
        return errors, len(rows), 0
    errors.extend(review_oracles.validate(api_rows, rust_rows, rows))
    case_schema = schema["oracle_cases"]
    case_path = ROOT / case_schema["file"]
    try:
        case_document: Any = json.loads(case_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as error:
        errors.append(f"{case_path}: cannot load executable coverage: {error}")
        template_count = 0
    else:
        errors.extend(
            review_oracles.validate_case_manifest(
                case_document, api_rows, rust_rows, rows
            )
        )
        templates = case_document.get("templates", [])
        template_count = len(templates) if isinstance(templates, list) else 0
    expected = schema["inventory"]["gate_a_counts"]
    if len(rows) != expected["oracles"]:
        errors.append(f"oracles.tsv: expected {expected['oracles']} rows, found {len(rows)}")
    if template_count != expected["oracle_templates"]:
        errors.append(
            f"oracle_cases.json: expected {expected['oracle_templates']} templates, "
            f"found {template_count}"
        )
    return errors, len(rows), template_count


def scan_production_text(files: dict[str, str]) -> list[str]:
    errors: list[str] = []
    for path, text in files.items():
        for label, pattern in PRODUCTION_FORBIDDEN_PATTERNS.items():
            if pattern.search(text):
                errors.append(f"{path}: forbidden production {label}")
    return errors


def validate_cargo_features(features: Any) -> list[str]:
    expected = {"default": [], "polynomial": [], "stream": []}
    if not isinstance(features, dict):
        return ["Cargo.toml: cargo metadata features are missing"]
    normalized = {
        str(name): sorted(str(member) for member in members)
        for name, members in features.items()
        if isinstance(members, list)
    }
    if normalized != expected:
        return [
            "Cargo.toml: features must be independent default=[], polynomial=[], "
            f"stream=[]; found {normalized!r}"
        ]
    return []


def validate_production_isolation() -> tuple[list[str], int]:
    errors: list[str] = []
    source_files: dict[str, str] = {}
    forbidden_suffixes = {".c", ".cc", ".cpp", ".cxx", ".h", ".hpp", ".m", ".mm"}
    for path in sorted(RUST_V2.rglob("*")):
        try:
            relative = path.relative_to(RUST_V2)
        except ValueError:
            continue
        if relative.parts and relative.parts[0] == "target":
            continue
        if path.is_symlink():
            errors.append(f"rust-v2/{relative}: symlinks are forbidden in the production crate")
            continue
        if path.is_file() and path.suffix.lower() in forbidden_suffixes:
            errors.append(f"rust-v2/{relative}: native source is forbidden")
    for path in sorted((RUST_V2 / "src").rglob("*.rs")):
        source_files[path.relative_to(REPO_ROOT).as_posix()] = path.read_text(encoding="utf-8")
    manifest = RUST_V2 / "Cargo.toml"
    source_files[manifest.relative_to(REPO_ROOT).as_posix()] = manifest.read_text(encoding="utf-8")
    errors.extend(scan_production_text(source_files))
    if (RUST_V2 / "build.rs").exists():
        errors.append("rust-v2/build.rs: production build scripts are forbidden")

    metadata_result = subprocess.run(
        [
            "cargo", "metadata", "--format-version", "1", "--no-deps", "--locked",
            "--manifest-path", str(manifest),
        ],
        cwd=REPO_ROOT,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        check=False,
    )
    direct_dependencies = 0
    if metadata_result.returncode:
        errors.append("cargo metadata failed: " + metadata_result.stderr.strip())
    else:
        metadata = json.loads(metadata_result.stdout)
        manifest_path = manifest.resolve()
        package = next(
            (
                candidate
                for candidate in metadata.get("packages", [])
                if Path(candidate["manifest_path"]).resolve() == manifest_path
            ),
            None,
        )
        if package is None:
            errors.append("cargo metadata did not contain the rust-v2 package")
        else:
            dependencies = package.get("dependencies", [])
            direct_dependencies = len(dependencies)
            errors.extend(validate_cargo_features(package.get("features")))
            old_root = (REPO_ROOT / "rust").resolve()
            for dependency in dependencies:
                name = str(dependency.get("name", ""))
                normalized = name.lower().replace("-", "_")
                if normalized in {"isl_sys", "libisl_sys"} or (
                    "isl" in normalized and normalized.endswith("_sys")
                ):
                    errors.append(f"Cargo.toml: forbidden C isl dependency {name!r}")
                dependency_path = dependency.get("path")
                if dependency_path:
                    resolved = Path(dependency_path).resolve()
                    if resolved == old_root or old_root in resolved.parents:
                        errors.append(f"Cargo.toml: dependency {name!r} points into rust/")
    return errors, direct_dependencies


def immutable_reference_fingerprint(
    reference: dict[str, Any],
) -> tuple[list[str], int, str]:
    errors: list[str] = []
    root = REPO_ROOT / str(reference.get("path", ""))
    excluded = set(reference.get("excluded_top_level_entries", []))
    paths: list[Path] = []
    if not root.is_dir():
        return [f"immutable reference directory is missing: {root}"], 0, ""
    for path in root.rglob("*"):
        relative = path.relative_to(root)
        if relative.parts and relative.parts[0] in excluded:
            continue
        if path.is_symlink():
            errors.append(f"immutable reference contains symlink: {path}")
        elif path.is_file():
            paths.append(path)
    paths.sort(key=lambda path: path.relative_to(REPO_ROOT).as_posix())
    digest = hashlib.sha256()
    for path in paths:
        relative = path.relative_to(REPO_ROOT).as_posix()
        digest.update(relative.encode("utf-8"))
        digest.update(b"\0")
        digest.update(path.read_bytes())
        digest.update(b"\0")
    actual = digest.hexdigest()
    if len(paths) != reference.get("expected_files"):
        errors.append(
            f"immutable rust/ reference has {len(paths)} files, "
            f"expected {reference.get('expected_files')}"
        )
    if actual != reference.get("sha256"):
        errors.append(
            f"immutable rust/ reference fingerprint differs: {actual}"
        )
    return errors, len(paths), actual


def integration_self_test(
    schema: dict[str, Any],
    api_rows: list[dict[str, str]],
    representations: list[dict[str, Any]],
    modules: list[dict[str, Any]],
    migration: dict[str, Any],
    rust_rows: list[dict[str, str]],
    oracle_rows: list[dict[str, str]],
) -> int:
    rejected = 0

    missing_val = [
        item for item in copy.deepcopy(representations) if item.get("type") != "Val"
    ]
    if validate_representation_coverage(
        schema, api_rows, missing_val, modules, allow_incomplete=False
    )[0]:
        rejected += 1

    wrong_feature = copy.deepcopy(representations)
    for item in wrong_feature:
        if item.get("type") == "stream::Value":
            item["feature"] = "default"
    if validate_representation_coverage(
        schema, api_rows, wrong_feature, modules, allow_incomplete=False
    )[0]:
        rejected += 1

    wrong_representation_owner = copy.deepcopy(representations)
    for item in wrong_representation_owner:
        if item.get("type") == "UnionSet<S>":
            item["module"] = "union_map"
    if validate_representation_coverage(
        schema, api_rows, wrong_representation_owner, modules, allow_incomplete=False
    )[0]:
        rejected += 1

    wrong_dependency = copy.deepcopy(modules)
    wrong_dependency[0]["allowed_dependencies"] = []
    if validate_modules_cross(
        schema, api_rows, wrong_dependency, migration, allow_incomplete=False
    )[0]:
        rejected += 1

    feature_leak = copy.deepcopy(api_rows)
    leaked = next(
        row for row in feature_leak
        if row["status"] == "SUPPORTED" and row["feature"] == "default"
    )
    leaked["target_signature"] += " QPolynomial"
    if validate_signature_dependencies(
        feature_leak, rust_rows, representations, modules, migration
    ):
        rejected += 1

    missing_owner = copy.deepcopy(modules)
    for item in missing_owner:
        if item.get("module") == "ctx":
            item["public_exports"] = []
    if validate_representation_coverage(
        schema, api_rows, representations, missing_owner, allow_incomplete=False
    )[0]:
        rejected += 1

    missing_rust_item = [
        row for row in copy.deepcopy(rust_rows)
        if row.get("rust_item_id") != "rust.algorithm.try_sccs_by"
    ]
    if review_rust_api.validate(schema, api_rows, missing_rust_item, modules):
        rejected += 1

    unknown_replacement = copy.deepcopy(api_rows)
    for row in unknown_replacement:
        if row["candidate_id"] == "isl_id_list_alloc":
            row["replacement_ids"] = "rust.missing"
    if review_rust_api.validate(schema, unknown_replacement, rust_rows, modules):
        rejected += 1

    missing_oracle = oracle_rows[:-1]
    temporary_rows = {row["oracle_id"]: row for row in missing_oracle}
    required_ids = {row["oracle_id"] for row in api_rows if row["status"] == "SUPPORTED"}
    required_ids.update(row["oracle_id"] for row in rust_rows if row["status"] == "FROZEN")
    if required_ids - set(temporary_rows) or len(missing_oracle) != schema["inventory"]["gate_a_counts"]["oracles"]:
        rejected += 1

    case_document = json.loads(
        (ROOT / schema["oracle_cases"]["file"]).read_text(encoding="utf-8")
    )
    rejected += review_oracles.case_mutation_review(
        case_document, api_rows, rust_rows, oracle_rows
    )

    feature_cycle = {"default": [], "polynomial": [], "stream": ["polynomial"]}
    if validate_cargo_features(feature_cycle):
        rejected += 1

    if scan_production_text({"rust-v2/src/lib.rs": 'extern "C" { fn isl_ctx_alloc(); }'}):
        rejected += 1

    bad_reference = copy.deepcopy(schema["inventory"]["immutable_reference"])
    bad_reference["sha256"] = "0" * 64
    if immutable_reference_fingerprint(bad_reference)[0]:
        rejected += 1

    extracted_rows = [
        {field: row[field] for field in extract_api.EXTRACTION_FIELDS}
        for row in copy.deepcopy(api_rows)
    ]
    extracted_rows[0]["c_signature"] += " changed"
    if validate_candidate_universe(
        schema, api_rows, extracted_rows=extracted_rows
    ):
        rejected += 1

    build_root = REPO_ROOT / schema["inventory"]["configured_build"]
    incomplete_headers = extract_api.configured_installed_headers(build_root)
    incomplete_headers.remove("vertices.h")
    try:
        extract_api.configured_candidate_symbols(
            schema, installed_headers=incomplete_headers
        )
    except RuntimeError:
        rejected += 1

    expected_rejections = 21
    if rejected != expected_rejections:
        raise ValueError(
            f"integration self-test rejected {rejected} mutations, expected {expected_rejections}"
        )
    return rejected


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--allow-unclassified",
        action="store_true",
        help="validate an in-progress Gate-A inventory without accepting it as complete",
    )
    parser.add_argument(
        "--api",
        type=Path,
        help="validate an alternate api.tsv fixture against the frozen schema",
    )
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="also prove that representative cross-ledger and isolation mutations are rejected",
    )
    parser.add_argument(
        "--phase012-closure",
        action="store_true",
        help="require every Phase 0-2 exact row verified, every rephased row absent, and every redesign resolved",
    )
    arguments = parser.parse_args()

    try:
        schema = load_schema()
        errors = validate_schema(schema)
        api_path = arguments.api or ROOT / schema["api"]["file"]
        _, api_rows = read_tsv(api_path, schema["api"]["columns"])
        api_errors, api_count = validate_api(
            schema,
            api_path,
            allow_unclassified=arguments.allow_unclassified,
        )
        errors.extend(api_errors)
        errors.extend(validate_candidate_universe(schema, api_rows))
        representation_errors, representation_count = validate_json_ledger(
            schema, "representations"
        )
        errors.extend(representation_errors)
        module_errors, module_count = validate_json_ledger(schema, "modules")
        errors.extend(module_errors)
        representations = load_json_entries(schema, "representations")
        modules = load_json_entries(schema, "modules")
        migration = json.loads(MIGRATION_PATH.read_text(encoding="utf-8"))
        rust_api_errors, rust_rows = read_tsv(
            ROOT / schema["rust_api"]["file"], schema["rust_api"]["columns"]
        )
        errors.extend(rust_api_errors)
        rust_api_count = len(rust_rows)
        if not rust_api_errors and not arguments.allow_unclassified:
            errors.extend(review_rust_api.validate(schema, api_rows, rust_rows, modules))
        module_cross_errors, public_export_owners, public_export_names = validate_modules_cross(
            schema,
            api_rows,
            modules,
            migration,
            allow_incomplete=arguments.allow_unclassified,
        )
        errors.extend(module_cross_errors)
        representation_cross_errors, target_handle_names = validate_representation_coverage(
            schema,
            api_rows,
            representations,
            modules,
            allow_incomplete=arguments.allow_unclassified,
        )
        errors.extend(representation_cross_errors)
        errors.extend(
            validate_signature_dependencies(
                api_rows, rust_rows, representations, modules, migration
            )
        )
        oracle_errors, oracle_count, oracle_template_count = validate_oracles(
            schema,
            api_rows,
            rust_rows,
            allow_incomplete=arguments.allow_unclassified,
        )
        errors.extend(oracle_errors)
        errors.extend(
            review_phase012_exactness.review(
                allow_incomplete=not arguments.phase012_closure
            )
        )
        production_errors, direct_dependencies = validate_production_isolation()
        errors.extend(production_errors)
        reference_errors, reference_files, _ = immutable_reference_fingerprint(
            schema["inventory"]["immutable_reference"]
        )
        errors.extend(reference_errors)
        oracle_header, oracle_rows = read_tsv(
            ROOT / schema["oracles"]["file"], schema["oracles"]["columns"]
        )
        if not oracle_header:
            oracle_rows = []
        mutation_count = 0
        if arguments.self_test and not errors:
            mutation_count = integration_self_test(
                schema,
                api_rows,
                representations,
                modules,
                migration,
                rust_rows,
                oracle_rows,
            )
    except (OSError, ValueError, KeyError, json.JSONDecodeError) as error:
        print(error, file=sys.stderr)
        return 1

    if errors:
        for error in errors:
            print(error, file=sys.stderr)
        return 1

    status_counts: Counter[str] = Counter()
    status_counts.update(row["status"] for row in api_rows)
    status_text = ", ".join(
        f"{status}={status_counts[status]}" for status in sorted(status_counts)
    )
    print(
        "ledgers valid "
        f"(api={api_count} [{status_text}], rust_api={rust_api_count}, representations={representation_count}, "
        f"modules={module_count}, oracles={oracle_count}, oracle_templates={oracle_template_count}, components="
        f"{schema['inventory']['gate_a_counts']['migration_components']}, "
        f"public_export_owners={public_export_owners}, "
        f"public_export_names={public_export_names}, target_handles={target_handle_names}, "
        f"linked_exclusions={sum(row['status'] == 'EXCLUDED' and bool(row['replacement_ids']) for row in api_rows)}, "
        f"phase012_exactness={'closed' if arguments.phase012_closure else 'open'}, "
        f"immutable_reference_files={reference_files}, direct_dependencies={direct_dependencies}, "
        f"integration_mutations={mutation_count})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
