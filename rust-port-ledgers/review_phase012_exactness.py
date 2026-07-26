#!/usr/bin/env python3
"""Validate the Phase 0-2 exactness audit against independent inventories."""

from __future__ import annotations

import argparse
import csv
import re
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent
API_PATH = ROOT / "api.tsv"
AUDIT_PATH = ROOT / "phase012_exactness.tsv"
NODE_PATH = ROOT.parent / "c-dependency-map" / "symbol-nodes.tsv"
EDGE_PATH = ROOT.parent / "c-dependency-map" / "symbol-edges.tsv"
C_PROOF_PATHS = (
    ROOT.parent / "rust-port-audits" / "phase012-regressions" / "reference.c",
    ROOT.parent / "rust-port-audits" / "phase012-regressions" / "raw_basic.c",
)
RUST_PROOF_PATH = (
    ROOT.parent
    / "rust-port-audits"
    / "phase012-regressions"
    / "src"
    / "main.rs"
)
RUST_SYNTAX_PROOF = {
    "isl_val_ge": "val.cmp ",
    "isl_val_gt": "val.cmp ",
    "isl_val_le": "val.cmp ",
    "isl_val_lt": "val.cmp ",
}
PHASE4_C_UNITS = {
    "basis_reduction_tab",
    "isl_affine_hull",
    "isl_coalesce",
    "isl_convex_hull",
    "isl_equalities",
    "isl_factorization",
    "isl_lp",
    "isl_map_simplify",
    "isl_map_subtract",
    "isl_morph",
    "isl_sample",
    "isl_tab",
}
MANUAL_REPHASED_EVIDENCE = {
    "isl_basic_map_read_from_str": (
        "constructs and finalizes basic relations",
        "Phase-4 normalization/finalization kernel",
    ),
    "isl_map_to_str": (
        "split_aff",
        "isl_basic_map_finalize",
        "isl_map_plain_unshifted_simple_hull",
    ),
    "isl_set_is_params": (
        "parameter-domain space",
        "rephased isl_set_from_params path",
    ),
    "isl_set_to_str": (
        "split_aff",
        "isl_basic_map_finalize",
        "isl_map_plain_unshifted_simple_hull",
    ),
}

COLUMNS = [
    "candidate_id",
    "original_phase",
    "classification",
    "target_phase",
    "c_implementation",
    "c_scc",
    "dependency_evidence",
    "rust_target",
    "verification",
    "surface",
    "approval",
    "rationale",
]
CLASSIFICATIONS = {"exact-now", "rephased", "api-redesign"}
EXPECTED_PHASE_COUNTS = Counter({"0": 74, "1": 265, "2": 433})


def read_tsv(path: Path) -> tuple[list[str], list[dict[str, str]]]:
    with path.open(encoding="utf-8", newline="") as source:
        reader = csv.DictReader(source, delimiter="\t")
        return reader.fieldnames or [], list(reader)


def quarantine_errors() -> list[str]:
    errors: list[str] = []
    lib = (ROOT.parent / "rust-v2" / "src" / "lib.rs").read_text(encoding="utf-8")
    low_level = (ROOT.parent / "rust-v2" / "src" / "low_level.rs").read_text(
        encoding="utf-8"
    )
    cargo = (ROOT.parent / "rust-v2" / "Cargo.toml").read_text(encoding="utf-8")
    local_relation = (
        ROOT.parent / "rust-v2" / "src" / "space" / "local_relation.rs"
    ).read_text(encoding="utf-8")
    cancellation = (
        ROOT.parent / "rust-v2" / "src" / "ctx" / "cancel.rs"
    ).read_text(encoding="utf-8")
    map_model = (ROOT.parent / "rust-v2" / "src" / "map" / "model.rs").read_text(
        encoding="utf-8"
    )
    set_model = (ROOT.parent / "rust-v2" / "src" / "set" / "model.rs").read_text(
        encoding="utf-8"
    )
    integration = (
        ROOT.parent / "rust-v2" / "tests" / "phase2_core.rs"
    ).read_text(encoding="utf-8")

    if "audit-internals" in cargo or "audit-internals" in lib or "audit-internals" in low_level:
        errors.append("downstream-enableable audit-internals escape hatch exists")
    if re.search(r"(?m)^pub mod (?:aff|map|set);", lib):
        errors.append("rust-v2/src/lib.rs: a quarantined Phase-2 module is public")
    for name in (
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
    ):
        if re.search(rf"(?m)^pub use [^;]*\b{name}\b", lib):
            errors.append(f"rust-v2/src/lib.rs: quarantined {name} is publicly re-exported")
    if re.search(r"(?m)^pub use constraint::", low_level):
        errors.append("rust-v2/src/low_level.rs: Constraint remains publicly re-exported")
    if re.search(r"(?m)^\s*pub fn (?:div|lifting)\b", local_relation):
        errors.append("LocalSpace Phase-2 relation methods remain public")
    if re.search(
        r"(?m)^\s*pub fn (?:with_checkpoint_budget|try_with_checkpoint_budget)\b",
        cancellation,
    ):
        errors.append("unapproved checkpoint-budget redesign remains public")
    if re.search(r"(?m)^\s*pub fn local_div\b", map_model):
        errors.append("unapproved BasicMap local-div redesign remains public")
    if re.search(r"(?m)^\s*pub fn is_params\b", set_model):
        errors.append("rephased Set parameter-domain predicate remains public")
    if not integration.startswith("#![cfg(any())]"):
        errors.append("tests/phase2_core.rs: revoked positive surface client is enabled")
    return errors


def review(*, allow_incomplete: bool) -> list[str]:
    errors: list[str] = []
    errors.extend(quarantine_errors())
    header, api = read_tsv(API_PATH)
    if "candidate_id" not in header:
        return [f"{API_PATH}: invalid API ledger"]
    expected = {
        row["candidate_id"]: row
        for row in api
        if row["status"] == "SUPPORTED" and row["phase"] in {"0", "1", "2"}
    }

    audit_header, audit = read_tsv(AUDIT_PATH)
    if audit_header != COLUMNS:
        errors.append(f"{AUDIT_PATH}: header differs from the exactness schema")
        return errors
    actual: dict[str, dict[str, str]] = {}
    for line, row in enumerate(audit, start=2):
        symbol = row["candidate_id"]
        if symbol in actual:
            errors.append(f"{AUDIT_PATH}:{line}: duplicate {symbol}")
        actual[symbol] = row
        if any(not row[column] for column in COLUMNS):
            errors.append(f"{AUDIT_PATH}:{line}: every audit field is required")
        if row["classification"] not in CLASSIFICATIONS:
            errors.append(f"{AUDIT_PATH}:{line}: invalid classification")

    missing = sorted(set(expected) - set(actual))
    extra = sorted(set(actual) - set(expected))
    if missing:
        errors.append(f"{AUDIT_PATH}: missing rows: {', '.join(missing[:10])}")
    if extra:
        errors.append(f"{AUDIT_PATH}: unexpected rows: {', '.join(extra[:10])}")
    if len(actual) != 772:
        errors.append(f"{AUDIT_PATH}: expected 772 rows, found {len(actual)}")

    _, node_rows = read_tsv(NODE_PATH)
    nodes = {row["symbol"]: row for row in node_rows}
    _, edge_rows = read_tsv(EDGE_PATH)
    edges = {(row["consumer"], row["dependency"]) for row in edge_rows}
    c_proof = "\n".join(path.read_text(encoding="utf-8") for path in C_PROOF_PATHS)
    rust_proof = RUST_PROOF_PATH.read_text(encoding="utf-8")
    for symbol in sorted(set(expected) & set(actual)):
        api_row = expected[symbol]
        row = actual[symbol]
        node = nodes.get(symbol)
        if row["original_phase"] != api_row["phase"]:
            errors.append(f"{symbol}: original phase differs from api.tsv")
        if row["rust_target"] != f"{api_row['target_type']}::{api_row['target_item']}":
            errors.append(f"{symbol}: Rust target differs from api.tsv")
        if node is None:
            errors.append(f"{symbol}: absent from C symbol graph")
        elif row["c_scc"] != node["scc"]:
            errors.append(f"{symbol}: C SCC differs from symbol graph")
        elif row["c_implementation"] != f"{node['translation_unit']}.c":
            errors.append(f"{symbol}: C implementation unit differs from symbol graph")

        classification = row["classification"]
        if classification == "exact-now":
            if row["target_phase"] != row["original_phase"]:
                errors.append(f"{symbol}: exact-now row changed phase")
            if row["approval"] != "not-applicable":
                errors.append(f"{symbol}: exact-now row has an approval state")
            if row["verification"] == "verified":
                match = re.search(r"\bproof=([^;]+)", row["rationale"])
                if not match:
                    errors.append(f"{symbol}: verified row lacks a proof runner")
                else:
                    proof = ROOT.parent / match.group(1)
                    if (
                        not proof.is_file()
                        or proof.suffix != ".py"
                        or "rust-port-audits" not in proof.parts
                    ):
                        errors.append(
                            f"{symbol}: verified proof runner is not a durable audit"
                        )
                if not re.search(rf"\b{re.escape(symbol)}\s*\(", c_proof):
                    errors.append(
                        f"{symbol}: exact C entry point is not invoked by the differential"
                    )
                rust_items = [
                    item.strip().split("::")[-1]
                    for item in api_row["target_item"].split(";")
                    if item.strip()
                ]
                syntax_marker = RUST_SYNTAX_PROOF.get(symbol)
                if syntax_marker is not None:
                    rust_covered = syntax_marker in rust_proof
                else:
                    rust_covered = any(
                        re.search(rf"\b{re.escape(item)}\b", rust_proof)
                        for item in rust_items
                    )
                if not rust_covered:
                    errors.append(
                        f"{symbol}: Rust target is not exercised by the differential"
                    )
            if not allow_incomplete and row["verification"] != "verified":
                errors.append(f"{symbol}: exact-now row lacks verified C/Rust proof")
        elif classification == "rephased":
            if int(row["target_phase"]) <= int(row["original_phase"]):
                errors.append(f"{symbol}: rephased row did not move later")
            if row["approval"] != "not-applicable":
                errors.append(f"{symbol}: rephased row has an approval state")
            if not allow_incomplete and row["surface"] != "absent":
                errors.append(f"{symbol}: rephased row remains callable")
            manual_fragments = MANUAL_REPHASED_EVIDENCE.get(symbol)
            if manual_fragments is not None:
                if any(
                    fragment not in row["dependency_evidence"]
                    for fragment in manual_fragments
                ):
                    errors.append(
                        f"{symbol}: manual same-unit dependency evidence is incomplete"
                    )
            else:
                path = row["dependency_evidence"].split(" -> ")
                if len(path) < 2 or path[0] != symbol:
                    errors.append(f"{symbol}: malformed C dependency path")
                for consumer, dependency in zip(path, path[1:]):
                    if (consumer, dependency) not in edges:
                        errors.append(
                            f"{symbol}: dependency path contains absent edge "
                            f"{consumer} -> {dependency}"
                        )
                terminal = nodes.get(path[-1])
                if (
                    terminal is None
                    or terminal["translation_unit"] not in PHASE4_C_UNITS
                ):
                    errors.append(
                        f"{symbol}: dependency path does not terminate in a Phase-4 kernel"
                    )
        else:
            if row["approval"] not in {"pending", "approved", "rejected"}:
                errors.append(f"{symbol}: invalid redesign approval state")
            if not allow_incomplete and row["approval"] == "pending":
                errors.append(f"{symbol}: redesign lacks explicit approval")
            if not allow_incomplete and row["approval"] != "approved" and row["surface"] != "absent":
                errors.append(f"{symbol}: unapproved redesign remains callable")

    if Counter(row["original_phase"] for row in audit) != EXPECTED_PHASE_COUNTS:
        errors.append(f"{AUDIT_PATH}: Phase 0-2 row counts differ from API ledger")
    return errors


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--allow-incomplete",
        action="store_true",
        help="validate row completeness and evidence structure without accepting closure",
    )
    args = parser.parse_args()
    errors = review(allow_incomplete=args.allow_incomplete)
    if errors:
        for error in errors:
            print(error, file=sys.stderr)
        return 1
    print(
        "phase012 exactness audit: PASS"
        + (" (classification complete; remediation still open)" if args.allow_incomplete else "")
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
