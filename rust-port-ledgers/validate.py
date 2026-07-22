#!/usr/bin/env python3
"""Validate the Rust port design ledgers against their frozen schemas."""

from __future__ import annotations

import argparse
import csv
import json
import sys
from collections import Counter
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent
SCHEMA_PATH = ROOT / "schema.json"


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

    ledger_files = [schema[name]["file"] for name in ("api", "representations", "modules", "oracles")]
    if len(ledger_files) != len(set(ledger_files)):
        errors.append("schema.json: ledger file ownership is not unique")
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
    return errors, len(rows)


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


def validate_oracles(schema: dict[str, Any]) -> tuple[list[str], int]:
    oracle_schema = schema["oracles"]
    path = ROOT / oracle_schema["file"]
    errors, rows = read_tsv(path, oracle_schema["columns"])
    if errors:
        return errors, len(rows)
    errors.extend(duplicate_errors(path, rows, ("oracle_id",)))
    statuses = set(oracle_schema["statuses"])
    for line_number, row in enumerate(rows, start=2):
        if row["status"] not in statuses:
            errors.append(f"{path}:{line_number}: unknown status {row['status']!r}")
        if not row["oracle_id"]:
            errors.append(f"{path}:{line_number}: oracle_id is empty")
    return errors, len(rows)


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
    arguments = parser.parse_args()

    try:
        schema = load_schema()
        errors = validate_schema(schema)
        api_path = arguments.api or ROOT / schema["api"]["file"]
        api_errors, api_count = validate_api(
            schema,
            api_path,
            allow_unclassified=arguments.allow_unclassified,
        )
        errors.extend(api_errors)
        representation_errors, representation_count = validate_json_ledger(
            schema, "representations"
        )
        errors.extend(representation_errors)
        module_errors, module_count = validate_json_ledger(schema, "modules")
        errors.extend(module_errors)
        oracle_errors, oracle_count = validate_oracles(schema)
        errors.extend(oracle_errors)
    except (OSError, ValueError, KeyError, json.JSONDecodeError) as error:
        print(error, file=sys.stderr)
        return 1

    if errors:
        for error in errors:
            print(error, file=sys.stderr)
        return 1

    status_counts: Counter[str] = Counter()
    _, api_rows = read_tsv(api_path, schema["api"]["columns"])
    status_counts.update(row["status"] for row in api_rows)
    status_text = ", ".join(
        f"{status}={status_counts[status]}" for status in sorted(status_counts)
    )
    print(
        "ledgers valid "
        f"(api={api_count} [{status_text}], representations={representation_count}, "
        f"modules={module_count}, oracles={oracle_count})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
