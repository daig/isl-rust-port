#!/usr/bin/env python3
"""Reproduce the complete public C API candidate inventory for the Rust port."""

from __future__ import annotations

import argparse
import csv
import json
import os
import re
import shlex
import subprocess
import sys
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any, Iterable

LEDGER_ROOT = Path(__file__).resolve().parent
REPO_ROOT = LEDGER_ROOT.parent
SCHEMA_PATH = LEDGER_ROOT / "schema.json"
API_PATH = LEDGER_ROOT / "api.tsv"
INCLUDE_ROOT = REPO_ROOT / "include" / "isl"

ANNOTATION_DEFINES: tuple[tuple[str, str, frozenset[str]], ...] = (
    ("__isl_give", '__attribute__((annotate("isl_give")))', frozenset({"give"})),
    ("__isl_keep", '__attribute__((annotate("isl_keep")))', frozenset({"keep"})),
    ("__isl_take", '__attribute__((annotate("isl_take")))', frozenset({"take"})),
    ("__isl_null", '__attribute__((annotate("isl_null")))', frozenset({"null"})),
    ("__isl_export", '__attribute__((annotate("isl_export")))', frozenset({"export"})),
    (
        "__isl_overload",
        '__attribute__((annotate("isl_overload"))) '
        '__attribute__((annotate("isl_export")))',
        frozenset({"overload", "export"}),
    ),
    (
        "__isl_constructor",
        '__attribute__((annotate("isl_constructor"))) '
        '__attribute__((annotate("isl_export")))',
        frozenset({"constructor", "export"}),
    ),
    (
        "__isl_subclass(super)",
        '__attribute__((annotate("isl_subclass(" #super ")"))) '
        '__attribute__((annotate("isl_export")))',
        frozenset({"subclass", "export"}),
    ),
)

ATTRIBUTE_ORDER = (
    "export",
    "overload",
    "constructor",
    "subclass",
    "give",
    "keep",
    "take",
    "null",
    "deprecated",
    "warn_unused_result",
)
EXTRACTION_FIELDS = (
    "candidate_id",
    "c_symbol",
    "c_signature",
    "c_source_locations",
    "c_header",
    "c_family",
    "c_attributes",
    "c_ownership",
    "curation",
    "review_lane",
)

CXX_INSTALLED_HEADERS = {
    "cpp.h",
    "cpp-checked.h",
    "cpp-checked-conversion.h",
    "typed_cpp.h",
}
DECLARATION_TEMPLATE_HEADERS = {
    "hmap.h",
    "hmap_templ.c",
    "list.h",
    "maybe_templ.h",
    "multi.h",
}


def load_schema() -> dict[str, Any]:
    return json.loads(SCHEMA_PATH.read_text(encoding="utf-8"))


def configured_cppflags(build_root: Path) -> list[str]:
    makefile = build_root / "Makefile"
    for line in makefile.read_text(encoding="utf-8").splitlines():
        if line.startswith("CPPFLAGS ="):
            return shlex.split(line.partition("=")[2].strip())
    raise RuntimeError(f"CPPFLAGS is missing from {makefile}")

def make_words(makefile: Path, variable: str) -> list[str]:
    lines = makefile.read_text(encoding="utf-8").splitlines()
    prefix = f"{variable} ="
    for index, line in enumerate(lines):
        if not line.startswith(prefix):
            continue
        fragments = [line.partition("=")[2].strip()]
        while fragments[-1].endswith("\\"):
            fragments[-1] = fragments[-1][:-1].rstrip()
            index += 1
            if index >= len(lines):
                raise RuntimeError(f"unterminated {variable} assignment in {makefile}")
            fragments.append(lines[index].strip())
        return shlex.split(" ".join(fragments))
    raise RuntimeError(f"{variable} is missing from {makefile}")


def configured_installed_headers(build_root: Path) -> list[str]:
    makefile = build_root / "Makefile"

    def expand(variable: str, active: set[str]) -> list[str]:
        if variable in active:
            raise RuntimeError(f"recursive make variable {variable} in {makefile}")
        result: list[str] = []
        for word in make_words(makefile, variable):
            match = re.fullmatch(r"\$\(([^)]+)\)", word)
            if match:
                result.extend(expand(match.group(1), active | {variable}))
            else:
                result.append(Path(word).name)
        return result

    headers = expand("nodist_pkginclude_HEADERS", set())
    headers.extend(expand("pkginclude_HEADERS", set()))
    if len(headers) != len(set(headers)):
        raise RuntimeError(f"configured installed headers contain duplicates: {headers!r}")
    return headers


def configured_candidate_symbols(
    schema: dict[str, Any], *, installed_headers: list[str] | None = None
) -> set[str]:
    inventory = schema["inventory"]
    build_root = REPO_ROOT / inventory["configured_build"]
    headers = (
        configured_installed_headers(build_root)
        if installed_headers is None
        else installed_headers
    )
    direct = list(inventory["api_headers"])
    installed = set(headers)
    missing_direct = sorted(set(direct) - installed)
    if missing_direct:
        raise RuntimeError(
            "configured installed headers omit API inputs: " + ", ".join(missing_direct)
        )
    unknown_templates = sorted(DECLARATION_TEMPLATE_HEADERS - installed)
    if unknown_templates:
        raise RuntimeError(
            "configured declaration-template header set drifted: "
            + ", ".join(unknown_templates)
        )
    ignored = CXX_INSTALLED_HEADERS | DECLARATION_TEMPLATE_HEADERS
    supplementary = sorted(
        header
        for header in installed - set(direct) - ignored
        if header.endswith(".h")
    )
    aggregate = "".join(
        f"#include <isl/{header}>\n" for header in direct + supplementary
    )
    ast = parse_ast(clang_command(build_root), aggregate, stdin=True)
    return set(grouped_functions(function_nodes(ast)))


def clang_command(build_root: Path) -> list[str]:
    command = [
        os.environ.get("CLANG", "clang"),
        "-x",
        "c",
        "-std=c11",
        "-fsyntax-only",
        "-Xclang",
        "-ast-dump=json",
        "-I",
        str(build_root),
        "-I",
        str(build_root / "include"),
        "-I",
        str(REPO_ROOT),
        "-I",
        str(REPO_ROOT / "include"),
    ]
    command.extend(configured_cppflags(build_root))
    command.extend(f"-D{name}={value}" for name, value, _ in ANNOTATION_DEFINES)
    return command


def parse_ast(command: list[str], source: str, *, stdin: bool) -> dict[str, Any]:
    invocation = command + (["-"] if stdin else [source])
    result = subprocess.run(
        invocation,
        input=source if stdin else None,
        capture_output=True,
        text=True,
        check=False,
    )
    if result.returncode != 0:
        raise RuntimeError(
            f"clang failed with status {result.returncode}:\n{result.stderr.rstrip()}"
        )
    return json.loads(result.stdout)


def walk_ast(root: dict[str, Any]) -> Iterable[dict[str, Any]]:
    stack = [root]
    while stack:
        node = stack.pop()
        yield node
        stack.extend(reversed(node.get("inner", ())))


def annotation_line(attribute: dict[str, Any]) -> int | None:
    begin = attribute.get("range", {}).get("begin", {})
    spelling = begin.get("spellingLoc", begin)
    return spelling.get("presumedLine")


def direct_attributes(node: dict[str, Any]) -> set[str]:
    attributes: set[str] = set()
    for child in node.get("inner", ()):
        kind = child.get("kind", "")
        if kind == "AnnotateAttr":
            line = annotation_line(child)
            if line is not None and 1 <= line <= len(ANNOTATION_DEFINES):
                attributes.update(ANNOTATION_DEFINES[line - 1][2])
        elif kind == "DeprecatedAttr":
            attributes.add("deprecated")
        elif kind == "WarnUnusedResultAttr":
            attributes.add("warn_unused_result")
    return attributes


def function_nodes(ast: dict[str, Any]) -> list[dict[str, Any]]:
    return [
        node
        for node in walk_ast(ast)
        if node.get("kind") == "FunctionDecl"
        and node.get("name", "").startswith("isl_")
    ]


def location_pairs(location: dict[str, Any]) -> Iterable[tuple[str, int]]:
    variants = [
        location.get("spellingLoc"),
        location.get("expansionLoc"),
    ]
    if not any(variant is not None for variant in variants):
        variants = [location]
    for variant in variants:
        if not isinstance(variant, dict):
            continue
        filename = variant.get("file")
        line = variant.get("line")
        if isinstance(filename, str) and isinstance(line, int):
            yield filename, line


def normalize_source_location(filename: str, line: int) -> tuple[str, int] | None:
    if filename.startswith("<"):
        return None
    path = Path(filename)
    if not path.is_absolute():
        path = (REPO_ROOT / path).resolve()
    else:
        path = path.resolve()
    try:
        relative = path.relative_to(REPO_ROOT)
    except ValueError:
        return None
    if relative.parts[:2] != ("include", "isl"):
        return None
    return relative.as_posix(), line


def ast_source_locations(node: dict[str, Any]) -> set[tuple[str, int]]:
    locations: set[tuple[str, int]] = set()
    endpoints = [node.get("loc", {})]
    source_range = node.get("range", {})
    endpoints.extend((source_range.get("begin", {}), source_range.get("end", {})))
    for endpoint in endpoints:
        for filename, line in location_pairs(endpoint):
            normalized = normalize_source_location(filename, line)
            if normalized is not None:
                locations.add(normalized)
    return locations


def source_headers() -> list[Path]:
    excluded = {
        "cpp.h",
        "cpp-checked.h",
        "cpp-checked-conversion.h",
        "typed_cpp.h",
    }
    return sorted(path for path in INCLUDE_ROOT.glob("*.h") if path.name not in excluded)


def literal_location_index(headers: Iterable[Path]) -> tuple[dict[str, set[tuple[str, int]]], int]:
    index: dict[str, set[tuple[str, int]]] = defaultdict(set)
    export_markers = 0
    token = re.compile(r"\bisl_[A-Za-z0-9_]+\b")
    for path in headers:
        text = path.read_text(encoding="utf-8")
        export_markers += text.count("__isl_export")
        relative = path.relative_to(REPO_ROOT).as_posix()
        for line_number, line in enumerate(text.splitlines(), start=1):
            for symbol in token.findall(line):
                index[symbol].add((relative, line_number))
    return index, export_markers


def grouped_functions(nodes: Iterable[dict[str, Any]]) -> dict[str, list[dict[str, Any]]]:
    grouped: dict[str, list[dict[str, Any]]] = defaultdict(list)
    signatures: dict[str, set[str]] = defaultdict(set)
    for node in nodes:
        symbol = node["name"]
        signature = node.get("type", {}).get("qualType")
        if not isinstance(signature, str):
            raise RuntimeError(f"missing C signature for {symbol}")
        grouped[symbol].append(node)
        signatures[symbol].add(signature)
    conflicts = {symbol: values for symbol, values in signatures.items() if len(values) != 1}
    if conflicts:
        raise RuntimeError(f"conflicting declarations: {conflicts!r}")
    return grouped


def ownership(nodes: list[dict[str, Any]]) -> str:
    function_attributes: set[str] = set()
    parameters: list[dict[str, Any]] = []
    for node in nodes:
        function_attributes.update(direct_attributes(node))
        current = [child for child in node.get("inner", ()) if child.get("kind") == "ParmVarDecl"]
        if len(current) > len(parameters):
            parameters = current

    return_ownership = next(
        (value for value in ("null", "give", "keep", "take") if value in function_attributes),
        "plain",
    )
    parts = [f"return={return_ownership}"]
    for index, parameter in enumerate(parameters):
        attributes = direct_attributes(parameter)
        parameter_ownership = next(
            (value for value in ("take", "keep") if value in attributes),
            "plain",
        )
        name = parameter.get("name") or f"arg{index}"
        parts.append(f"{name}={parameter_ownership}")
    return ";".join(parts)


def ordered_attributes(attributes: set[str]) -> str:
    return ",".join(value for value in ATTRIBUTE_ORDER if value in attributes)


def extract_rows(schema: dict[str, Any]) -> list[dict[str, str]]:
    inventory = schema["inventory"]
    build_root = REPO_ROOT / inventory["configured_build"]
    command = clang_command(build_root)

    api_headers: list[str] = inventory["api_headers"]
    aggregate_source = "".join(f"#include <isl/{header}>\n" for header in api_headers)
    aggregate_ast = parse_ast(command, aggregate_source, stdin=True)
    curated_ast = parse_ast(command, str(REPO_ROOT / inventory["curated_umbrella"]), stdin=False)

    grouped = grouped_functions(function_nodes(aggregate_ast))
    installed_symbols = configured_candidate_symbols(schema)
    if set(grouped) != installed_symbols:
        raise RuntimeError(
            "schema API headers differ from configured installed headers: "
            f"missing={sorted(installed_symbols - set(grouped))}, "
            f"extra={sorted(set(grouped) - installed_symbols)}"
        )
    curated_exports = {
        node["name"]
        for node in function_nodes(curated_ast)
        if "export" in direct_attributes(node)
    }
    if len(grouped) != inventory["expected_candidates"]:
        raise RuntimeError(
            f"candidate count changed: expected {inventory['expected_candidates']}, "
            f"found {len(grouped)}"
        )
    if len(curated_exports) != inventory["expected_binding_exports"]:
        raise RuntimeError(
            f"binding export count changed: expected {inventory['expected_binding_exports']}, "
            f"found {len(curated_exports)}"
        )

    literal_locations, export_markers = literal_location_index(source_headers())
    if export_markers != inventory["expected_physical_export_markers"]:
        raise RuntimeError(
            "physical __isl_export marker count changed: "
            f"expected {inventory['expected_physical_export_markers']}, found {export_markers}"
        )

    header_order = {header: index for index, header in enumerate(api_headers)}
    header_lanes: dict[str, str] = inventory["header_lanes"]
    header_aliases: dict[str, str] = inventory["header_aliases"]
    rows: list[dict[str, str]] = []
    for symbol in sorted(grouped):
        nodes = grouped[symbol]
        signature = nodes[0]["type"]["qualType"]
        attributes: set[str] = set()
        locations = set(literal_locations.get(symbol, ()))
        for node in nodes:
            attributes.update(direct_attributes(node))
            locations.update(ast_source_locations(node))

        location_headers = {Path(path).name for path, _ in locations}
        concrete_headers = {
            header_aliases.get(source_header, source_header)
            for source_header in location_headers
            if source_header in header_lanes or source_header in header_aliases
        }
        if not concrete_headers:
            prefix_headers = {
                header
                for header in api_headers
                if symbol.startswith(f"isl_{Path(header).stem}_")
            }
            if prefix_headers:
                concrete_headers.add(max(prefix_headers, key=lambda value: len(Path(value).stem)))
        if not concrete_headers:
            raise RuntimeError(
                f"unable to assign {symbol} to a concrete installed API header; "
                f"locations={sorted(locations)!r}"
            )
        header = min(concrete_headers, key=header_order.__getitem__)
        family = Path(header).stem
        if symbol in curated_exports:
            curation = "binding_export"
        elif "export" in attributes:
            curation = "annotated_nonbinding"
        else:
            curation = "public_low_level"

        row = {column: "" for column in schema["api"]["columns"]}
        row.update(
            {
                "candidate_id": symbol,
                "c_symbol": symbol,
                "c_signature": signature,
                "c_source_locations": ";".join(
                    f"{path}:{line}" for path, line in sorted(locations)
                ),
                "c_header": header,
                "c_family": family,
                "c_attributes": ordered_attributes(attributes),
                "c_ownership": ownership(nodes),
                "curation": curation,
                "review_lane": header_lanes[header],
                "status": "UNCLASSIFIED",
            }
        )
        rows.append(row)
    return rows


def read_existing(columns: list[str]) -> list[dict[str, str]]:
    with API_PATH.open(encoding="utf-8", newline="") as source:
        reader = csv.DictReader(source, delimiter="\t")
        if reader.fieldnames != columns:
            raise RuntimeError(
                f"{API_PATH}: header does not match schema: {reader.fieldnames!r}"
            )
        return list(reader)


def write_rows(columns: list[str], rows: list[dict[str, str]]) -> None:
    existing = read_existing(columns)
    if existing:
        raise RuntimeError(
            f"refusing to replace non-empty {API_PATH}; use --check after G01"
        )
    with API_PATH.open("w", encoding="utf-8", newline="") as destination:
        writer = csv.DictWriter(
            destination,
            fieldnames=columns,
            delimiter="\t",
            lineterminator="\n",
        )
        writer.writeheader()
        writer.writerows(rows)


def check_rows(columns: list[str], extracted: list[dict[str, str]]) -> None:
    existing = read_existing(columns)
    by_candidate = {row["candidate_id"]: row for row in existing}
    if len(by_candidate) != len(existing):
        raise RuntimeError(f"{API_PATH}: duplicate candidate_id values")
    expected = {row["candidate_id"]: row for row in extracted}
    if by_candidate.keys() != expected.keys():
        missing = sorted(expected.keys() - by_candidate.keys())
        extra = sorted(by_candidate.keys() - expected.keys())
        raise RuntimeError(f"candidate universe differs: missing={missing!r}, extra={extra!r}")
    for candidate_id, expected_row in expected.items():
        actual_row = by_candidate[candidate_id]
        for field in EXTRACTION_FIELDS:
            if actual_row[field] != expected_row[field]:
                raise RuntimeError(
                    f"{candidate_id}: extracted field {field} differs: "
                    f"expected {expected_row[field]!r}, found {actual_row[field]!r}"
                )


def print_stats(rows: list[dict[str, str]], action: str) -> None:
    curations = Counter(row["curation"] for row in rows)
    lanes = Counter(row["review_lane"] for row in rows)
    curation_text = ", ".join(f"{key}={curations[key]}" for key in sorted(curations))
    lane_text = ", ".join(f"{key}={lanes[key]}" for key in sorted(lanes))
    print(f"{action} {len(rows)} API candidates ({curation_text}; {lane_text})")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--write",
        action="store_true",
        help="populate an empty api.tsv inventory; refused once decisions exist",
    )
    arguments = parser.parse_args()

    try:
        schema = load_schema()
        rows = extract_rows(schema)
        columns: list[str] = schema["api"]["columns"]
        if arguments.write:
            write_rows(columns, rows)
            print_stats(rows, "wrote")
        else:
            check_rows(columns, rows)
            print_stats(rows, "verified")
    except (OSError, RuntimeError, json.JSONDecodeError) as error:
        print(error, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
