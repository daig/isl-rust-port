#!/usr/bin/env python3
"""Generate a complete, compiler-verified API signature ledger from rustdoc HTML.

Usage:
    python3 rust-v3/scripts/gen_api_ledger.py [--doc-dir rust-v3/target/doc/isl] [--out rust-v3/docs/api-ledger.md]
"""

from __future__ import annotations

import argparse
import html
import os
import re
import sys
from pathlib import Path

GROUPS: list[tuple[str, list[str]]] = [
    (
        "1. Context, Options, Cancellation & Errors",
        [
            "Context",
            "ContextOptions",
            "CancelToken",
            "SeparationBounds",
            "ScheduleAlgorithm",
            "BoundAlgorithm",
            "PipContext",
            "GbrMode",
            "ClosureAlgorithm",
            "ConvexHullAlgorithm",
            "BernsteinRecurse",
            "LimitError",
            "LimitResult",
            "LexOptError",
            "ScanError",
            "MatrixError",
            "ParseError",
            "ParseResult",
            "PrintError",
            "PrintResult",
            "ScheduleError",
            "ScheduleResult",
            "CodegenError",
            "CodegenResult",
            "IslError",
            "IslResult",
        ],
    ),
    (
        "2. Values, Identifiers, Dense Storage & Graphs",
        [
            "Val",
            "IntoVal",
            "Id",
            "IdToken",
            "IdMap",
            "IdArg",
            "IntoIdArg",
            "IntoName",
            "IntVec",
            "IntMat",
            "sccs_by",
            "try_sccs_by",
            "component_sccs_by",
            "try_component_sccs_by",
        ],
    ),
    (
        "3. Spaces, Local Spaces & Constraints",
        [
            "Space",
            "SetSpace",
            "MapSpace",
            "SpaceTuple",
            "SpaceDim",
            "SetDim",
            "MapDim",
            "AffCoeffDim",
            "LocalSpace",
            "LocalSpaceDim",
            "Constraint",
            "ConstraintKind",
        ],
    ),
    (
        "4. Sets, Maps, Unions, Points & Derived Geometry",
        [
            "BasicSet",
            "BasicMap",
            "Set",
            "Map",
            "UnionSet",
            "UnionMap",
            "Point",
            "Points",
            "LpResult",
            "StrideInfo",
            "FixedBox",
            "Vertices",
            "Vertex",
            "Cell",
        ],
    ),
    (
        "5. Affine, Piecewise & Multi-Valued Expressions",
        [
            "Aff",
            "MultiAff",
            "MultiVal",
            "MultiId",
            "PwAff",
            "PwMultiAff",
            "MultiPwAff",
            "UnionPwAff",
            "UnionPwMultiAff",
            "MultiUnionPwAff",
        ],
    ),
    (
        "6. Quasi-Polynomials, Folds & Bounds (feature: polynomial)",
        [
            "Term",
            "QPolynomial",
            "FoldKind",
            "QPolynomialFold",
            "PwQPolynomial",
            "PwQPolynomialFold",
            "UnionPwQPolynomial",
            "UnionPwQPolynomialFold",
        ],
    ),
    (
        "7. Dependence & Dataflow Analysis",
        [
            "ExecutionOrder",
            "UnionAccessInfoData",
            "UnionAccessInfo",
            "UnionFlow",
            "AccessRestriction",
            "AccessLevelBefore",
            "AccessInfo",
            "Flow",
        ],
    ),
    (
        "8. Schedules, Scheduler & Tree Transforms",
        [
            "Schedule",
            "ScheduleNode",
            "ScheduleNodeKind",
            "ScheduleNodeView",
            "AstLoopType",
            "ScheduleConstraintsData",
            "ScheduleConstraints",
            "BandSpec",
            "ScheduleSpec",
            "Walk",
        ],
    ),
    (
        "9. Polyhedral AST & Code Generation",
        [
            "AstBuild",
            "AstNode",
            "AstNodeKind",
            "AstNodeView",
            "AstExpr",
            "AstExprKind",
            "AstExprView",
            "AstOp",
            "AstPrintOptions",
        ],
    ),
    (
        "10. Printing, Parsing & Streaming I/O",
        [
            "Printer",
            "IoWriter",
            "DynPrinter",
            "OutputFormat",
            "YamlStyle",
            "Stream",
            "StreamObj",
            "Token",
            "TokenKind",
        ],
    ),
]

KIND_PREFIXES = ("struct", "enum", "trait", "type", "fn")


def strip_tags(raw: str) -> str:
    # Remove rustdoc "Show N variants/fields" toggle summaries inside item declarations.
    raw = re.sub(r"<span class=\"comment\">.*?</span>", "", raw, flags=re.S)
    raw = re.sub(r"<summary[^>]*>.*?</summary>", "", raw, flags=re.S)
    raw = re.sub(r"<button[^>]*>.*?</button>", "", raw, flags=re.S)
    raw = re.sub(r"<a class=\"anchor\"[^>]*>.*?</a>", "", raw, flags=re.S)
    raw = re.sub(r"<[^>]+>", "", raw)
    text = html.unescape(raw)
    text = re.sub(r"\s+", " ", text).strip()
    text = re.sub(r"Show \d+ (?:variants|fields)\s+", "", text)
    text = text.replace("#[non_exhaustive]pub ", "#[non_exhaustive] pub ")
    # Tighten whitespace around parentheses and punctuation from multiline formatting.
    text = re.sub(r"\(\s+", "(", text)
    text = re.sub(r",\s*\)", ")", text)
    text = re.sub(r"\s+\)", ")", text)
    text = re.sub(r"\{\s+", "{ ", text)
    text = re.sub(r"\s+\}", " }", text)
    return text


def extract_section(page: str, start_id: str, end_ids: list[str]) -> str:
    m = re.search(rf'<h2 id="{re.escape(start_id)}"[^>]*>', page)
    if not m:
        return ""
    start = m.end()
    end = len(page)
    for eid in end_ids:
        m2 = re.search(rf'<h2 id="{re.escape(eid)}"[^>]*>', page[start:])
        if m2:
            end = min(end, start + m2.start())
    return page[start:end]


def parse_item_page(path: Path) -> dict[str, object]:
    text = path.read_text(encoding="utf-8")
    kind, name = path.stem.split(".", 1)

    decl_m = re.search(r'<pre class="rust item-decl">(.*?)</pre>', text, re.S)
    decl = strip_tags(decl_m.group(1)) if decl_m else ""
    # Strip private-fields placeholder noise cleanly.
    decl = decl.replace("/* private fields */", "/* opaque */")

    # Inherent implementations grouped by impl header (important for Printer<String> vs Printer<IoWriter<W>>).
    impl_sec = extract_section(
        text,
        "implementations",
        ["trait-implementations", "synthetic-implementations", "blanket-implementations"],
    )
    inherent_groups: dict[str, list[str]] = {}
    if impl_sec:
        # Split on each <details class="toggle implementors-toggle" open><summary><section id="impl-..."
        blocks = re.split(r'(?=<section id="impl-)', impl_sec)
        for blk in blocks:
            h3 = re.search(r'<h3 class="code-header">(.*?)</h3>', blk, re.S)
            if not h3:
                continue
            impl_hdr = strip_tags(h3.group(1))
            methods = [
                strip_tags(m)
                for m in re.findall(r'<h4 class="code-header">(.*?)</h4>', blk, re.S)
            ]
            if methods:
                inherent_groups.setdefault(impl_hdr, []).extend(methods)

    # Trait implementations (explicit only; excludes synthetic auto traits and blanket impls).
    trait_sec = extract_section(
        text,
        "trait-implementations",
        ["synthetic-implementations", "blanket-implementations"],
    )
    traits: list[str] = []
    if trait_sec:
        for h3 in re.findall(r'<h3 class="code-header">(.*?)</h3>', trait_sec, re.S):
            t = strip_tags(h3)
            if t not in traits:
                traits.append(t)

    # Foreign impls (for traits like IntoVal / IntoName / IntoIdArg).
    foreign_sec = extract_section(
        text, "foreign-impls", ["implementors", "dyn-compatibility"]
    )
    foreign_impls: list[str] = []
    if foreign_sec:
        for h3 in re.findall(r'<h3 class="code-header">(.*?)</h3>', foreign_sec, re.S):
            t = strip_tags(h3)
            if t not in foreign_impls:
                foreign_impls.append(t)

    # Local implementors (for traits).
    implor_sec = extract_section(text, "implementors", ["synthetic-implementations"])
    implementors: list[str] = []
    if implor_sec:
        for h3 in re.findall(r'<h3 class="code-header">(.*?)</h3>', implor_sec, re.S):
            t = strip_tags(h3)
            if t not in implementors:
                implementors.append(t)

    # Auto traits: check specifically Send / Sync status for structs.
    auto_sec = extract_section(text, "synthetic-implementations", ["blanket-implementations"])
    send_sync = ""
    if kind == "struct" and auto_sec:
        h3s = [strip_tags(h) for h in re.findall(r'<h3 class="code-header">(.*?)</h3>', auto_sec, re.S)]
        has_not_send = any("!Send" in h for h in h3s)
        has_not_sync = any("!Sync" in h for h in h3s)
        has_send = any(re.search(r"\bSend\b", h) and "!Send" not in h for h in h3s)
        has_sync = any(re.search(r"\bSync\b", h) and "!Sync" not in h for h in h3s)
        if has_not_send and has_not_sync:
            send_sync = "`!Send + !Sync`"
        elif has_send and has_sync:
            send_sync = "`Send + Sync`"

    return {
        "kind": kind,
        "name": name,
        "decl": decl,
        "inherent_groups": inherent_groups,
        "traits": traits,
        "foreign_impls": foreign_impls,
        "implementors": implementors,
        "send_sync": send_sync,
    }


def generate_ledger(doc_dir: Path) -> str:
    pages: dict[str, Path] = {}
    for entry in sorted(doc_dir.iterdir()):
        if entry.is_file() and entry.suffix == ".html" and "." in entry.stem:
            prefix, name = entry.stem.split(".", 1)
            if prefix in KIND_PREFIXES:
                pages[name] = entry

    assigned: set[str] = set()
    ordered_sections: list[tuple[str, list[str]]] = []
    for title, names in GROUPS:
        present = [n for n in names if n in pages]
        assigned.update(present)
        ordered_sections.append((title, present))

    leftovers = sorted(set(pages) - assigned)
    if leftovers:
        ordered_sections.append(("11. Additional Public Items", leftovers))

    total_items = len(pages)
    total_methods = 0
    body_lines: list[str] = []

    for title, names in ordered_sections:
        body_lines.append(f"## {title}")
        body_lines.append("")
        for name in names:
            info = parse_item_page(pages[name])
            kind = str(info["kind"])
            decl = str(info["decl"])
            send_sync = str(info["send_sync"])
            header = f"### `{name}` ({kind})"
            if send_sync:
                header += f" — {send_sync}"
            body_lines.append(header)
            body_lines.append("")
            body_lines.append(f"```rust\n{decl}\n```")

            traits: list[str] = info["traits"]  # type: ignore[assignment]
            if traits:
                # Compact trait summary line.
                compact_traits = [
                    ct
                    for t in traits
                    if (
                        ct := re.sub(
                            r"\s+for\s+" + re.escape(name) + r"(?:<[^>]*>)?$", "", t
                        ).removeprefix("impl ")
                    )
                    != "StructuralPartialEq"
                ]
                body_lines.append("")
                body_lines.append("**Traits:** " + ", ".join(f"`{t}`" for t in compact_traits))

            foreign_impls: list[str] = info["foreign_impls"]  # type: ignore[assignment]
            if foreign_impls:
                body_lines.append("")
                body_lines.append("**Foreign Impls:** " + ", ".join(f"`{t}`" for t in foreign_impls))

            implementors: list[str] = info["implementors"]  # type: ignore[assignment]
            if implementors:
                body_lines.append("")
                body_lines.append("**Implementors:** " + ", ".join(f"`{t}`" for t in implementors))

            inherent_groups: dict[str, list[str]] = info["inherent_groups"]  # type: ignore[assignment]
            if inherent_groups:
                body_lines.append("")
                multi_group = len(inherent_groups) > 1
                for impl_hdr, methods in inherent_groups.items():
                    # Deduplicate while preserving deterministic sorted order.
                    unique_methods = sorted(set(methods))
                    total_methods += len(unique_methods)
                    if multi_group:
                        body_lines.append(f"*{impl_hdr}:*")
                    for m in unique_methods:
                        body_lines.append(f"- `{m}`")
            body_lines.append("")

    header_lines = [
        "# `isl` Complete Public API Signature Ledger",
        "",
        "> Auto-generated from `cargo doc --no-deps --all-features` via `rust-v3/scripts/gen_api_ledger.py`.",
        "> Verified against live `rustdoc` output by `tests/api_ledger.rs` — **do not edit manually**.",
        f"> **Coverage:** {total_items} top-level public items, {total_methods} inherent public methods (all macros expanded).",
        "",
        "## Table of Contents",
        "",
    ]
    for title, names in ordered_sections:
        anchor = re.sub(r"[^a-z0-9 -]", "", title.lower()).replace(" ", "-")
        header_lines.append(f"- [{title}](#{anchor}) ({len(names)} items)")
    header_lines.append("")

    return "\n".join(header_lines + body_lines).rstrip() + "\n"


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--doc-dir",
        type=Path,
        default=Path("rust-v3/target/doc/isl"),
        help="Path to rustdoc HTML directory for crate `isl`",
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=Path("rust-v3/docs/api-ledger.md"),
        help="Output markdown file path",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Exit non-zero if existing output differs from freshly generated ledger",
    )
    args = parser.parse_args()

    if not args.doc_dir.is_dir():
        print(f"error: rustdoc directory not found: {args.doc_dir}", file=sys.stderr)
        return 1

    rendered = generate_ledger(args.doc_dir)
    if args.check:
        if not args.out.is_file():
            print(f"error: ledger missing: {args.out}", file=sys.stderr)
            return 1
        existing = args.out.read_text(encoding="utf-8")
        if existing != rendered:
            print(f"error: {args.out} is out of date; regenerate with gen_api_ledger.py", file=sys.stderr)
            return 1
        return 0

    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(rendered, encoding="utf-8")
    print(f"wrote {args.out} ({len(rendered.splitlines())} lines)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
