#!/usr/bin/env python3
"""Review the frozen Rust-only API inventory and C-exclusion replacement links."""

from __future__ import annotations

import argparse
import copy
import csv
import json
import re
import subprocess
import sys
import tempfile
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent
REPO_ROOT = ROOT.parent
SCHEMA_PATH = ROOT / "schema.json"
API_PATH = ROOT / "api.tsv"
RUST_API_PATH = ROOT / "rust_api.tsv"
MODULE_PATH = ROOT / "modules.json"

RUST_REQUIRED = {
    "rust.parse.trait": "pub trait Parse: Sized { fn parse(ctx: &Context, text: &str) -> Result<Self, ParseError>; }",
    "rust.cancel.kind": "pub enum CancelKind { QuotaExceeded { limit: u64 }, TokenCancelled }",
    "rust.cancel.cancelled": "pub struct Cancelled { pub kind: CancelKind }",
    "rust.cancel.scope_error": "pub enum ScopeError<E> { Cancelled(Cancelled), User(E) }",
    "rust.options.bound_algorithm": "pub enum BoundAlgorithm { Bernstein, Range }",
    "rust.options.schedule_algorithm": "pub enum ScheduleAlgorithm { Isl, Feautrier }",
    "rust.tuple.mismatch": "pub struct TupleMismatch { /* private fields */ }",
    "rust.set.point_iter": "pub struct PointIter<'a, 's, S: TupleSpec = Dyn> { /* private scan state borrowing Set<S> and CancelScope<'s> */ } impl<'a, 's, S: TupleSpec> Iterator for PointIter<'a, 's, S> { type Item = Point<S>; }",
    "rust.algorithm.sccs_by": "pub fn sccs_by<T>(items: impl IntoIterator<Item = T>, follows: impl FnMut(&T, &T) -> bool) -> Vec<Vec<T>>",
    "rust.algorithm.try_sccs_by": "pub fn try_sccs_by<T, E>(items: impl IntoIterator<Item = T>, follows: impl FnMut(&T, &T) -> Result<bool, E>) -> Result<Vec<Vec<T>>, E>",
    "rust.ast.callback_error": "pub enum CallbackError<E> { Callback(E), Unsupported(UnsupportedError) }",
    "rust.ast.build_callbacks.new": "impl<'cb> AstBuildCallbacks<'cb, Infallible> { pub fn new() -> Self; }",
    "rust.ast.build_callbacks.fallible": "impl<'cb, E> AstBuildCallbacks<'cb, E> { pub fn fallible() -> Self; }",
    "rust.ast.print_callbacks.new": "impl<'cb> AstPrintCallbacks<'cb, Infallible> { pub fn new() -> Self; }",
    "rust.ast.print_callbacks.fallible": "impl<'cb, E> AstPrintCallbacks<'cb, E> { pub fn fallible() -> Self; }",
    "rust.printer.error": "pub enum PrintError<E = Infallible> { Io(io::Error), Unsupported(UnsupportedError), Callback(E) }",
    "rust.printer.printable": "pub trait Printable: private::Sealed { #[doc(hidden)] fn print_to<W: io::Write>(&self, printer: &mut Printer<W>) -> Result<(), PrintError<Infallible>>; fn write_to<W: io::Write>(&self, writer: W, format: Format) -> Result<(), PrintError<Infallible>>; }",
    "rust.printer.print": "pub fn print<T: Printable + ?Sized>(&mut self, value: &T) -> Result<&mut Self, PrintError<Infallible>>",
    "rust.printer.write_to": "fn write_to<W: io::Write>(&self, writer: W, format: Format) -> Result<(), PrintError<Infallible>>",
    "rust.printer.slice": "impl<T: Printable> Printable for [T]",
    "rust.std.vec": "pub struct Vec<T>",
    "rust.std.iterator": "pub trait Iterator { type Item; }",
    "rust.std.hash_map": "pub struct HashMap<K, V>",
    "rust.std.clone": "pub trait Clone { fn clone(&self) -> Self; }",
    "rust.std.drop": "pub trait Drop { fn drop(&mut self); }",
    "rust.std.display": "pub trait Display { fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result; }",
    "rust.std.debug": "pub trait Debug { fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result; }",
    "rust.std.io_write": "pub trait Write { fn write(&mut self, buffer: &[u8]) -> io::Result<usize>; fn flush(&mut self) -> io::Result<()>; }",
    "rust.std.not": "pub trait Not { type Output; fn not(self) -> Self::Output; }",
    "rust.val.partial_cmp": "impl PartialOrd for Val { fn partial_cmp(&self, other: &Self) -> Option<Ordering>; }",
    "rust.std.bool": "pub type bool = primitive",
    "rust.std.option": "pub enum Option<T> { None, Some(T) }",
    "rust.std.result": "pub enum Result<T, E> { Ok(T), Err(E) }",
}

SCC_SIGNATURE = f"{RUST_REQUIRED['rust.algorithm.sccs_by']}; {RUST_REQUIRED['rust.algorithm.try_sccs_by']}"
BUILD_CALLBACKS = {
    "isl_ast_build_set_at_each_domain": ("AstNode, &AstBuild", "AstNode"),
    "isl_ast_build_set_after_each_for": ("AstNode, &AstBuild", "AstNode"),
    "isl_ast_build_set_after_each_mark": ("AstNode, &AstBuild", "AstNode"),
    "isl_ast_build_set_before_each_for": ("&AstBuild", "Option<Id>"),
    "isl_ast_build_set_before_each_mark": ("&Id, &AstBuild", "()"),
    "isl_ast_build_set_create_leaf": ("AstBuild", "AstNode"),
}
PRINT_CALLBACKS = {
    "isl_ast_print_options_set_print_for": "ForNodeRef<'a>",
    "isl_ast_print_options_set_print_user": "UserNodeRef<'a>",
}
TERMINAL_CALLBACKS = {
    "isl_ast_build_node_from_schedule": (
        "pub fn node_from_schedule_with<S: TupleSpec>(&self, schedule: Schedule<S>, callbacks: &mut AstBuildCallbacks<'_, Infallible>) -> AstNode",
        "pub fn try_node_from_schedule_with<S: TupleSpec, E>(&self, schedule: Schedule<S>, callbacks: &mut AstBuildCallbacks<'_, E>) -> Result<AstNode, CallbackError<E>>",
    ),
    "isl_ast_build_node_from_schedule_map": (
        "pub fn node_from_schedule_map_with<S: TupleSpec, T: TupleSpec>(&self, schedule: UnionMap<S, T>, callbacks: &mut AstBuildCallbacks<'_, Infallible>) -> AstNode",
        "pub fn try_node_from_schedule_map_with<S: TupleSpec, T: TupleSpec, E>(&self, schedule: UnionMap<S, T>, callbacks: &mut AstBuildCallbacks<'_, E>) -> Result<AstNode, CallbackError<E>>",
    ),
    "isl_ast_node_print": (
        "pub fn print_ast_with<E>(&mut self, node: &AstNode, options: &AstPrintOptions, callbacks: &mut AstPrintCallbacks<'_, E>) -> Result<&mut Self, PrintError<E>>",
    ),
}
PRINTER_COMPLETION = {
    "isl_printer_to_file": "pub fn to_writer<W: io::Write>(ctx: &Context, writer: W) -> Printer<W>",
    "isl_printer_flush": "pub fn flush(&mut self) -> Result<(), PrintError<Infallible>>",
    "isl_printer_to_str": "pub fn to_string(ctx: &Context) -> Printer<StringTarget>",
    "isl_printer_get_str": "pub fn finish(self) -> Result<String, PrintError<Infallible>>",
}

NO_PUBLIC_SUBSTITUTE = (
    "explicitly superseded",
    "remain private",
    "private ",
    "not ported",
    "not exposed",
    "absent from the public",
    "cannot apply",
    "forbidden in the public",
    "no meaning in the independent",
    "cannot be null",
    "no representation hash",
    "no mutable",
    "deliberately not",
    "explicitly excluded",
    "rust cli tooling",
    "clap/std argument parsing",
    "deprecated c entry",
    "internal representation",
    "internal set-shaped",
    "internal plumbing",
    "implementation annotations",
    "raw yaml",
    "raw memory",
    "uninitialized",
    "not a stable public",
    "not a semantic public",
    "not part of the final",
    "no single tuple",
    "no public",
    "does not expose",
    "inapplicable",
    "keep it private",
    "private to",
    "is absent",
    "excludes isl_arg",
    "not an exact-value",
    "delegates to the default",
    "restore counters automatically",
    "impossible and unnecessary",
    "violate the public invariant",
    "disappear with focused result",
    "not a public representation-independent",
)

REQUIRED_EXCLUSION_REPLACEMENTS = {
    "isl_set_flat_product": {"api:isl_set_product"},
    "isl_ctx_reset_operations": {"api:isl_ctx_set_max_operations"},
    "isl_id_get_free_user": {"api:isl_id_alloc", "rust.std.drop"},
    "isl_id_set_free_user": {"api:isl_id_alloc", "rust.std.drop"},
    "isl_mat_extend": {
        "api:isl_mat_add_zero_cols",
        "api:isl_mat_add_zero_rows",
    },
    "isl_options_get_on_error": {"rust.std.result"},
    "isl_options_set_on_error": {"rust.std.result"},
}

STANDARD_NAMES = {
    "Add", "Allocator", "Any", "BitAnd", "BitOr", "Box", "ControlFlow", "Cow", "Debug", "Div",
    "Default", "Display", "Eq", "ExactSizeIterator", "Fn", "FnMut", "FnOnce", "From", "Global",
    "Hash", "HashMap", "Infallible", "Into", "IntoIterator", "Io", "Iterator", "Mul", "Neg", "Never",
    "Not", "Option", "Ordering", "PartialEq", "PartialOrd", "RandomState", "RangeBounds", "Result",
    "Self", "Sized", "String", "Sub", "TryFrom", "Vec", "Write",
}
GENERIC_NAMES = {
    "A", "B", "C", "D", "D2", "DR", "DS", "E", "F", "G", "I", "K", "N", "ND", "NR", "R",
    "R2", "RR", "RS", "S", "T", "U", "V", "W", "X", "Y",
}
ASSOCIATED_OR_VARIANT_NAMES = {
    "Bernstein", "Callback", "Cancelled", "Error", "Explicit", "Feautrier", "Isl", "Item", "Name",
    "None", "Ok", "Output", "QuotaExceeded", "Range", "Role", "Sealed", "Some", "TokenCancelled",
    "Unsupported", "User", "Weakened",
}
FORBIDDEN_PUBLIC_SYNTAX = (
    "#![feature", "generic_const_exprs", "extern \"C\"", "*const ", "*mut ", "unsafe ", "dyn Fn",
)


def load_schema() -> dict[str, Any]:
    return json.loads(SCHEMA_PATH.read_text(encoding="utf-8"))


def read_tsv(path: Path, columns: list[str]) -> list[dict[str, str]]:
    with path.open(newline="", encoding="utf-8") as source:
        reader = csv.DictReader(source, delimiter="\t")
        if reader.fieldnames != columns:
            raise RuntimeError(f"{path.name}: columns do not match schema")
        return list(reader)


def export_name(item: Any) -> str:
    return item if isinstance(item, str) else str(item["name"])


def refs(text: str) -> list[str]:
    return [item for item in text.split(";") if item]


def validate(
    schema: dict[str, Any],
    api_rows: list[dict[str, str]],
    rust_rows: list[dict[str, str]],
    modules: list[dict[str, Any]],
) -> list[str]:
    errors: list[str] = []
    api_by_id = {row["candidate_id"]: row for row in api_rows}
    rust_by_id = {row["rust_item_id"]: row for row in rust_rows}
    module_by_name = {row["module"]: row for row in modules}

    if len(api_by_id) != len(api_rows):
        errors.append("api.tsv has duplicate candidate_id values")
    if len(rust_by_id) != len(rust_rows):
        errors.append("rust_api.tsv has duplicate rust_item_id values")
    if set(RUST_REQUIRED) != set(rust_by_id):
        missing = sorted(set(RUST_REQUIRED) - set(rust_by_id))
        extra = sorted(set(rust_by_id) - set(RUST_REQUIRED))
        errors.append(f"rust_api.tsv inventory mismatch: missing={missing}, extra={extra}")

    for row_id, expected in RUST_REQUIRED.items():
        row = rust_by_id.get(row_id)
        if row and row.get("signature") != expected:
            errors.append(f"{row_id}: frozen signature differs from the reviewed contract")

    required = schema["rust_api"]["required"]
    allowed_owners = set(schema["rust_api"]["surface_owners"])
    features = {row["feature"] for row in modules}
    for row in rust_rows:
        row_id = row.get("rust_item_id", "<missing>")
        for field in required:
            if not row.get(field):
                errors.append(f"{row_id}: required field {field!r} is blank")
        if row.get("surface_owner") not in allowed_owners:
            errors.append(f"{row_id}: unknown surface owner {row.get('surface_owner')!r}")
        if row.get("feature") not in features:
            errors.append(f"{row_id}: unknown feature {row.get('feature')!r}")
        if row.get("surface_owner") == "crate":
            module = module_by_name.get(row.get("module", ""))
            if not module:
                errors.append(f"{row_id}: nonexistent final module {row.get('module')!r}")
            elif (row.get("component"), row.get("phase")) != (module["component"], str(module["phase"])):
                errors.append(f"{row_id}: component/phase disagrees with module {module['module']}")
            if module and row.get("item_kind") in {"enum", "struct", "trait", "function"}:
                export = next(
                    (item for item in module["public_exports"] if export_name(item) == row["item_name"]),
                    None,
                )
                if not export:
                    errors.append(f"{row_id}: public definition is absent from module {module['module']}")
                elif isinstance(export, dict):
                    expected_kind = "trait" if row["item_kind"] == "trait" else (
                        "function" if row["item_kind"] == "function" else "type"
                    )
                    if export.get("kind") != expected_kind:
                        errors.append(f"{row_id}: public definition kind disagrees with module export")
                    if export.get("feature") != row["feature"]:
                        errors.append(f"{row_id}: public definition feature disagrees with module export")
        for candidate_id in refs(row.get("canonical_c_ids", "")):
            candidate = api_by_id.get(candidate_id)
            if not candidate:
                errors.append(f"{row_id}: unknown canonical C candidate {candidate_id!r}")
            elif candidate["status"] != "SUPPORTED":
                errors.append(f"{row_id}: canonical C candidate {candidate_id!r} is not SUPPORTED")
            elif row.get("surface_owner") == "crate" and (
                row["component"], row["phase"], row["feature"]
            ) != (candidate["component"], candidate["phase"], candidate["feature"]):
                errors.append(f"{row_id}: canonical C candidate {candidate_id!r} has incompatible ownership")

    linked_exclusions = 0
    for row in api_rows:
        row_refs = refs(row.get("replacement_ids", ""))
        if len(row_refs) != len(set(row_refs)):
            errors.append(f"{row['candidate_id']}: duplicate replacement reference")
        if row["status"] == "SUPPORTED" and any(ref.startswith("api:") for ref in row_refs):
            errors.append(f"{row['candidate_id']}: supported row cannot redirect to another C candidate")
        for reference in row_refs:
            if reference.startswith("api:"):
                target_id = reference[4:]
                target = api_by_id.get(target_id)
                if not target:
                    errors.append(f"{row['candidate_id']}: unknown API replacement {reference!r}")
                elif target["status"] != "SUPPORTED":
                    errors.append(f"{row['candidate_id']}: API replacement {reference!r} is not SUPPORTED")
                elif target_id == row["candidate_id"]:
                    errors.append(f"{row['candidate_id']}: replacement refers to itself")
            elif reference.startswith("rust."):
                target = rust_by_id.get(reference)
                if not target:
                    errors.append(f"{row['candidate_id']}: unknown Rust replacement {reference!r}")
                elif row["status"] == "SUPPORTED" and row["candidate_id"] not in refs(target["canonical_c_ids"]):
                    errors.append(f"{row['candidate_id']}: Rust replacement {reference!r} does not name it as canonical")
            else:
                errors.append(f"{row['candidate_id']}: malformed replacement reference {reference!r}")
        if row["status"] == "EXCLUDED":
            if row_refs:
                linked_exclusions += 1
            elif not any(fragment in row["rationale"].lower() for fragment in NO_PUBLIC_SUBSTITUTE):
                errors.append(f"{row['candidate_id']}: exclusion describes a substitute but has no replacement_ids")

    for candidate_id, expected in REQUIRED_EXCLUSION_REPLACEMENTS.items():
        row = api_by_id.get(candidate_id)
        if not row:
            errors.append(f"{candidate_id}: required replacement-backed exclusion is missing")
            continue
        actual = set(refs(row.get("replacement_ids", "")))
        if row["status"] != "EXCLUDED" or actual != expected:
            errors.append(
                f"{candidate_id}: replacement-backed exclusion must link "
                f"{sorted(expected)}, found {sorted(actual)}"
            )

    for row in rust_rows:
        for candidate_id in refs(row["canonical_c_ids"]):
            candidate = api_by_id.get(candidate_id)
            if candidate and row["rust_item_id"] not in refs(candidate.get("replacement_ids", "")):
                errors.append(f"{row['rust_item_id']}: canonical C row {candidate_id!r} lacks the reverse replacement link")

    scc = api_by_id.get("isl_id_list_foreach_scc")
    if not scc or scc["target_signature"] != SCC_SIGNATURE or scc["target_item"] != "sccs_by; try_sccs_by":
        errors.append("isl_id_list_foreach_scc: both infallible and fallible SCC functions must be frozen")

    for candidate_id, (input_signature, output_signature) in BUILD_CALLBACKS.items():
        row = api_by_id.get(candidate_id)
        if not row:
            errors.append(f"{candidate_id}: missing callback row")
            continue
        stem = row["target_item"].split(";", 1)[0]
        expected = (
            f"pub fn {stem}(self, f: impl FnMut({input_signature}) -> {output_signature} + 'cb) -> Self; "
            f"pub fn try_{stem}(self, f: impl FnMut({input_signature}) -> Result<{output_signature}, E> + 'cb) -> Self"
        )
        if row["target_type"] != "AstBuildCallbacks<'cb, E = Infallible>" or row["target_signature"] != expected:
            errors.append(f"{candidate_id}: callback must expose the exact plain and fallible closure signatures")

    for candidate_id, view in PRINT_CALLBACKS.items():
        row = api_by_id.get(candidate_id)
        if not row:
            errors.append(f"{candidate_id}: missing print callback row")
            continue
        stem = row["target_item"].split(";", 1)[0]
        expected = (
            f"pub fn {stem}(self, f: impl for<'a> FnMut({view}, &AstPrintOptions) -> Option<String> + 'cb) -> Self; "
            f"pub fn try_{stem}(self, f: impl for<'a> FnMut({view}, &AstPrintOptions) -> Result<Option<String>, E> + 'cb) -> Self"
        )
        if row["target_type"] != "AstPrintCallbacks<'cb, E = Infallible>" or row["target_signature"] != expected:
            errors.append(f"{candidate_id}: print callback must expose the exact HRTB plain and fallible signatures")

    for candidate_id, required_fragments in TERMINAL_CALLBACKS.items():
        row = api_by_id.get(candidate_id)
        if not row or any(fragment not in row["target_signature"] for fragment in required_fragments):
            errors.append(f"{candidate_id}: terminal operation does not carry the callback sidecar")
    for candidate_id, expected in PRINTER_COMPLETION.items():
        row = api_by_id.get(candidate_id)
        if not row or row["target_signature"] != expected:
            errors.append(f"{candidate_id}: printer completion contract is not frozen exactly")


    all_exports = {export_name(item) for module in modules for item in module["public_exports"]}
    all_exports.update(
        row["item_name"] for row in rust_rows
        if row["surface_owner"] == "crate" and re.fullmatch(r"[A-Z][A-Za-z0-9_]*", row["item_name"])
    )
    known_names = all_exports | STANDARD_NAMES | GENERIC_NAMES | ASSOCIATED_OR_VARIANT_NAMES
    unresolved: dict[str, list[str]] = defaultdict(list)
    signature_rows = [(row["candidate_id"], f"{row['target_type']} {row['target_signature']}") for row in api_rows if row["status"] == "SUPPORTED"]
    signature_rows.extend((row["rust_item_id"], row["signature"]) for row in rust_rows if row["surface_owner"] == "crate")
    for row_id, signature in signature_rows:
        for token in re.findall(r"\b[A-Z][A-Za-z0-9_]*\b", signature):
            if token not in known_names:
                unresolved[token].append(row_id)
        for forbidden in FORBIDDEN_PUBLIC_SYNTAX:
            if forbidden in signature:
                errors.append(f"{row_id}: forbidden stable/safe public syntax {forbidden!r}")
        if re.search(r"\{\s*[A-Z]\w*\s*[+*/-]", signature):
            errors.append(f"{row_id}: public const-generic arithmetic is not stable Rust 1.88")
    for token, locations in sorted(unresolved.items()):
        errors.append(f"public signature type {token!r} has no final definition owner (first used by {locations[0]})")

    duplicate_exports = sorted(key for key, count in Counter(
        (module["module"].split("::", 1)[0], export_name(item))
        for module in modules for item in module["public_exports"]
    ).items() if count > 1)
    if duplicate_exports:
        errors.append(f"module public definitions have duplicate namespace-qualified owners: {duplicate_exports}")

    if not errors:
        counts = schema["inventory"]["gate_a_counts"]
        schema_count = counts.get("rust_api_items")
        if schema_count != len(rust_rows):
            errors.append(f"schema rust_api_items={schema_count!r}, actual={len(rust_rows)}")
        linked_count = counts.get("excluded_api_with_replacements")
        if linked_count != linked_exclusions:
            errors.append(f"schema excluded_api_with_replacements={linked_count!r}, actual={linked_exclusions}")
    return errors


COMPILE_FIXTURE = r'''
#![allow(dead_code, unused_variables, private_bounds)]
use std::cmp::Ordering;
use std::convert::Infallible;
use std::io;
use std::marker::PhantomData;

pub struct Context;
pub trait TupleSpec {}
pub struct Dyn;
impl TupleSpec for Dyn {}
pub struct Id;
pub struct AstNode;
pub struct AstBuild;
pub struct AstPrintOptions;
pub struct Schedule<S: TupleSpec>(PhantomData<S>);
pub struct UnionMap<S: TupleSpec, T: TupleSpec>(PhantomData<(S, T)>);
pub struct Set<S: TupleSpec>(PhantomData<S>);
pub struct Point<S: TupleSpec>(PhantomData<S>);
pub struct ForNodeRef<'a>(PhantomData<&'a AstNode>);
pub struct UserNodeRef<'a>(PhantomData<&'a AstNode>);
pub struct ParseError;
pub struct UnsupportedError;
pub struct Format;
pub struct CancelScope<'s>(PhantomData<&'s mut ()>);

pub trait Parse: Sized {
    fn parse(ctx: &Context, text: &str) -> Result<Self, ParseError>;
}
pub enum CancelKind { QuotaExceeded { limit: u64 }, TokenCancelled }
pub struct Cancelled { pub kind: CancelKind }
pub enum ScopeError<E> { Cancelled(Cancelled), User(E) }
pub enum BoundAlgorithm { Bernstein, Range }
pub enum ScheduleAlgorithm { Isl, Feautrier }
pub struct TupleMismatch(String, String);
pub struct PointIter<'a, 's, S: TupleSpec = Dyn> { inner: PhantomData<(&'a Set<S>, &'s mut CancelScope<'s>)> }
impl<'a, 's, S: TupleSpec> Iterator for PointIter<'a, 's, S> {
    type Item = Point<S>;
    fn next(&mut self) -> Option<Self::Item> { None }
}

pub fn sccs_by<T>(items: impl IntoIterator<Item = T>, mut follows: impl FnMut(&T, &T) -> bool) -> Vec<Vec<T>> {
    let _ = &mut follows;
    items.into_iter().map(|item| vec![item]).collect()
}
pub fn try_sccs_by<T, E>(items: impl IntoIterator<Item = T>, mut follows: impl FnMut(&T, &T) -> Result<bool, E>) -> Result<Vec<Vec<T>>, E> {
    let _ = &mut follows;
    Ok(items.into_iter().map(|item| vec![item]).collect())
}

pub enum CallbackError<E> { Callback(E), Unsupported(UnsupportedError) }
pub struct AstBuildCallbacks<'cb, E = Infallible>(PhantomData<(&'cb (), E)>);
impl<'cb> AstBuildCallbacks<'cb, Infallible> {
    pub fn new() -> Self { Self(PhantomData) }
}
impl<'cb, E> AstBuildCallbacks<'cb, E> {
    pub fn fallible() -> Self { Self(PhantomData) }
    pub fn at_each_domain(self, f: impl FnMut(AstNode, &AstBuild) -> AstNode + 'cb) -> Self { self }
    pub fn try_at_each_domain(self, f: impl FnMut(AstNode, &AstBuild) -> Result<AstNode, E> + 'cb) -> Self { self }
    pub fn after_each_for(self, f: impl FnMut(AstNode, &AstBuild) -> AstNode + 'cb) -> Self { self }
    pub fn try_after_each_for(self, f: impl FnMut(AstNode, &AstBuild) -> Result<AstNode, E> + 'cb) -> Self { self }
    pub fn after_each_mark(self, f: impl FnMut(AstNode, &AstBuild) -> AstNode + 'cb) -> Self { self }
    pub fn try_after_each_mark(self, f: impl FnMut(AstNode, &AstBuild) -> Result<AstNode, E> + 'cb) -> Self { self }
    pub fn before_each_for(self, f: impl FnMut(&AstBuild) -> Option<Id> + 'cb) -> Self { self }
    pub fn try_before_each_for(self, f: impl FnMut(&AstBuild) -> Result<Option<Id>, E> + 'cb) -> Self { self }
    pub fn before_each_mark(self, f: impl FnMut(&Id, &AstBuild) -> () + 'cb) -> Self { self }
    pub fn try_before_each_mark(self, f: impl FnMut(&Id, &AstBuild) -> Result<(), E> + 'cb) -> Self { self }
    pub fn create_leaf(self, f: impl FnMut(AstBuild) -> AstNode + 'cb) -> Self { self }
    pub fn try_create_leaf(self, f: impl FnMut(AstBuild) -> Result<AstNode, E> + 'cb) -> Self { self }
}
impl AstBuild {
    pub fn node_from_schedule<S: TupleSpec>(&self, schedule: Schedule<S>) -> AstNode { AstNode }
    pub fn node_from_schedule_with<S: TupleSpec>(&self, schedule: Schedule<S>, callbacks: &mut AstBuildCallbacks<'_, Infallible>) -> AstNode { AstNode }
    pub fn try_node_from_schedule_with<S: TupleSpec, E>(&self, schedule: Schedule<S>, callbacks: &mut AstBuildCallbacks<'_, E>) -> Result<AstNode, CallbackError<E>> { Ok(AstNode) }
    pub fn node_from_schedule_map<S: TupleSpec, T: TupleSpec>(&self, schedule: UnionMap<S, T>) -> AstNode { AstNode }
    pub fn node_from_schedule_map_with<S: TupleSpec, T: TupleSpec>(&self, schedule: UnionMap<S, T>, callbacks: &mut AstBuildCallbacks<'_, Infallible>) -> AstNode { AstNode }
    pub fn try_node_from_schedule_map_with<S: TupleSpec, T: TupleSpec, E>(&self, schedule: UnionMap<S, T>, callbacks: &mut AstBuildCallbacks<'_, E>) -> Result<AstNode, CallbackError<E>> { Ok(AstNode) }
}

pub struct AstPrintCallbacks<'cb, E = Infallible>(PhantomData<(&'cb (), E)>);
impl<'cb> AstPrintCallbacks<'cb, Infallible> {
    pub fn new() -> Self { Self(PhantomData) }
}
impl<'cb, E> AstPrintCallbacks<'cb, E> {
    pub fn fallible() -> Self { Self(PhantomData) }
    pub fn print_for(self, f: impl for<'a> FnMut(ForNodeRef<'a>, &AstPrintOptions) -> Option<String> + 'cb) -> Self { self }
    pub fn try_print_for(self, f: impl for<'a> FnMut(ForNodeRef<'a>, &AstPrintOptions) -> Result<Option<String>, E> + 'cb) -> Self { self }
    pub fn print_user(self, f: impl for<'a> FnMut(UserNodeRef<'a>, &AstPrintOptions) -> Option<String> + 'cb) -> Self { self }
    pub fn try_print_user(self, f: impl for<'a> FnMut(UserNodeRef<'a>, &AstPrintOptions) -> Result<Option<String>, E> + 'cb) -> Self { self }
}

pub enum PrintError<E = Infallible> { Io(io::Error), Unsupported(UnsupportedError), Callback(E) }
pub struct Printer<W: io::Write> { writer: W }
pub struct StringTarget(Vec<u8>);
impl io::Write for StringTarget {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> { self.0.extend_from_slice(buf); Ok(buf.len()) }
    fn flush(&mut self) -> io::Result<()> { Ok(()) }
}
mod private { pub trait Sealed {} }
pub trait Printable: private::Sealed {
    #[doc(hidden)]
    fn print_to<W: io::Write>(&self, printer: &mut Printer<W>) -> Result<(), PrintError<Infallible>>;
    fn write_to<W: io::Write>(&self, writer: W, format: Format) -> Result<(), PrintError<Infallible>>;
}
impl<T: Printable> private::Sealed for [T] {}
impl<T: Printable> Printable for [T] {
    fn print_to<W: io::Write>(&self, printer: &mut Printer<W>) -> Result<(), PrintError<Infallible>> { Ok(()) }
    fn write_to<W: io::Write>(&self, writer: W, format: Format) -> Result<(), PrintError<Infallible>> { Ok(()) }
}
impl<W: io::Write> Printer<W> {
    pub fn to_writer(ctx: &Context, writer: W) -> Printer<W> { Printer { writer } }
    pub fn flush(&mut self) -> Result<(), PrintError<Infallible>> {
        self.writer.flush().map_err(PrintError::Io)
    }
    pub fn print<T: Printable + ?Sized>(&mut self, value: &T) -> Result<&mut Self, PrintError<Infallible>> {
        value.print_to(self)?;
        Ok(self)
    }
    pub fn print_ast_with<E>(&mut self, node: &AstNode, options: &AstPrintOptions, callbacks: &mut AstPrintCallbacks<'_, E>) -> Result<&mut Self, PrintError<E>> { Ok(self) }
}
impl Printer<StringTarget> {
    pub fn to_string(ctx: &Context) -> Printer<StringTarget> { Printer { writer: StringTarget(Vec::new()) } }
    pub fn finish(self) -> Result<String, PrintError<Infallible>> {
        String::from_utf8(self.writer.0).map_err(|_| PrintError::Io(io::Error::new(io::ErrorKind::InvalidData, "utf-8")))
    }
}

pub struct Val(i64);
impl PartialEq for Val { fn eq(&self, other: &Self) -> bool { self.0 == other.0 } }
impl PartialOrd for Val {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> { self.0.partial_cmp(&other.0) }
}
'''


STANDARD_SIGNATURE_TYPES = {
    "Add", "Any", "BitOr", "Box", "Cow", "Debug", "Display", "Div", "Eq",
    "Error", "ExactSizeIterator", "FnMut", "FnOnce", "From", "Hash", "HashMap",
    "Infallible", "Into", "IntoIterator", "Item", "Iterator", "Mul", "Neg",
    "Option", "Ordering", "Output", "PartialEq", "PartialOrd", "RangeBounds",
    "Result", "Self", "Sized", "String", "Sub", "TryFrom", "Vec", "Write",
}
SIGNATURE_TRAITS = {
    "IntoIdArg", "IntoName", "IntoVal", "Parse", "Printable", "TupleSchema",
    "TupleSpec",
}
BORROWED_NODE_REFINEMENTS = {
    "BandNodeRef", "ContextNodeRef", "DomainNodeRef", "ExpansionNodeRef",
    "ExtensionNodeRef", "FilterNodeRef", "GuardNodeRef", "LeafNodeRef",
    "MarkNodeRef", "SequenceNodeRef", "SetNodeRef",
}
MANUAL_SIGNATURE_TYPES = {
    "AstBuildCallbacks", "AstExprView", "AstNodeView", "AstPrintCallbacks",
    "CancelScope", "Fixed", "FixedBox", "ForNodeRef", "IdArg", "PointIter",
    "ScheduleNodeView", "UserNodeRef",
} | BORROWED_NODE_REFINEMENTS
GENERIC_SIGNATURE_IDENTIFIERS = set("ABCDEFGHIJKLMNOPQRSTUVWXYZ") | {
    "D2", "DR", "DS", "Item", "ND", "NR", "Output", "R2", "RS", "Weakened",
}


def public_function_declarations(
    signature: str,
) -> list[tuple[str, str, str | None]]:
    declarations: list[tuple[str, str, str | None]] = []
    for match in re.finditer(r"\bpub fn\b", signature):
        start = match.start()
        index = match.end()
        angle = 0
        paren = 0
        bracket = 0
        while index < len(signature):
            character = signature[index]
            if character == "<":
                angle += 1
            elif character == ">":
                angle = max(0, angle - 1)
            elif character == "(":
                paren += 1
            elif character == ")":
                paren -= 1
            elif character == "[":
                bracket += 1
            elif character == "]":
                bracket -= 1
            elif character == ";" and angle == paren == bracket == 0:
                break
            index += 1
        if angle or paren or bracket:
            raise RuntimeError(f"unbalanced public function declaration: {signature}")
        fragment = signature[start:index].strip()

        brace_stack: list[int] = []
        for position, character in enumerate(signature[:start]):
            if character == "{":
                brace_stack.append(position)
            elif character == "}" and brace_stack:
                brace_stack.pop()
        context_generics = ""
        context_type: str | None = None
        if brace_stack:
            opener = brace_stack[-1]
            header = signature[:opener]
            impl_match = re.search(
                r"(?:^|[;}]\s*)(impl(?P<generics><[^{}]+>)?\s+"
                r"(?P<type>[^{};]+?))\s*$",
                header,
            )
            if impl_match:
                context_generics = impl_match.group("generics") or ""
                context_type = impl_match.group("type").strip()
        declarations.append((fragment, context_generics, context_type))
    return declarations


def generic_arities(text: str) -> dict[str, int]:
    arities: dict[str, int] = {}
    for match in re.finditer(r"\b([A-Z][A-Za-z0-9_]*)\s*<", text):
        name = match.group(1)
        index = match.end()
        depth = 1
        commas = 0
        nonempty = False
        while index < len(text) and depth:
            character = text[index]
            if character == "<":
                depth += 1
            elif character == ">":
                depth -= 1
            elif character == "," and depth == 1:
                commas += 1
            if depth and not character.isspace():
                nonempty = True
            index += 1
        if depth == 0:
            arities[name] = max(arities.get(name, 0), commas + 1 if nonempty else 0)
    return arities


def function_generic_names(fragment: str) -> set[str]:
    header = re.search(r"pub fn\s+\w+\s*<", fragment)
    if not header:
        return set()
    index = header.end()
    start = index
    depth = 1
    while index < len(fragment) and depth:
        if fragment[index] == "<":
            depth += 1
        elif fragment[index] == ">":
            depth -= 1
        index += 1
    if depth:
        return set()
    names: set[str] = set()
    for parameter in fragment[start:index - 1].split(","):
        value = parameter.strip()
        if value.startswith("'"):
            names.add(value.split(":", 1)[0])
            continue
        match = re.match(r"(?:const\s+)?([A-Z][A-Za-z0-9_]*)", value)
        if match:
            names.add(match.group(1))
    return names


def receiver_generic_parameters(target_type: str, fragment: str) -> str:
    candidates = re.findall(r"'[a-z][A-Za-z0-9_]*", target_type)
    candidates.extend(re.findall(r"\b[A-Z](?:[0-9]+)?\b", target_type))
    declared = function_generic_names(fragment)
    associated = set(
        re.findall(r"\b([A-Z](?:[0-9]+)?)::(?:Role|Weakened)\b", fragment)
    )
    parameters: list[str] = []
    seen: set[str] = set()
    for name in candidates:
        if name in seen or name in declared:
            continue
        seen.add(name)
        if name.startswith("'"):
            parameters.append(name)
        elif name == "N":
            parameters.append("const N: usize")
        elif name in associated:
            parameters.append(f"{name}: TupleSpec")
        else:
            parameters.append(name)
    return f"<{','.join(parameters)}>" if parameters else ""


SURFACE_TRAITS = {
    "Add": "SurfaceAdd",
    "BitOr": "SurfaceBitOr",
    "Debug": "SurfaceDebug",
    "Display": "SurfaceDisplay",
    "Div": "SurfaceDiv",
    "Eq": "SurfaceEq",
    "From": "SurfaceFrom",
    "Hash": "SurfaceHash",
    "IntoIdArg": "SurfaceIntoIdArg",
    "IntoName": "SurfaceIntoName",
    "IntoVal": "SurfaceIntoVal",
    "Mul": "SurfaceMul",
    "Neg": "SurfaceNeg",
    "Parse": "SurfaceParse",
    "PartialEq": "SurfacePartialEq",
    "PartialOrd": "SurfacePartialOrd",
    "Sub": "SurfaceSub",
    "TryFrom": "SurfaceTryFrom",
}


def split_top_level_commas(text: str) -> list[str]:
    result: list[str] = []
    start = 0
    depth = 0
    for index, character in enumerate(text):
        if character == "<":
            depth += 1
        elif character == ">":
            depth -= 1
        elif character == "," and depth == 0:
            result.append(text[start:index].strip())
            start = index + 1
    result.append(text[start:].strip())
    return result


def surface_generic_names(text: str) -> list[str]:
    names: list[str] = []
    for name in re.findall(r"\b(?:[A-Z]|D2|DR|DS|R2|RS)\b", text):
        if name not in names:
            names.append(name)
    return names


def surface_generics(text: str, *lifetimes: str) -> str:
    parameters = list(lifetimes) + surface_generic_names(text)
    return f"<{', '.join(parameters)}>" if parameters else ""


def generated_trait_impl_surface(
    api_rows: list[dict[str, str]],
) -> tuple[list[str], int]:
    declarations = [
        "pub trait SurfaceAdd<Rhs = Self> { type Output; }",
        "pub trait SurfaceBitOr<Rhs = Self> { type Output; }",
        "pub trait SurfaceDebug {}",
        "pub trait SurfaceDisplay {}",
        "pub trait SurfaceDiv<Rhs = Self> { type Output; }",
        "pub trait SurfaceEq {}",
        "pub trait SurfaceFrom<T> {}",
        "pub trait SurfaceHash {}",
        "pub trait SurfaceIntoIdArg<'a> {}",
        "pub trait SurfaceIntoName<'a> {}",
        "pub trait SurfaceIntoVal {}",
        "pub trait SurfaceMul<Rhs = Self> { type Output; }",
        "pub trait SurfaceNeg { type Output; }",
        "pub trait SurfaceParse {}",
        "pub trait SurfacePartialEq {}",
        "pub trait SurfacePartialOrd {}",
        "pub trait SurfaceSub<Rhs = Self> { type Output; }",
        "pub trait SurfaceTryFrom<T> { type Error; }",
    ]
    impls: set[str] = set()
    scalar_types = [
        "Val", "&'b Val", "i8", "i16", "i32", "i64", "i128", "isize",
        "u8", "u16", "u32", "u64", "u128", "usize",
    ]

    def add_operator(
        trait: str,
        lhs: str,
        rhs: str | None,
        output: str,
        *lifetimes: str,
        generic_bounds: str = "",
    ) -> None:
        proxy = SURFACE_TRAITS[trait]
        type_text = " ".join(value for value in (lhs, rhs or "", output) if value)
        generic_names = surface_generic_names(type_text)
        parameters = list(lifetimes)
        if generic_bounds:
            parameters.append(generic_bounds)
            bounded_name = generic_bounds.split(":", 1)[0].strip()
            generic_names = [name for name in generic_names if name != bounded_name]
        parameters.extend(generic_names)
        generics = f"<{', '.join(parameters)}>" if parameters else ""
        argument = f"<{rhs}>" if rhs is not None else ""
        impls.add(
            f"impl{generics} {proxy}{argument} for {lhs} "
            f"{{ type Output = {output}; }}"
        )

    notations: list[str] = []
    for row in api_rows:
        if row["status"] != "SUPPORTED":
            continue
        for fragment in row["target_signature"].split("; "):
            notation = fragment.strip().lstrip("} ").strip()
            if (
                re.match(r"impl(?:<[^>]+>)?\s", notation)
                and "{" not in notation
            ) or notation.startswith("scalar "):
                notations.append(notation)

        for match in re.finditer(
            r"impl\s+TryFrom<(?P<source>[^>]+)>\s+for\s+"
            r"(?P<target>[^{}]+)\s*\{\s*type Error = (?P<error>[^;]+);",
            row["target_signature"],
        ):
            source = match.group("source").strip()
            target = match.group("target").strip()
            error = match.group("error").strip()
            generics = surface_generics(f"{source} {target} {error}")
            impls.add(
                f"impl{generics} SurfaceTryFrom<{source}> for {target} "
                f"{{ type Error = {error}; }}"
            )

    for notation in notations:
        scalar = re.fullmatch(
            r"scalar (?P<traits>[A-Za-z/]+) impls for Val, &Val, and integer "
            r"primitives on (?P<type>[A-Za-z]+<S>) and &(?P=type), "
            r"Output = (?P<output>[A-Za-z]+<S>)",
            notation,
        )
        if scalar:
            for trait in scalar.group("traits").split("/"):
                for lhs, lhs_lifetimes in (
                    (scalar.group("type"), ()),
                    (f"&'a {scalar.group('type')}", ("'a",)),
                ):
                    for rhs in scalar_types:
                        rhs_lifetimes = ("'b",) if rhs.startswith("&") else ()
                        add_operator(
                            trait,
                            lhs,
                            rhs,
                            scalar.group("output"),
                            *(lhs_lifetimes + rhs_lifetimes),
                        )
            continue

        crossed = re.fullmatch(
            r"impl (?P<trait>Add|Div|Mul|Sub)<(?P<type>[A-Za-z]+<S>)> and "
            r"(?P=trait)<&(?P=type)> for (?P=type) and &(?P=type), "
            r"Output = (?P<output>[A-Za-z]+<S>)",
            notation,
        )
        if crossed:
            value = crossed.group("type")
            output = crossed.group("output")
            trait = crossed.group("trait")
            add_operator(trait, value, value, output)
            add_operator(trait, value, f"&'b {value}", output, "'b")
            add_operator(trait, f"&'a {value}", value, output, "'a")
            add_operator(
                trait, f"&'a {value}", f"&'b {value}", output, "'a", "'b"
            )
            continue

        generic_operator = re.fullmatch(
            r"impl<R: IntoVal> (?P<trait>Add|Div|Mul|Sub)<R> for "
            r"(?P<type>[A-Za-z]+) and &(?P=type), Output = (?P<output>[A-Za-z]+)",
            notation,
        )
        if generic_operator:
            trait = generic_operator.group("trait")
            value = generic_operator.group("type")
            output = generic_operator.group("output")
            add_operator(
                trait, value, "R", output, generic_bounds="R: SurfaceIntoVal"
            )
            add_operator(
                trait,
                f"&'a {value}",
                "R",
                output,
                "'a",
                generic_bounds="R: SurfaceIntoVal",
            )
            continue

        negation = re.fullmatch(
            r"impl Neg for (?P<type>[A-Za-z]+(?:<S>)?) and &(?P=type), "
            r"Output = (?P<output>[A-Za-z]+(?:<S>)?)",
            notation,
        )
        if negation:
            value = negation.group("type")
            output = negation.group("output")
            add_operator("Neg", value, None, output)
            add_operator("Neg", f"&'a {value}", None, output, "'a")
            continue

        grouped = re.fullmatch(
            r"impl(?P<generics><[^>]+>)?\s+"
            r"(?P<trait>IntoIdArg|IntoName|IntoVal)"
            r"(?P<trait_args><[^>]+>)?\s+for\s+(?P<types>.+)",
            notation,
        )
        if grouped:
            trait = grouped.group("trait")
            proxy = SURFACE_TRAITS[trait]
            trait_args = grouped.group("trait_args") or ""
            declared = grouped.group("generics") or ""
            for value in split_top_level_commas(grouped.group("types")):
                generics = declared
                if value == "&Val" and not generics:
                    value = "&'a Val"
                    generics = "<'a>"
                impls.add(f"impl{generics} {proxy}{trait_args} for {value} {{}}")
            continue

        simple = re.fullmatch(
            r"impl(?P<generics><[^>]+>)?\s+"
            r"(?P<trait>[A-Za-z]+)(?:<(?P<argument>.+)>)? for "
            r"(?P<target>.+?)(?:, Output = (?P<output>.+))?",
            notation,
        )
        if simple and simple.group("trait") in SURFACE_TRAITS:
            trait = simple.group("trait")
            if (
                trait in {"Add", "BitOr", "Div", "Mul", "Neg", "Sub"}
                and simple.group("output") is None
            ):
                raise RuntimeError(
                    f"{trait} implementation lacks an Output contract: {notation}"
                )
            proxy = SURFACE_TRAITS[trait]
            argument = simple.group("argument")
            target = simple.group("target").strip()
            output = simple.group("output")
            generics = simple.group("generics") or surface_generics(
                " ".join(value for value in (argument, target, output) if value)
            )
            trait_argument = f"<{argument}>" if argument else ""
            body = f" type Output = {output};" if output else ""
            impls.add(
                f"impl{generics} {proxy}{trait_argument} for {target} "
                f"{{{body} }}"
            )
            continue
        raise RuntimeError(f"unrecognized public trait implementation: {notation}")

    return declarations + sorted(impls), len(impls)


def generated_function_surface(api_rows: list[dict[str, str]]) -> tuple[str, int]:
    fragments = [
        (row, fragment, context_generics, context_type)
        for row in api_rows
        if row["status"] == "SUPPORTED"
        for fragment, context_generics, context_type in public_function_declarations(
            row["target_signature"]
        )
    ]
    joined = "\n".join(
        row["target_signature"] for row in api_rows if row["status"] == "SUPPORTED"
    )
    identifiers = set(re.findall(r"\b[A-Z][A-Za-z0-9_]*\b", joined))
    arities = generic_arities(joined)
    lines = [
        "#![allow(dead_code, unused_imports, unused_variables, private_bounds, async_fn_in_trait)]",
        "use std::{any::Any, borrow::Cow, cmp::Ordering, collections::HashMap, convert::Infallible, io, marker::PhantomData, ops::{Add, BitOr, Div, Mul, RangeBounds, Sub}};",
        "pub struct Dyn;",
        "pub trait TupleSpec { type Weakened; type Role; }",
        "impl TupleSpec for Dyn { type Weakened = Dyn; type Role = Dyn; }",
        "pub trait TupleSchema { type Role; }",
        "pub trait IntoVal {}",
        "pub trait IntoIdArg<'a> {}",
        "pub trait IntoName<'a> {}",
        "pub trait Printable {}",
        "pub trait Parse {}",
        "pub struct AstBuildCallbacks<'cb, E = Infallible>(PhantomData<(&'cb (), E)>);",
        "pub struct AstPrintCallbacks<'cb, E = Infallible>(PhantomData<(&'cb (), E)>);",
        "pub struct AstExprView<'a>(PhantomData<&'a ()>);",
        "pub struct AstNodeView<'a>(PhantomData<&'a ()>);",
        "pub struct ScheduleNodeView<'a, S = Dyn>(PhantomData<(&'a (), S)>);",
        "pub struct ForNodeRef<'a>(PhantomData<&'a ()>);",
        "pub struct UserNodeRef<'a>(PhantomData<&'a ()>);",
        "pub struct IdArg<'a>(PhantomData<&'a ()>);",
        "pub struct CancelScope<'s>(PhantomData<&'s ()>);",
        "pub struct PointIter<'a, 's, S = Dyn>(PhantomData<(&'a (), &'s (), S)>);",
        "pub struct Fixed<R, const N: usize>(PhantomData<R>);",
        "pub struct FixedBox<A = Dyn, B = Dyn>(PhantomData<(A, B)>);",
        "mod private { pub trait Sealed {} }",
    ]
    declarations = (
        identifiers
        - STANDARD_SIGNATURE_TYPES
        - SIGNATURE_TRAITS
        - MANUAL_SIGNATURE_TYPES
        - GENERIC_SIGNATURE_IDENTIFIERS
        - {"Dyn"}
    )
    for name in sorted(declarations):
        arity = arities.get(name, 0)
        if arity == 0:
            lines.append(f"pub struct {name};")
            continue
        parameters = [chr(ord("A") + index) for index in range(arity)]
        defaults = ",".join(f"{parameter}=Dyn" for parameter in parameters)
        payload = parameters[0] if arity == 1 else f"({','.join(parameters)})"
        lines.append(f"pub struct {name}<{defaults}>(PhantomData<{payload}>);")
    for name in sorted(BORROWED_NODE_REFINEMENTS):
        lines.append(
            f"pub struct {name}<'a, S = Dyn>(PhantomData<(&'a (), S)>);"
        )
    lines.append("mod low_level { pub use super::{Constraint, IntMat}; }")
    trait_impls, trait_impl_count = generated_trait_impl_surface(api_rows)
    lines.extend(trait_impls)
    for index, (row, fragment, context_generics, context_type) in enumerate(fragments):
        generics = context_generics or receiver_generic_parameters(
            row["target_type"], fragment
        )
        method = fragment.replace("pub fn", "fn", 1)
        receiver_check = (
            f" fn __receiver_type(value: {context_type});"
            if context_type is not None
            else ""
        )
        lines.append(
            f"pub trait Candidate{index}{generics}: Sized {{{receiver_check} {method}; }}"
        )
    return "\n".join(lines) + "\n", len(fragments) + trait_impl_count


def compile_generated_function_surface(api_rows: list[dict[str, str]]) -> int:
    text, count = generated_function_surface(api_rows)
    with tempfile.TemporaryDirectory(prefix="isl-public-signatures-") as directory:
        source = Path(directory) / "lib.rs"
        output = Path(directory) / "lib.rmeta"
        source.write_text(text, encoding="utf-8")
        command = [
            "rustc", "+1.88.0", "--edition=2024", "--crate-type=lib",
            "--emit=metadata", "-Dwarnings", str(source), "-o", str(output),
        ]
        result = subprocess.run(
            command, cwd=REPO_ROOT, text=True, capture_output=True, check=False
        )
        if result.returncode:
            detail = result.stderr.strip() or result.stdout.strip()
            raise RuntimeError(
                f"generated {count}-signature public method surface failed to compile:\n{detail}"
            )
    return count


def compile_fixture() -> None:
    with tempfile.TemporaryDirectory(prefix="isl-rust-api-") as directory:
        source = Path(directory) / "lib.rs"
        output = Path(directory) / "lib.rmeta"
        source.write_text(COMPILE_FIXTURE, encoding="utf-8")
        command = [
            "rustc", "+1.88.0", "--edition=2024", "--crate-type=lib",
            "--emit=metadata", "-Dwarnings", str(source), "-o", str(output),
        ]
        result = subprocess.run(command, cwd=REPO_ROOT, text=True, capture_output=True, check=False)
        if result.returncode:
            detail = result.stderr.strip() or result.stdout.strip()
            raise RuntimeError(f"generated public API fixture failed to compile:\n{detail}")


def self_test(
    schema: dict[str, Any],
    api_rows: list[dict[str, str]],
    rust_rows: list[dict[str, str]],
    modules: list[dict[str, Any]],
) -> int:
    mutations: list[tuple[str, list[dict[str, str]], list[dict[str, str]], list[dict[str, Any]]]] = []

    rust_missing = copy.deepcopy(rust_rows)
    rust_missing[:] = [row for row in rust_missing if row["rust_item_id"] != "rust.algorithm.sccs_by"]
    mutations.append(("missing Rust-only item", copy.deepcopy(api_rows), rust_missing, copy.deepcopy(modules)))

    bad_ref = copy.deepcopy(api_rows)
    next(row for row in bad_ref if row["candidate_id"] == "isl_id_list_alloc")["replacement_ids"] = "rust.missing"
    mutations.append(("unknown replacement reference", bad_ref, copy.deepcopy(rust_rows), copy.deepcopy(modules)))

    supported_redirect = copy.deepcopy(api_rows)
    next(row for row in supported_redirect if row["status"] == "SUPPORTED")["replacement_ids"] = "api:isl_set_empty"
    mutations.append(("supported redirect", supported_redirect, copy.deepcopy(rust_rows), copy.deepcopy(modules)))

    bad_canonical = copy.deepcopy(rust_rows)
    next(row for row in bad_canonical if row["rust_item_id"] == "rust.cancel.kind")["canonical_c_ids"] = "isl_id_free"
    mutations.append(("excluded canonical source", copy.deepcopy(api_rows), bad_canonical, copy.deepcopy(modules)))

    unresolved = copy.deepcopy(api_rows)
    next(row for row in unresolved if row["status"] == "SUPPORTED")["target_signature"] += " -> MysteryType"
    mutations.append(("unowned signature type", unresolved, copy.deepcopy(rust_rows), copy.deepcopy(modules)))

    named_callback = copy.deepcopy(api_rows)
    row = next(row for row in named_callback if row["candidate_id"] == "isl_ast_build_set_at_each_domain")
    row["target_signature"] = row["target_signature"].replace("FnMut(AstNode, &AstBuild)", "FnMut(node: AstNode, build: &AstBuild)")
    mutations.append(("invalid callback syntax", named_callback, copy.deepcopy(rust_rows), copy.deepcopy(modules)))

    duplicate = copy.deepcopy(rust_rows)
    duplicate.append(copy.deepcopy(duplicate[0]))
    mutations.append(("duplicate Rust item", copy.deepcopy(api_rows), duplicate, copy.deepcopy(modules)))

    missing_link = copy.deepcopy(api_rows)
    next(row for row in missing_link if row["candidate_id"] == "isl_id_list_alloc")["replacement_ids"] = ""
    mutations.append(("missing idiomatic replacement", missing_link, copy.deepcopy(rust_rows), copy.deepcopy(modules)))
    missing_required_link = copy.deepcopy(api_rows)
    next(
        row
        for row in missing_required_link
        if row["candidate_id"] == "isl_id_set_free_user"
    )["replacement_ids"] = ""
    mutations.append(
        (
            "missing replacement-backed exclusion link",
            missing_required_link,
            copy.deepcopy(rust_rows),
            copy.deepcopy(modules),
        )
    )

    unstable = copy.deepcopy(api_rows)
    next(row for row in unstable if row["status"] == "SUPPORTED")["target_signature"] += " where [(); { N + 1 }]:"
    mutations.append(("unstable const expression", unstable, copy.deepcopy(rust_rows), copy.deepcopy(modules)))

    failures: list[str] = []
    for label, api_copy, rust_copy, module_copy in mutations:
        if not validate(schema, api_copy, rust_copy, module_copy):
            failures.append(label)
    invalid_scope = copy.deepcopy(api_rows)
    row = next(
        item
        for item in invalid_scope
        if item["candidate_id"] == "isl_multi_aff_identity_on_domain_space"
    )
    row["target_signature"] = row["target_signature"].replace("<S: TupleSpec>", "")
    try:
        compile_generated_function_surface(invalid_scope)
    except RuntimeError:
        pass
    else:
        failures.append("undeclared signature generic")
    invalid_trait_surface = copy.deepcopy(api_rows)
    row = next(
        item for item in invalid_trait_surface
        if item["candidate_id"] == "isl_val_neg"
    )
    row["target_signature"] = row["target_signature"].replace(
        "Output = Val", "Output maybe Val"
    )
    try:
        generated_trait_impl_surface(invalid_trait_surface)
    except RuntimeError:
        pass
    else:
        failures.append("unrecognized trait implementation notation")

    if failures:
        raise RuntimeError(f"reviewer accepted semantic mutations: {', '.join(failures)}")
    return len(mutations) + 2


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true", help="prove semantic mutations are rejected")
    args = parser.parse_args()

    schema = load_schema()
    api_rows = read_tsv(API_PATH, schema["api"]["columns"])
    rust_rows = read_tsv(RUST_API_PATH, schema["rust_api"]["columns"])
    modules_document = json.loads(MODULE_PATH.read_text(encoding="utf-8"))
    modules = modules_document["modules"]
    errors = validate(schema, api_rows, rust_rows, modules)
    if errors:
        for error in errors:
            print(f"error: {error}", file=sys.stderr)
        return 1
    compile_fixture()
    signature_count = compile_generated_function_surface(api_rows)
    mutation_count = self_test(schema, api_rows, rust_rows, modules) if args.self_test else 0
    suffix = f"; {mutation_count} semantic mutations rejected" if args.self_test else ""
    linked = sum(row["status"] == "EXCLUDED" and bool(row["replacement_ids"]) for row in api_rows)
    print(
        f"verified {len(rust_rows)} Rust-only/external public definitions; "
        f"{signature_count} compiled public signature declarations; "
        f"{linked} exclusions linked{suffix}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
