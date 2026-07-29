#!/usr/bin/env python3
"""Review and optionally write the complete API-low design ledger lane."""

from __future__ import annotations

import argparse
import csv
import json
import sys
from collections import Counter
from pathlib import Path
from typing import Any


ROOT = Path(__file__).resolve().parents[1]
API_PATH = ROOT / "rust-port-ledgers" / "api.tsv"
SCHEMA_PATH = ROOT / "rust-port-ledgers" / "schema.json"
MIGRATION_PATH = ROOT / "rust-port-migration-phases.json"
LANE = "API-low"
EXPECTED_LANE_ROWS = 191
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
    "status",
    "rationale",
)


def supported(
    target_type: str,
    target_item: str,
    target_signature: str,
    *,
    receiver: str,
    ownership: str,
    tuple_equation: str,
    component: str,
    phase: str,
    rationale: str,
    weakening: str = "none",
    fallibility: str = "infallible",
    error_type: str = "Never",
    parameter_alignment: str = "not applicable",
    callback_behavior: str = "none",
    user_error_behavior: str = "not applicable",
    feature: str = "default",
    oracle_id: str = "low-level.structural",
) -> dict[str, str]:
    return {
        "target_type": target_type,
        "target_item": target_item,
        "target_signature": target_signature,
        "receiver": receiver,
        "ownership": ownership,
        "tuple_equation": tuple_equation,
        "weakening": weakening,
        "fallibility": fallibility,
        "error_type": error_type,
        "parameter_alignment": parameter_alignment,
        "callback_behavior": callback_behavior,
        "user_error_behavior": user_error_behavior,
        "feature": feature,
        "component": component,
        "phase": phase,
        "oracle_id": oracle_id,
        "status": "SUPPORTED",
        "rationale": rationale,
    }


def excluded(rationale: str) -> dict[str, str]:
    values = {field: "" for field in DECISION_FIELDS}
    values["status"] = "EXCLUDED"
    values["rationale"] = rationale
    return values


DECISIONS: dict[str, dict[str, str]] = {}


def add(symbol: str, decision: dict[str, str]) -> None:
    if symbol in DECISIONS:
        raise RuntimeError(f"duplicate low-level decision for {symbol}")
    DECISIONS[symbol] = decision


def low(
    symbol: str,
    target_type: str,
    item: str,
    signature: str,
    *,
    receiver: str,
    ownership: str,
    tuple_equation: str,
    rationale: str,
    component: str,
    phase: str,
    weakening: str = "none",
    fallibility: str = "infallible",
    error_type: str = "Never",
    parameter_alignment: str = "not applicable",
    callback_behavior: str = "none",
    user_error_behavior: str = "not applicable",
    feature: str = "default",
    oracle_id: str = "low-level.structural",
) -> None:
    add(
        symbol,
        supported(
            target_type,
            item,
            signature,
            receiver=receiver,
            ownership=ownership,
            tuple_equation=tuple_equation,
            weakening=weakening,
            fallibility=fallibility,
            error_type=error_type,
            parameter_alignment=parameter_alignment,
            callback_behavior=callback_behavior,
            user_error_behavior=user_error_behavior,
            feature=feature,
            component=component,
            phase=phase,
            oracle_id=oracle_id,
            rationale=rationale,
        ),
    )


for symbol in (
    "isl_arg_str_list_append",
    "isl_args_free",
    "isl_args_parse",
    "isl_args_set_defaults",
    "isl_options_free",
    "isl_options_new_with_defaults",
    "isl_options_parse",
):
    add(symbol, excluded("The governing design excludes isl_arg; Rust tools use typed Context options and clap/std argument parsing."))

for symbol in (
    "isl_hash_mem",
    "isl_hash_string",
    "isl_hash_table_alloc",
    "isl_hash_table_clear",
    "isl_hash_table_every",
    "isl_hash_table_find",
    "isl_hash_table_foreach",
    "isl_hash_table_free",
    "isl_hash_table_init",
    "isl_hash_table_remove",
):
    add(symbol, excluded("Hashing and hash tables are private substrate implementation details; no representation hash or raw entry API is public."))

add(
    "isl_version",
    excluded("The C library build-version string has no meaning in the independent Rust crate; Cargo package metadata owns crate versioning."),
)


CONSTRAINT_COMPONENT = "core-representations"
CONSTRAINT_PHASE = "2"

for symbol in (
    "isl_basic_map_get_constraint_list",
    "isl_basic_set_get_constraint_list",
    "isl_constraint_list_add",
    "isl_constraint_list_alloc",
    "isl_constraint_list_clear",
    "isl_constraint_list_concat",
    "isl_constraint_list_copy",
    "isl_constraint_list_drop",
    "isl_constraint_list_dump",
    "isl_constraint_list_every",
    "isl_constraint_list_foreach",
    "isl_constraint_list_foreach_scc",
    "isl_constraint_list_free",
    "isl_constraint_list_from_constraint",
    "isl_constraint_list_get_at",
    "isl_constraint_list_get_constraint",
    "isl_constraint_list_get_ctx",
    "isl_constraint_list_insert",
    "isl_constraint_list_map",
    "isl_constraint_list_n_constraint",
    "isl_constraint_list_reverse",
    "isl_constraint_list_set_at",
    "isl_constraint_list_set_constraint",
    "isl_constraint_list_size",
    "isl_constraint_list_sort",
    "isl_constraint_list_swap",
    "isl_constraint_list_to_str",
    "isl_constraint_to_list",
    "isl_printer_print_constraint_list",
):
    add(symbol, excluded("Vec<Constraint>, slices, iterators, and standard collection algorithms replace the generated constraint-list wrapper."))

for symbol, rationale in {
    "isl_constraint_copy": "Clone is the persistent Constraint handle operation.",
    "isl_constraint_free": "Drop replaces manual release.",
    "isl_basic_map_n_constraint": "BasicMap::constraints returns an ExactSizeIterator whose len owns the count.",
    "isl_basic_set_n_constraint": "BasicSet::constraints returns an ExactSizeIterator whose len owns the count.",
    "isl_equality_alloc": "Constraint::equality owns the documented allocation alias.",
    "isl_inequality_alloc": "Constraint::inequality owns the documented allocation alias.",
    "isl_constraint_set_constant_si": "Constraint::set_constant accepts IntoVal and owns scalar inputs.",
    "isl_constraint_set_coefficient_si": "Constraint::set_coefficient accepts IntoVal and owns scalar inputs.",
}.items():
    add(symbol, excluded(rationale))

for suffix, item, label in (
    ("equality", "equality", "zero equality"),
    ("inequality", "inequality", "nonnegative inequality"),
):
    low(
        f"isl_constraint_alloc_{suffix}",
        "Constraint",
        item,
        f"pub fn {item}(space: LocalSpace) -> Constraint",
        receiver="associated",
        ownership="consumes the local space; returns an owned zero-coefficient constraint",
        tuple_equation="dynamic LocalSpace -> Constraint",
        fallibility="cancellation/work-budget unwind",
        error_type="Cancelled at the active Context scope",
        component=CONSTRAINT_COMPONENT,
        phase=CONSTRAINT_PHASE,
        rationale=f"Construct the low-level {label} with fully initialized coefficients.",
    )

for suffix, item, result, equation in (
    ("get_ctx", "ctx", "&Context", "Constraint -> Context"),
    ("get_space", "space", "Space", "Constraint -> dynamic Space"),
    ("get_local_space", "local_space", "LocalSpace", "Constraint -> dynamic LocalSpace"),
):
    low(
        f"isl_constraint_{suffix}",
        "Constraint",
        item,
        f"pub fn {item}(&self) -> {result}",
        receiver="&self",
        ownership="borrows the constraint" + (" and retained Context" if item == "ctx" else "; returns an owned structural handle"),
        tuple_equation=equation,
        component=CONSTRAINT_COMPONENT,
        phase=CONSTRAINT_PHASE,
        rationale="Expose the constraint's retained structural context without inventing tuple generics for dynamic LocalSpace.",
    )

low(
    "isl_constraint_dim",
    "Constraint",
    "dim; total_dim",
    "pub fn dim(&self, dim: ConstraintDim) -> usize; pub fn total_dim(&self) -> usize",
    receiver="&self",
    ownership="borrows the constraint",
    tuple_equation="dynamic constraint dimensions -> usize",
    component=CONSTRAINT_COMPONENT,
    phase=CONSTRAINT_PHASE,
    rationale="ConstraintDim is broad but object-specific and replaces the universal C selector.",
)
low(
    "isl_constraint_involves_dims",
    "Constraint",
    "involves_dims",
    "pub fn involves_dims(&self, dim: ConstraintDim, range: impl RangeBounds<usize>) -> bool",
    receiver="&self",
    ownership="borrows the constraint",
    tuple_equation="preserves dynamic local-space shape",
    fallibility="contract panic",
    error_type="panic(selector/range contract)",
    component=CONSTRAINT_COMPONENT,
    phase=CONSTRAINT_PHASE,
    rationale="RangeBounds replaces the raw first/count pair while retaining local-division dependency semantics.",
)
low(
    "isl_constraint_get_dim_name",
    "Constraint",
    "dim_name",
    "pub fn dim_name(&self, dim: ConstraintDim, pos: usize) -> Option<&str>",
    receiver="&self",
    ownership="borrows the constraint and stable interned name",
    tuple_equation="preserves dynamic local-space shape",
    fallibility="contract panic",
    error_type="panic(selector/position contract)",
    component=CONSTRAINT_COMPONENT,
    phase=CONSTRAINT_PHASE,
    rationale="Missing names are ordinary Option values.",
)
for suffix, item, args, label in (
    ("constant_val", "constant", "", "constant"),
    ("coefficient_val", "coefficient", "dim: ConstraintDim, pos: usize", "coefficient"),
):
    low(
        f"isl_constraint_get_{suffix}",
        "Constraint",
        item,
        f"pub fn {item}(&self{', ' if args else ''}{args}) -> Val",
        receiver="&self",
        ownership="borrows the constraint; returns an owned exact value",
        tuple_equation="preserves dynamic local-space shape",
        fallibility="contract panic",
        error_type="panic(selector/position contract)" if args else "Never",
        component=CONSTRAINT_COMPONENT,
        phase=CONSTRAINT_PHASE,
        rationale=f"Expose the exact {label} through Val rather than backend integers.",
    )
for suffix, item, args, label in (
    ("constant_val", "set_constant", "value: impl IntoVal", "constant"),
    ("coefficient_val", "set_coefficient", "dim: ConstraintDim, pos: usize, value: impl IntoVal", "coefficient"),
):
    low(
        f"isl_constraint_set_{suffix}",
        "Constraint",
        item,
        f"pub fn {item}(self, {args}) -> Constraint",
        receiver="self",
        ownership="consumes the constraint/value; returns the updated COW handle",
        tuple_equation="preserves dynamic local-space shape",
        fallibility="contract panic; cancellation/work-budget unwind",
        error_type="panic(context/selector/position/integer contract); Cancelled at the active Context scope",
        component=CONSTRAINT_COMPONENT,
        phase=CONSTRAINT_PHASE,
        rationale=f"IntoVal collapses scalar overloads for exact {label} mutation.",
    )
low(
    "isl_constraint_get_div",
    "Constraint",
    "div",
    "pub fn div(&self, pos: usize) -> Aff<Dyn>",
    receiver="&self",
    ownership="borrows the constraint; returns an owned division definition",
    tuple_equation="runtime local-division layout -> Aff<Dyn>",
    weakening="local division definitions use a runtime coefficient layout",
    fallibility="contract panic",
    error_type="panic(position/known-division contract)",
    component=CONSTRAINT_COMPONENT,
    phase=CONSTRAINT_PHASE,
    rationale="Division definitions cannot inherit a static tuple claim from dynamic LocalSpace.",
)
low(
    "isl_constraint_negate",
    "Constraint",
    "negate",
    "pub fn negate(self) -> Constraint",
    receiver="self",
    ownership="consumes and returns the logically negated constraint",
    tuple_equation="preserves dynamic local-space shape",
    fallibility="contract panic; cancellation/work-budget unwind",
    error_type="panic(inequality-kind contract); Cancelled at the active Context scope",
    component=CONSTRAINT_COMPONENT,
    phase=CONSTRAINT_PHASE,
    rationale="Logical constraint negation is named rather than confused with coefficient-wise numeric Neg.",
)
for suffix, item, args, label in (
    ("is_equality", "is_equality", "", "equality kind"),
    ("is_div_constraint", "is_div_constraint", "", "local-division defining form"),
    ("is_lower_bound", "is_lower_bound", "dim: ConstraintDim, pos: usize", "lower-bound form"),
    ("is_upper_bound", "is_upper_bound", "dim: ConstraintDim, pos: usize", "upper-bound form"),
):
    low(
        f"isl_constraint_{suffix}",
        "Constraint",
        item,
        f"pub fn {item}(&self{', ' if args else ''}{args}) -> bool",
        receiver="&self",
        ownership="borrows the constraint",
        tuple_equation="preserves dynamic local-space shape",
        fallibility="contract panic" if args else "infallible",
        error_type="panic(selector/position contract)" if args else "Never",
        component=CONSTRAINT_COMPONENT,
        phase=CONSTRAINT_PHASE,
        rationale=f"Expose the structural {label} predicate as bool.",
    )
low(
    "isl_constraint_is_equal",
    "Constraint",
    "is_equal",
    "pub fn is_equal(&self, other: &Constraint) -> bool",
    receiver="&self",
    ownership="borrows both constraints",
    tuple_equation="compares dynamic local spaces and exact coefficient vectors",
    parameter_alignment="no alignment",
    component=CONSTRAINT_COMPONENT,
    phase=CONSTRAINT_PHASE,
    rationale="Retain explicit representation equality without claiming semantic equivalence of arbitrary constraints.",
)
for suffix, item, label in (
    ("get_aff", "aff", "the complete affine expression"),
    ("get_bound", "bound", "the normalized affine bound"),
):
    args = "" if suffix == "get_aff" else "dim: ConstraintDim, pos: usize"
    low(
        f"isl_constraint_{suffix}",
        "Constraint",
        item,
        f"pub fn {item}(&self{', ' if args else ''}{args}) -> Aff<Dyn>",
        receiver="&self",
        ownership="borrows the constraint; returns an owned affine expression",
        tuple_equation="dynamic constraint LocalSpace -> Aff<Dyn>",
        weakening="Constraint has no static tuple descriptor to transfer",
        fallibility="contract panic" if args else "infallible",
        error_type="panic(set-shape/selector/position/nonzero-bound contract)" if args else "Never",
        component=CONSTRAINT_COMPONENT,
        phase=CONSTRAINT_PHASE,
        rationale=f"Expose {label} without a nullable C answer.",
    )
for stem, item, label in (
    ("equality", "equality_from_aff", "aff == 0"),
    ("inequality", "inequality_from_aff", "aff >= 0"),
):
    low(
        f"isl_{stem}_from_aff",
        "Constraint",
        item,
        f"pub fn {item}<S: TupleSpec>(aff: Aff<S>) -> Constraint",
        receiver="associated",
        ownership="consumes the affine expression; returns an owned constraint",
        tuple_equation="Aff<Dyn> -> dynamic Constraint",
        component=CONSTRAINT_COMPONENT,
        phase=CONSTRAINT_PHASE,
        rationale=f"Construct the exact low-level {label} constraint.",
    )
for suffix, item, label in (
    ("plain_cmp", "plain_cmp", "complete representation order"),
    ("cmp_last_non_zero", "cmp_last_non_zero", "last-nonzero coefficient order"),
):
    low(
        f"isl_constraint_{suffix}",
        "Constraint",
        item,
        f"pub fn {item}(&self, other: &Constraint) -> Ordering",
        receiver="&self",
        ownership="borrows both constraints",
        tuple_equation="dynamic constraints -> Ordering",
        parameter_alignment="no alignment",
        component=CONSTRAINT_COMPONENT,
        phase=CONSTRAINT_PHASE,
        rationale=f"Rust Ordering replaces the integer sentinel for the {label}.",
    )
low(
    "isl_constraint_dump",
    "Constraint",
    "Debug::fmt",
    "impl Debug for Constraint",
    receiver="trait impl",
    ownership="formatting borrows the constraint",
    tuple_equation="preserves dynamic local-space shape",
    component=CONSTRAINT_COMPONENT,
    phase=CONSTRAINT_PHASE,
    rationale="Typed diagnostic formatting replaces stderr dumping.",
)
low(
    "isl_printer_print_constraint",
    "Constraint",
    "Display::fmt",
    "impl Display for Constraint",
    receiver="trait impl",
    ownership="formatting borrows the constraint",
    tuple_equation="preserves dynamic local-space shape",
    component=CONSTRAINT_COMPONENT,
    phase=CONSTRAINT_PHASE,
    rationale="Canonical constraint syntax is the default Display form; explicit formats use Printer.",
)

for owner, shape, result, dim in (
    ("basic_map", "BasicMap<D = Dyn, R = Dyn>", "BasicMap<D, R>", "BasicMapDim"),
    ("basic_set", "BasicSet<S = Dyn>", "BasicSet<S>", "BasicSetDim"),
):
    low(
        f"isl_{owner}_add_constraint",
        shape,
        "add_constraint",
        f"pub fn add_constraint(self, constraint: Constraint) -> {result}",
        receiver="self",
        ownership="consumes relation/constraint; returns the updated basic relation",
        tuple_equation="constraint runtime space must equal the relation space; tuple descriptors are preserved",
        fallibility="contract panic; cancellation/work-budget unwind",
        error_type="panic(context/space contract); Cancelled at the active Context scope",
        parameter_alignment="no alignment; exact local spaces must match",
        component=CONSTRAINT_COMPONENT,
        phase=CONSTRAINT_PHASE,
        rationale="Basic constraint insertion is a phase-2 representation operation and preserves the checked relation schema.",
    )
    low(
        f"isl_{owner}_foreach_constraint",
        shape,
        "constraints",
        "pub fn constraints(&self) -> impl ExactSizeIterator<Item = Constraint> + '_",
        receiver="&self",
        ownership="borrows the basic relation and yields owned persistent constraint handles",
        tuple_equation="relation schema -> dynamic Constraint members",
        component=CONSTRAINT_COMPONENT,
        phase=CONSTRAINT_PHASE,
        rationale="An exact-size iterator replaces both the immediate callback and separate count call.",
    )
    low(
        f"isl_{owner}_has_defining_equality",
        shape,
        "defining_equality",
        f"pub fn defining_equality(&self, dim: {dim}, pos: usize) -> Option<Constraint>",
        receiver="&self",
        ownership="borrows the basic relation; returns an owned defining constraint when present",
        tuple_equation="preserves relation schema",
        fallibility="contract panic",
        error_type="panic(selector/position contract)",
        component=CONSTRAINT_COMPONENT,
        phase=CONSTRAINT_PHASE,
        rationale="The bool plus nullable out-parameter becomes Option<Constraint>.",
    )

for owner, result in (
    ("basic_map", "BasicMap<Dyn, Dyn>"),
    ("basic_set", "BasicSet<Dyn>"),
):
    low(
        f"isl_{owner}_from_constraint",
        result,
        "TryFrom::try_from",
        f"impl TryFrom<Constraint> for {result} {{ type Error = Constraint; fn try_from(value: Constraint) -> Result<Self, Constraint>; }}",
        receiver="trait impl",
        ownership="consumes the constraint and returns it unchanged on shape mismatch",
        tuple_equation=f"dynamic Constraint -> {result} or original",
        weakening="dynamic LocalSpace yields Dyn descriptors",
        fallibility="ordinary set/map shape downcast",
        error_type="Constraint",
        component=CONSTRAINT_COMPONENT,
        phase=CONSTRAINT_PHASE,
        rationale="The unified C constraint shape requires a non-lossy Rust set/map refinement.",
    )

low(
    "isl_basic_set_has_defining_inequalities",
    "BasicSet<S = Dyn>",
    "defining_inequalities",
    "pub fn defining_inequalities(&self, dim: BasicSetDim, pos: usize) -> Option<(Constraint, Constraint)>",
    receiver="&self",
    ownership="borrows the basic set; returns owned lower/upper constraints when the pair exists",
    tuple_equation="preserves S",
    fallibility="contract panic",
    error_type="panic(selector/position contract)",
    component=CONSTRAINT_COMPONENT,
    phase=CONSTRAINT_PHASE,
    rationale="The bool plus two nullable out-parameters becomes one optional pair.",
)
low(
    "isl_basic_set_foreach_bound_pair",
    "BasicSet<S = Dyn>",
    "param_bound_pairs; set_bound_pairs",
    "pub fn param_bound_pairs(&self, pos: usize) -> impl Iterator<Item = (Option<Constraint>, Option<Constraint>, BasicSet<S>)> + '_; pub fn set_bound_pairs(&self, pos: usize) -> impl Iterator<Item = (Option<Constraint>, Option<Constraint>, BasicSet<S::Weakened>)> + '_",
    receiver="&self",
    ownership="borrows the set; yields owned optional bounds and active contexts",
    tuple_equation="parameter removal preserves S; set-coordinate removal weakens S",
    weakening="set-bound active contexts remove one runtime tuple coordinate",
    fallibility="contract panic; cancellation/work-budget unwind",
    error_type="panic(position contract); Cancelled at the active Context scope",
    callback_behavior="immediate C traversal becomes a lazy-looking borrowing iterator backed by real bounded enumeration state",
    user_error_behavior="not applicable; no user callback crosses the implementation boundary",
    component="feasibility-normalization",
    phase="4",
    oracle_id="low-level.bounds",
    rationale="Split parameter and set selectors so active-context tuple weakening remains explicit; absent one-sided bounds remain Option.",
)
for owner, shape, result in (
    ("map", "Map<D = Dyn, R = Dyn>", "Map<D, R>"),
    ("set", "Set<S = Dyn>", "Set<S>"),
):
    low(
        f"isl_{owner}_add_constraint",
        shape,
        "add_constraint",
        f"pub fn add_constraint(self, constraint: Constraint) -> {result}",
        receiver="self",
        ownership="consumes relation/constraint; intersects every piece with the constraint",
        tuple_equation="constraint runtime space must match the relation; descriptors are preserved",
        fallibility="contract panic; cancellation/work-budget unwind",
        error_type="panic(context/space contract); Cancelled at the active Context scope",
        parameter_alignment="semantic intersection aligns named parameters",
        component="feasibility-normalization",
        phase="4",
        oracle_id="low-level.constraints",
        rationale="Non-basic insertion is semantic intersection and therefore enters with the phase-4 normalization kernel.",
    )


MATRIX_COMPONENT = "space-coefficients"
MATRIX_PHASE = "1"

for symbol, rationale in {
    "isl_mat_copy": "Clone is the persistent IntMat handle operation.",
    "isl_mat_free": "Drop replaces manual release.",
    "isl_mat_extend": "The C operation exposes uninitialized cells; safe Rust uses explicit zero-row/column insertion.",
    "isl_mat_insert_cols": "The C operation exposes uninitialized columns; IntMat::insert_zero_cols is the safe initialized form.",
    "isl_mat_insert_rows": "The C operation exposes uninitialized rows; IntMat::insert_zero_rows is the safe initialized form.",
    "isl_mat_add_rows": "The C operation appends uninitialized rows; IntMat::append_zero_rows is the safe initialized form.",
    "isl_mat_col_add": "The C keep-pointer mutates shared storage without COW; matrix column mutation remains a private unique-borrow helper.",
    "isl_mat_print_internal": "Raw FILE output and indentation protocol are private; Debug and Printer own public formatting.",
}.items():
    add(symbol, excluded(rationale))

low(
    "isl_mat_alloc",
    "IntMat",
    "zero",
    "pub fn zero(ctx: &Context, rows: usize, cols: usize) -> IntMat",
    receiver="associated",
    ownership="borrows Context; returns an owned fully initialized matrix",
    tuple_equation="rows x cols runtime shape -> IntMat",
    fallibility="cancellation/work-budget unwind",
    error_type="Cancelled at the active Context scope",
    component=MATRIX_COMPONENT,
    phase=MATRIX_PHASE,
    rationale="Safe Rust never exposes the C allocator's uninitialized cells; the sole arbitrary-shape constructor zero-initializes them.",
)
low(
    "isl_mat_identity",
    "IntMat",
    "identity",
    "pub fn identity(ctx: &Context, size: usize) -> IntMat",
    receiver="associated",
    ownership="borrows Context; returns an owned identity matrix",
    tuple_equation="size -> square IntMat",
    component=MATRIX_COMPONENT,
    phase=MATRIX_PHASE,
    rationale="Construct the exact integer identity matrix.",
)
low(
    "isl_mat_get_ctx",
    "IntMat",
    "ctx",
    "pub fn ctx(&self) -> &Context",
    receiver="&self",
    ownership="borrows the matrix and retained Context",
    tuple_equation="IntMat -> Context",
    component=MATRIX_COMPONENT,
    phase=MATRIX_PHASE,
    rationale="Borrow the context retained by the coefficient storage.",
)
for suffix, item in (("rows", "rows"), ("cols", "cols")):
    low(
        f"isl_mat_{suffix}",
        "IntMat",
        item,
        f"pub fn {item}(&self) -> usize",
        receiver="&self",
        ownership="borrows the matrix",
        tuple_equation="runtime matrix shape -> usize",
        component=MATRIX_COMPONENT,
        phase=MATRIX_PHASE,
        rationale=f"Expose the matrix {item} count without a signed sentinel.",
    )
low(
    "isl_mat_get_element_val",
    "IntMat",
    "element",
    "pub fn element(&self, row: usize, col: usize) -> Val",
    receiver="&self",
    ownership="borrows the matrix; returns an owned exact integer value",
    tuple_equation="matrix coordinate -> Val",
    fallibility="contract panic",
    error_type="panic(row/column bounds contract)",
    component=MATRIX_COMPONENT,
    phase=MATRIX_PHASE,
    rationale="Expose coefficients through Val rather than backend integer representation.",
)
low(
    "isl_mat_set_element_val",
    "IntMat",
    "set_element",
    "pub fn set_element(self, row: usize, col: usize, value: impl IntoVal) -> IntMat",
    receiver="self",
    ownership="consumes matrix/value; returns the updated COW handle",
    tuple_equation="preserves runtime matrix shape",
    fallibility="contract panic; cancellation/work-budget unwind",
    error_type="panic(context/bounds/integer contract); Cancelled at the active Context scope",
    component=MATRIX_COMPONENT,
    phase=MATRIX_PHASE,
    rationale="IntoVal owns both scalar/value forms and enforces integral coefficients.",
)
add("isl_mat_set_element_si", excluded("IntMat::set_element accepts IntoVal and owns scalar inputs."))

for suffix, item, axis in (("swap_cols", "swap_cols", "column"), ("swap_rows", "swap_rows", "row")):
    low(
        f"isl_mat_{suffix}",
        "IntMat",
        item,
        f"pub fn {item}(self, a: usize, b: usize) -> IntMat",
        receiver="self",
        ownership="consumes and returns the updated COW matrix",
        tuple_equation="preserves matrix shape",
        fallibility="contract panic",
        error_type=f"panic({axis} bounds contract)",
        component=MATRIX_COMPONENT,
        phase=MATRIX_PHASE,
        rationale=f"Retain exact {axis} permutation with usize indices.",
    )

for symbol, target_type, item, signature, equation, rationale in (
    ("isl_mat_vec_product", "IntMat", "mul_vector", "pub fn mul_vector(self, vector: IntVec) -> IntVec", "(m x n) matrix times n-vector -> m-vector", "Retain column-vector multiplication with runtime shape checks."),
    ("isl_vec_mat_product", "IntVec", "mul_matrix", "pub fn mul_matrix(self, matrix: IntMat) -> IntVec", "m-vector times (m x n) matrix -> n-vector", "Retain row-vector multiplication with runtime shape checks."),
    ("isl_mat_aff_direct_sum", "IntMat", "affine_direct_sum", "pub fn affine_direct_sum(self, other: IntMat) -> IntMat", "affine block sum combines two runtime shapes", "Retain the affine-coordinate-aware direct sum separately from ordinary block diagonal."),
    ("isl_mat_diagonal", "IntMat", "block_diagonal", "pub fn block_diagonal(self, other: IntMat) -> IntMat", "(a x b) and (c x d) -> ((a+c) x (b+d))", "Use the standard block-diagonal name for the ordinary diagonal composition."),
    ("isl_mat_lin_to_aff", "IntMat", "linear_to_affine", "pub fn linear_to_affine(self) -> IntMat", "(m x n) -> ((m+1) x (n+1)) with homogeneous coordinate", "Make the homogeneous affine coordinate insertion explicit."),
    ("isl_mat_product", "IntMat", "product", "pub fn product(self, other: IntMat) -> IntMat", "(m x n) times (n x p) -> (m x p)", "Retain exact integer matrix multiplication."),
    ("isl_mat_transpose", "IntMat", "transpose", "pub fn transpose(self) -> IntMat", "(m x n) -> (n x m)", "Transpose exchanges runtime axes."),
    ("isl_mat_right_kernel", "IntMat", "right_kernel", "pub fn right_kernel(self) -> IntMat", "(m x n) -> (n x (n-rank)) kernel basis", "Compute an exact integer basis for the right kernel."),
    ("isl_mat_row_basis", "IntMat", "row_basis", "pub fn row_basis(self) -> IntMat", "matrix -> independent row basis", "Retain the exact row-lattice basis algorithm."),
    ("isl_mat_row_basis_extension", "IntMat", "row_basis_extension", "pub fn row_basis_extension(self, basis: IntMat) -> IntMat", "compatible matrices -> extended row basis", "Retain the exact basis-extension operation with runtime shape checks."),
    ("isl_mat_from_row_vec", "IntMat", "from_row", "pub fn from_row(row: IntVec) -> IntMat", "n-vector -> (1 x n) matrix", "Lift one initialized vector into a one-row matrix."),
    ("isl_mat_concat", "IntMat", "concat_rows", "pub fn concat_rows(self, bottom: IntMat) -> IntMat", "(m x n) plus (p x n) -> ((m+p) x n)", "Name vertical concatenation by the axis it extends."),
    ("isl_mat_vec_concat", "IntMat", "append_row", "pub fn append_row(self, bottom: IntVec) -> IntMat", "(m x n) plus n-vector -> ((m+1) x n)", "Append one initialized row without exposing allocation internals."),
):
    low(
        symbol,
        target_type,
        item,
        signature,
        receiver="self" if "impl" not in signature else "trait impl",
        ownership="consumes all operands; returns the owned exact result",
        tuple_equation=equation,
        fallibility="contract panic; cancellation/work-budget unwind",
        error_type="panic(context/shape contract); Cancelled at the active Context scope",
        component=MATRIX_COMPONENT,
        phase=MATRIX_PHASE,
        rationale=rationale,
    )

for symbol, target_type, item, signature, equation, rationale in (
    ("isl_mat_vec_inverse_product", "IntMat", "solve_vector", "pub fn solve_vector(self, vector: IntVec) -> Result<IntVec, MatrixError>", "invertible square matrix and matching vector -> exact solution vector", "Singularity is a recoverable matrix-domain failure, not a null sentinel."),
    ("isl_mat_inverse_product", "IntMat", "solve_matrix", "pub fn solve_matrix(self, right: IntMat) -> Result<IntMat, MatrixError>", "invertible square left matrix and matching right rows -> exact solution matrix", "Expose inverse-product as solving without materializing a rational inverse."),
    ("isl_mat_right_inverse", "IntMat", "right_inverse", "pub fn right_inverse(self) -> Result<IntMat, MatrixError>", "full-row-rank (m x n) -> square transform (n x n), with M*R = [d I_m | 0]", "Preserve the C function's full square column transform; rank deficiency is ordinary data-dependent failure."),
):
    low(
        symbol,
        target_type,
        item,
        signature,
        receiver="self",
        ownership="consumes operands; returns owned result or a focused matrix error",
        tuple_equation=equation,
        fallibility="recoverable singular/rank failure; contract panic; cancellation/work-budget unwind",
        error_type="MatrixError; panic(context/shape contract); Cancelled at the active Context scope",
        component=MATRIX_COMPONENT,
        phase=MATRIX_PHASE,
        rationale=rationale,
    )

low(
    "isl_mat_left_hermite",
    "IntMat",
    "left_hermite",
    "pub fn left_hermite(self, negative: bool) -> (IntMat, IntMat, IntMat)",
    receiver="self",
    ownership="consumes the matrix; returns owned H, U, and Q matrices",
    tuple_equation="M -> (H, U, Q) satisfying M*U=H and M=H*Q",
    fallibility="cancellation/work-budget unwind",
    error_type="Cancelled at the active Context scope",
    component=MATRIX_COMPONENT,
    phase=MATRIX_PHASE,
    rationale="Both C out-matrices become an unconditional decomposition tuple and the sign flag becomes bool.",
)
for suffix, item, args, label in (
    ("normalize", "normalize", "", "all rows"),
    ("normalize_row", "normalize_row", "row: usize", "one row"),
):
    low(
        f"isl_mat_{suffix}",
        "IntMat",
        item,
        f"pub fn {item}(self{', ' if args else ''}{args}) -> IntMat",
        receiver="self",
        ownership="consumes and returns the normalized COW matrix",
        tuple_equation="preserves matrix shape",
        fallibility="contract panic; cancellation/work-budget unwind" if args else "cancellation/work-budget unwind",
        error_type="panic(row bounds contract); Cancelled at the active Context scope" if args else "Cancelled at the active Context scope",
        component=MATRIX_COMPONENT,
        phase=MATRIX_PHASE,
        rationale=f"Normalize {label} by exact integer gcd/sign rules.",
    )
for axis in ("cols", "rows"):
    low(
        f"isl_mat_drop_{axis}",
        "IntMat",
        f"drop_{axis}",
        f"pub fn drop_{axis}(self, range: impl RangeBounds<usize>) -> IntMat",
        receiver="self",
        ownership="consumes and returns the reshaped matrix",
        tuple_equation=f"runtime {axis} count shrinks",
        fallibility="contract panic",
        error_type=f"panic({axis} range contract)",
        component=MATRIX_COMPONENT,
        phase=MATRIX_PHASE,
        rationale="RangeBounds replaces the C first/count pair.",
    )
low(
    "isl_mat_move_cols",
    "IntMat",
    "move_cols",
    "pub fn move_cols(self, dst: usize, src: impl RangeBounds<usize>) -> IntMat",
    receiver="self",
    ownership="consumes and returns the column-permuted matrix",
    tuple_equation="preserves matrix shape",
    fallibility="contract panic",
    error_type="panic(source/destination range contract)",
    component=MATRIX_COMPONENT,
    phase=MATRIX_PHASE,
    rationale="Use a normalized source range and destination index for stable column movement.",
)
for suffix, item, axis, position in (
    ("insert_zero_cols", "insert_zero_cols", "columns", "pos: usize, n: usize"),
    ("add_zero_cols", "append_zero_cols", "columns", "n: usize"),
    ("insert_zero_rows", "insert_zero_rows", "rows", "pos: usize, n: usize"),
    ("add_zero_rows", "append_zero_rows", "rows", "n: usize"),
):
    low(
        f"isl_mat_{suffix}",
        "IntMat",
        item,
        f"pub fn {item}(self, {position}) -> IntMat",
        receiver="self",
        ownership="consumes and returns the enlarged initialized matrix",
        tuple_equation=f"runtime {axis} count grows by n",
        fallibility="contract panic; cancellation/work-budget unwind",
        error_type=f"panic({axis} insertion contract); Cancelled at the active Context scope",
        component=MATRIX_COMPONENT,
        phase=MATRIX_PHASE,
        rationale=f"Expose only fully zero-initialized inserted {axis}.",
    )
low(
    "isl_mat_unimodular_complete",
    "IntMat",
    "unimodular_complete",
    "pub fn unimodular_complete(self, rows: usize) -> Result<IntMat, MatrixError>",
    receiver="self",
    ownership="consumes the matrix; returns an owned unimodular completion",
    tuple_equation="first rows of a square matrix -> full square unimodular completion",
    fallibility="recoverable non-primitive-prefix failure; contract panic; cancellation/work-budget unwind",
    error_type="MatrixError; panic(row-count/square-shape contract); Cancelled at the active Context scope",
    component=MATRIX_COMPONENT,
    phase=MATRIX_PHASE,
    rationale="A valid prefix that does not generate a primitive row lattice is a data-dependent MatrixError.",
)
for suffix, item, args, label in (
    ("is_equal", "is_equal", "other: &IntMat", "exact matrix equality"),
    ("has_linearly_independent_rows", "has_linearly_independent_rows", "other: &IntMat", "combined row independence"),
):
    low(
        f"isl_mat_{suffix}",
        "IntMat",
        item,
        f"pub fn {item}(&self, {args}) -> bool",
        receiver="&self",
        ownership="borrows both matrices",
        tuple_equation="runtime matrices -> bool",
        fallibility="contract panic; cancellation/work-budget unwind" if suffix != "is_equal" else "infallible",
        error_type="panic(context/shape contract); Cancelled at the active Context scope" if suffix != "is_equal" else "Never",
        component=MATRIX_COMPONENT,
        phase=MATRIX_PHASE,
        rationale=f"Expose {label} as a named low-level predicate.",
    )
for suffix, item, label in (("rank", "rank", "exact rank"), ("initial_non_zero_cols", "initial_non_zero_cols", "leading nonzero-column count")):
    low(
        f"isl_mat_{suffix}",
        "IntMat",
        item,
        f"pub fn {item}(&self) -> usize",
        receiver="&self",
        ownership="borrows the matrix",
        tuple_equation="runtime matrix -> usize",
        fallibility="cancellation/work-budget unwind" if suffix == "rank" else "infallible",
        error_type="Cancelled at the active Context scope" if suffix == "rank" else "Never",
        component=MATRIX_COMPONENT,
        phase=MATRIX_PHASE,
        rationale=f"Return the {label} without a signed error sentinel.",
    )
low(
    "isl_mat_dump",
    "IntMat",
    "dump",
    "pub fn dump(&self)",
    receiver="&self",
    ownership="borrows the matrix",
    tuple_equation="preserves matrix shape",
    component=MATRIX_COMPONENT,
    phase=MATRIX_PHASE,
    rationale="Writes the exact isl_mat_dump multiline representation and trailing newline to standard error.",
)


for symbol, rationale in {
    "isl_vec_alloc": "The C allocator exposes uninitialized elements; IntVec::zero owns safe arbitrary-size construction.",
    "isl_vec_copy": "Clone is the persistent IntVec handle operation.",
    "isl_vec_free": "Drop replaces manual release.",
    "isl_vec_extend": "The C operation exposes uninitialized elements; IntVec::resize_zeroed is the safe initialized form.",
    "isl_vec_add_els": "The C operation appends uninitialized elements; initialized extension uses resize_zeroed.",
    "isl_vec_insert_els": "The C operation inserts uninitialized elements; IntVec::insert_zeros is the safe initialized form.",
    "isl_vec_read_from_file": "Raw FILE input is excluded; low-level vectors are built from initialized values or structured Rust readers.",
}.items():
    add(symbol, excluded(rationale))

low(
    "isl_vec_zero",
    "IntVec",
    "zero",
    "pub fn zero(ctx: &Context, len: usize) -> IntVec",
    receiver="associated",
    ownership="borrows Context; returns an owned fully initialized vector",
    tuple_equation="len -> IntVec",
    fallibility="cancellation/work-budget unwind",
    error_type="Cancelled at the active Context scope",
    component=MATRIX_COMPONENT,
    phase=MATRIX_PHASE,
    rationale="Zero initialization is the sole arbitrary-length safe constructor.",
)
low(
    "isl_vec_get_ctx",
    "IntVec",
    "ctx",
    "pub fn ctx(&self) -> &Context",
    receiver="&self",
    ownership="borrows the vector and retained Context",
    tuple_equation="IntVec -> Context",
    component=MATRIX_COMPONENT,
    phase=MATRIX_PHASE,
    rationale="Borrow the context retained by the coefficient storage.",
)
low(
    "isl_vec_size",
    "IntVec",
    "len",
    "pub fn len(&self) -> usize",
    receiver="&self",
    ownership="borrows the vector",
    tuple_equation="runtime vector shape -> usize",
    component=MATRIX_COMPONENT,
    phase=MATRIX_PHASE,
    rationale="Use Rust collection vocabulary and remove the signed sentinel.",
)
low(
    "isl_vec_get_element_val",
    "IntVec",
    "element",
    "pub fn element(&self, pos: usize) -> Val",
    receiver="&self",
    ownership="borrows the vector; returns an owned exact integer value",
    tuple_equation="vector coordinate -> Val",
    fallibility="contract panic",
    error_type="panic(position bounds contract)",
    component=MATRIX_COMPONENT,
    phase=MATRIX_PHASE,
    rationale="Expose elements through Val rather than backend integers.",
)
low(
    "isl_vec_set_element_val",
    "IntVec",
    "set_element",
    "pub fn set_element(self, pos: usize, value: impl IntoVal) -> IntVec",
    receiver="self",
    ownership="consumes vector/value; returns the updated COW handle",
    tuple_equation="preserves vector length",
    fallibility="contract panic; cancellation/work-budget unwind",
    error_type="panic(context/bounds/integer contract); Cancelled at the active Context scope",
    component=MATRIX_COMPONENT,
    phase=MATRIX_PHASE,
    rationale="IntoVal owns both scalar/value forms and enforces integral elements.",
)
add("isl_vec_set_element_si", excluded("IntVec::set_element accepts IntoVal and owns scalar inputs."))
low(
    "isl_vec_is_equal",
    "IntVec",
    "is_equal",
    "pub fn is_equal(&self, other: &IntVec) -> bool",
    receiver="&self",
    ownership="borrows both vectors",
    tuple_equation="exact vector values and lengths -> bool",
    component=MATRIX_COMPONENT,
    phase=MATRIX_PHASE,
    rationale="Retain explicit exact representation equality.",
)
low(
    "isl_vec_cmp_element",
    "IntVec",
    "cmp_element",
    "pub fn cmp_element(&self, other: &IntVec, pos: usize) -> Ordering",
    receiver="&self",
    ownership="borrows both vectors",
    tuple_equation="matching vector coordinate -> Ordering",
    fallibility="contract panic",
    error_type="panic(context/position bounds contract)",
    component=MATRIX_COMPONENT,
    phase=MATRIX_PHASE,
    rationale="Ordering replaces the integer comparison sentinel.",
)
low(
    "isl_vec_dump",
    "IntVec",
    "dump",
    "pub fn dump(&self)",
    receiver="&self",
    ownership="borrows the vector",
    tuple_equation="preserves vector shape",
    component=MATRIX_COMPONENT,
    phase=MATRIX_PHASE,
    rationale="Writes the exact isl_vec_dump representation and trailing newline to standard error.",
)
low(
    "isl_printer_print_vec",
    "IntVec",
    "Display::fmt",
    "impl Display for IntVec",
    receiver="trait impl",
    ownership="formatting borrows the vector",
    tuple_equation="preserves vector shape",
    component=MATRIX_COMPONENT,
    phase=MATRIX_PHASE,
    rationale="Canonical low-level vector text is the default Display form.",
)
for suffix, item, rationale in (
    ("ceil", "ceil", "Interpret the leading denominator and ceil each represented rational coordinate exactly."),
    ("normalize", "normalize", "Normalize the integer vector by the C gcd/sign convention."),
    ("clr", "clear", "Set every initialized element to zero."),
    ("sort", "sort", "Sort exact integer elements in ascending order."),
):
    low(
        f"isl_vec_{suffix}",
        "IntVec",
        item,
        f"pub fn {item}(self) -> IntVec",
        receiver="self",
        ownership="consumes and returns the updated COW vector",
        tuple_equation="preserves vector length",
        fallibility="contract panic; cancellation/work-budget unwind" if suffix == "ceil" else "cancellation/work-budget unwind",
        error_type="panic(nonzero-denominator contract); Cancelled at the active Context scope" if suffix == "ceil" else "Cancelled at the active Context scope",
        component=MATRIX_COMPONENT,
        phase=MATRIX_PHASE,
        rationale=rationale,
    )
low(
    "isl_vec_set_val",
    "IntVec",
    "fill",
    "pub fn fill(self, value: impl IntoVal) -> IntVec",
    receiver="self",
    ownership="consumes vector/value; returns the filled vector",
    tuple_equation="preserves vector length",
    fallibility="contract panic; cancellation/work-budget unwind",
    error_type="panic(context/integer contract); Cancelled at the active Context scope",
    component=MATRIX_COMPONENT,
    phase=MATRIX_PHASE,
    rationale="IntoVal owns the scalar/value fill forms.",
)
add("isl_vec_set_si", excluded("IntVec::fill accepts IntoVal and owns scalar inputs."))
low(
    "isl_vec_neg",
    "IntVec",
    "Neg::neg",
    "impl Neg for IntVec { type Output = IntVec; fn neg(self) -> IntVec; }",
    receiver="self",
    ownership="consumes and returns the coefficient-wise negation",
    tuple_equation="preserves vector length",
    component=MATRIX_COMPONENT,
    phase=MATRIX_PHASE,
    rationale="Coefficient-wise additive inversion has standard operator semantics.",
)
low(
    "isl_vec_add",
    "IntVec",
    "Add::add",
    "impl Add for IntVec { type Output = IntVec; fn add(self, other: IntVec) -> IntVec; }",
    receiver="self",
    ownership="consumes both vectors; returns the exact sum",
    tuple_equation="equal-length vectors -> same-length vector",
    fallibility="contract panic; cancellation/work-budget unwind",
    error_type="panic(context/length contract); Cancelled at the active Context scope",
    component=MATRIX_COMPONENT,
    phase=MATRIX_PHASE,
    rationale="Exact coefficient-wise addition has standard operator semantics.",
)
low(
    "isl_vec_zero_extend",
    "IntVec",
    "resize_zeroed",
    "pub fn resize_zeroed(self, len: usize) -> IntVec",
    receiver="self",
    ownership="consumes and returns the vector, appending initialized zeros when it grows",
    tuple_equation="runtime vector length grows to at least len",
    fallibility="cancellation/work-budget unwind",
    error_type="Cancelled at the active Context scope",
    component=MATRIX_COMPONENT,
    phase=MATRIX_PHASE,
    rationale="Expose only the initialized extension operation.",
)
low(
    "isl_vec_concat",
    "IntVec",
    "concat",
    "pub fn concat(self, other: IntVec) -> IntVec",
    receiver="self",
    ownership="consumes both vectors; returns their concatenation",
    tuple_equation="length m plus length n -> length m+n",
    fallibility="contract panic; cancellation/work-budget unwind",
    error_type="panic(context contract); Cancelled at the active Context scope",
    component=MATRIX_COMPONENT,
    phase=MATRIX_PHASE,
    rationale="Retain initialized exact-vector concatenation.",
)
low(
    "isl_vec_drop_els",
    "IntVec",
    "drop",
    "pub fn drop(self, range: impl RangeBounds<usize>) -> IntVec",
    receiver="self",
    ownership="consumes and returns the shortened vector",
    tuple_equation="runtime vector length shrinks",
    fallibility="contract panic",
    error_type="panic(range contract)",
    component=MATRIX_COMPONENT,
    phase=MATRIX_PHASE,
    rationale="RangeBounds replaces the raw first/count pair.",
)
low(
    "isl_vec_insert_zero_els",
    "IntVec",
    "insert_zeros",
    "pub fn insert_zeros(self, pos: usize, n: usize) -> IntVec",
    receiver="self",
    ownership="consumes and returns the enlarged initialized vector",
    tuple_equation="runtime vector length grows by n",
    fallibility="contract panic; cancellation/work-budget unwind",
    error_type="panic(position contract); Cancelled at the active Context scope",
    component=MATRIX_COMPONENT,
    phase=MATRIX_PHASE,
    rationale="Expose only fully initialized inserted elements.",
)
low(
    "isl_vec_move_els",
    "IntVec",
    "move_elements",
    "pub fn move_elements(self, dst: usize, src: impl RangeBounds<usize>) -> IntVec",
    receiver="self",
    ownership="consumes and returns the permuted vector",
    tuple_equation="preserves vector length",
    fallibility="contract panic; cancellation/work-budget unwind",
    error_type="panic(source/destination range contract); Cancelled at the active Context scope",
    component=MATRIX_COMPONENT,
    phase=MATRIX_PHASE,
    rationale="Use a normalized source range and destination index.",
)


for suffix, item in (("min", "min_lp_value"), ("max", "max_lp_value")):
    low(
        f"isl_basic_set_{suffix}_lp_val",
        "BasicSet<S = Dyn>",
        item,
        f"pub fn {item}(&self, objective: &Aff<S>) -> Val",
        receiver="&self",
        ownership="borrows set/objective; returns an owned exact rational optimum",
        tuple_equation="BasicSet<S> x Aff<S> -> Val",
        fallibility="contract panic; cancellation/work-budget unwind",
        error_type="panic(context/domain contract); empty/unbounded answers remain NaN/infinity Val; Cancelled at the active Context scope",
        parameter_alignment="automatically aligns named parameters",
        component="feasibility-normalization",
        phase="4",
        oracle_id="low-level.lp",
        rationale=f"Rational {suffix}imum returns Val so empty and unbounded answers preserve ISL's NaN/infinity value semantics.",
    )


for symbol, rationale in {
    "isl_vertices_free": "Drop replaces manual release of Vertices.",
    "isl_vertex_free": "Drop replaces manual release of Vertex.",
    "isl_cell_free": "Drop replaces manual release of Cell.",
    "isl_vertices_get_n_vertices": "Vertices::vertices returns an ExactSizeIterator whose len owns the count.",
}.items():
    add(symbol, excluded(rationale))

VERTEX_COMMON = {
    "component": "polynomial",
    "phase": "6",
    "feature": "default",
    "oracle_id": "low-level.vertices",
}
low(
    "isl_basic_set_compute_vertices",
    "BasicSet<S = Dyn>",
    "compute_vertices",
    "pub fn compute_vertices(&self) -> Vertices<S>",
    receiver="&self",
    ownership="borrows the basic set; returns an owned chamber decomposition",
    tuple_equation="BasicSet<S> -> Vertices<S>",
    fallibility="contract/internal panic; cancellation/work-budget unwind",
    error_type="panic(parametric-vertex invariant); Cancelled at the active Context scope",
    rationale="Parametric vertex enumeration preserves the set tuple role in every vertex expression.",
    **VERTEX_COMMON,
)
for owner, target in (("vertices", "Vertices<S = Dyn>"), ("vertex", "Vertex<S = Dyn>"), ("cell", "Cell<S = Dyn>")):
    low(
        f"isl_{owner}_get_ctx",
        target,
        "ctx",
        "pub fn ctx(&self) -> &Context",
        receiver="&self",
        ownership=f"borrows the {owner} handle and retained Context",
        tuple_equation="S -> Context",
        rationale="Borrow the Context shared by the chamber decomposition.",
        **VERTEX_COMMON,
    )
low(
    "isl_vertices_foreach_vertex",
    "Vertices<S = Dyn>",
    "vertices",
    "pub fn vertices(&self) -> impl ExactSizeIterator<Item = Vertex<S>> + '_",
    receiver="&self",
    ownership="borrows the decomposition and yields owned persistent vertex handles",
    tuple_equation="Vertices<S> -> Vertex<S> members",
    rationale="An exact-size iterator replaces the immediate callback and separate count.",
    **VERTEX_COMMON,
)
low(
    "isl_vertices_foreach_cell",
    "Vertices<S = Dyn>",
    "cells",
    "pub fn cells(&self) -> impl Iterator<Item = Cell<S>> + '_",
    receiver="&self",
    ownership="borrows the decomposition and yields owned persistent chamber handles",
    tuple_equation="Vertices<S> -> Cell<S> chambers",
    rationale="An iterator replaces the immediate chamber callback.",
    **VERTEX_COMMON,
)
low(
    "isl_cell_foreach_vertex",
    "Cell<S = Dyn>",
    "vertices",
    "pub fn vertices(&self) -> impl Iterator<Item = Vertex<S>> + '_",
    receiver="&self",
    ownership="borrows the chamber and yields owned active vertex handles",
    tuple_equation="Cell<S> -> active Vertex<S> members",
    rationale="An iterator exposes exactly the vertices active in one parameter chamber.",
    **VERTEX_COMMON,
)
for owner, target in (("vertex", "Vertex<S = Dyn>"), ("cell", "Cell<S = Dyn>")):
    low(
        f"isl_{owner}_get_domain",
        target,
        "domain",
        "pub fn domain(&self) -> BasicSet<Anonymous>",
        receiver="&self",
        ownership=f"borrows the {owner}; returns an owned parameter-domain basic set",
        tuple_equation=f"{target.split('<')[0]}<S> -> BasicSet<Anonymous>",
        weakening="activity chambers live only in parameter space",
        rationale="Vertex and chamber activity domains are purely parametric.",
        **VERTEX_COMMON,
    )
low(
    "isl_vertex_get_id",
    "Vertex<S = Dyn>",
    "id",
    "pub fn id(&self) -> usize",
    receiver="&self",
    ownership="borrows the vertex",
    tuple_equation="Vertex<S> -> stable decomposition-local index",
    rationale="Return the nonnegative vertex index as usize.",
    **VERTEX_COMMON,
)
low(
    "isl_vertex_get_expr",
    "Vertex<S = Dyn>",
    "expression",
    "pub fn expression(&self) -> MultiAff<Anonymous, S>",
    receiver="&self",
    ownership="borrows the vertex; returns its owned parameterized coordinate expression",
    tuple_equation="parameters Anonymous -> vertex coordinates S",
    rationale="The quasi-affine vertex expression maps pure parameters to the original set tuple.",
    **VERTEX_COMMON,
)


REVIEWED_FAMILIES = {
    "arg": (7, Counter({"EXCLUDED": 7})),
    "constraint": (76, Counter({"SUPPORTED": 39, "EXCLUDED": 37})),
    "hash": (10, Counter({"EXCLUDED": 10})),
    "lp": (2, Counter({"SUPPORTED": 2})),
    "mat": (50, Counter({"SUPPORTED": 41, "EXCLUDED": 9})),
    "vec": (30, Counter({"SUPPORTED": 21, "EXCLUDED": 9})),
    "version": (1, Counter({"EXCLUDED": 1})),
    "vertices": (15, Counter({"SUPPORTED": 11, "EXCLUDED": 4})),
}


def load_columns() -> list[str]:
    schema: dict[str, Any] = json.loads(SCHEMA_PATH.read_text(encoding="utf-8"))
    return schema["api"]["columns"]


def read_rows(columns: list[str]) -> list[dict[str, str]]:
    with API_PATH.open(encoding="utf-8", newline="") as source:
        reader = csv.DictReader(source, delimiter="\t")
        if reader.fieldnames != columns:
            raise RuntimeError(f"{API_PATH}: header does not match schema")
        return list(reader)


def validate_policy(rows: list[dict[str, str]]) -> list[str]:
    errors: list[str] = []
    low_rows = [row for row in rows if row["review_lane"] == LANE]
    if len(low_rows) != EXPECTED_LANE_ROWS:
        errors.append(f"expected {EXPECTED_LANE_ROWS} {LANE} rows, found {len(low_rows)}")
    symbols = {row["c_symbol"] for row in low_rows}
    missing = sorted(symbols - DECISIONS.keys())
    extra = sorted(DECISIONS.keys() - symbols)
    if missing or extra:
        errors.append(f"low-level decision universe differs: missing={missing!r}, extra={extra!r}")
    for family, (expected_count, expected_statuses) in REVIEWED_FAMILIES.items():
        family_rows = [row for row in low_rows if row["c_family"] == family]
        if len(family_rows) != expected_count:
            errors.append(f"{family}: expected {expected_count} rows, found {len(family_rows)}")
            continue
        statuses = Counter(DECISIONS[row["c_symbol"]]["status"] for row in family_rows)
        if statuses != expected_statuses:
            errors.append(f"{family}: expected statuses {expected_statuses!r}, found {statuses!r}")

    migration = json.loads(MIGRATION_PATH.read_text(encoding="utf-8"))
    component_phases = {component["id"]: str(component["phase"]) for component in migration["components"]}
    owners: dict[tuple[str, str], list[str]] = {}
    for symbol, decision in DECISIONS.items():
        if decision["status"] != "SUPPORTED":
            continue
        if component_phases.get(decision["component"]) != decision["phase"]:
            errors.append(f"{symbol}: component/phase differs from migration DAG")
        signature = decision["target_signature"].lower()
        for token in ("isl_", "*mut ", "*const ", "void *", "file *", "rug::", "gmp"):
            if token in signature:
                errors.append(f"{symbol}: forbidden C/backend token {token!r}")
        owners.setdefault((decision["target_type"], decision["target_item"]), []).append(symbol)
    duplicates = {key: value for key, value in owners.items() if len(value) > 1}
    if duplicates:
        errors.append(f"low-level target ownership is duplicated: {duplicates!r}")

    for symbol in DECISIONS:
        decision = DECISIONS[symbol]
        if symbol.startswith(("isl_arg", "isl_args", "isl_hash")) or symbol in (
            "isl_options_free", "isl_options_new_with_defaults", "isl_options_parse", "isl_version"
        ):
            if decision["status"] != "EXCLUDED":
                errors.append(f"{symbol}: C argument/hash/version plumbing must remain excluded")
        if "constraint_list" in symbol or symbol == "isl_constraint_to_list":
            if decision["status"] != "EXCLUDED":
                errors.append(f"{symbol}: generated constraint lists must remain excluded")
        if symbol.endswith(("_copy", "_free")) and decision["status"] != "EXCLUDED":
            errors.append(f"{symbol}: Clone/Drop must own lifecycle operations")
    for symbol in (
        "isl_constraint_set_constant_si",
        "isl_constraint_set_coefficient_si",
        "isl_mat_set_element_si",
        "isl_vec_set_element_si",
        "isl_vec_set_si",
    ):
        if DECISIONS[symbol]["status"] != "EXCLUDED":
            errors.append(f"{symbol}: IntoVal method must own scalar overload")
    for symbol in (
        "isl_mat_extend", "isl_mat_insert_cols", "isl_mat_insert_rows", "isl_mat_add_rows",
        "isl_vec_alloc", "isl_vec_extend", "isl_vec_add_els", "isl_vec_insert_els",
    ):
        if DECISIONS[symbol]["status"] != "EXCLUDED":
            errors.append(f"{symbol}: safe public API must not expose uninitialized coefficients")
    if "zero" not in DECISIONS["isl_mat_alloc"]["target_signature"]:
        errors.append("isl_mat_alloc: arbitrary matrix construction must zero-initialize every cell")
    if "IntoVal" not in DECISIONS["isl_constraint_set_coefficient_val"]["target_signature"]:
        errors.append("isl_constraint_set_coefficient_val: coefficient mutation must collapse scalar inputs")
    negate = DECISIONS["isl_constraint_negate"]
    if "inequality-kind" not in negate["error_type"]:
        errors.append("isl_constraint_negate: equality input must remain a contract violation")
    for symbol in ("isl_equality_from_aff", "isl_inequality_from_aff"):
        if "<S: TupleSpec>" not in DECISIONS[symbol]["target_signature"]:
            errors.append(f"{symbol}: typed Aff<S> construction must not require explicit Dyn erasure")
    bound_pairs = DECISIONS["isl_basic_set_foreach_bound_pair"]["target_signature"]
    for fragment in ("Option<Constraint>", "BasicSet<S>", "BasicSet<S::Weakened>"):
        if fragment not in bound_pairs:
            errors.append(f"isl_basic_set_foreach_bound_pair: missing selector-specific result {fragment!r}")
    for symbol in ("isl_basic_map_from_constraint", "isl_basic_set_from_constraint"):
        decision = DECISIONS[symbol]
        if "TryFrom<Constraint>" not in decision["target_signature"] or decision["error_type"] != "Constraint":
            errors.append(f"{symbol}: dynamic constraint shape conversion must be non-lossy")
    for symbol in ("isl_basic_set_min_lp_val", "isl_basic_set_max_lp_val"):
        decision = DECISIONS[symbol]
        if (decision["component"], decision["phase"]) != ("feasibility-normalization", "4"):
            errors.append(f"{symbol}: rational LP must remain in the phase-4 kernel")
        if "-> Val" not in decision["target_signature"] or "NaN/infinity" not in decision["error_type"]:
            errors.append(f"{symbol}: empty/unbounded LP answers must remain Val values")
    for row in low_rows:
        if row["c_family"] != "vertices":
            continue
        decision = DECISIONS[row["c_symbol"]]
        if decision["status"] == "SUPPORTED" and (
            decision["feature"], decision["component"], decision["phase"]
        ) != ("default", "polynomial", "6"):
            errors.append(f"{row['c_symbol']}: vertex enumeration must be default phase-6 low-level API")
    vertex_expr = DECISIONS["isl_vertex_get_expr"]["target_signature"]
    if "MultiAff<Anonymous, S>" not in vertex_expr:
        errors.append("isl_vertex_get_expr: vertex expression must map parameters to original set tuple S")
    completion = DECISIONS["isl_mat_unimodular_complete"]["target_signature"]
    if "rows: usize" not in completion or "row: usize" in completion:
        errors.append("isl_mat_unimodular_complete: argument is a preserved row count, not a row index")
    for symbol in ("isl_vertex_get_domain", "isl_cell_get_domain"):
        if "BasicSet<Anonymous>" not in DECISIONS[symbol]["target_signature"]:
            errors.append(f"{symbol}: activity domain must remain purely parametric")
    for row in low_rows:
        if row["c_symbol"] in DECISIONS:
            continue
        if row["status"] != "UNCLASSIFIED":
            errors.append(f"{row['c_symbol']}: classified outside review_low_api.py")
    return errors


def compare_rows(rows: list[dict[str, str]]) -> list[str]:
    errors: list[str] = []
    for line_number, row in enumerate(rows, start=2):
        expected = DECISIONS.get(row["c_symbol"])
        if expected is None:
            continue
        for field in DECISION_FIELDS:
            if row[field] != expected[field]:
                errors.append(
                    f"{API_PATH}:{line_number}: {row['c_symbol']} field {field} differs: "
                    f"expected {expected[field]!r}, found {row[field]!r}"
                )
    return errors


def write_rows(columns: list[str], rows: list[dict[str, str]]) -> None:
    destination = API_PATH.with_suffix(".tsv.tmp")
    with destination.open("w", encoding="utf-8", newline="") as output:
        writer = csv.DictWriter(output, fieldnames=columns, delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    destination.replace(API_PATH)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="write reviewed API-low decisions")
    args = parser.parse_args()
    columns = load_columns()
    rows = read_rows(columns)
    errors = validate_policy(rows)
    if errors:
        for error in errors:
            print(error, file=sys.stderr)
        return 1
    if args.write:
        for row in rows:
            decision = DECISIONS.get(row["c_symbol"])
            if decision is not None:
                row.update(decision)
        write_rows(columns, rows)
    errors = compare_rows(rows)
    if errors:
        for error in errors:
            print(error, file=sys.stderr)
        return 1
    counts = Counter(decision["status"] for decision in DECISIONS.values())
    verb = "wrote" if args.write else "verified"
    print(
        f"{verb} {len(DECISIONS)} API-low decisions "
        f"(SUPPORTED={counts['SUPPORTED']}, EXCLUDED={counts['EXCLUDED']}, remaining=0)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
