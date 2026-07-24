#!/usr/bin/env python3
"""Populate and review dependency-ordered Gate-A API-core decisions."""

from __future__ import annotations

import argparse
import csv
import json
import sys
from collections import Counter
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent
API_PATH = ROOT / "api.tsv"
SCHEMA_PATH = ROOT / "schema.json"
MIGRATION_PATH = ROOT.parent / "rust-port-migration-phases.json"
LANE = "API-core"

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
    oracle_id: str,
    rationale: str,
    weakening: str = "none",
    fallibility: str = "infallible",
    error_type: str = "Never",
    parameter_alignment: str = "not applicable",
    callback_behavior: str = "none",
    user_error_behavior: str = "not applicable",
    feature: str = "default",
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
        raise RuntimeError(f"duplicate core decision for {symbol}")
    DECISIONS[symbol] = decision


def point(
    symbol: str,
    item: str,
    signature: str,
    *,
    receiver: str,
    ownership: str,
    tuple_equation: str,
    rationale: str,
    fallibility: str = "infallible",
    error_type: str = "Never",
) -> None:
    add(
        symbol,
        supported(
            "Point<S = Dyn>",
            item,
            signature,
            receiver=receiver,
            ownership=ownership,
            tuple_equation=tuple_equation,
            fallibility=fallibility,
            error_type=error_type,
            component="core-representations",
            phase="2",
            oracle_id="core.point",
            rationale=rationale,
        ),
    )


point(
    "isl_point_zero",
    "zero",
    "pub fn zero(space: SetSpace<S>) -> Point<S>",
    receiver="associated",
    ownership="consumes the space witness; returns an owned Point",
    tuple_equation="SetSpace<S> -> Point<S>",
    rationale="A checked set-space witness prevents constructing a point over a map space and preserves S.",
)
point(
    "isl_point_get_ctx",
    "ctx",
    "pub fn ctx(&self) -> &Context",
    receiver="&self",
    ownership="borrows Point and its retained Context",
    tuple_equation="S -> Context",
    rationale="Borrow the Context retained by the point's stored space.",
)
point(
    "isl_point_get_space",
    "space",
    "pub fn space(&self) -> &SetSpace<S>",
    receiver="&self",
    ownership="borrows Point and its stable stored SetSpace",
    tuple_equation="Point<S> -> &SetSpace<S>",
    rationale="Point always stores its checked set space, so the representation can promise a stable borrow.",
)
point(
    "isl_point_get_coordinate_val",
    "coordinate",
    "pub fn coordinate(&self, dim: SetDim, pos: usize) -> Val",
    receiver="&self",
    ownership="borrows Point; returns an owned exact Val",
    tuple_equation="S -> Val",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="SetDim admits only parameter/set coordinates; bounds are a caller contract.",
)
point(
    "isl_point_set_coordinate_val",
    "set_coordinate",
    "pub fn set_coordinate(self, dim: SetDim, pos: usize, value: impl IntoVal) -> Point<S>",
    receiver="self",
    ownership="consumes Point and the converted value; returns an owned Point",
    tuple_equation="S -> S",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="IntoVal removes scalar representation overloads; context, rational-value, and bounds checks are contracts.",
)
point(
    "isl_point_get_multi_val",
    "coordinates",
    "pub fn coordinates(&self) -> MultiVal<S>",
    receiver="&self",
    ownership="borrows Point; returns an owned MultiVal",
    tuple_equation="Point<S> -> MultiVal<S>",
    rationale="Return the set coordinates as one typed result-tuple value; parameters remain in its space.",
)
point(
    "isl_point_to_str",
    "Display::fmt",
    "impl<S: TupleSpec> Display for Point<S>",
    receiver="trait impl",
    ownership="formatting borrows Point",
    tuple_equation="preserves S",
    rationale="Canonical ISL point text uses Display.",
)
point(
    "isl_point_dump",
    "dump",
    "pub fn dump(&self)",
    receiver="&self",
    ownership="borrows Point",
    tuple_equation="preserves S",
    rationale="Writes the exact isl_point_dump representation and trailing newline to standard error.",
)

for symbol, rationale in {
    "isl_point_copy": "Clone is the O(1) COW handle operation.",
    "isl_point_free": "Drop replaces manual release.",
    "isl_point_void": "Public Point has no invalid sentinel; empty sampling results are Option<Point<S>>.",
    "isl_point_is_void": "Public Point has no invalid sentinel; semantic absence is tested at the Option boundary.",
    "isl_point_add_ui": "The raw homogeneous-numerator convenience is replaced by coordinate plus set_coordinate with exact IntoVal arithmetic.",
    "isl_point_sub_ui": "The raw homogeneous-numerator convenience is replaced by coordinate plus set_coordinate with exact IntoVal arithmetic.",
    "isl_printer_print_point": "The generic Printer/format trait owns explicit printing; per-type entry points are redundant.",
}.items():
    add(symbol, excluded(rationale))


def stride_info(
    symbol: str,
    item: str,
    signature: str,
    *,
    ownership: str,
    tuple_equation: str,
    rationale: str,
) -> None:
    add(
        symbol,
        supported(
            "StrideInfo<S = Dyn>",
            item,
            signature,
            receiver="&self",
            ownership=ownership,
            tuple_equation=tuple_equation,
            component="presburger-completion",
            phase="5",
            oracle_id="presburger.stride",
            rationale=rationale,
        ),
    )


stride_info(
    "isl_stride_info_get_ctx",
    "ctx",
    "pub fn ctx(&self) -> &Context",
    ownership="borrows StrideInfo and its retained Context",
    tuple_equation="S -> Context",
    rationale="Borrow the Context shared by the stored stride and affine offset.",
)
stride_info(
    "isl_stride_info_get_stride",
    "stride",
    "pub fn stride(&self) -> &Val",
    ownership="borrows the stable stored stride",
    tuple_equation="S -> Val",
    rationale="StrideInfo is immutable and stores the exact stride as a first-class Val, so a stable borrow is available.",
)
stride_info(
    "isl_stride_info_get_offset",
    "offset",
    "pub fn offset(&self) -> &Aff<S>",
    ownership="borrows the stable stored affine offset",
    tuple_equation="StrideInfo<S> -> &Aff<S>",
    rationale="The affine offset's domain is the stable tuple contract carried by StrideInfo<S>.",
)

for symbol, rationale in {
    "isl_stride_info_copy": "Clone is the O(1) Rust handle operation.",
    "isl_stride_info_free": "Drop replaces manual release.",
}.items():
    add(symbol, excluded(rationale))


def fixed_box(
    symbol: str,
    item: str,
    signature: str,
    *,
    receiver: str,
    ownership: str,
    tuple_equation: str,
    rationale: str,
    fallibility: str = "infallible",
    error_type: str = "Never",
) -> None:
    add(
        symbol,
        supported(
            "FixedBox<D = Dyn, R = Dyn>",
            item,
            signature,
            receiver=receiver,
            ownership=ownership,
            tuple_equation=tuple_equation,
            fallibility=fallibility,
            error_type=error_type,
            component="presburger-completion",
            phase="5",
            oracle_id="presburger.fixed_box",
            rationale=rationale,
        ),
    )


fixed_box(
    "isl_fixed_box_get_ctx",
    "ctx",
    "pub fn ctx(&self) -> &Context",
    receiver="&self",
    ownership="borrows FixedBox and its retained Context",
    tuple_equation="(D, R) -> Context",
    rationale="Borrow the Context shared by the stored affine offset and size.",
)
fixed_box(
    "isl_fixed_box_get_space",
    "space",
    "pub fn space(&self) -> &Space",
    receiver="&self",
    ownership="borrows the stable full space stored by the affine offset",
    tuple_equation="(D, R) -> dynamic full Space",
    rationale="Parsed boxes may retain set- or map-shaped offset spaces, so full-space reflection remains dynamic even though D and R constrain typed operations.",
)
fixed_box(
    "isl_fixed_box_is_valid",
    "is_valid",
    "pub fn is_valid(&self) -> bool",
    receiver="&self",
    ownership="borrows FixedBox",
    tuple_equation="(D, R) -> bool",
    rationale="Parsed FixedBox values can encode C's invalid NaN-offset state; set/map hull methods convert that state to Option at their boundary.",
)
fixed_box(
    "isl_fixed_box_get_offset",
    "offset",
    "pub fn offset(&self) -> &MultiAff<D, R>",
    receiver="&self",
    ownership="borrows the stable stored affine offset",
    tuple_equation="FixedBox<D, R> -> &MultiAff<D, R>",
    rationale="The box offset maps its input/domain tuple D to the boxed result tuple R.",
)
fixed_box(
    "isl_fixed_box_get_size",
    "size",
    "pub fn size(&self) -> &MultiVal<R>",
    receiver="&self",
    ownership="borrows the stable stored size",
    tuple_equation="FixedBox<D, R> -> &MultiVal<R>",
    rationale="Box extents live only in the result tuple R and do not carry the offset domain D.",
)
fixed_box(
    "isl_fixed_box_plain_is_equal",
    "plain_is_equal",
    "pub fn plain_is_equal(&self, other: &FixedBox<D, R>) -> bool",
    receiver="&self",
    ownership="borrows both boxes",
    tuple_equation="(D, R) x (D, R) -> bool",
    rationale="Keep obvious structural equality named; it must not become implicit semantic PartialEq.",
)
fixed_box(
    "isl_fixed_box_read_from_str",
    "Parse::parse",
    "impl Parse for FixedBox<Dyn, Dyn>; pub fn parse(ctx: &Context, text: &str) -> Result<FixedBox<Dyn, Dyn>, ParseError>",
    receiver="associated(&Context)",
    ownership="borrows Context; returns an owned dynamic FixedBox",
    tuple_equation="runtime text -> FixedBox<Dyn, Dyn>",
    fallibility="recoverable parsing",
    error_type="ParseError",
    rationale="Runtime YAML parsing preserves valid and invalid C box states; callers explicitly refine dynamic tuple descriptors.",
)
fixed_box(
    "isl_fixed_box_to_str",
    "Display::fmt",
    "impl<D: TupleSpec, R: TupleSpec> Display for FixedBox<D, R>",
    receiver="trait impl",
    ownership="formatting borrows FixedBox",
    tuple_equation="preserves (D, R)",
    rationale="Canonical ISL fixed-box YAML uses Display.",
)
fixed_box(
    "isl_fixed_box_dump",
    "Debug::fmt",
    "impl<D: TupleSpec, R: TupleSpec> Debug for FixedBox<D, R>",
    receiver="trait impl",
    ownership="formatting borrows FixedBox",
    tuple_equation="preserves (D, R)",
    rationale="Typed diagnostic formatting replaces the stderr dump function.",
)

for symbol, rationale in {
    "isl_fixed_box_copy": "Clone is the O(1) Rust handle operation.",
    "isl_fixed_box_free": "Drop replaces manual release.",
    "isl_printer_print_fixed_box": "The generic Printer/format trait owns explicit printing; per-type entry points are redundant.",
}.items():
    add(symbol, excluded(rationale))


def ilp(
    symbol: str,
    target_type: str,
    item: str,
    signature: str,
    *,
    receiver: str,
    ownership: str,
    tuple_equation: str,
    rationale: str,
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
            fallibility="value-domain NaN/infinity; contract panic for invalid contexts/spaces",
            error_type="panic(contract); NaN/infinity remain Val states",
            component="presburger-completion",
            phase="5",
            oracle_id="presburger.ilp",
            rationale=rationale,
        ),
    )


for symbol, target_type, item, signature, equation in (
    (
        "isl_basic_set_max_val",
        "BasicSet<S = Dyn>",
        "max_value",
        "pub fn max_value(&self, objective: &Aff<S>) -> Val",
        "BasicSet<S> x Aff<S> -> Val",
    ),
    (
        "isl_set_min_val",
        "Set<S = Dyn>",
        "min_value",
        "pub fn min_value(&self, objective: &Aff<S>) -> Val",
        "Set<S> x Aff<S> -> Val",
    ),
    (
        "isl_set_max_val",
        "Set<S = Dyn>",
        "max_value",
        "pub fn max_value(&self, objective: &Aff<S>) -> Val",
        "Set<S> x Aff<S> -> Val",
    ),
    (
        "isl_union_set_min_multi_union_pw_aff",
        "UnionSet<S = Dyn>",
        "min_values",
        "pub fn min_values<R>(&self, objective: &MultiUnionPwAff<S, R>) -> MultiVal<R>",
        "UnionSet<S> x MultiUnionPwAff<S, R> -> MultiVal<R>",
    ),
):
    ilp(
        symbol,
        target_type,
        item,
        signature,
        receiver="&self",
        ownership="borrows the feasible set and objective; returns an owned exact value",
        tuple_equation=equation,
        rationale="Eager ILP observes any active Context scope; empty and unbounded optima remain NaN/infinity values rather than errors.",
    )


for symbol, target_type, item, signature, equation in (
    (
        "isl_pw_aff_min_val",
        "PwAff<S = Dyn>",
        "min_value",
        "pub fn min_value(self) -> Val",
        "PwAff<S> -> Val",
    ),
    (
        "isl_pw_aff_max_val",
        "PwAff<S = Dyn>",
        "max_value",
        "pub fn max_value(self) -> Val",
        "PwAff<S> -> Val",
    ),
    (
        "isl_pw_multi_aff_min_multi_val",
        "PwMultiAff<D = Dyn, R = Dyn>",
        "min_values",
        "pub fn min_values(self) -> MultiVal<R>",
        "PwMultiAff<D, R> -> MultiVal<R>",
    ),
    (
        "isl_pw_multi_aff_max_multi_val",
        "PwMultiAff<D = Dyn, R = Dyn>",
        "max_values",
        "pub fn max_values(self) -> MultiVal<R>",
        "PwMultiAff<D, R> -> MultiVal<R>",
    ),
    (
        "isl_multi_pw_aff_min_multi_val",
        "MultiPwAff<D = Dyn, R = Dyn>",
        "min_values",
        "pub fn min_values(self) -> MultiVal<R>",
        "MultiPwAff<D, R> -> MultiVal<R>",
    ),
    (
        "isl_multi_pw_aff_max_multi_val",
        "MultiPwAff<D = Dyn, R = Dyn>",
        "max_values",
        "pub fn max_values(self) -> MultiVal<R>",
        "MultiPwAff<D, R> -> MultiVal<R>",
    ),
    (
        "isl_union_pw_aff_min_val",
        "UnionPwAff<S = Dyn>",
        "min_value",
        "pub fn min_value(self) -> Val",
        "UnionPwAff<S> -> Val",
    ),
    (
        "isl_union_pw_aff_max_val",
        "UnionPwAff<S = Dyn>",
        "max_value",
        "pub fn max_value(self) -> Val",
        "UnionPwAff<S> -> Val",
    ),
    (
        "isl_multi_union_pw_aff_min_multi_val",
        "MultiUnionPwAff<D = Dyn, R = Dyn>",
        "min_values",
        "pub fn min_values(self) -> MultiVal<R>",
        "MultiUnionPwAff<D, R> -> MultiVal<R>",
    ),
    (
        "isl_multi_union_pw_aff_max_multi_val",
        "MultiUnionPwAff<D = Dyn, R = Dyn>",
        "max_values",
        "pub fn max_values(self) -> MultiVal<R>",
        "MultiUnionPwAff<D, R> -> MultiVal<R>",
    ),
):
    ilp(
        symbol,
        target_type,
        item,
        signature,
        receiver="self",
        ownership="consumes the expression; returns an owned exact value",
        tuple_equation=equation,
        rationale="Optimize over the expression's definition domain; empty and unbounded answers remain NaN/infinity values.",
    )


for symbol, target_type, item, signature, equation in (
    (
        "isl_basic_set_dim_max_val",
        "BasicSet<S = Dyn>",
        "dim_max_value",
        "pub fn dim_max_value(self, pos: usize) -> Val",
        "BasicSet<S> -> Val",
    ),
    (
        "isl_set_dim_min_val",
        "Set<S = Dyn>",
        "dim_min_value",
        "pub fn dim_min_value(self, pos: usize) -> Val",
        "Set<S> -> Val",
    ),
    (
        "isl_set_dim_max_val",
        "Set<S = Dyn>",
        "dim_max_value",
        "pub fn dim_max_value(self, pos: usize) -> Val",
        "Set<S> -> Val",
    ),
):
    ilp(
        symbol,
        target_type,
        item,
        signature,
        receiver="self",
        ownership="consumes the set; returns an owned exact value",
        tuple_equation=equation,
        rationale="The C operation always selects a set dimension, so a position-only method avoids a redundant selector; bounds are a contract.",
    )


for symbol in (
    "isl_id_to_pw_aff_alloc",
    "isl_id_to_pw_aff_copy",
    "isl_id_to_pw_aff_drop",
    "isl_id_to_pw_aff_dump",
    "isl_id_to_pw_aff_every",
    "isl_id_to_pw_aff_foreach",
    "isl_id_to_pw_aff_free",
    "isl_id_to_pw_aff_get",
    "isl_id_to_pw_aff_get_ctx",
    "isl_id_to_pw_aff_has",
    "isl_id_to_pw_aff_plain_is_equal",
    "isl_id_to_pw_aff_read_from_str",
    "isl_id_to_pw_aff_set",
    "isl_id_to_pw_aff_to_str",
    "isl_id_to_pw_aff_try_get",
):
    add(
        symbol,
        excluded(
            "Public isl hmap wrappers are replaced by inert HashMap<Id, PwAff<S>> values; context compatibility is checked only when an isl operation consumes the dictionary."
        ),
    )


for symbol in (
    "isl_map_to_basic_set_alloc",
    "isl_map_to_basic_set_copy",
    "isl_map_to_basic_set_drop",
    "isl_map_to_basic_set_dump",
    "isl_map_to_basic_set_every",
    "isl_map_to_basic_set_foreach",
    "isl_map_to_basic_set_free",
    "isl_map_to_basic_set_get",
    "isl_map_to_basic_set_get_ctx",
    "isl_map_to_basic_set_has",
    "isl_map_to_basic_set_plain_is_equal",
    "isl_map_to_basic_set_read_from_str",
    "isl_map_to_basic_set_set",
    "isl_map_to_basic_set_to_str",
    "isl_map_to_basic_set_try_get",
):
    add(
        symbol,
        excluded(
            "This generated hmap is scheduler-internal cache plumbing, not a semantic public collection; the Rust scheduler owns its private memo-key representation."
        ),
    )


AFF_LIST_SPECS = {
    "aff": ("aff", True),
    "pw_aff": ("pw_aff", True),
    "pw_multi_aff": ("pw_multi_aff", True),
    "union_pw_aff": ("union_pw_aff", True),
    "union_pw_multi_aff": ("union_pw_multi_aff", False),
}
LIST_CONTAINER_SUFFIXES = (
    "add",
    "alloc",
    "clear",
    "concat",
    "copy",
    "drop",
    "dump",
    "every",
    "foreach",
    "foreach_scc",
    "free",
    "get_at",
    "get_ctx",
    "insert",
    "map",
    "read_from_str",
    "reverse",
    "set_at",
    "size",
    "sort",
    "swap",
    "to_str",
)
for list_stem, (element_stem, has_parser) in AFF_LIST_SPECS.items():
    suffixes = LIST_CONTAINER_SUFFIXES
    if not has_parser:
        suffixes = tuple(suffix for suffix in suffixes if suffix != "read_from_str")
    symbols = [f"isl_{list_stem}_list_{suffix}" for suffix in suffixes]
    symbols.extend(
        (
            f"isl_{list_stem}_list_from_{element_stem}",
            f"isl_{list_stem}_list_get_{element_stem}",
            f"isl_{list_stem}_list_n_{element_stem}",
            f"isl_{list_stem}_list_set_{element_stem}",
        )
    )
    for symbol in symbols:
        add(
            symbol,
            excluded(
                "Public isl list wrappers are replaced by Vec/slices/iterators; callback traversal uses iterator combinators and foreach_scc uses the generic try_sccs_by helper."
            ),
        )


def pw_aff_list_algorithm(
    symbol: str,
    item: str,
    signature: str,
    *,
    tuple_equation: str,
    ownership: str,
    rationale: str,
) -> None:
    solver_reduction = symbol in {"isl_pw_aff_list_min", "isl_pw_aff_list_max"}
    add(
        symbol,
        supported(
            "PwAff<S = Dyn>",
            item,
            signature,
            receiver="associated",
            ownership=ownership,
            tuple_equation=tuple_equation,
            fallibility=(
                "contract panic for invalid contexts/spaces or unnamed parameter alignment; cancellation/quota unwind"
                if solver_reduction
                else "contract panic for empty comparison slices or invalid contexts/spaces"
            ),
            error_type="panic(contract); cancellation/quota unwind" if solver_reduction else "panic(contract)",
            parameter_alignment="implicit named-parameter alignment across every input expression",
            component="feasibility-normalization" if solver_reduction else "composite-lattice",
            phase="4" if solver_reduction else "3",
            oracle_id="core.pw_aff.list",
            rationale=rationale,
        ),
    )


for symbol, item, signature in (
    (
        "isl_pw_aff_list_eq_set",
        "where_all_equal",
        "pub fn where_all_equal(left: &[PwAff<S>], right: &[PwAff<S>]) -> Set<S>",
    ),
    (
        "isl_pw_aff_list_ne_set",
        "where_all_not_equal",
        "pub fn where_all_not_equal(left: &[PwAff<S>], right: &[PwAff<S>]) -> Set<S>",
    ),
    (
        "isl_pw_aff_list_le_set",
        "where_all_less_equal",
        "pub fn where_all_less_equal(left: &[PwAff<S>], right: &[PwAff<S>]) -> Set<S>",
    ),
    (
        "isl_pw_aff_list_lt_set",
        "where_all_less",
        "pub fn where_all_less(left: &[PwAff<S>], right: &[PwAff<S>]) -> Set<S>",
    ),
    (
        "isl_pw_aff_list_ge_set",
        "where_all_greater_equal",
        "pub fn where_all_greater_equal(left: &[PwAff<S>], right: &[PwAff<S>]) -> Set<S>",
    ),
    (
        "isl_pw_aff_list_gt_set",
        "where_all_greater",
        "pub fn where_all_greater(left: &[PwAff<S>], right: &[PwAff<S>]) -> Set<S>",
    ),
):
    pw_aff_list_algorithm(
        symbol,
        item,
        signature,
        tuple_equation="[PwAff<S>] x [PwAff<S>] -> Set<S>",
        ownership="borrows both non-empty slices; returns an owned Set",
        rationale="Preserve the all-pairs pointwise relation over the shared domain without retaining a public list handle.",
    )


for symbol, item in (
    ("isl_pw_aff_list_min", "pointwise_min"),
    ("isl_pw_aff_list_max", "pointwise_max"),
):
    pw_aff_list_algorithm(
        symbol,
        item,
        f"pub fn {item}(values: impl IntoIterator<Item = PwAff<S>>) -> Option<PwAff<S>>",
        tuple_equation="PwAff<S> elements -> Option<PwAff<S>>",
        ownership="consumes input expressions; returns an owned reduction result",
        rationale="The non-empty C reduction becomes Option for an empty Rust iterator while preserving pointwise min/max over the intersection domain.",
    )


CORE_LIST_SPECS = {
    "basic_map": ("basic_map", False),
    "basic_set": ("basic_set", False),
    "map": ("map", True),
    "set": ("set", True),
    "union_map": ("union_map", False),
    "union_set": ("union_set", True),
}
for list_stem, (element_stem, has_parser) in CORE_LIST_SPECS.items():
    suffixes = LIST_CONTAINER_SUFFIXES
    if not has_parser:
        suffixes = tuple(suffix for suffix in suffixes if suffix != "read_from_str")
    symbols = [f"isl_{list_stem}_list_{suffix}" for suffix in suffixes]
    symbols.extend(
        (
            f"isl_{list_stem}_list_from_{element_stem}",
            f"isl_{list_stem}_list_get_{element_stem}",
            f"isl_{list_stem}_list_n_{element_stem}",
            f"isl_{list_stem}_list_set_{element_stem}",
        )
    )
    for symbol in symbols:
        add(
            symbol,
            excluded(
                "Public isl list wrappers are replaced by Vec/slices/iterators; callback traversal uses iterator combinators and foreach_scc uses the generic try_sccs_by helper."
            ),
        )

add(
    "isl_basic_set_list_coefficients",
    excluded(
        "This list-specific map is ordinary values.into_iter().map(BasicSet::coefficients).collect(); no public list wrapper or duplicate algorithm is retained."
    ),
)


def core_list_reduction(
    symbol: str,
    target_type: str,
    item: str,
    signature: str,
    *,
    tuple_equation: str,
    rationale: str,
) -> None:
    basic_intersection = symbol in {
        "isl_basic_map_list_intersect",
        "isl_basic_set_list_intersect",
    }
    add(
        symbol,
        supported(
            target_type,
            item,
            signature,
            receiver="associated",
            ownership="consumes iterator elements; returns an owned reduction result",
            tuple_equation=tuple_equation,
            fallibility=(
                "contract panic for incompatible contexts, spaces, or parameter order; cancellation/quota unwind"
                if basic_intersection
                else "contract panic for invalid contexts/spaces"
            ),
            error_type="panic(contract); cancellation/quota unwind" if basic_intersection else "panic(contract)",
            parameter_alignment=(
                "none; equal parameter order and spaces required across input elements"
                if basic_intersection
                else "implicit named-parameter alignment across input elements"
            ),
            component="feasibility-normalization" if basic_intersection else "composite-lattice",
            phase="4" if basic_intersection else "3",
            oracle_id="core.collection_reduction",
            rationale=rationale,
        ),
    )


core_list_reduction(
    "isl_basic_map_list_intersect",
    "BasicMap<D = Dyn, R = Dyn>",
    "intersect_all",
    "pub fn intersect_all(values: impl IntoIterator<Item = BasicMap<D, R>>) -> Option<BasicMap<D, R>>",
    tuple_equation="BasicMap<D, R> elements -> Option<BasicMap<D, R>>",
    rationale="The C reduction requires a non-empty list; Option records an empty iterator without retaining a context-only list allocation.",
)
core_list_reduction(
    "isl_basic_set_list_intersect",
    "BasicSet<S = Dyn>",
    "intersect_all",
    "pub fn intersect_all(values: impl IntoIterator<Item = BasicSet<S>>) -> Option<BasicSet<S>>",
    tuple_equation="BasicSet<S> elements -> Option<BasicSet<S>>",
    rationale="The C reduction requires a non-empty list; Option records an empty iterator without retaining a context-only list allocation.",
)
core_list_reduction(
    "isl_set_list_union",
    "Set<S = Dyn>",
    "union_all",
    "pub fn union_all(values: impl IntoIterator<Item = Set<S>>) -> Option<Set<S>>",
    tuple_equation="Set<S> elements -> Option<Set<S>>",
    rationale="The homogeneous C reduction requires a non-empty list; Option makes that precondition explicit for an iterator.",
)
add(
    "isl_union_set_list_union",
    supported(
        "UnionSet<S = Dyn>",
        "union_all",
        "pub fn union_all(params: Space, values: impl IntoIterator<Item = UnionSet<S>>) -> UnionSet<S>",
        receiver="associated",
        ownership="consumes the parameter-space witness and iterator elements; returns an owned UnionSet",
        tuple_equation="parameter Space x UnionSet<S> elements -> UnionSet<S>",
        fallibility="contract panic for invalid contexts or unnamed alignment parameters",
        error_type="panic(contract)",
        parameter_alignment="implicit named-parameter alignment against the explicit empty-result witness",
        component="composite-lattice",
        phase="3",
        oracle_id="core.collection_reduction",
        rationale="An explicit parameter-space witness preserves the result context and parameters for an empty iterator, which Vec alone cannot recover.",
    ),
)


CORE_PRINTER_SYMBOLS = (
    "isl_printer_print_aff",
    "isl_printer_print_aff_list",
    "isl_printer_print_basic_map",
    "isl_printer_print_basic_map_list",
    "isl_printer_print_basic_set",
    "isl_printer_print_basic_set_list",
    "isl_printer_print_map",
    "isl_printer_print_map_list",
    "isl_printer_print_multi_aff",
    "isl_printer_print_multi_pw_aff",
    "isl_printer_print_multi_union_pw_aff",
    "isl_printer_print_pw_aff",
    "isl_printer_print_pw_aff_list",
    "isl_printer_print_pw_multi_aff",
    "isl_printer_print_pw_multi_aff_list",
    "isl_printer_print_set",
    "isl_printer_print_set_list",
    "isl_printer_print_union_map",
    "isl_printer_print_union_map_list",
    "isl_printer_print_union_pw_aff",
    "isl_printer_print_union_pw_aff_list",
    "isl_printer_print_union_pw_multi_aff",
    "isl_printer_print_union_pw_multi_aff_list",
    "isl_printer_print_union_set",
    "isl_printer_print_union_set_list",
)
for symbol in CORE_PRINTER_SYMBOLS:
    add(
        symbol,
        excluded(
            "The generic Printer/format trait owns explicit printing and each concrete type owns Display; per-type C printer entry points are redundant."
        ),
    )


CORE_HANDLE_STEMS = (
    "aff",
    "basic_map",
    "basic_set",
    "map",
    "multi_aff",
    "multi_pw_aff",
    "multi_union_pw_aff",
    "pw_aff",
    "pw_multi_aff",
    "set",
    "union_map",
    "union_pw_aff",
    "union_pw_multi_aff",
    "union_set",
)
CORE_LIFECYCLE_SYMBOLS = tuple(
    f"isl_{stem}_{suffix}"
    for stem in CORE_HANDLE_STEMS
    for suffix in ("copy", "free")
)
for symbol in CORE_LIFECYCLE_SYMBOLS:
    operation = "Clone" if symbol.endswith("_copy") else "Drop"
    add(
        symbol,
        excluded(
            f"{operation} replaces the manual C lifecycle entry point and preserves the final O(1) opaque-handle contract."
        ),
    )


CORE_TEXT_TYPES = {
    "aff": ("Aff<S = Dyn>", "Aff<Dyn>", "<S: TupleSpec>", "Aff<S>", "S"),
    "basic_map": (
        "BasicMap<D = Dyn, R = Dyn>",
        "BasicMap<Dyn, Dyn>",
        "<D: TupleSpec, R: TupleSpec>",
        "BasicMap<D, R>",
        "(D, R)",
    ),
    "basic_set": (
        "BasicSet<S = Dyn>",
        "BasicSet<Dyn>",
        "<S: TupleSpec>",
        "BasicSet<S>",
        "S",
    ),
    "map": (
        "Map<D = Dyn, R = Dyn>",
        "Map<Dyn, Dyn>",
        "<D: TupleSpec, R: TupleSpec>",
        "Map<D, R>",
        "(D, R)",
    ),
    "multi_aff": (
        "MultiAff<D = Dyn, R = Dyn>",
        "MultiAff<Dyn, Dyn>",
        "<D: TupleSpec, R: TupleSpec>",
        "MultiAff<D, R>",
        "(D, R)",
    ),
    "multi_pw_aff": (
        "MultiPwAff<D = Dyn, R = Dyn>",
        "MultiPwAff<Dyn, Dyn>",
        "<D: TupleSpec, R: TupleSpec>",
        "MultiPwAff<D, R>",
        "(D, R)",
    ),
    "multi_union_pw_aff": (
        "MultiUnionPwAff<D = Dyn, R = Dyn>",
        "MultiUnionPwAff<Dyn, Dyn>",
        "<D: TupleSpec, R: TupleSpec>",
        "MultiUnionPwAff<D, R>",
        "(D, R)",
    ),
    "pw_aff": ("PwAff<S = Dyn>", "PwAff<Dyn>", "<S: TupleSpec>", "PwAff<S>", "S"),
    "pw_multi_aff": (
        "PwMultiAff<D = Dyn, R = Dyn>",
        "PwMultiAff<Dyn, Dyn>",
        "<D: TupleSpec, R: TupleSpec>",
        "PwMultiAff<D, R>",
        "(D, R)",
    ),
    "set": ("Set<S = Dyn>", "Set<Dyn>", "<S: TupleSpec>", "Set<S>", "S"),
    "union_map": (
        "UnionMap<D = Dyn, R = Dyn>",
        "UnionMap<Dyn, Dyn>",
        "<D: TupleSpec, R: TupleSpec>",
        "UnionMap<D, R>",
        "(D, R)",
    ),
    "union_pw_aff": (
        "UnionPwAff<S = Dyn>",
        "UnionPwAff<Dyn>",
        "<S: TupleSpec>",
        "UnionPwAff<S>",
        "S",
    ),
    "union_pw_multi_aff": (
        "UnionPwMultiAff<D = Dyn, R = Dyn>",
        "UnionPwMultiAff<Dyn, Dyn>",
        "<D: TupleSpec, R: TupleSpec>",
        "UnionPwMultiAff<D, R>",
        "(D, R)",
    ),
    "union_set": (
        "UnionSet<S = Dyn>",
        "UnionSet<Dyn>",
        "<S: TupleSpec>",
        "UnionSet<S>",
        "S",
    ),
}
CORE_TEXT_SYMBOLS: list[str] = []
for stem, (target_type, dynamic_type, generics, typed_type, tuple_desc) in CORE_TEXT_TYPES.items():
    parse_symbol = f"isl_{stem}_read_from_str"
    display_symbol = f"isl_{stem}_to_str"
    debug_symbol = f"isl_{stem}_dump"
    CORE_TEXT_SYMBOLS.extend((parse_symbol, display_symbol, debug_symbol))
    component = (
        "core-representations"
        if stem in {"aff", "basic_map", "basic_set", "map", "set"}
        else "composite-lattice"
    )
    phase = "2" if component == "core-representations" else "3"
    add(
        parse_symbol,
        supported(
            target_type,
            "Parse::parse",
            f"impl Parse for {dynamic_type}; pub fn parse(ctx: &Context, text: &str) -> Result<{dynamic_type}, ParseError>",
            receiver="associated(&Context)",
            ownership="borrows Context; returns an owned dynamically typed value",
            tuple_equation=f"runtime text -> dynamic {tuple_desc}",
            fallibility="recoverable parsing",
            error_type="ParseError",
            component=component,
            phase=phase,
            oracle_id="core.text",
            rationale="V1 exposes runtime parsing only; typed callers explicitly refine the dynamic result.",
        ),
    )
    add(
        display_symbol,
        supported(
            target_type,
            "Display::fmt",
            f"impl{generics} Display for {typed_type}",
            receiver="trait impl",
            ownership="formatting borrows the value",
            tuple_equation=f"preserves {tuple_desc}",
            component=component,
            phase=phase,
            oracle_id="core.text",
            rationale="Canonical ISL text uses Display.",
        ),
    )
    add(
        debug_symbol,
        supported(
            target_type,
            (
                "dump"
                if stem in {"aff", "basic_map", "basic_set", "map", "set"}
                else "Debug::fmt"
            ),
            (
                "pub fn dump(&self)"
                if stem in {"aff", "basic_map", "basic_set", "map", "set"}
                else f"impl{generics} Debug for {typed_type}"
            ),
            receiver=(
                "&self"
                if stem in {"aff", "basic_map", "basic_set", "map", "set"}
                else "trait impl"
            ),
            ownership=(
                "borrows the value"
                if stem in {"aff", "basic_map", "basic_set", "map", "set"}
                else "formatting borrows the value"
            ),
            tuple_equation=f"preserves {tuple_desc}",
            component=component,
            phase=phase,
            oracle_id="core.text",
            rationale=(
                f"Writes the exact {debug_symbol} representation and trailing newline to standard error."
                if stem in {"aff", "basic_map", "basic_set", "map", "set"}
                else "Typed diagnostic formatting replaces the stderr dump function."
            ),
        ),
    )


CORE_SPACE_SIGNATURES = {
    "aff": ("space", "pub fn space(&self) -> MapSpace<S, Anonymous>", "S -> MapSpace<S, Anonymous>", "borrows the affine expression; returns an owned reconstructed relation space"),
    "basic_map": ("space", "pub fn space(&self) -> &MapSpace<D, R>", "(D, R) -> &MapSpace<D, R>", "borrows the stable stored map space"),
    "basic_set": ("space", "pub fn space(&self) -> &SetSpace<S>", "S -> &SetSpace<S>", "borrows the stable stored set space"),
    "map": ("space", "pub fn space(&self) -> &MapSpace<D, R>", "(D, R) -> &MapSpace<D, R>", "borrows the stable stored map space"),
    "multi_aff": ("space", "pub fn space(&self) -> &MapSpace<D, R>", "(D, R) -> &MapSpace<D, R>", "borrows the stable stored map space"),
    "multi_pw_aff": ("space", "pub fn space(&self) -> &MapSpace<D, R>", "(D, R) -> &MapSpace<D, R>", "borrows the stable stored map space"),
    "multi_union_pw_aff": ("space", "pub fn space(&self) -> &SetSpace<R>", "(D, R) -> &SetSpace<R>", "borrows the stable stored result space"),
    "pw_aff": ("space", "pub fn space(&self) -> &MapSpace<S, Anonymous>", "S -> &MapSpace<S, Anonymous>", "borrows the stable stored scalar-function space"),
    "pw_multi_aff": ("space", "pub fn space(&self) -> &MapSpace<D, R>", "(D, R) -> &MapSpace<D, R>", "borrows the stable stored map space"),
    "set": ("space", "pub fn space(&self) -> &SetSpace<S>", "S -> &SetSpace<S>", "borrows the stable stored set space"),
    "union_map": ("params", "pub fn params(&self) -> &Space", "(D, R) -> parameter Space", "borrows the stable stored parameter space"),
    "union_pw_aff": ("params", "pub fn params(&self) -> &Space", "S -> parameter Space", "borrows the stable stored parameter space"),
    "union_pw_multi_aff": ("params", "pub fn params(&self) -> &Space", "(D, R) -> parameter Space", "borrows the stable stored parameter space"),
    "union_set": ("params", "pub fn params(&self) -> &Space", "S -> parameter Space", "borrows the stable stored parameter space"),
}
CORE_INTROSPECTION_SYMBOLS: list[str] = []
for stem, (target_type, _, _, _, tuple_desc) in CORE_TEXT_TYPES.items():
    ctx_symbol = f"isl_{stem}_get_ctx"
    space_symbol = f"isl_{stem}_get_space"
    CORE_INTROSPECTION_SYMBOLS.extend((ctx_symbol, space_symbol))
    component = (
        "core-representations"
        if stem in {"aff", "basic_map", "basic_set", "map", "set"}
        else "composite-lattice"
    )
    phase = "2" if component == "core-representations" else "3"
    add(
        ctx_symbol,
        supported(
            target_type,
            "ctx",
            "pub fn ctx(&self) -> &Context",
            receiver="&self",
            ownership="borrows the value and its retained Context",
            tuple_equation=f"{tuple_desc} -> Context",
            component=component,
            phase=phase,
            oracle_id="core.introspection",
            rationale="Borrow the Context retained by the opaque handle.",
        ),
    )
    item, signature, equation, ownership = CORE_SPACE_SIGNATURES[stem]
    add(
        space_symbol,
        supported(
            target_type,
            item,
            signature,
            receiver="&self",
            ownership=ownership,
            tuple_equation=equation,
            component=component,
            phase=phase,
            oracle_id="core.introspection",
            rationale="Expose the strongest representation-stable typed space contract without inventing homogeneous member spaces for semantic unions.",
        ),
    )


def core_dimension(
    symbol: str,
    target_type: str,
    item: str,
    signature: str,
    *,
    tuple_equation: str,
    component: str,
    rationale: str,
) -> None:
    add(
        symbol,
        supported(
            target_type,
            item,
            signature,
            receiver="&self",
            ownership="borrows the value and returns an exact dimension count",
            tuple_equation=tuple_equation,
            fallibility="contract panic for an inapplicable selector",
            error_type="panic(contract)",
            component=component,
            phase="2" if component == "core-representations" else "3",
            oracle_id="core.dimension",
            rationale=rationale,
        ),
    )


CORE_DIMENSION_SPECS = (
    (
        "isl_aff_dim",
        "Aff<S = Dyn>",
        "dim; total_dim",
        "pub fn dim(&self, dim: AffCoeffDim) -> usize; pub fn total_dim(&self) -> usize",
        "S -> usize",
        "core-representations",
        "AffCoeffDim exposes parameter, input, and local-division coefficient counts; the scalar result arity is statically one and isl_dim_all becomes total_dim().",
    ),
    (
        "isl_basic_map_dim",
        "BasicMap<D = Dyn, R = Dyn>",
        "dim",
        "pub fn dim(&self, dim: BasicMapDim) -> usize",
        "(D, R) -> usize",
        "core-representations",
        "The low-level BasicMapDim selector includes local divisions but excludes constant/all count vocabulary.",
    ),
    (
        "isl_basic_map_total_dim",
        "BasicMap<D = Dyn, R = Dyn>",
        "total_dim",
        "pub fn total_dim(&self) -> usize",
        "(D, R) -> usize",
        "core-representations",
        "Keep the C total variable count, including local divisions, as dedicated count vocabulary.",
    ),
    (
        "isl_basic_set_dim",
        "BasicSet<S = Dyn>",
        "dim",
        "pub fn dim(&self, dim: BasicSetDim) -> usize",
        "S -> usize",
        "core-representations",
        "The low-level BasicSetDim selector includes local divisions but excludes constant/all count vocabulary.",
    ),
    (
        "isl_basic_set_total_dim",
        "BasicSet<S = Dyn>",
        "total_dim",
        "pub fn total_dim(&self) -> usize",
        "S -> usize",
        "core-representations",
        "Keep the C total variable count, including local divisions, as dedicated count vocabulary.",
    ),
    (
        "isl_map_dim",
        "Map<D = Dyn, R = Dyn>",
        "dim; total_dim",
        "pub fn dim(&self, dim: MapDim) -> usize; pub fn total_dim(&self) -> usize",
        "(D, R) -> usize",
        "core-representations",
        "MapDim rejects C-only aliases and isl_dim_all becomes the dedicated total_dim() count.",
    ),
    (
        "isl_set_dim",
        "Set<S = Dyn>",
        "dim; total_dim",
        "pub fn dim(&self, dim: SetDim) -> usize; pub fn total_dim(&self) -> usize",
        "S -> usize",
        "core-representations",
        "SetDim distinguishes the set tuple from map output and isl_dim_all becomes total_dim().",
    ),
    (
        "isl_multi_aff_dim",
        "MultiAff<D = Dyn, R = Dyn>",
        "dim; total_dim",
        "pub fn dim(&self, dim: MapDim) -> usize; pub fn total_dim(&self) -> usize",
        "(D, R) -> usize",
        "composite-lattice",
        "A multi-affine expression has a homogeneous D-to-R relation space, so MapDim is the complete public selector and all becomes total_dim().",
    ),
    (
        "isl_multi_pw_aff_dim",
        "MultiPwAff<D = Dyn, R = Dyn>",
        "dim; total_dim",
        "pub fn dim(&self, dim: MapDim) -> usize; pub fn total_dim(&self) -> usize",
        "(D, R) -> usize",
        "composite-lattice",
        "A multiple piecewise expression has a homogeneous D-to-R relation space, so MapDim is the complete public selector and all becomes total_dim().",
    ),
    (
        "isl_pw_multi_aff_dim",
        "PwMultiAff<D = Dyn, R = Dyn>",
        "dim; total_dim",
        "pub fn dim(&self, dim: MapDim) -> usize; pub fn total_dim(&self) -> usize",
        "(D, R) -> usize",
        "composite-lattice",
        "A piecewise multi-affine expression has a homogeneous D-to-R relation space, so MapDim is the complete public selector and all becomes total_dim().",
    ),
    (
        "isl_pw_aff_dim",
        "PwAff<S = Dyn>",
        "dim; total_dim",
        "pub fn dim(&self, dim: MapDim) -> usize; pub fn total_dim(&self) -> usize",
        "S -> usize",
        "composite-lattice",
        "PwAff exposes its external scalar-function map space; MapDim includes the statically unary result and all becomes total_dim().",
    ),
    (
        "isl_multi_union_pw_aff_dim",
        "MultiUnionPwAff<D = Dyn, R = Dyn>",
        "dim; total_dim",
        "pub fn dim(&self, dim: SetDim) -> usize; pub fn total_dim(&self) -> usize",
        "(D, R) -> usize",
        "composite-lattice",
        "The stored homogeneous space describes only the result tuple R; heterogeneous union domains are not exposed as a fictitious MapDim side.",
    ),
    (
        "isl_union_map_dim",
        "UnionMap<D = Dyn, R = Dyn>",
        "n_params",
        "pub fn n_params(&self) -> usize",
        "(D, R) -> usize",
        "composite-lattice",
        "C rejects every non-parameter selector because union members may have heterogeneous tuple arities.",
    ),
    (
        "isl_union_pw_aff_dim",
        "UnionPwAff<S = Dyn>",
        "n_params",
        "pub fn n_params(&self) -> usize",
        "S -> usize",
        "composite-lattice",
        "C rejects every non-parameter selector because union members may have heterogeneous domain arities.",
    ),
    (
        "isl_union_pw_multi_aff_dim",
        "UnionPwMultiAff<D = Dyn, R = Dyn>",
        "n_params",
        "pub fn n_params(&self) -> usize",
        "(D, R) -> usize",
        "composite-lattice",
        "C rejects every non-parameter selector because union members may have heterogeneous tuple arities.",
    ),
    (
        "isl_union_set_dim",
        "UnionSet<S = Dyn>",
        "n_params",
        "pub fn n_params(&self) -> usize",
        "S -> usize",
        "composite-lattice",
        "C rejects every non-parameter selector because union members may have heterogeneous tuple arities.",
    ),
)
CORE_DIMENSION_SYMBOLS: list[str] = []
for (
    symbol,
    target_type,
    item,
    signature,
    tuple_equation,
    component,
    rationale,
) in CORE_DIMENSION_SPECS:
    CORE_DIMENSION_SYMBOLS.append(symbol)
    core_dimension(
        symbol,
        target_type,
        item,
        signature,
        tuple_equation=tuple_equation,
        component=component,
        rationale=rationale,
    )

for symbol, rationale in {
    "isl_basic_set_n_dim": "BasicSet::dim(BasicSetDim::Set) is the canonical query; the position-only C alias is redundant.",
    "isl_map_domain_tuple_dim": "Map::dim(MapDim::In) is the canonical query; the tuple-side C alias is redundant.",
    "isl_map_range_tuple_dim": "Map::dim(MapDim::Out) is the canonical query; the tuple-side C alias is redundant.",
    "isl_set_n_dim": "Set::dim(SetDim::Set) is the canonical query; the position-only C alias is redundant.",
    "isl_set_tuple_dim": "Set::dim(SetDim::Set) is the canonical query; the tuple-specific C alias is redundant.",
}.items():
    CORE_DIMENSION_SYMBOLS.append(symbol)
    add(symbol, excluded(rationale))


def core_collection(
    symbol: str,
    target_type: str,
    item: str,
    signature: str,
    *,
    tuple_equation: str,
    rationale: str,
) -> None:
    add(
        symbol,
        supported(
            target_type,
            item,
            signature,
            receiver="&self",
            ownership="borrows the collection; yielded opaque handles are owned O(1) clones",
            tuple_equation=tuple_equation,
            component="composite-lattice",
            phase="3",
            oracle_id="core.collection_reflection",
            rationale=rationale,
        ),
    )


CORE_COLLECTION_SYMBOLS: list[str] = []
CORE_ITERATOR_SPECS = (
    (
        "isl_map_foreach_basic_map",
        "Map<D = Dyn, R = Dyn>",
        "basic_maps",
        "pub fn basic_maps(&self) -> impl ExactSizeIterator<Item = BasicMap<D, R>> + '_",
        "Map<D, R> -> BasicMap<D, R> elements",
    ),
    (
        "isl_pw_aff_foreach_piece",
        "PwAff<S = Dyn>",
        "pieces",
        "pub fn pieces(&self) -> impl ExactSizeIterator<Item = (Set<S>, Aff<S>)> + '_",
        "PwAff<S> -> (Set<S>, Aff<S>) pieces",
    ),
    (
        "isl_pw_multi_aff_foreach_piece",
        "PwMultiAff<D = Dyn, R = Dyn>",
        "pieces",
        "pub fn pieces(&self) -> impl ExactSizeIterator<Item = (Set<D>, MultiAff<D, R>)> + '_",
        "PwMultiAff<D, R> -> (Set<D>, MultiAff<D, R>) pieces",
    ),
    (
        "isl_set_foreach_basic_set",
        "Set<S = Dyn>",
        "basic_sets",
        "pub fn basic_sets(&self) -> impl ExactSizeIterator<Item = BasicSet<S>> + '_",
        "Set<S> -> BasicSet<S> elements",
    ),
    (
        "isl_union_map_foreach_map",
        "UnionMap<D = Dyn, R = Dyn>",
        "maps",
        "pub fn maps(&self) -> impl ExactSizeIterator<Item = Map<D, R>> + '_",
        "UnionMap<D, R> -> Map<D, R> elements",
    ),
    (
        "isl_union_pw_aff_foreach_pw_aff",
        "UnionPwAff<S = Dyn>",
        "pw_affs",
        "pub fn pw_affs(&self) -> impl ExactSizeIterator<Item = PwAff<S>> + '_",
        "UnionPwAff<S> -> PwAff<S> elements",
    ),
    (
        "isl_union_pw_multi_aff_foreach_pw_multi_aff",
        "UnionPwMultiAff<D = Dyn, R = Dyn>",
        "pw_multi_affs",
        "pub fn pw_multi_affs(&self) -> impl ExactSizeIterator<Item = PwMultiAff<D, R>> + '_",
        "UnionPwMultiAff<D, R> -> PwMultiAff<D, R> elements",
    ),
    (
        "isl_union_set_foreach_set",
        "UnionSet<S = Dyn>",
        "sets",
        "pub fn sets(&self) -> impl ExactSizeIterator<Item = Set<S>> + '_",
        "UnionSet<S> -> Set<S> elements",
    ),
)
for symbol, target_type, item, signature, tuple_equation in CORE_ITERATOR_SPECS:
    CORE_COLLECTION_SYMBOLS.append(symbol)
    core_collection(
        symbol,
        target_type,
        item,
        signature,
        tuple_equation=tuple_equation,
        rationale="Replace the immediate C callback with an exact-size Rust iterator that owns callback control flow and user state naturally.",
    )

CORE_COUNT_SPECS = (
    ("isl_map_n_basic_map", "Map<D = Dyn, R = Dyn>", "n_basic_maps", "pub fn n_basic_maps(&self) -> usize", "(D, R) -> usize"),
    ("isl_multi_aff_size", "MultiAff<D = Dyn, R = Dyn>", "len", "pub fn len(&self) -> usize", "(D, R) -> usize"),
    ("isl_multi_pw_aff_size", "MultiPwAff<D = Dyn, R = Dyn>", "len", "pub fn len(&self) -> usize", "(D, R) -> usize"),
    ("isl_multi_union_pw_aff_size", "MultiUnionPwAff<D = Dyn, R = Dyn>", "len", "pub fn len(&self) -> usize", "(D, R) -> usize"),
    ("isl_pw_aff_n_piece", "PwAff<S = Dyn>", "n_pieces", "pub fn n_pieces(&self) -> usize", "S -> usize"),
    ("isl_pw_multi_aff_n_piece", "PwMultiAff<D = Dyn, R = Dyn>", "n_pieces", "pub fn n_pieces(&self) -> usize", "(D, R) -> usize"),
    ("isl_set_n_basic_set", "Set<S = Dyn>", "n_basic_sets", "pub fn n_basic_sets(&self) -> usize", "S -> usize"),
    ("isl_union_map_n_map", "UnionMap<D = Dyn, R = Dyn>", "n_maps", "pub fn n_maps(&self) -> usize", "(D, R) -> usize"),
    ("isl_union_pw_aff_n_pw_aff", "UnionPwAff<S = Dyn>", "n_pw_affs", "pub fn n_pw_affs(&self) -> usize", "S -> usize"),
    ("isl_union_pw_multi_aff_n_pw_multi_aff", "UnionPwMultiAff<D = Dyn, R = Dyn>", "n_pw_multi_affs", "pub fn n_pw_multi_affs(&self) -> usize", "(D, R) -> usize"),
    ("isl_union_set_n_set", "UnionSet<S = Dyn>", "n_sets", "pub fn n_sets(&self) -> usize", "S -> usize"),
)
for symbol, target_type, item, signature, tuple_equation in CORE_COUNT_SPECS:
    CORE_COLLECTION_SYMBOLS.append(symbol)
    core_collection(
        symbol,
        target_type,
        item,
        signature,
        tuple_equation=tuple_equation,
        rationale="Preserve the exact semantic component count without materializing the corresponding iterator.",
    )

for symbol, rationale in {
    "isl_pw_aff_every_piece": "Use pw_aff.pieces().all(...) or try_fold(...); a dedicated callback method would duplicate iterator control flow.",
    "isl_pw_multi_aff_every_piece": "Use pw_multi_aff.pieces().all(...) or try_fold(...); a dedicated callback method would duplicate iterator control flow.",
    "isl_union_map_every_map": "Use union_map.maps().all(...) or try_fold(...); a dedicated callback method would duplicate iterator control flow.",
    "isl_union_pw_aff_every_pw_aff": "Use union_pw_aff.pw_affs().all(...) or try_fold(...); a dedicated callback method would duplicate iterator control flow.",
    "isl_union_pw_multi_aff_every_pw_multi_aff": "Use union_pw_multi_aff.pw_multi_affs().all(...) or try_fold(...); a dedicated callback method would duplicate iterator control flow.",
    "isl_union_set_every_set": "Use union_set.sets().all(...) or try_fold(...); a dedicated callback method would duplicate iterator control flow.",
    "isl_basic_set_n_param": "BasicSet::dim(BasicSetDim::Param) is the canonical parameter count query.",
    "isl_set_n_param": "Set::dim(SetDim::Param) is the canonical parameter count query.",
    "isl_set_size": "This is a representation-dependent constraint-coefficient count, not set cardinality or a stable semantic size; keep it private to heuristics.",
}.items():
    CORE_COLLECTION_SYMBOLS.append(symbol)
    add(symbol, excluded(rationale))


CORE_PREDICATE_TYPES = {
    "aff": ("Aff<S = Dyn>", "Aff<S>", "S", "core-representations"),
    "basic_map": ("BasicMap<D = Dyn, R = Dyn>", "BasicMap<D, R>", "(D, R)", "core-representations"),
    "basic_set": ("BasicSet<S = Dyn>", "BasicSet<S>", "S", "core-representations"),
    "map": ("Map<D = Dyn, R = Dyn>", "Map<D, R>", "(D, R)", "core-representations"),
    "multi_aff": ("MultiAff<D = Dyn, R = Dyn>", "MultiAff<D, R>", "(D, R)", "composite-lattice"),
    "multi_pw_aff": ("MultiPwAff<D = Dyn, R = Dyn>", "MultiPwAff<D, R>", "(D, R)", "composite-lattice"),
    "multi_union_pw_aff": ("MultiUnionPwAff<D = Dyn, R = Dyn>", "MultiUnionPwAff<D, R>", "(D, R)", "composite-lattice"),
    "pw_aff": ("PwAff<S = Dyn>", "PwAff<S>", "S", "composite-lattice"),
    "pw_multi_aff": ("PwMultiAff<D = Dyn, R = Dyn>", "PwMultiAff<D, R>", "(D, R)", "composite-lattice"),
    "set": ("Set<S = Dyn>", "Set<S>", "S", "core-representations"),
    "union_map": ("UnionMap<D = Dyn, R = Dyn>", "UnionMap<D, R>", "(D, R)", "composite-lattice"),
    "union_pw_aff": ("UnionPwAff<S = Dyn>", "UnionPwAff<S>", "S", "composite-lattice"),
    "union_pw_multi_aff": ("UnionPwMultiAff<D = Dyn, R = Dyn>", "UnionPwMultiAff<D, R>", "(D, R)", "composite-lattice"),
    "union_set": ("UnionSet<S = Dyn>", "UnionSet<S>", "S", "composite-lattice"),
}
CORE_PREDICATE_SUFFIXES = {
    "aff": ("is_cst", "is_nan", "plain_is_equal", "plain_is_zero"),
    "basic_map": (
        "can_curry", "can_uncurry", "can_zip", "is_disjoint", "is_empty",
        "is_equal", "is_rational", "is_single_valued", "is_strict_subset",
        "is_subset", "is_universe", "plain_is_empty", "plain_is_universe",
    ),
    "basic_set": (
        "is_bounded", "is_disjoint", "is_empty", "is_equal", "is_rational",
        "is_subset", "is_universe", "is_wrapping", "plain_is_empty",
        "plain_is_equal", "plain_is_universe",
    ),
    "map": (
        "can_curry", "can_range_curry", "can_uncurry", "can_zip",
        "has_equal_space", "is_bijective", "is_disjoint", "is_empty",
        "is_equal", "is_identity", "is_injective", "is_product",
        "is_single_valued", "is_strict_subset", "is_subset", "is_translation",
        "plain_is_empty", "plain_is_equal", "plain_is_injective",
        "plain_is_single_valued", "plain_is_universe",
    ),
    "multi_aff": ("plain_is_equal",),
    "multi_pw_aff": ("is_cst", "is_equal", "plain_is_equal"),
    "multi_union_pw_aff": ("plain_is_equal",),
    "pw_aff": ("is_cst", "is_empty", "is_equal", "plain_is_equal"),
    "pw_multi_aff": ("is_equal", "plain_is_equal"),
    "set": (
        "has_equal_space", "is_bounded", "is_box", "is_disjoint", "is_empty",
        "is_equal", "is_params", "is_singleton", "is_strict_subset", "is_subset",
        "is_wrapping", "plain_is_disjoint", "plain_is_empty", "plain_is_equal",
        "plain_is_universe",
    ),
    "union_map": (
        "is_bijective", "is_disjoint", "is_empty", "is_equal", "is_identity",
        "is_injective", "is_single_valued", "is_strict_subset", "is_subset",
        "plain_is_empty", "plain_is_injective",
    ),
    "union_pw_aff": ("plain_is_equal",),
    "union_pw_multi_aff": ("plain_is_empty", "plain_is_equal"),
    "union_set": (
        "is_disjoint", "is_empty", "is_equal", "is_params", "is_strict_subset",
        "is_subset",
    ),
}
CORE_BINARY_PREDICATES = {
    "has_equal_space",
    "is_disjoint",
    "is_equal",
    "is_strict_subset",
    "is_subset",
    "plain_is_disjoint",
    "plain_is_equal",
}
CORE_ALIGNED_PREDICATES = {
    "is_disjoint",
    "is_equal",
    "is_strict_subset",
    "is_subset",
}
CORE_PREDICATE_PHASE4 = {
    "isl_basic_map_is_disjoint",
    "isl_basic_map_is_empty",
    "isl_basic_set_is_bounded",
    "isl_basic_set_is_disjoint",
    "isl_basic_set_is_empty",
    "isl_map_is_disjoint",
    "isl_map_is_empty",
    "isl_set_is_bounded",
    "isl_set_is_disjoint",
    "isl_set_is_empty",
    "isl_union_map_is_disjoint",
    "isl_union_set_is_disjoint",
}
CORE_PREDICATE_PHASE5 = {
    "isl_basic_map_is_equal",
    "isl_basic_map_is_single_valued",
    "isl_basic_map_is_strict_subset",
    "isl_basic_map_is_subset",
    "isl_basic_map_is_universe",
    "isl_basic_set_is_equal",
    "isl_basic_set_is_subset",
    "isl_basic_set_is_universe",
    "isl_map_is_bijective",
    "isl_map_is_equal",
    "isl_map_is_identity",
    "isl_map_is_injective",
    "isl_map_is_single_valued",
    "isl_map_is_strict_subset",
    "isl_map_is_subset",
    "isl_map_is_translation",
    "isl_multi_pw_aff_is_equal",
    "isl_pw_aff_is_equal",
    "isl_pw_multi_aff_is_equal",
    "isl_set_is_equal",
    "isl_set_is_singleton",
    "isl_set_is_strict_subset",
    "isl_set_is_subset",
    "isl_union_map_is_bijective",
    "isl_union_map_is_equal",
    "isl_union_map_is_identity",
    "isl_union_map_is_injective",
    "isl_union_map_is_single_valued",
    "isl_union_map_is_strict_subset",
    "isl_union_map_is_subset",
    "isl_union_set_is_equal",
    "isl_union_set_is_strict_subset",
    "isl_union_set_is_subset",
}
CORE_UNALIGNED_SEMANTIC_PREDICATES = {
    "isl_basic_map_is_disjoint",
    "isl_basic_set_is_disjoint",
}
CORE_PREDICATE_SYMBOLS: list[str] = []
for stem, suffixes in CORE_PREDICATE_SUFFIXES.items():
    target_type, typed_type, tuple_desc, representation_component = CORE_PREDICATE_TYPES[stem]
    for suffix in suffixes:
        symbol = f"isl_{stem}_{suffix}"
        CORE_PREDICATE_SYMBOLS.append(symbol)
        if symbol in CORE_PREDICATE_PHASE5:
            component = "presburger-completion"
            phase = "5"
        elif symbol in CORE_PREDICATE_PHASE4:
            component = "feasibility-normalization"
            phase = "4"
        else:
            component = representation_component
            phase = "2" if component == "core-representations" else "3"
        aligned = (
            suffix in CORE_ALIGNED_PREDICATES
            and symbol not in CORE_UNALIGNED_SEMANTIC_PREDICATES
        )
        item = "is_constant" if suffix == "is_cst" else suffix
        binary = suffix in CORE_BINARY_PREDICATES
        signature = (
            f"pub fn {item}(&self, other: &{typed_type}) -> bool"
            if binary
            else f"pub fn {item}(&self) -> bool"
        )
        if suffix.startswith("plain_"):
            rationale = "Preserve the C cheap structural/obvious predicate as a named operation distinct from the potentially expensive semantic predicate."
        elif suffix.startswith("can_"):
            rationale = "Expose the non-mutating shape-applicability check used before the corresponding tuple transformation."
        elif component == "feasibility-normalization":
            rationale = "Preserve the named feasibility/normalization predicate at the phase-4 kernel boundary rather than exposing it before its real algorithm exists."
        elif component == "presburger-completion":
            rationale = "Preserve the named semantic predicate at the phase-5 PIP/subset completion boundary without hiding expensive reasoning in a Rust trait."
        else:
            rationale = "Preserve the named semantic predicate without turning potentially expensive relation reasoning into an implicit Rust trait operation."
        add(
            symbol,
            supported(
                target_type,
                item,
                signature,
                receiver="&self",
                ownership="borrows self and the comparison operand when present",
                tuple_equation=(
                    f"{tuple_desc} x {tuple_desc} -> bool"
                    if binary
                    else f"{tuple_desc} -> bool"
                ),
                fallibility=(
                    "contract panic for invalid contexts or unnamed parameter alignment; cancellation/quota unwind"
                    if aligned and component in {"feasibility-normalization", "presburger-completion"}
                    else "active Context cancellation/quota unwind"
                    if component in {"feasibility-normalization", "presburger-completion"} and not binary
                    else "contract panic for incompatible spaces or parameter order; cancellation/quota unwind"
                    if component in {"feasibility-normalization", "presburger-completion"}
                    else "contract panic for invalid contexts or unnamed parameter alignment"
                    if aligned
                    else "infallible"
                ),
                error_type=(
                    "panic(contract); cancellation/quota unwind"
                    if component in {"feasibility-normalization", "presburger-completion"} and binary
                    else "private cancellation/quota unwind"
                    if component in {"feasibility-normalization", "presburger-completion"}
                    else "panic(contract)"
                    if aligned
                    else "Never"
                ),
                parameter_alignment=(
                    "implicit named-parameter alignment"
                    if aligned
                    else "none; equal parameter order and spaces required"
                    if symbol in CORE_UNALIGNED_SEMANTIC_PREDICATES
                    else "none"
                ),
                component=component,
                phase=phase,
                oracle_id="core.predicate",
                rationale=rationale,
            ),
        )


def core_constructor(
    symbol: str,
    target_type: str,
    item: str,
    signature: str,
    *,
    tuple_equation: str,
    component: str,
    ownership: str,
    rationale: str,
) -> None:
    add(
        symbol,
        supported(
            target_type,
            item,
            signature,
            receiver="associated",
            ownership=ownership,
            tuple_equation=tuple_equation,
            fallibility="contract panic for an invalid space kind, tuple refinement, or Context",
            error_type="panic(contract)",
            component=component,
            phase="2" if component == "core-representations" else "3",
            oracle_id="core.constructor",
            rationale=rationale,
        ),
    )


CORE_CONSTRUCTOR_SYMBOLS: list[str] = []
CORE_SPACE_CONSTRUCTORS = (
    ("isl_basic_map_empty", "BasicMap<D = Dyn, R = Dyn>", "empty", "MapSpace<D, R>", "BasicMap<D, R>", "core-representations"),
    ("isl_basic_map_nat_universe", "BasicMap<D = Dyn, R = Dyn>", "nat_universe", "MapSpace<D, R>", "BasicMap<D, R>", "core-representations"),
    ("isl_basic_map_universe", "BasicMap<D = Dyn, R = Dyn>", "universe", "MapSpace<D, R>", "BasicMap<D, R>", "core-representations"),
    ("isl_basic_set_empty", "BasicSet<S = Dyn>", "empty", "SetSpace<S>", "BasicSet<S>", "core-representations"),
    ("isl_basic_set_nat_universe", "BasicSet<S = Dyn>", "nat_universe", "SetSpace<S>", "BasicSet<S>", "core-representations"),
    ("isl_basic_set_universe", "BasicSet<S = Dyn>", "universe", "SetSpace<S>", "BasicSet<S>", "core-representations"),
    ("isl_map_empty", "Map<D = Dyn, R = Dyn>", "empty", "MapSpace<D, R>", "Map<D, R>", "core-representations"),
    ("isl_map_nat_universe", "Map<D = Dyn, R = Dyn>", "nat_universe", "MapSpace<D, R>", "Map<D, R>", "core-representations"),
    ("isl_map_universe", "Map<D = Dyn, R = Dyn>", "universe", "MapSpace<D, R>", "Map<D, R>", "core-representations"),
    ("isl_set_empty", "Set<S = Dyn>", "empty", "SetSpace<S>", "Set<S>", "core-representations"),
    ("isl_set_nat_universe", "Set<S = Dyn>", "nat_universe", "SetSpace<S>", "Set<S>", "core-representations"),
    ("isl_set_universe", "Set<S = Dyn>", "universe", "SetSpace<S>", "Set<S>", "core-representations"),
    ("isl_pw_aff_empty", "PwAff<S = Dyn>", "empty", "MapSpace<S, Anonymous>", "PwAff<S>", "composite-lattice"),
    ("isl_pw_multi_aff_empty", "PwMultiAff<D = Dyn, R = Dyn>", "empty", "MapSpace<D, R>", "PwMultiAff<D, R>", "composite-lattice"),
)
for symbol, target_type, item, space_type, return_type, component in CORE_SPACE_CONSTRUCTORS:
    CORE_CONSTRUCTOR_SYMBOLS.append(symbol)
    core_constructor(
        symbol,
        target_type,
        item,
        f"pub fn {item}(space: {space_type}) -> {return_type}",
        tuple_equation=f"{space_type} -> {return_type}",
        component=component,
        ownership="consumes the typed space witness; returns an owned value",
        rationale=(
            "Construct the named relation in exactly the supplied typed space; nat_universe constrains every represented coordinate to be nonnegative."
            if item == "nat_universe"
            else "Construct the named relation in exactly the supplied typed space without guessing tuple shape or Context."
        ),
    )

CORE_UNION_EMPTY_TYPES = {
    "union_map": ("UnionMap<D = Dyn, R = Dyn>", "UnionMap<D, R>", "(D, R)"),
    "union_pw_aff": ("UnionPwAff<S = Dyn>", "UnionPwAff<S>", "S"),
    "union_pw_multi_aff": ("UnionPwMultiAff<D = Dyn, R = Dyn>", "UnionPwMultiAff<D, R>", "(D, R)"),
    "union_set": ("UnionSet<S = Dyn>", "UnionSet<S>", "S"),
}
for stem, (target_type, typed_type, tuple_desc) in CORE_UNION_EMPTY_TYPES.items():
    empty_symbol = f"isl_{stem}_empty"
    ctx_symbol = f"isl_{stem}_empty_ctx"
    alias_symbol = f"isl_{stem}_empty_space"
    CORE_CONSTRUCTOR_SYMBOLS.extend((empty_symbol, ctx_symbol, alias_symbol))
    core_constructor(
        empty_symbol,
        target_type,
        "empty",
        f"pub fn empty(params: Space) -> {typed_type}",
        tuple_equation=f"parameter Space -> empty {tuple_desc}",
        component="composite-lattice",
        ownership="consumes the parameter-space witness; returns an owned empty union",
        rationale="The explicit parameter-space witness preserves Context and named parameters when no member can supply them.",
    )
    core_constructor(
        ctx_symbol,
        target_type,
        "empty_in",
        f"pub fn empty_in(ctx: &Context) -> {typed_type}",
        tuple_equation=f"Context -> zero-parameter empty {tuple_desc}",
        component="composite-lattice",
        ownership="borrows Context; returns an owned zero-parameter empty union",
        rationale="Retain the zero-parameter convenience constructor without conflating it with an arbitrary parameter-space witness.",
    )
    add(
        alias_symbol,
        excluded(
            f"{typed_type}::empty(params) is the canonical parameter-space constructor; the C _space spelling is a redundant alias."
        ),
    )


def core_structural(
    symbol: str,
    target_type: str,
    item: str,
    signature: str,
    *,
    receiver: str,
    tuple_equation: str,
    aligned: bool = False,
    contract: bool = False,
    component: str = "core-representations",
    rationale: str,
) -> None:
    add(
        symbol,
        supported(
            target_type,
            item,
            signature,
            receiver=receiver,
            ownership=(
                "consumes self and the owned operand; returns an owned transformed value"
                if "other:" in signature
                else "consumes the owned input value or typed space; returns an owned transformed value"
            ),
            tuple_equation=tuple_equation,
            fallibility=(
                "contract panic for invalid contexts or unnamed parameter alignment"
                if aligned
                else "contract panic for an invalid runtime tuple shape"
                if contract
                else "infallible"
            ),
            error_type="panic(contract)" if aligned or contract else "Never",
            parameter_alignment=(
                "implicit named-parameter alignment" if aligned else "none"
            ),
            component=component,
            phase="2" if component == "core-representations" else "3",
            oracle_id="core.tuple_algebra",
            rationale=rationale,
        ),
    )


CORE_STRUCTURAL_SYMBOLS: list[str] = []
for stem, relation, set_type in (
    ("basic_map", "BasicMap", "BasicSet"),
    ("map", "Map", "Set"),
):
    relation_type = f"{relation}<D = Dyn, R = Dyn>"
    unary_specs = (
        ("domain", relation_type, "domain", f"pub fn domain(self) -> {set_type}<D>", "(D, R) -> D"),
        ("range", relation_type, "range", f"pub fn range(self) -> {set_type}<R>", "(D, R) -> R"),
        ("domain_map", relation_type, "domain_map", f"pub fn domain_map(self) -> {relation}<Pair<D, R>, D>", "(D, R) -> (Pair<D, R>, D)"),
        ("range_map", relation_type, "range_map", f"pub fn range_map(self) -> {relation}<Pair<D, R>, R>", "(D, R) -> (Pair<D, R>, R)"),
        ("reverse", relation_type, "reverse", f"pub fn reverse(self) -> {relation}<R, D>", "(D, R) -> (R, D)"),
        ("wrap", relation_type, "wrap", f"pub fn wrap(self) -> {set_type}<Pair<D, R>>", "(D, R) -> Pair<D, R>"),
        ("flatten", relation_type, "flatten", f"pub fn flatten(self) -> {relation}<Anonymous, Anonymous>", "(D, R) -> (Anonymous, Anonymous)"),
        ("flatten_domain", relation_type, "flatten_domain", f"pub fn flatten_domain(self) -> {relation}<Anonymous, R>", "(D, R) -> (Anonymous, R)"),
        ("flatten_range", relation_type, "flatten_range", f"pub fn flatten_range(self) -> {relation}<D, Anonymous>", "(D, R) -> (D, Anonymous)"),
        ("curry", f"{relation}<Pair<A, B>, C>", "curry", f"pub fn curry(self) -> {relation}<A, Pair<B, C>>", "(Pair<A, B>, C) -> (A, Pair<B, C>)"),
        ("uncurry", f"{relation}<A, Pair<B, C>>", "uncurry", f"pub fn uncurry(self) -> {relation}<Pair<A, B>, C>", "(A, Pair<B, C>) -> (Pair<A, B>, C)"),
        ("zip", f"{relation}<Pair<A, B>, Pair<C, E>>", "zip", f"pub fn zip(self) -> {relation}<Pair<A, C>, Pair<B, E>>", "(Pair<A, B>, Pair<C, E>) -> (Pair<A, C>, Pair<B, E>)"),
    )
    for suffix, target_type, item, signature, equation in unary_specs:
        symbol = f"isl_{stem}_{suffix}"
        CORE_STRUCTURAL_SYMBOLS.append(symbol)
        core_structural(
            symbol,
            target_type,
            item,
            signature,
            receiver="self",
            tuple_equation=equation,
            rationale="Preserve the C tuple transformation by name while making its nested tuple equation explicit in the primary Rust type.",
        )

    associated_specs = (
        ("from_domain", "from_domain", f"pub fn from_domain(domain: {set_type}<D>) -> {relation}<D, Anonymous>", "D -> (D, Anonymous)", False),
        ("from_range", "from_range", f"pub fn from_range(range: {set_type}<R>) -> {relation}<Anonymous, R>", "R -> (Anonymous, R)", False),
        ("from_domain_and_range", "from_domain_and_range", f"pub fn from_domain_and_range(domain: {set_type}<D>, range: {set_type}<R>) -> {relation}<D, R>", "D x R -> (D, R)", True),
        ("identity", "identity", f"pub fn identity(space: MapSpace<D, R>) -> {relation}<D, R>", "MapSpace<D, R> with equal arities -> (D, R)", False),
    )
    for suffix, item, signature, equation, aligned in associated_specs:
        symbol = f"isl_{stem}_{suffix}"
        CORE_STRUCTURAL_SYMBOLS.append(symbol)
        core_structural(
            symbol,
            f"{relation}<D = Dyn, R = Dyn>",
            item,
            signature,
            receiver="associated",
            tuple_equation=equation,
            aligned=aligned,
            contract=suffix == "identity",
            rationale="Construct the relation with statically known tuple endpoints; zero-dimensional endpoints remain explicitly Anonymous.",
        )

    binary_specs = (
        ("product", f"pub fn product<D2: TupleSpec, R2: TupleSpec>(self, other: {relation}<D2, R2>) -> {relation}<Pair<D, D2>, Pair<R, R2>>", "(D, R) x (D2, R2) -> (Pair<D, D2>, Pair<R, R2>)"),
        ("domain_product", f"pub fn domain_product<D2: TupleSpec>(self, other: {relation}<D2, R>) -> {relation}<Pair<D, D2>, R>", "(D, R) x (D2, R) -> (Pair<D, D2>, R)"),
        ("range_product", f"pub fn range_product<R2: TupleSpec>(self, other: {relation}<D, R2>) -> {relation}<D, Pair<R, R2>>", "(D, R) x (D, R2) -> (D, Pair<R, R2>)"),
    )
    for suffix, signature, equation in binary_specs:
        symbol = f"isl_{stem}_{suffix}"
        CORE_STRUCTURAL_SYMBOLS.append(symbol)
        core_structural(
            symbol,
            relation_type,
            suffix,
            signature,
            receiver="self",
            tuple_equation=equation,
            aligned=True,
            rationale="Preserve Cartesian tuple nesting with Pair and align named parameters before combining operands.",
        )

    flat_symbol = f"isl_{stem}_flat_product"
    CORE_STRUCTURAL_SYMBOLS.append(flat_symbol)
    add(
        flat_symbol,
        excluded(
            f"{relation}::product preserves Pair tuple structure; the legacy flat_product variant is deliberately not ported."
        ),
    )

for stem, set_type, map_type in (
    ("basic_set", "BasicSet", "BasicMap"),
    ("set", "Set", "Map"),
):
    flatten_symbol = f"isl_{stem}_flatten"
    unwrap_symbol = f"isl_{stem}_unwrap"
    flat_symbol = f"isl_{stem}_flat_product"
    CORE_STRUCTURAL_SYMBOLS.extend((flatten_symbol, unwrap_symbol, flat_symbol))
    core_structural(
        flatten_symbol,
        f"{set_type}<S = Dyn>",
        "flatten",
        f"pub fn flatten(self) -> {set_type}<Anonymous>",
        receiver="self",
        tuple_equation="S -> Anonymous",
        rationale="Flatten nested tuple structure while retaining the stronger fact that the resulting tuple is anonymous.",
    )
    core_structural(
        unwrap_symbol,
        f"{set_type}<Pair<D, R>>",
        "unwrap",
        f"pub fn unwrap(self) -> {map_type}<D, R>",
        receiver="self",
        tuple_equation="Pair<D, R> -> (D, R)",
        rationale="Recover the exact domain/range pair represented by a wrapped set tuple.",
    )
    add(
        flat_symbol,
        excluded(
            f"{set_type} Cartesian products preserve Pair tuple structure; the legacy flat_product variant is deliberately not ported."
        ),
    )

for symbol, target_type, item, signature, equation, aligned, rationale in (
    ("isl_set_product", "Set<S = Dyn>", "product", "pub fn product<T: TupleSpec>(self, other: Set<T>) -> Set<Pair<S, T>>", "S x T -> Pair<S, T>", True, "Preserve Cartesian tuple nesting with Pair and align named parameters before combining operands."),
    ("isl_set_identity", "Set<S = Dyn>", "identity", "pub fn identity(self) -> Map<S, S>", "S -> (S, S)", False, "Construct the identity relation restricted to the set while preserving its tuple descriptor on both endpoints."),
    ("isl_set_wrapped_domain_map", "Set<Pair<D, R>>", "wrapped_domain_map", "pub fn wrapped_domain_map(self) -> Map<Pair<D, R>, D>", "Pair<D, R> -> (Pair<D, R>, D)", False, "Map each wrapped element to its exact domain component without flattening the pair."),
):
    CORE_STRUCTURAL_SYMBOLS.append(symbol)
    core_structural(
        symbol,
        target_type,
        item,
        signature,
        receiver="self",
        tuple_equation=equation,
        aligned=aligned,
        rationale=rationale,
    )


CORE_FACTOR_SYMBOLS: list[str] = []
for stem, relation, component in (
    ("map", "Map", "core-representations"),
    ("union_map", "UnionMap", "composite-lattice"),
):
    specs = (
        ("domain_factor_domain", f"{relation}<Pair<A, B>, R>", f"pub fn domain_factor_domain(self) -> {relation}<A, R>", "(Pair<A, B>, R) -> (A, R)"),
        ("domain_factor_range", f"{relation}<Pair<A, B>, R>", f"pub fn domain_factor_range(self) -> {relation}<B, R>", "(Pair<A, B>, R) -> (B, R)"),
        ("range_factor_domain", f"{relation}<D, Pair<A, B>>", f"pub fn range_factor_domain(self) -> {relation}<D, A>", "(D, Pair<A, B>) -> (D, A)"),
        ("range_factor_range", f"{relation}<D, Pair<A, B>>", f"pub fn range_factor_range(self) -> {relation}<D, B>", "(D, Pair<A, B>) -> (D, B)"),
        ("factor_domain", f"{relation}<Pair<A, B>, Pair<C, E>>", f"pub fn factor_domain(self) -> {relation}<A, C>", "(Pair<A, B>, Pair<C, E>) -> (A, C)"),
        ("factor_range", f"{relation}<Pair<A, B>, Pair<C, E>>", f"pub fn factor_range(self) -> {relation}<B, E>", "(Pair<A, B>, Pair<C, E>) -> (B, E)"),
        ("range_curry", f"{relation}<D, Pair<Pair<A, B>, C>>", f"pub fn range_curry(self) -> {relation}<D, Pair<A, Pair<B, C>>>", "(D, Pair<Pair<A, B>, C>) -> (D, Pair<A, Pair<B, C>>)"),
    )
    for suffix, target_type, signature, equation in specs:
        symbol = f"isl_{stem}_{suffix}"
        CORE_FACTOR_SYMBOLS.append(symbol)
        core_structural(
            symbol,
            target_type,
            suffix,
            signature,
            receiver="self",
            tuple_equation=equation,
            component=component,
            rationale="The Pair-specialized receiver makes the selected factor or nested curry equation statically explicit.",
        )

UNION_MAP_STRUCTURAL_SPECS = (
    ("domain", "UnionMap<D = Dyn, R = Dyn>", "pub fn domain(self) -> UnionSet<D>", "(D, R) -> D", False),
    ("range", "UnionMap<D = Dyn, R = Dyn>", "pub fn range(self) -> UnionSet<R>", "(D, R) -> R", False),
    ("domain_map", "UnionMap<D = Dyn, R = Dyn>", "pub fn domain_map(self) -> UnionMap<Pair<D, R>, D>", "(D, R) -> (Pair<D, R>, D)", False),
    ("range_map", "UnionMap<D = Dyn, R = Dyn>", "pub fn range_map(self) -> UnionMap<Pair<D, R>, R>", "(D, R) -> (Pair<D, R>, R)", False),
    ("reverse", "UnionMap<D = Dyn, R = Dyn>", "pub fn reverse(self) -> UnionMap<R, D>", "(D, R) -> (R, D)", False),
    ("wrap", "UnionMap<D = Dyn, R = Dyn>", "pub fn wrap(self) -> UnionSet<Pair<D, R>>", "(D, R) -> Pair<D, R>", False),
    ("curry", "UnionMap<Pair<A, B>, C>", "pub fn curry(self) -> UnionMap<A, Pair<B, C>>", "(Pair<A, B>, C) -> (A, Pair<B, C>)", False),
    ("uncurry", "UnionMap<A, Pair<B, C>>", "pub fn uncurry(self) -> UnionMap<Pair<A, B>, C>", "(A, Pair<B, C>) -> (Pair<A, B>, C)", False),
    ("zip", "UnionMap<Pair<A, B>, Pair<C, E>>", "pub fn zip(self) -> UnionMap<Pair<A, C>, Pair<B, E>>", "(Pair<A, B>, Pair<C, E>) -> (Pair<A, C>, Pair<B, E>)", False),
    ("from_domain", "UnionMap<D = Dyn, R = Dyn>", "pub fn from_domain(domain: UnionSet<D>) -> UnionMap<D, Anonymous>", "D -> (D, Anonymous)", False),
    ("from_range", "UnionMap<D = Dyn, R = Dyn>", "pub fn from_range(range: UnionSet<R>) -> UnionMap<Anonymous, R>", "R -> (Anonymous, R)", False),
    ("from_domain_and_range", "UnionMap<D = Dyn, R = Dyn>", "pub fn from_domain_and_range(domain: UnionSet<D>, range: UnionSet<R>) -> UnionMap<D, R>", "D x R -> (D, R)", True),
    ("product", "UnionMap<D = Dyn, R = Dyn>", "pub fn product<D2: TupleSpec, R2: TupleSpec>(self, other: UnionMap<D2, R2>) -> UnionMap<Pair<D, D2>, Pair<R, R2>>", "(D, R) x (D2, R2) -> (Pair<D, D2>, Pair<R, R2>)", True),
    ("domain_product", "UnionMap<D = Dyn, R = Dyn>", "pub fn domain_product<D2: TupleSpec>(self, other: UnionMap<D2, R>) -> UnionMap<Pair<D, D2>, R>", "(D, R) x (D2, R) -> (Pair<D, D2>, R)", True),
    ("range_product", "UnionMap<D = Dyn, R = Dyn>", "pub fn range_product<R2: TupleSpec>(self, other: UnionMap<D, R2>) -> UnionMap<D, Pair<R, R2>>", "(D, R) x (D, R2) -> (D, Pair<R, R2>)", True),
)
for suffix, target_type, signature, equation, aligned in UNION_MAP_STRUCTURAL_SPECS:
    symbol = f"isl_union_map_{suffix}"
    CORE_FACTOR_SYMBOLS.append(symbol)
    core_structural(
        symbol,
        target_type,
        suffix,
        signature,
        receiver="associated" if suffix.startswith("from_") else "self",
        tuple_equation=equation,
        aligned=aligned,
        component="composite-lattice",
        rationale="Preserve semantic union tuple algebra without collapsing heterogeneous member storage into a public map container.",
    )

for symbol, target_type, item, signature, equation, aligned in (
    ("isl_union_set_identity", "UnionSet<S = Dyn>", "identity", "pub fn identity(self) -> UnionMap<S, S>", "S -> (S, S)", False),
    ("isl_union_set_product", "UnionSet<S = Dyn>", "product", "pub fn product<T: TupleSpec>(self, other: UnionSet<T>) -> UnionSet<Pair<S, T>>", "S x T -> Pair<S, T>", True),
    ("isl_union_set_unwrap", "UnionSet<Pair<D, R>>", "unwrap", "pub fn unwrap(self) -> UnionMap<D, R>", "Pair<D, R> -> (D, R)", False),
    ("isl_union_set_wrapped_domain_map", "UnionSet<Pair<D, R>>", "wrapped_domain_map", "pub fn wrapped_domain_map(self) -> UnionMap<Pair<D, R>, D>", "Pair<D, R> -> (Pair<D, R>, D)", False),
):
    CORE_FACTOR_SYMBOLS.append(symbol)
    core_structural(
        symbol,
        target_type,
        item,
        signature,
        receiver="self",
        tuple_equation=equation,
        aligned=aligned,
        component="composite-lattice",
        rationale="Preserve the semantic union-set tuple transformation and its exact Pair equation.",
    )


CORE_MULTI_STRUCTURAL_SYMBOLS: list[str] = []


def multi_structural(
    symbol: str,
    target_type: str,
    item: str,
    signature: str,
    equation: str,
    *,
    receiver: str = "self",
    aligned: bool = False,
    contract: bool = False,
    rationale: str = "Preserve the concrete multi/piecewise tuple equation without introducing a generic public object lattice.",
) -> None:
    CORE_MULTI_STRUCTURAL_SYMBOLS.append(symbol)
    core_structural(
        symbol,
        target_type,
        item,
        signature,
        receiver=receiver,
        tuple_equation=equation,
        aligned=aligned,
        contract=contract,
        component="composite-lattice",
        rationale=rationale,
    )


for stem, rust_type in (
    ("multi_aff", "MultiAff"),
    ("multi_pw_aff", "MultiPwAff"),
    ("pw_multi_aff", "PwMultiAff"),
):
    multi_structural(
        f"isl_{stem}_identity",
        f"{rust_type}<D = Dyn, R = Dyn>",
        "identity",
        f"pub fn identity(space: MapSpace<D, R>) -> {rust_type}<D, R>",
        "MapSpace<D, R> with equal arities -> (D, R)",
        receiver="associated",
        contract=True,
        rationale="Construct the positional identity in the supplied map space; C requires equal endpoint arities but not equal tuple identities.",
    )
    multi_structural(
        f"isl_{stem}_identity_on_domain_space",
        f"{rust_type}<D = Dyn, R = Dyn>",
        "identity_on_domain",
        f"pub fn identity_on_domain<S: TupleSpec>(space: SetSpace<S>) -> {rust_type}<S, S>",
        "SetSpace<S> -> (S, S)",
        receiver="associated",
        rationale="Mapping a set space to itself establishes the same tuple descriptor on both endpoints.",
    )
    multi_structural(
        f"isl_{stem}_product",
        f"{rust_type}<D = Dyn, R = Dyn>",
        "product",
        f"pub fn product<D2: TupleSpec, R2: TupleSpec>(self, other: {rust_type}<D2, R2>) -> {rust_type}<Pair<D, D2>, Pair<R, R2>>",
        "(D, R) x (D2, R2) -> (Pair<D, D2>, Pair<R, R2>)",
        aligned=True,
    )
    multi_structural(
        f"isl_{stem}_range_product",
        f"{rust_type}<D = Dyn, R = Dyn>",
        "range_product",
        f"pub fn range_product<R2: TupleSpec>(self, other: {rust_type}<D, R2>) -> {rust_type}<D, Pair<R, R2>>",
        "(D, R) x (D, R2) -> (D, Pair<R, R2>)",
        aligned=True,
    )
    for suffix, selected in (("range_factor_domain", "A"), ("range_factor_range", "B")):
        multi_structural(
            f"isl_{stem}_{suffix}",
            f"{rust_type}<D, Pair<A, B>>",
            suffix,
            f"pub fn {suffix}(self) -> {rust_type}<D, {selected}>",
            f"(D, Pair<A, B>) -> (D, {selected})",
            rationale="The Pair-specialized result tuple makes factor extraction statically exact.",
        )

for stem, rust_type in (("multi_aff", "MultiAff"), ("pw_multi_aff", "PwMultiAff")):
    for suffix, selected in (("domain_map", "D"), ("range_map", "R")):
        multi_structural(
            f"isl_{stem}_{suffix}",
            f"{rust_type}<D = Dyn, R = Dyn>",
            suffix,
            f"pub fn {suffix}(space: MapSpace<D, R>) -> {rust_type}<Pair<D, R>, {selected}>",
            f"MapSpace<D, R> -> (Pair<D, R>, {selected})",
            receiver="associated",
            rationale="Construct the exact affine projection from a wrapped relation tuple to the selected endpoint.",
        )

multi_structural(
    "isl_multi_aff_flatten_domain",
    "MultiAff<D = Dyn, R = Dyn>",
    "flatten_domain",
    "pub fn flatten_domain(self) -> MultiAff<Anonymous, R>",
    "(D, R) -> (Anonymous, R)",
)
for stem, rust_type in (
    ("multi_aff", "MultiAff"),
    ("multi_pw_aff", "MultiPwAff"),
    ("multi_union_pw_aff", "MultiUnionPwAff"),
):
    multi_structural(
        f"isl_{stem}_flatten_range",
        f"{rust_type}<D = Dyn, R = Dyn>",
        "flatten_range",
        f"pub fn flatten_range(self) -> {rust_type}<D, Anonymous>",
        "(D, R) -> (D, Anonymous)",
        rationale="Flatten the homogeneous result tuple while retaining the stronger fact that it is anonymous.",
    )

for stem, rust_type, set_type in (
    ("multi_pw_aff", "MultiPwAff", "Set"),
    ("multi_union_pw_aff", "MultiUnionPwAff", "UnionSet"),
    ("pw_multi_aff", "PwMultiAff", "Set"),
    ("union_pw_multi_aff", "UnionPwMultiAff", "UnionSet"),
):
    multi_structural(
        f"isl_{stem}_domain",
        f"{rust_type}<D = Dyn, R = Dyn>",
        "domain",
        f"pub fn domain(self) -> {set_type}<D>",
        "(D, R) -> D",
    )

for stem, rust_type, set_type in (
    ("pw_multi_aff", "PwMultiAff", "Set"),
    ("union_pw_multi_aff", "UnionPwMultiAff", "UnionSet"),
):
    multi_structural(
        f"isl_{stem}_from_domain",
        f"{rust_type}<D = Dyn, R = Dyn>",
        "from_domain",
        f"pub fn from_domain(domain: {set_type}<D>) -> {rust_type}<D, Anonymous>",
        "D -> (D, Anonymous)",
        receiver="associated",
        rationale="The supplied domain determines D and the constructed zero-dimensional result is statically Anonymous.",
    )

for stem, rust_type in (
    ("multi_union_pw_aff", "MultiUnionPwAff"),
    ("union_pw_multi_aff", "UnionPwMultiAff"),
):
    multi_structural(
        f"isl_{stem}_range_product",
        f"{rust_type}<D = Dyn, R = Dyn>",
        "range_product",
        f"pub fn range_product<R2: TupleSpec>(self, other: {rust_type}<D, R2>) -> {rust_type}<D, Pair<R, R2>>",
        "(D, R) x (D, R2) -> (D, Pair<R, R2>)",
        aligned=True,
    )

for suffix, selected in (("range_factor_domain", "A"), ("range_factor_range", "B")):
    multi_structural(
        f"isl_union_pw_multi_aff_{suffix}",
        "UnionPwMultiAff<D, Pair<A, B>>",
        suffix,
        f"pub fn {suffix}(self) -> UnionPwMultiAff<D, {selected}>",
        f"(D, Pair<A, B>) -> (D, {selected})",
        rationale="The Pair-specialized result tuple makes factor extraction statically exact.",
    )

multi_structural(
    "isl_multi_union_pw_aff_factor_range",
    "MultiUnionPwAff<D, Pair<A, B>>",
    "factor_range",
    "pub fn factor_range(self) -> MultiUnionPwAff<D, B>",
    "(D, Pair<A, B>) -> (D, B)",
    rationale="This C multi family stores its homogeneous result as a set space, so set-factor extraction selects the right result component while preserving the explicit union domain D.",
)

for symbol, rationale in {
    "isl_multi_aff_factor_range": "Public MultiAff is map-shaped; this set-shaped template instance is a C representation bridge and cannot apply.",
    "isl_multi_aff_from_range": "Public MultiAff is already map-shaped with an explicit domain descriptor; the C set-to-map representation bridge is not exposed.",
    "isl_multi_aff_identity_multi_aff": "MultiAff::identity(value.space().clone()) is owned by the explicit typed-space constructor; the consuming convenience duplicate is omitted.",
    "isl_multi_pw_aff_factor_range": "Public MultiPwAff is map-shaped; this set-shaped template instance is a C representation bridge and cannot apply.",
    "isl_multi_pw_aff_from_range": "Public MultiPwAff is already map-shaped with an explicit domain descriptor; the C set-to-map representation bridge is not exposed.",
    "isl_multi_pw_aff_identity_multi_pw_aff": "MultiPwAff::identity(value.space().clone()) is owned by the explicit typed-space constructor; the consuming convenience duplicate is omitted.",
    "isl_multi_union_pw_aff_from_range": "MultiUnionPwAff deliberately retains its set-shaped homogeneous result space plus explicit union domain; converting that storage to a map shape would violate the public invariant.",
    "isl_multi_union_pw_aff_range_factor_domain": "MultiUnionPwAff has a set-shaped homogeneous result space, so the map-range factor template is inapplicable; factor_range owns set-factor extraction.",
    "isl_multi_union_pw_aff_range_factor_range": "MultiUnionPwAff has a set-shaped homogeneous result space, so the map-range factor template is inapplicable; factor_range owns set-factor extraction.",
}.items():
    CORE_MULTI_STRUCTURAL_SYMBOLS.append(symbol)
    add(symbol, excluded(rationale))


CORE_HYGIENE_TYPES = {
    "basic_map": ("BasicMap<D = Dyn, R = Dyn>", "BasicMap<D, R>", "(D, R)"),
    "basic_set": ("BasicSet<S = Dyn>", "BasicSet<S>", "S"),
    "map": ("Map<D = Dyn, R = Dyn>", "Map<D, R>", "(D, R)"),
    "multi_pw_aff": ("MultiPwAff<D = Dyn, R = Dyn>", "MultiPwAff<D, R>", "(D, R)"),
    "multi_union_pw_aff": ("MultiUnionPwAff<D = Dyn, R = Dyn>", "MultiUnionPwAff<D, R>", "(D, R)"),
    "pw_aff": ("PwAff<S = Dyn>", "PwAff<S>", "S"),
    "pw_multi_aff": ("PwMultiAff<D = Dyn, R = Dyn>", "PwMultiAff<D, R>", "(D, R)"),
    "set": ("Set<S = Dyn>", "Set<S>", "S"),
    "union_map": ("UnionMap<D = Dyn, R = Dyn>", "UnionMap<D, R>", "(D, R)"),
    "union_pw_aff": ("UnionPwAff<S = Dyn>", "UnionPwAff<S>", "S"),
    "union_pw_multi_aff": ("UnionPwMultiAff<D = Dyn, R = Dyn>", "UnionPwMultiAff<D, R>", "(D, R)"),
    "union_set": ("UnionSet<S = Dyn>", "UnionSet<S>", "S"),
}
CORE_HYGIENE_SUFFIXES = {
    "basic_map": ("compute_divs", "detect_equalities", "drop_unused_params", "remove_divs", "remove_redundancies"),
    "basic_set": ("compute_divs", "detect_equalities", "drop_unused_params", "remove_divs", "remove_redundancies", "remove_unknown_divs"),
    "map": ("coalesce", "compute_divs", "detect_equalities", "drop_unused_params", "make_disjoint", "remove_divs", "remove_redundancies", "remove_unknown_divs"),
    "multi_pw_aff": ("coalesce",),
    "multi_union_pw_aff": ("coalesce",),
    "pw_aff": ("coalesce", "drop_unused_params"),
    "pw_multi_aff": ("coalesce", "drop_unused_params"),
    "set": ("coalesce", "compute_divs", "detect_equalities", "drop_unused_params", "make_disjoint", "remove_divs", "remove_redundancies", "remove_unknown_divs"),
    "union_map": ("coalesce", "compute_divs", "detect_equalities", "drop_unused_params", "remove_divs", "remove_redundancies"),
    "union_pw_aff": ("coalesce", "drop_unused_params"),
    "union_pw_multi_aff": ("coalesce", "drop_unused_params"),
    "union_set": ("coalesce", "compute_divs", "detect_equalities", "drop_unused_params", "remove_divs", "remove_redundancies"),
}
CORE_HYGIENE_SYMBOLS: list[str] = []
for stem, suffixes in CORE_HYGIENE_SUFFIXES.items():
    target_type, default_return, tuple_desc = CORE_HYGIENE_TYPES[stem]
    for suffix in suffixes:
        symbol = f"isl_{stem}_{suffix}"
        CORE_HYGIENE_SYMBOLS.append(symbol)
        return_type = default_return
        if stem == "basic_map" and suffix == "compute_divs":
            return_type = "Map<D, R>"
        elif stem == "basic_set" and suffix == "compute_divs":
            return_type = "Set<S>"
        add(
            symbol,
            supported(
                target_type,
                suffix,
                f"pub fn {suffix}(self) -> {return_type}",
                receiver="self",
                ownership="consumes self; returns the owned explicitly simplified value",
                tuple_equation=f"{tuple_desc} -> {tuple_desc}",
                fallibility="active Context cancellation/quota unwind; otherwise infallible",
                error_type="private cancellation/quota unwind",
                component="feasibility-normalization",
                phase="4",
                oracle_id="core.simplification_hygiene",
                rationale="Keep simplification and representation hygiene explicit and manual; the operation never runs implicitly as part of unrelated algebra.",
            ),
        )


CORE_AFFINE_ARITHMETIC_SYMBOLS: list[str] = []


def affine_arithmetic(
    symbol: str,
    target_type: str,
    item: str,
    signature: str,
    tuple_equation: str,
    *,
    component: str,
    phase: str,
    rationale: str,
    receiver: str = "self",
    ownership: str = "consumes self and any owned operand; returns the owned arithmetic result",
    fallibility: str = "infallible",
    error_type: str = "Never",
    parameter_alignment: str = "not applicable",
) -> None:
    CORE_AFFINE_ARITHMETIC_SYMBOLS.append(symbol)
    add(
        symbol,
        supported(
            target_type,
            item,
            signature,
            receiver=receiver,
            ownership=ownership,
            tuple_equation=tuple_equation,
            fallibility=fallibility,
            error_type=error_type,
            parameter_alignment=parameter_alignment,
            component=component,
            phase=phase,
            oracle_id="core.affine_arithmetic",
            rationale=rationale,
        ),
    )


AFF_TYPE = "Aff<S = Dyn>"
for symbol, item, signature, rationale, fallibility, error_type in (
    (
        "isl_aff_add",
        "add; Add::add",
        "pub fn add(self, other: Aff<S>) -> Aff<S>; impl Add<Aff<S>> and Add<&Aff<S>> for Aff<S> and &Aff<S>, Output = Aff<S>",
        "Named and operator addition merge local divisions while preserving the exact affine domain; borrowed operator forms clone only O(1) handles.",
        "contract panic for mixed contexts/spaces; NaN propagates as a value",
        "panic(contract)",
    ),
    (
        "isl_aff_ceil",
        "ceil",
        "pub fn ceil(self) -> Aff<S>",
        "Exact ceiling preserves the affine domain and canonicalizes the resulting integer-division representation.",
        "infallible",
        "Never",
    ),
    (
        "isl_aff_div",
        "div; Div::div",
        "pub fn div(self, divisor: Aff<S>) -> Aff<S>; impl Div<Aff<S>> and Div<&Aff<S>> for Aff<S> and &Aff<S>, Output = Aff<S>",
        "Preserve affine division by a constant affine expression; zero produces NaN while a nonconstant divisor violates the C applicability contract.",
        "contract panic for mixed contexts/spaces or a nonconstant divisor; zero/NaN propagate as values",
        "panic(contract)",
    ),
    (
        "isl_aff_floor",
        "floor",
        "pub fn floor(self) -> Aff<S>",
        "Exact floor preserves the affine domain and introduces only canonical local divisions.",
        "infallible",
        "Never",
    ),
    (
        "isl_aff_mul",
        "mul; Mul::mul",
        "pub fn mul(self, other: Aff<S>) -> Aff<S>; impl Mul<Aff<S>> and Mul<&Aff<S>> for Aff<S> and &Aff<S>, Output = Aff<S>",
        "Preserve affine multiplication only when at least one operand is constant, exactly matching the C representability boundary.",
        "contract panic for mixed contexts/spaces or two nonconstant operands; NaN propagates as a value",
        "panic(contract)",
    ),
    (
        "isl_aff_neg",
        "neg; Neg::neg",
        "pub fn neg(self) -> Aff<S>; impl Neg for Aff<S> and &Aff<S>, Output = Aff<S>",
        "Named and operator negation preserve the affine domain and NaN value semantics.",
        "infallible",
        "Never",
    ),
    (
        "isl_aff_sub",
        "sub; Sub::sub",
        "pub fn sub(self, other: Aff<S>) -> Aff<S>; impl Sub<Aff<S>> and Sub<&Aff<S>> for Aff<S> and &Aff<S>, Output = Aff<S>",
        "Named and operator subtraction share the exact-space contract of affine addition.",
        "contract panic for mixed contexts/spaces; NaN propagates as a value",
        "panic(contract)",
    ),
):
    affine_arithmetic(
        symbol,
        AFF_TYPE,
        item,
        signature,
        "S x S -> S" if "other:" in signature or "divisor:" in signature else "S -> S",
        component="core-representations",
        phase="2",
        rationale=rationale,
        receiver="trait impl and self" if "::" in item else "self",
        fallibility=fallibility,
        error_type=error_type,
        parameter_alignment="none",
    )

affine_arithmetic(
    "isl_aff_add_coefficient_val",
    AFF_TYPE,
    "add_coefficient",
    "pub fn add_coefficient(self, dim: AffCoeffDim, pos: usize, value: impl IntoVal) -> Aff<S>",
    "S -> S",
    component="core-representations",
    phase="2",
    rationale="AffCoeffDim excludes output coefficients, and IntoVal folds the scalar C overload while retaining exact rational coefficients.",
    fallibility="contract panic for mixed contexts, non-rational values, or an invalid coefficient position",
    error_type="panic(contract)",
    parameter_alignment="none",
)
affine_arithmetic(
    "isl_aff_add_constant_val",
    AFF_TYPE,
    "add_constant; scalar Add::add; scalar Sub::sub",
    "pub fn add_constant(self, value: impl IntoVal) -> Aff<S>; scalar Add/Sub impls for Val, &Val, and integer primitives on Aff<S> and &Aff<S>, Output = Aff<S>",
    "S -> S",
    component="core-representations",
    phase="2",
    rationale="One IntoVal conversion path replaces scalar encodings; scalar subtraction is implemented by adding the negated exact value.",
    receiver="self and trait impl",
    fallibility="contract panic for mixed contexts or a non-rational non-NaN value; NaN propagates as a value",
    error_type="panic(contract)",
    parameter_alignment="none",
)
affine_arithmetic(
    "isl_aff_scale_val",
    AFF_TYPE,
    "scale; scalar Mul::mul",
    "pub fn scale(self, factor: impl IntoVal) -> Aff<S>; scalar Mul impls for Val, &Val, and integer primitives on Aff<S> and &Aff<S>, Output = Aff<S>",
    "S -> S",
    component="core-representations",
    phase="2",
    rationale="Named scaling and scalar multiplication share one exact-rational IntoVal implementation.",
    receiver="self and trait impl",
    fallibility="contract panic for mixed contexts or a non-rational factor",
    error_type="panic(contract)",
    parameter_alignment="none",
)
affine_arithmetic(
    "isl_aff_scale_down_val",
    AFF_TYPE,
    "scale_down; scalar Div::div",
    "pub fn scale_down(self, divisor: impl IntoVal) -> Aff<S>; scalar Div impls for Val, &Val, and integer primitives on Aff<S> and &Aff<S>, Output = Aff<S>",
    "S -> S",
    component="core-representations",
    phase="2",
    rationale="Named scaling down and scalar division share one exact-rational IntoVal implementation and reject zero.",
    receiver="self and trait impl",
    fallibility="contract panic for mixed contexts, a non-rational divisor, or zero",
    error_type="panic(contract)",
    parameter_alignment="none",
)

for symbol, rationale in {
    "isl_aff_add_coefficient_si": "The sealed IntoVal parameter on Aff::add_coefficient owns all scalar representations.",
    "isl_aff_add_constant_num_si": "Raw homogeneous-numerator mutation is representation-specific and is not an exact-value arithmetic operation.",
    "isl_aff_add_constant_si": "The sealed IntoVal parameter on Aff::add_constant and its scalar operators owns all scalar representations.",
    "isl_aff_scale_down_ui": "The sealed IntoVal parameter on Aff::scale_down and scalar division owns all scalar representations.",
}.items():
    CORE_AFFINE_ARITHMETIC_SYMBOLS.append(symbol)
    add(symbol, excluded(rationale))


MULTI_ARITHMETIC_TYPES = {
    "multi_aff": ("MultiAff<D = Dyn, R = Dyn>", "MultiAff<D, R>", "core-representations", "2"),
    "multi_pw_aff": ("MultiPwAff<D = Dyn, R = Dyn>", "MultiPwAff<D, R>", "composite-lattice", "3"),
    "multi_union_pw_aff": ("MultiUnionPwAff<D = Dyn, R = Dyn>", "MultiUnionPwAff<D, R>", "composite-lattice", "3"),
    "pw_multi_aff": ("PwMultiAff<D = Dyn, R = Dyn>", "PwMultiAff<D, R>", "composite-lattice", "3"),
}
MULTI_ARITHMETIC_SUFFIXES = {
    "multi_aff": ("add", "add_constant_multi_val", "add_constant_val", "floor", "neg", "scale_down_multi_val", "scale_down_val", "scale_multi_val", "scale_val", "sub"),
    "multi_pw_aff": ("add", "add_constant_multi_val", "add_constant_val", "neg", "scale_down_multi_val", "scale_down_val", "scale_multi_val", "scale_val", "sub"),
    "multi_union_pw_aff": ("add", "floor", "neg", "scale_down_multi_val", "scale_down_val", "scale_multi_val", "scale_val", "sub"),
    "pw_multi_aff": ("add", "add_constant_multi_val", "add_constant_val", "neg", "scale_down_multi_val", "scale_down_val", "scale_multi_val", "scale_val", "sub"),
}
MULTI_ARITHMETIC_ITEMS = {
    "add": ("add", "pub fn add(self, other: {ret}) -> {ret}", "(D, R) x (D, R) -> (D, R)"),
    "add_constant_multi_val": ("add_constant_multi", "pub fn add_constant_multi(self, values: MultiVal<R>) -> {ret}", "(D, R) x R -> (D, R)"),
    "add_constant_val": ("add_constant", "pub fn add_constant(self, value: impl IntoVal) -> {ret}", "(D, R) -> (D, R)"),
    "floor": ("floor", "pub fn floor(self) -> {ret}", "(D, R) -> (D, R)"),
    "neg": ("neg", "pub fn neg(self) -> {ret}", "(D, R) -> (D, R)"),
    "scale_down_multi_val": ("scale_down_multi", "pub fn scale_down_multi(self, divisors: MultiVal<R>) -> {ret}", "(D, R) x R -> (D, R)"),
    "scale_down_val": ("scale_down", "pub fn scale_down(self, divisor: impl IntoVal) -> {ret}", "(D, R) -> (D, R)"),
    "scale_multi_val": ("scale_multi", "pub fn scale_multi(self, factors: MultiVal<R>) -> {ret}", "(D, R) x R -> (D, R)"),
    "scale_val": ("scale", "pub fn scale(self, factor: impl IntoVal) -> {ret}", "(D, R) -> (D, R)"),
    "sub": ("sub", "pub fn sub(self, other: {ret}) -> {ret}", "(D, R) x (D, R) -> (D, R)"),
}

for stem, suffixes in MULTI_ARITHMETIC_SUFFIXES.items():
    target_type, return_type, component, phase = MULTI_ARITHMETIC_TYPES[stem]
    for suffix in suffixes:
        item, signature_template, tuple_equation = MULTI_ARITHMETIC_ITEMS[suffix]
        signature = signature_template.format(ret=return_type)
        is_binary = suffix in {"add", "sub"}
        is_multi_val = suffix.endswith("multi_val")
        fallibility = "infallible"
        error_type = "Never"
        alignment = "not applicable"
        if is_binary:
            fallibility = "contract panic for mixed contexts or incompatible spaces"
            error_type = "panic(contract)"
            alignment = "implicit named-parameter alignment"
        elif is_multi_val:
            fallibility = "contract panic for mixed contexts, a mismatched result tuple, or invalid rational values"
            error_type = "panic(contract)"
            alignment = "MultiVal parameters ignored after Context/result-tuple checks"
            if stem == "union_pw_multi_aff":
                alignment = "implicit named-parameter alignment"
        elif suffix in {"add_constant_val", "scale_val", "scale_down_val"}:
            fallibility = "contract panic for mixed contexts or invalid rational values"
            error_type = "panic(contract)"
        if suffix.startswith("scale_down_"):
            fallibility += ", including zero divisors"
        rationale = "Elementwise arithmetic preserves both tuple descriptors and the explicit domain carried by the multi expression."
        if suffix == "floor":
            rationale = "Elementwise floor preserves both tuple descriptors and canonicalizes every component expression."
        elif suffix == "neg":
            rationale = "Elementwise negation preserves both tuple descriptors and explicit-domain semantics."
        elif is_multi_val:
            rationale = "The result descriptor R statically ties each exact component value to the corresponding output expression; MultiVal parameter metadata is semantically irrelevant except where union storage must be realigned."
        elif suffix in {"add_constant_val", "scale_val", "scale_down_val"}:
            rationale = "The sealed IntoVal fast path applies one exact scalar to every component without exposing scalar representation overloads."
        affine_arithmetic(
            f"isl_{stem}_{suffix}",
            target_type,
            item,
            signature,
            tuple_equation,
            component=component,
            phase=phase,
            rationale=rationale,
            fallibility=fallibility,
            error_type=error_type,
            parameter_alignment=alignment,
        )


PW_AFF_TYPE = "PwAff<S = Dyn>"
for symbol, item, signature, rationale, fallibility in (
    (
        "isl_pw_aff_add",
        "add; Add::add",
        "pub fn add(self, other: PwAff<S>) -> PwAff<S>; impl Add<PwAff<S>> and Add<&PwAff<S>> for PwAff<S> and &PwAff<S>, Output = PwAff<S>",
        "Add on shared domains after named-parameter alignment; borrowed operator forms clone only O(1) handles.",
        "contract panic for mixed contexts or incompatible domain spaces",
    ),
    (
        "isl_pw_aff_ceil",
        "ceil",
        "pub fn ceil(self) -> PwAff<S>",
        "Apply exact ceiling to every piece while preserving the typed domain.",
        "infallible",
    ),
    (
        "isl_pw_aff_div",
        "div; Div::div",
        "pub fn div(self, divisor: PwAff<S>) -> PwAff<S>; impl Div<PwAff<S>> and Div<&PwAff<S>> for PwAff<S> and &PwAff<S>, Output = PwAff<S>",
        "Division is defined on shared domains and retains the C requirement that the divisor be piecewise constant.",
        "contract panic for mixed contexts/spaces or a nonconstant divisor; zero/NaN propagate as values",
    ),
    (
        "isl_pw_aff_floor",
        "floor",
        "pub fn floor(self) -> PwAff<S>",
        "Apply exact floor to every piece while preserving the typed domain.",
        "infallible",
    ),
    (
        "isl_pw_aff_mul",
        "mul; Mul::mul",
        "pub fn mul(self, other: PwAff<S>) -> PwAff<S>; impl Mul<PwAff<S>> and Mul<&PwAff<S>> for PwAff<S> and &PwAff<S>, Output = PwAff<S>",
        "Multiplication is defined on shared domains and retains the per-cell constant-operand representability rule.",
        "contract panic for mixed contexts/spaces or cells with two nonconstant operands; NaN propagates as a value",
    ),
    (
        "isl_pw_aff_neg",
        "neg; Neg::neg",
        "pub fn neg(self) -> PwAff<S>; impl Neg for PwAff<S> and &PwAff<S>, Output = PwAff<S>",
        "Named and operator negation preserve the piecewise domain and exact values.",
        "infallible",
    ),
    (
        "isl_pw_aff_sub",
        "sub; Sub::sub",
        "pub fn sub(self, other: PwAff<S>) -> PwAff<S>; impl Sub<PwAff<S>> and Sub<&PwAff<S>> for PwAff<S> and &PwAff<S>, Output = PwAff<S>",
        "Subtract on shared domains after named-parameter alignment.",
        "contract panic for mixed contexts or incompatible domain spaces",
    ),
):
    affine_arithmetic(
        symbol,
        PW_AFF_TYPE,
        item,
        signature,
        "S x S -> S" if "other:" in signature or "divisor:" in signature else "S -> S",
        component="composite-lattice",
        phase="3",
        rationale=rationale,
        receiver="trait impl and self" if "::" in item else "self",
        fallibility=fallibility,
        error_type="panic(contract)" if fallibility != "infallible" else "Never",
        parameter_alignment="implicit named-parameter alignment" if " x S" in ("S x S" if "other:" in signature or "divisor:" in signature else "") else "not applicable",
    )

for symbol, item, signature, rationale, fallibility in (
    (
        "isl_pw_aff_add_constant_val",
        "add_constant; scalar Add::add; scalar Sub::sub",
        "pub fn add_constant(self, value: impl IntoVal) -> PwAff<S>; scalar Add/Sub impls for Val, &Val, and integer primitives on PwAff<S> and &PwAff<S>, Output = PwAff<S>",
        "One IntoVal path applies exact scalar addition to every piece and supplies scalar subtraction by negation.",
        "contract panic for mixed contexts or a non-rational non-NaN value; NaN propagates as a value",
    ),
    (
        "isl_pw_aff_scale_val",
        "scale; scalar Mul::mul",
        "pub fn scale(self, factor: impl IntoVal) -> PwAff<S>; scalar Mul impls for Val, &Val, and integer primitives on PwAff<S> and &PwAff<S>, Output = PwAff<S>",
        "Named scaling and scalar multiplication share one exact-rational IntoVal implementation across all pieces.",
        "contract panic for mixed contexts or a non-rational factor",
    ),
    (
        "isl_pw_aff_scale_down_val",
        "scale_down; scalar Div::div",
        "pub fn scale_down(self, divisor: impl IntoVal) -> PwAff<S>; scalar Div impls for Val, &Val, and integer primitives on PwAff<S> and &PwAff<S>, Output = PwAff<S>",
        "Named scaling down and scalar division share one exact-rational IntoVal implementation and reject zero.",
        "contract panic for mixed contexts, a non-rational divisor, or zero",
    ),
):
    affine_arithmetic(
        symbol,
        PW_AFF_TYPE,
        item,
        signature,
        "S -> S",
        component="composite-lattice",
        phase="3",
        rationale=rationale,
        receiver="self and trait impl",
        fallibility=fallibility,
        error_type="panic(contract)",
    )

for symbol, item, rationale in (
    (
        "isl_pw_aff_tdiv_q",
        "trunc_div",
        "Expose quotient rounding toward zero explicitly rather than conflating it with exact affine division.",
    ),
    (
        "isl_pw_aff_tdiv_r",
        "trunc_rem",
        "Expose the remainder paired with trunc_div explicitly; its sign follows the dividend through truncation toward zero.",
    ),
):
    affine_arithmetic(
        symbol,
        PW_AFF_TYPE,
        item,
        f"pub fn {item}(self, divisor: PwAff<S>) -> PwAff<S>",
        "S x S -> S",
        component="composite-lattice",
        phase="3",
        rationale=rationale,
        fallibility="contract panic for mixed contexts/spaces or a nonconstant divisor; zero/NaN propagate as values",
        error_type="panic(contract)",
        parameter_alignment="implicit named-parameter alignment",
    )


UNION_ARITHMETIC_TYPES = {
    "union_pw_aff": ("UnionPwAff<S = Dyn>", "UnionPwAff<S>", "PwAff<S>", "S"),
    "union_pw_multi_aff": ("UnionPwMultiAff<D = Dyn, R = Dyn>", "UnionPwMultiAff<D, R>", "PwMultiAff<D, R>", "(D, R)"),
}
UNION_ARITHMETIC_SUFFIXES = {
    "union_pw_aff": ("add", "add_pw_aff", "floor", "neg", "scale_down_val", "scale_val", "sub"),
    "union_pw_multi_aff": ("add", "add_pw_multi_aff", "neg", "scale_down_val", "scale_multi_val", "scale_val", "sub"),
}

for stem, suffixes in UNION_ARITHMETIC_SUFFIXES.items():
    target_type, return_type, piece_type, tuple_desc = UNION_ARITHMETIC_TYPES[stem]
    for suffix in suffixes:
        item = suffix
        signature = f"pub fn {suffix}(self) -> {return_type}"
        tuple_equation = f"{tuple_desc} -> {tuple_desc}"
        alignment = "not applicable"
        fallibility = "infallible"
        error_type = "Never"
        rationale = "Apply the exact unary operation to every stored piece while preserving the union tuple contract."
        if suffix in {"add", "sub"}:
            signature = f"pub fn {suffix}(self, other: {return_type}) -> {return_type}"
            tuple_equation = f"{tuple_desc} x {tuple_desc} -> {tuple_desc}"
            alignment = "implicit named-parameter alignment"
            fallibility = "contract panic for mixed contexts or incompatible tuple families"
            error_type = "panic(contract)"
            rationale = "Compute pointwise arithmetic on matching spaces after one named-parameter alignment while retaining heterogeneous union storage."
        elif suffix.startswith("add_pw_"):
            item = "add_piece"
            signature = f"pub fn add_piece(self, piece: {piece_type}) -> {return_type}"
            tuple_equation = f"{tuple_desc} x piece {tuple_desc} -> {tuple_desc}"
            alignment = "none"
            fallibility = "contract panic for mixed contexts/parameters or an overlapping piece domain"
            error_type = "panic(contract)"
            rationale = "Piece insertion is a disjoint-domain operation, distinct from pointwise add, and deliberately performs no implicit parameter realignment."
        elif suffix == "scale_multi_val":
            item = "scale_multi"
            signature = f"pub fn scale_multi(self, factors: MultiVal<R>) -> {return_type}"
            tuple_equation = f"{tuple_desc} x R -> {tuple_desc}"
            alignment = "implicit named-parameter alignment"
            fallibility = "contract panic for mixed contexts, a mismatched result tuple, or invalid rational factors"
            error_type = "panic(contract)"
            rationale = "Align the component-value parameter space once, then scale every matching result component exactly."
        elif suffix in {"scale_val", "scale_down_val"}:
            item = "scale" if suffix == "scale_val" else "scale_down"
            argument = "factor" if suffix == "scale_val" else "divisor"
            signature = f"pub fn {item}(self, {argument}: impl IntoVal) -> {return_type}"
            fallibility = "contract panic for mixed contexts or invalid rational values"
            if suffix == "scale_down_val":
                fallibility += ", including a zero divisor"
            error_type = "panic(contract)"
            rationale = "The sealed IntoVal fast path applies one exact scalar across heterogeneous stored pieces."
        affine_arithmetic(
            f"isl_{stem}_{suffix}",
            target_type,
            item,
            signature,
            tuple_equation,
            component="composite-lattice",
            phase="3",
            rationale=rationale,
            fallibility=fallibility,
            error_type=error_type,
            parameter_alignment=alignment,
        )


CORE_DIMENSION_SURGERY_SYMBOLS: list[str] = []


def dimension_surgery(
    symbol: str,
    target_type: str,
    item: str,
    signature: str,
    tuple_equation: str,
    weakening: str,
    *,
    component: str,
    phase: str,
    rationale: str,
    fallibility: str = "contract panic for out-of-bounds ranges or count overflow",
    error_type: str = "panic(contract)",
) -> None:
    CORE_DIMENSION_SURGERY_SYMBOLS.append(symbol)
    add(
        symbol,
        supported(
            target_type,
            item,
            signature,
            receiver="self",
            ownership="consumes self; returns the owned value with an updated dimension layout",
            tuple_equation=tuple_equation,
            weakening=weakening,
            fallibility=fallibility,
            error_type=error_type,
            component=component,
            phase=phase,
            oracle_id="core.dimension_surgery",
            rationale=rationale,
        ),
    )


for suffix, item, signature, tuple_equation, weakening, rationale in (
    (
        "add_dims",
        "add_params; add_domain_dims; add_local_divs",
        "pub fn add_params(self, n: usize) -> Aff<S>; pub fn add_domain_dims(self, n: usize) -> Aff<S::Weakened>; pub fn add_local_divs(self, n: usize) -> Aff<S>",
        "params/divs: S -> S; domain: S -> S::Weakened",
        "domain addition weakens S; parameter/local-div addition preserves S",
        "Side-specific append methods expose the three valid affine dimension classes without a runtime C selector.",
    ),
    (
        "insert_dims",
        "insert_params; insert_domain_dims; insert_local_divs",
        "pub fn insert_params(self, at: usize, n: usize) -> Aff<S>; pub fn insert_domain_dims(self, at: usize, n: usize) -> Aff<S::Weakened>; pub fn insert_local_divs(self, at: usize, n: usize) -> Aff<S>",
        "params/divs: S -> S; domain: S -> S::Weakened",
        "domain insertion weakens S; parameter/local-div insertion preserves S",
        "Side-specific insertion keeps local divisions explicit and prevents the invalid affine output case.",
    ),
    (
        "drop_dims",
        "drop_params; drop_domain_dims; drop_local_divs",
        "pub fn drop_params(self, range: impl RangeBounds<usize>) -> Aff<S>; pub fn drop_domain_dims(self, range: impl RangeBounds<usize>) -> Aff<S::Weakened>; pub fn drop_local_divs(self, range: impl RangeBounds<usize>) -> Aff<S>",
        "params/divs: S -> S; domain: S -> S::Weakened",
        "domain removal weakens S; parameter/local-div removal preserves S",
        "Raw affine dropping removes the selected coefficients and local-space entries; it is deliberately distinct from semantic projection.",
    ),
    (
        "move_dims",
        "move_params_to_domain; move_domain_to_params",
        "pub fn move_params_to_domain(self, dst: usize, src: impl RangeBounds<usize>) -> Aff<S::Weakened>; pub fn move_domain_to_params(self, dst: usize, src: impl RangeBounds<usize>) -> Aff<S::Weakened>",
        "S -> S::Weakened",
        "moving between parameters and the domain weakens S",
        "Two directional methods encode the only affine move combinations accepted by C and avoid admitting output/local-div selectors.",
    ),
):
    dimension_surgery(
        f"isl_aff_{suffix}",
        "Aff<S = Dyn>",
        item,
        signature,
        tuple_equation,
        weakening,
        component="core-representations",
        phase="2",
        rationale=rationale,
    )


RELATION_DIMENSION_TYPES = {
    "basic_map": ("BasicMap<D = Dyn, R = Dyn>", "BasicMap", "D", "R"),
    "map": ("Map<D = Dyn, R = Dyn>", "Map", "D", "R"),
    "basic_set": ("BasicSet<S = Dyn>", "BasicSet", "S", None),
    "set": ("Set<S = Dyn>", "Set", "S", None),
}

for stem, (target_type, rust_type, left, right) in RELATION_DIMENSION_TYPES.items():
    is_map = right is not None
    if is_map:
        add_signature = (
            f"pub fn add_params(self, n: usize) -> {rust_type}<D, R>; "
            f"pub fn add_domain_dims(self, n: usize) -> {rust_type}<D::Weakened, R>; "
            f"pub fn add_range_dims(self, n: usize) -> {rust_type}<D, R::Weakened>"
        )
        insert_signature = (
            f"pub fn insert_params(self, at: usize, n: usize) -> {rust_type}<D, R>; "
            f"pub fn insert_domain_dims(self, at: usize, n: usize) -> {rust_type}<D::Weakened, R>; "
            f"pub fn insert_range_dims(self, at: usize, n: usize) -> {rust_type}<D, R::Weakened>"
        )
        tuple_equation = "params: (D, R) -> (D, R); domain: D -> D::Weakened; range: R -> R::Weakened"
        weakening = "parameter edits preserve D/R; domain/range edits weaken only the selected endpoint"
        move_signature = (
            f"pub fn move_dims(self, dst: (MapDim, usize), src: (MapDim, usize), n: usize) "
            f"-> {rust_type}<D::Weakened, R::Weakened>"
        )
        move_equation = "(D, R) -> (D::Weakened, R::Weakened)"
        move_weakening = "general cross-side movement conservatively weakens D and R"
        remove_signature = (
            f"pub fn remove_params(self, range: impl RangeBounds<usize>) -> {rust_type}<D, R>; "
            f"pub fn remove_domain_dims(self, range: impl RangeBounds<usize>) -> {rust_type}<D::Weakened, R>; "
            f"pub fn remove_range_dims(self, range: impl RangeBounds<usize>) -> {rust_type}<D, R::Weakened>"
        )
        if stem == "basic_map":
            remove_signature += (
                f"; pub fn remove_local_divs(self, range: impl RangeBounds<usize>) -> {rust_type}<D, R>"
            )
            tuple_remove = "params/divs: (D, R) -> (D, R); domain: D -> D::Weakened; range: R -> R::Weakened"
        else:
            tuple_remove = tuple_equation
        item_sides = "params; domain; range"
    else:
        add_signature = (
            f"pub fn add_params(self, n: usize) -> {rust_type}<S>; "
            f"pub fn add_set_dims(self, n: usize) -> {rust_type}<S::Weakened>"
        )
        insert_signature = (
            f"pub fn insert_params(self, at: usize, n: usize) -> {rust_type}<S>; "
            f"pub fn insert_set_dims(self, at: usize, n: usize) -> {rust_type}<S::Weakened>"
        )
        tuple_equation = "params: S -> S; set: S -> S::Weakened"
        weakening = "parameter edits preserve S; set-tuple edits weaken S"
        move_signature = (
            f"pub fn move_dims(self, dst: (SetDim, usize), src: (SetDim, usize), n: usize) "
            f"-> {rust_type}<S::Weakened>"
        )
        move_equation = "S -> S::Weakened"
        move_weakening = "general movement conservatively weakens S"
        remove_signature = (
            f"pub fn remove_params(self, range: impl RangeBounds<usize>) -> {rust_type}<S>; "
            f"pub fn remove_set_dims(self, range: impl RangeBounds<usize>) -> {rust_type}<S::Weakened>"
        )
        if stem == "basic_set":
            remove_signature += (
                f"; pub fn remove_local_divs(self, range: impl RangeBounds<usize>) -> {rust_type}<S>"
            )
            tuple_remove = "params/divs: S -> S; set: S -> S::Weakened"
        else:
            tuple_remove = tuple_equation
        item_sides = "params; set"

    dimension_surgery(
        f"isl_{stem}_add_dims",
        target_type,
        "; ".join(f"add_{side}_dims" if side not in {"params"} else "add_params" for side in item_sides.split("; ")),
        add_signature,
        tuple_equation,
        weakening,
        component="core-representations",
        phase="2",
        rationale="Appending dimensions is split by semantic side so unaffected tuple descriptors remain statically exact.",
    )
    dimension_surgery(
        f"isl_{stem}_insert_dims",
        target_type,
        "; ".join(f"insert_{side}_dims" if side not in {"params"} else "insert_params" for side in item_sides.split("; ")),
        insert_signature,
        tuple_equation,
        weakening,
        component="core-representations",
        phase="2",
        rationale="Positioned insertion is split by semantic side and empty insertions remain true no-ops.",
    )
    dimension_surgery(
        f"isl_{stem}_move_dims",
        target_type,
        "move_dims",
        move_signature,
        move_equation,
        move_weakening,
        component="core-representations",
        phase="2",
        rationale="The general cross-side move follows the design's conservative weakening rule and uses an object-specific selector.",
        fallibility="contract panic for invalid ranges, same-side moves, or count overflow",
    )
    remove_items = "remove_params; remove_set_dims" if not is_map else "remove_params; remove_domain_dims; remove_range_dims"
    if stem in {"basic_map", "basic_set"}:
        remove_items += "; remove_local_divs"
    dimension_surgery(
        f"isl_{stem}_remove_dims",
        target_type,
        remove_items,
        remove_signature,
        tuple_remove,
        weakening,
        component="feasibility-normalization",
        phase="4",
        rationale="Retain Fourier-Motzkin-style dimension removal as a named operation distinct from exact existential project_out methods.",
        fallibility="contract panic for invalid ranges; active Context cancellation/quota unwind",
        error_type="panic(contract) or private cancellation/quota unwind",
    )


MULTI_DIMENSION_TYPES = {
    "multi_aff": ("MultiAff<D = Dyn, R = Dyn>", "MultiAff<D, R>", "core-representations", "2"),
    "multi_pw_aff": ("MultiPwAff<D = Dyn, R = Dyn>", "MultiPwAff<D, R>", "composite-lattice", "3"),
}
for stem, (target_type, return_type, component, phase) in MULTI_DIMENSION_TYPES.items():
    for suffix, item, signature, equation, weakening, rationale in (
        (
            "add_dims",
            "add_params; add_domain_dims",
            f"pub fn add_params(self, n: usize) -> {return_type}; pub fn add_domain_dims(self, n: usize) -> {return_type.replace('<D, R>', '<D::Weakened, R>')}",
            "params: (D, R) -> (D, R); domain: D -> D::Weakened",
            "parameter addition preserves D/R; domain addition weakens D only",
            "The C template rejects result insertion, so only parameter and domain append methods are exposed.",
        ),
        (
            "insert_dims",
            "insert_params; insert_domain_dims",
            f"pub fn insert_params(self, at: usize, n: usize) -> {return_type}; pub fn insert_domain_dims(self, at: usize, n: usize) -> {return_type.replace('<D, R>', '<D::Weakened, R>')}",
            "params: (D, R) -> (D, R); domain: D -> D::Weakened",
            "parameter insertion preserves D/R; domain insertion weakens D only",
            "The C template rejects result insertion, so side-specific methods make that restriction structural.",
        ),
        (
            "drop_dims",
            "drop_params; drop_domain_dims; drop_range_dims",
            f"pub fn drop_params(self, range: impl RangeBounds<usize>) -> {return_type}; pub fn drop_domain_dims(self, range: impl RangeBounds<usize>) -> {return_type.replace('<D, R>', '<D::Weakened, R>')}; pub fn drop_range_dims(self, range: impl RangeBounds<usize>) -> {return_type.replace('<D, R>', '<D, R::Weakened>')}",
            "params: (D, R) -> (D, R); domain: D -> D::Weakened; range: R -> R::Weakened",
            "parameter dropping preserves D/R; domain/range dropping weakens only the selected endpoint",
            "Dropping result dimensions removes components, while parameter/domain drops transform every component and any explicit domain.",
        ),
        (
            "move_dims",
            "move_params_to_domain; move_domain_to_params",
            f"pub fn move_params_to_domain(self, dst: usize, src: impl RangeBounds<usize>) -> {return_type.replace('<D, R>', '<D::Weakened, R>')}; pub fn move_domain_to_params(self, dst: usize, src: impl RangeBounds<usize>) -> {return_type.replace('<D, R>', '<D::Weakened, R>')}",
            "(D, R) -> (D::Weakened, R)",
            "moving between parameters and the domain weakens D only",
            "Directional methods encode the only move combinations accepted by the multi template and preserve R.",
        ),
    ):
        dimension_surgery(
            f"isl_{stem}_{suffix}",
            target_type,
            item,
            signature,
            equation,
            weakening,
            component=component,
            phase=phase,
            rationale=rationale,
        )


for suffix, item, signature, equation, weakening, rationale in (
    (
        "add_dims",
        "add_params; add_domain_dims",
        "pub fn add_params(self, n: usize) -> PwAff<S>; pub fn add_domain_dims(self, n: usize) -> PwAff<S::Weakened>",
        "params: S -> S; domain: S -> S::Weakened",
        "parameter addition preserves S; domain addition weakens S",
        "Piecewise affine insertion is limited to parameters and domain dimensions; scalar result shape is fixed.",
    ),
    (
        "insert_dims",
        "insert_params; insert_domain_dims",
        "pub fn insert_params(self, at: usize, n: usize) -> PwAff<S>; pub fn insert_domain_dims(self, at: usize, n: usize) -> PwAff<S::Weakened>",
        "params: S -> S; domain: S -> S::Weakened",
        "parameter insertion preserves S; domain insertion weakens S",
        "Side-specific insertion transforms both piece domains and affine bodies without admitting a result selector.",
    ),
    (
        "drop_dims",
        "drop_params; drop_domain_dims",
        "pub fn drop_params(self, range: impl RangeBounds<usize>) -> PwAff<S>; pub fn drop_domain_dims(self, range: impl RangeBounds<usize>) -> PwAff<S::Weakened>",
        "params: S -> S; domain: S -> S::Weakened",
        "parameter dropping preserves S; domain dropping weakens S",
        "Raw piecewise dropping requires the removed dimensions to be removable from both cells and expressions; semantic projection remains separate.",
    ),
    (
        "move_dims",
        "move_params_to_domain; move_domain_to_params",
        "pub fn move_params_to_domain(self, dst: usize, src: impl RangeBounds<usize>) -> PwAff<S::Weakened>; pub fn move_domain_to_params(self, dst: usize, src: impl RangeBounds<usize>) -> PwAff<S::Weakened>",
        "S -> S::Weakened",
        "moving between parameters and the domain weakens S",
        "Directional methods encode the only move combinations supported by both piece domains and affine bodies.",
    ),
):
    dimension_surgery(
        f"isl_pw_aff_{suffix}",
        "PwAff<S = Dyn>",
        item,
        signature,
        equation,
        weakening,
        component="composite-lattice",
        phase="3",
        rationale=rationale,
    )


dimension_surgery(
    "isl_multi_union_pw_aff_drop_dims",
    "MultiUnionPwAff<D = Dyn, R = Dyn>",
    "drop_params; drop_range_dims",
    "pub fn drop_params(self, range: impl RangeBounds<usize>) -> MultiUnionPwAff<D, R>; pub fn drop_range_dims(self, range: impl RangeBounds<usize>) -> MultiUnionPwAff<D, R::Weakened>",
    "params: (D, R) -> (D, R); range: R -> R::Weakened",
    "parameter dropping preserves D/R; homogeneous result dropping weakens R only",
    component="composite-lattice",
    phase="3",
    rationale="The set-shaped homogeneous result permits component dropping while its heterogeneous explicit union domain D remains unchanged.",
)
dimension_surgery(
    "isl_pw_multi_aff_drop_dims",
    "PwMultiAff<D = Dyn, R = Dyn>",
    "drop_params; drop_domain_dims; drop_range_dims",
    "pub fn drop_params(self, range: impl RangeBounds<usize>) -> PwMultiAff<D, R>; pub fn drop_domain_dims(self, range: impl RangeBounds<usize>) -> PwMultiAff<D::Weakened, R>; pub fn drop_range_dims(self, range: impl RangeBounds<usize>) -> PwMultiAff<D, R::Weakened>",
    "params: (D, R) -> (D, R); domain: D -> D::Weakened; range: R -> R::Weakened",
    "parameter dropping preserves D/R; domain/range dropping weakens only the selected endpoint",
    component="composite-lattice",
    phase="3",
    rationale="Raw dropping transforms cells and affine bodies together and removes result components when the range is selected.",
)
for stem, target_type, return_type, tuple_desc in (
    ("union_pw_aff", "UnionPwAff<S = Dyn>", "UnionPwAff<S>", "S"),
    ("union_pw_multi_aff", "UnionPwMultiAff<D = Dyn, R = Dyn>", "UnionPwMultiAff<D, R>", "(D, R)"),
):
    dimension_surgery(
        f"isl_{stem}_drop_dims",
        target_type,
        "drop_params",
        f"pub fn drop_params(self, range: impl RangeBounds<usize>) -> {return_type}",
        f"{tuple_desc} -> {tuple_desc}",
        "heterogeneous tuple descriptors are unchanged",
        component="composite-lattice",
        phase="3",
        rationale="Union storage admits only parameter dropping; removing domain or result dimensions through this C selector is structurally unavailable.",
    )


CORE_PROJECTION_SYMBOLS: list[str] = []


def projection_operation(
    symbol: str,
    target_type: str,
    item: str,
    signature: str,
    tuple_equation: str,
    weakening: str,
    *,
    component: str,
    phase: str,
    rationale: str,
    receiver: str = "self",
    ownership: str = "consumes self; returns the owned projected or normalized value",
    fallibility: str = "contract panic for invalid ranges; active Context cancellation/quota unwind",
    error_type: str = "panic(contract) or private cancellation/quota unwind",
) -> None:
    CORE_PROJECTION_SYMBOLS.append(symbol)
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
            component=component,
            phase=phase,
            oracle_id="core.projection_elimination",
            rationale=rationale,
        ),
    )


for stem, target_type, rust_type, is_map, has_local_divs in (
    ("basic_map", "BasicMap<D = Dyn, R = Dyn>", "BasicMap", True, True),
    ("map", "Map<D = Dyn, R = Dyn>", "Map", True, False),
    ("basic_set", "BasicSet<S = Dyn>", "BasicSet", False, True),
    ("set", "Set<S = Dyn>", "Set", False, False),
):
    if is_map:
        eliminate_item = "eliminate_params; eliminate_domain; eliminate_range"
        eliminate_signature = (
            f"pub fn eliminate_params(self, range: impl RangeBounds<usize>) -> {rust_type}<D, R>; "
            f"pub fn eliminate_domain(self, range: impl RangeBounds<usize>) -> {rust_type}<D, R>; "
            f"pub fn eliminate_range(self, range: impl RangeBounds<usize>) -> {rust_type}<D, R>"
        )
        project_item = "project_out_params; project_out_domain; project_out_range"
        project_signature = (
            f"pub fn project_out_params(self, range: impl RangeBounds<usize>) -> {rust_type}<D, R>; "
            f"pub fn project_out_domain(self, range: impl RangeBounds<usize>) -> {rust_type}<D::Weakened, R>; "
            f"pub fn project_out_range(self, range: impl RangeBounds<usize>) -> {rust_type}<D, R::Weakened>"
        )
        project_equation = "params: (D, R) -> (D, R); domain: D -> D::Weakened; range: R -> R::Weakened"
        project_weakening = "parameter projection preserves D/R; domain/range projection weakens only the selected endpoint"
        remove_item = "remove_local_divs_involving_params; remove_local_divs_involving_domain; remove_local_divs_involving_range"
        remove_signature = (
            f"pub fn remove_local_divs_involving_params(self, range: impl RangeBounds<usize>) -> {rust_type}<D, R>; "
            f"pub fn remove_local_divs_involving_domain(self, range: impl RangeBounds<usize>) -> {rust_type}<D, R>; "
            f"pub fn remove_local_divs_involving_range(self, range: impl RangeBounds<usize>) -> {rust_type}<D, R>"
        )
        tuple_desc = "(D, R)"
    else:
        eliminate_item = "eliminate_params; eliminate_set"
        eliminate_signature = (
            f"pub fn eliminate_params(self, range: impl RangeBounds<usize>) -> {rust_type}<S>; "
            f"pub fn eliminate_set(self, range: impl RangeBounds<usize>) -> {rust_type}<S>"
        )
        project_item = "project_out_params; project_out_set"
        project_signature = (
            f"pub fn project_out_params(self, range: impl RangeBounds<usize>) -> {rust_type}<S>; "
            f"pub fn project_out_set(self, range: impl RangeBounds<usize>) -> {rust_type}<S::Weakened>"
        )
        project_equation = "params: S -> S; set: S -> S::Weakened"
        project_weakening = "parameter projection preserves S; set projection weakens S"
        remove_item = "remove_local_divs_involving_params; remove_local_divs_involving_set"
        remove_signature = (
            f"pub fn remove_local_divs_involving_params(self, range: impl RangeBounds<usize>) -> {rust_type}<S>; "
            f"pub fn remove_local_divs_involving_set(self, range: impl RangeBounds<usize>) -> {rust_type}<S>"
        )
        tuple_desc = "S"
    if has_local_divs:
        remove_item += "; remove_local_divs_involving_local_divs"
        if is_map:
            remove_signature += (
                f"; pub fn remove_local_divs_involving_local_divs(self, range: impl RangeBounds<usize>) -> {rust_type}<D, R>"
            )
        else:
            remove_signature += (
                f"; pub fn remove_local_divs_involving_local_divs(self, range: impl RangeBounds<usize>) -> {rust_type}<S>"
            )

    projection_operation(
        f"isl_{stem}_eliminate",
        target_type,
        eliminate_item,
        eliminate_signature,
        f"{tuple_desc} -> {tuple_desc}",
        "none; elimination restores the original tuple layout",
        component="feasibility-normalization",
        phase="4",
        rationale="Elimination removes constraints on the selected variables and then restores the original dimension layout; it does not project the tuple.",
    )
    projection_operation(
        f"isl_{stem}_project_out",
        target_type,
        project_item,
        project_signature,
        project_equation,
        project_weakening,
        component="feasibility-normalization",
        phase="4",
        rationale="Exact projection existentially quantifies selected tuple dimensions; side-specific methods preserve unaffected tuple facts.",
    )
    projection_operation(
        f"isl_{stem}_remove_divs_involving_dims",
        target_type,
        remove_item,
        remove_signature,
        f"{tuple_desc} -> {tuple_desc}",
        "none; tuple dimensions are not removed",
        component="feasibility-normalization",
        phase="4",
        rationale="Remove or rewrite local integer divisions whose definitions depend on the selected variables without changing tuple shape.",
    )


for stem, target_type, return_type, tuple_desc in (
    ("map", "Map<D = Dyn, R = Dyn>", "Map<D, R>", "(D, R)"),
    ("set", "Set<S = Dyn>", "Set<S>", "S"),
    ("union_map", "UnionMap<D = Dyn, R = Dyn>", "UnionMap<D, R>", "(D, R)"),
):
    projection_operation(
        f"isl_{stem}_project_out_param_id",
        target_type,
        "project_out_named_param",
        f"pub fn project_out_named_param(self, id: &Id) -> {return_type}",
        f"{tuple_desc} -> {tuple_desc}",
        "parameter removal preserves tuple descriptors",
        component="feasibility-normalization",
        phase="4",
        rationale="Identity-based parameter projection remains useful when positions are unstable; borrowing Id avoids needless ownership transfer.",
        fallibility="contract panic for mixed contexts; active Context cancellation/quota unwind",
    )
    projection_operation(
        f"isl_{stem}_project_out_param_id_list",
        target_type,
        "project_out_named_params",
        f"pub fn project_out_named_params(self, ids: impl IntoIterator<Item = Id>) -> {return_type}",
        f"{tuple_desc} -> {tuple_desc}",
        "parameter removal preserves tuple descriptors",
        component="feasibility-normalization",
        phase="4",
        rationale="The public C IdList wrapper becomes an IntoIterator boundary while preserving identity-based parameter projection.",
        fallibility="contract panic for mixed contexts; active Context cancellation/quota unwind",
    )


for stem, target_type, return_type, tuple_desc in (
    ("union_map", "UnionMap<D = Dyn, R = Dyn>", "UnionMap<D, R>", "(D, R)"),
    ("union_set", "UnionSet<S = Dyn>", "UnionSet<S>", "S"),
):
    projection_operation(
        f"isl_{stem}_project_out",
        target_type,
        "project_out_params",
        f"pub fn project_out_params(self, range: impl RangeBounds<usize>) -> {return_type}",
        f"{tuple_desc} -> {tuple_desc}",
        "heterogeneous tuple descriptors are unchanged",
        component="feasibility-normalization",
        phase="4",
        rationale="Heterogeneous unions admit only parameter projection; the selector is removed from the Rust surface.",
    )


projection_operation(
    "isl_multi_aff_project_out_map",
    "MultiAff<D = Dyn, R = Dyn>",
    "project_out",
    "pub fn project_out<S: TupleSpec>(space: SetSpace<S>, range: impl RangeBounds<usize>) -> MultiAff<S, S::Weakened>",
    "SetSpace<S> -> (S, S::Weakened)",
    "the projection result weakens S; the domain remains S",
    component="core-representations",
    phase="2",
    rationale="Construct the exact coordinate projection from a typed set-space witness without exposing the fixed C set selector.",
    receiver="associated",
    ownership="consumes the set-space witness; returns the owned coordinate projection",
    fallibility="contract panic for an invalid range",
    error_type="panic(contract)",
)
projection_operation(
    "isl_pw_multi_aff_project_out_map",
    "PwMultiAff<D = Dyn, R = Dyn>",
    "project_out",
    "pub fn project_out<S: TupleSpec>(space: SetSpace<S>, range: impl RangeBounds<usize>) -> PwMultiAff<S, S::Weakened>",
    "SetSpace<S> -> (S, S::Weakened)",
    "the projection result weakens S; the domain remains S",
    component="composite-lattice",
    phase="3",
    rationale="Provide the piecewise coordinate projection constructor directly while preserving the same typed shape equation as MultiAff.",
    receiver="associated",
    ownership="consumes the set-space witness; returns the owned piecewise coordinate projection",
    fallibility="contract panic for an invalid range",
    error_type="panic(contract)",
)
projection_operation(
    "isl_set_project_onto_map",
    "Set<S = Dyn>",
    "project_onto",
    "pub fn project_onto(self, range: impl RangeBounds<usize>) -> Map<S, S::Weakened>",
    "S -> (S, S::Weakened)",
    "the map domain preserves S; the selected coordinate result weakens S",
    component="core-representations",
    phase="2",
    rationale="Return the graph mapping each set element to the selected coordinate subsequence; this is distinct from existentially projecting the set itself.",
    fallibility="contract panic for an invalid range",
    error_type="panic(contract)",
)


for symbol, rationale in {
    "isl_map_project_out_all_params": "Map::project_out_params(..) owns the all-parameter case.",
    "isl_map_remove_inputs": "Map::remove_domain_dims owns this side-specific convenience alias.",
    "isl_set_eliminate_dims": "Set::eliminate_set owns this side-specific convenience alias.",
    "isl_set_project_out_all_params": "Set::project_out_params(..) owns the all-parameter case.",
    "isl_union_map_project_out_all_params": "UnionMap::project_out_params(..) owns the all-parameter case.",
    "isl_union_set_project_out_all_params": "UnionSet::project_out_params(..) owns the all-parameter case.",
}.items():
    CORE_PROJECTION_SYMBOLS.append(symbol)
    add(symbol, excluded(rationale))


CORE_PARAM_ALIGNMENT_SYMBOLS: list[str] = []
for stem, target_type, return_type, tuple_equation, component, phase in (
    ("aff", "Aff<S = Dyn>", "Aff<S>", "S -> S", "core-representations", "2"),
    ("basic_map", "BasicMap<D = Dyn, R = Dyn>", "BasicMap<D, R>", "(D, R) -> (D, R)", "core-representations", "2"),
    ("basic_set", "BasicSet<S = Dyn>", "BasicSet<S>", "S -> S", "core-representations", "2"),
    ("map", "Map<D = Dyn, R = Dyn>", "Map<D, R>", "(D, R) -> (D, R)", "core-representations", "2"),
    ("multi_aff", "MultiAff<D = Dyn, R = Dyn>", "MultiAff<D, R>", "(D, R) -> (D, R)", "core-representations", "2"),
    ("multi_pw_aff", "MultiPwAff<D = Dyn, R = Dyn>", "MultiPwAff<D, R>", "(D, R) -> (D, R)", "composite-lattice", "3"),
    ("multi_union_pw_aff", "MultiUnionPwAff<D = Dyn, R = Dyn>", "MultiUnionPwAff<D, R>", "(D, R) -> (D, R)", "composite-lattice", "3"),
    ("pw_aff", "PwAff<S = Dyn>", "PwAff<S>", "S -> S", "composite-lattice", "3"),
    ("pw_multi_aff", "PwMultiAff<D = Dyn, R = Dyn>", "PwMultiAff<D, R>", "(D, R) -> (D, R)", "composite-lattice", "3"),
    ("set", "Set<S = Dyn>", "Set<S>", "S -> S", "core-representations", "2"),
    ("union_map", "UnionMap<D = Dyn, R = Dyn>", "UnionMap<D, R>", "(D, R) -> (D, R)", "composite-lattice", "3"),
    ("union_pw_aff", "UnionPwAff<S = Dyn>", "UnionPwAff<S>", "S -> S", "composite-lattice", "3"),
    ("union_pw_multi_aff", "UnionPwMultiAff<D = Dyn, R = Dyn>", "UnionPwMultiAff<D, R>", "(D, R) -> (D, R)", "composite-lattice", "3"),
    ("union_set", "UnionSet<S = Dyn>", "UnionSet<S>", "S -> S", "composite-lattice", "3"),
):
    symbol = f"isl_{stem}_align_params"
    CORE_PARAM_ALIGNMENT_SYMBOLS.append(symbol)
    add(
        symbol,
        supported(
            target_type,
            "align_params",
            f"pub fn align_params(self, model: Space) -> {return_type}",
            receiver="self",
            ownership="consumes self and the parameter-order model; returns the owned aligned value",
            tuple_equation=tuple_equation,
            fallibility="contract panic for mixed contexts or unnamed parameters",
            error_type="panic(contract)",
            parameter_alignment="explicit alignment to model parameter order; all parameters must be named",
            component=component,
            phase=phase,
            oracle_id="core.parameter_alignment",
            rationale="Keep the explicit alignment primitive for caller-controlled parameter order while binary semantic operations invoke the same algorithm implicitly.",
        ),
    )


CORE_DIM_METADATA_SYMBOLS: list[str] = []
DIM_METADATA_SPECS = {
    "aff": (
        "Aff<S = Dyn>", "Aff<S>", "AffCoeffDim", "S", "core-representations", "2",
        ("find_dim_by_name", "get_dim_name", "set_dim_id", "set_dim_name"),
    ),
    "basic_map": (
        "BasicMap<D = Dyn, R = Dyn>", "BasicMap<D, R>", "BasicMapDim", "(D, R)", "core-representations", "2",
        ("find_dim_by_name", "get_dim_name", "has_dim_id", "set_dim_name"),
    ),
    "basic_set": (
        "BasicSet<S = Dyn>", "BasicSet<S>", "BasicSetDim", "S", "core-representations", "2",
        ("get_dim_id", "get_dim_name", "set_dim_name"),
    ),
    "map": (
        "Map<D = Dyn, R = Dyn>", "Map<D, R>", "MapDim", "(D, R)", "core-representations", "2",
        ("find_dim_by_id", "find_dim_by_name", "get_dim_id", "get_dim_name", "has_dim_id", "has_dim_name", "set_dim_id", "set_dim_name"),
    ),
    "multi_aff": (
        "MultiAff<D = Dyn, R = Dyn>", "MultiAff<D, R>", "MapDim", "(D, R)", "core-representations", "2",
        ("find_dim_by_id", "find_dim_by_name", "get_dim_id", "set_dim_id", "set_dim_name"),
    ),
    "multi_pw_aff": (
        "MultiPwAff<D = Dyn, R = Dyn>", "MultiPwAff<D, R>", "MapDim", "(D, R)", "composite-lattice", "3",
        ("find_dim_by_id", "find_dim_by_name", "get_dim_id", "set_dim_id", "set_dim_name"),
    ),
    "multi_union_pw_aff": (
        "MultiUnionPwAff<D = Dyn, R = Dyn>", "MultiUnionPwAff<D, R>", "SetDim", "(D, R)", "composite-lattice", "3",
        ("find_dim_by_id", "find_dim_by_name", "get_dim_id", "set_dim_id", "set_dim_name"),
    ),
    "pw_aff": (
        "PwAff<S = Dyn>", "PwAff<S>", "MapDim", "S", "composite-lattice", "3",
        ("find_dim_by_name", "get_dim_id", "get_dim_name", "has_dim_id", "set_dim_id"),
    ),
    "pw_multi_aff": (
        "PwMultiAff<D = Dyn, R = Dyn>", "PwMultiAff<D, R>", "MapDim", "(D, R)", "composite-lattice", "3",
        ("find_dim_by_name", "get_dim_id", "get_dim_name", "set_dim_id"),
    ),
    "set": (
        "Set<S = Dyn>", "Set<S>", "SetDim", "S", "core-representations", "2",
        ("find_dim_by_id", "find_dim_by_name", "get_dim_id", "get_dim_name", "has_dim_id", "has_dim_name", "set_dim_id", "set_dim_name"),
    ),
    "union_map": (
        "UnionMap<D = Dyn, R = Dyn>", "UnionMap<D, R>", None, "(D, R)", "composite-lattice", "3",
        ("find_dim_by_name", "get_dim_id"),
    ),
    "union_pw_aff": (
        "UnionPwAff<S = Dyn>", "UnionPwAff<S>", None, "S", "composite-lattice", "3",
        ("find_dim_by_name", "set_dim_name"),
    ),
    "union_pw_multi_aff": (
        "UnionPwMultiAff<D = Dyn, R = Dyn>", "UnionPwMultiAff<D, R>", None, "(D, R)", "composite-lattice", "3",
        ("find_dim_by_name", "set_dim_name"),
    ),
}

for stem, spec in DIM_METADATA_SPECS.items():
    target_type, return_type, selector, tuple_desc, component, phase, suffixes = spec
    for suffix in suffixes:
        symbol = f"isl_{stem}_{suffix}"
        CORE_DIM_METADATA_SYMBOLS.append(symbol)
        is_union = selector is None
        dim_arg = "" if is_union else f"dim: {selector}, "
        if suffix == "find_dim_by_id":
            item = "find_dim_by_id"
            signature = f"pub fn find_dim_by_id(&self, {dim_arg}id: &Id) -> Option<usize>"
            receiver = "&self"
            ownership = "borrows self and Id; returns an optional position"
            fallibility = "contract panic for mixed contexts or an inapplicable dimension selector"
            rationale = "C -1 absence becomes Option; Id identity and selector applicability remain checked contracts."
        elif suffix == "find_dim_by_name":
            item = "find_param_by_name" if is_union else "find_dim_by_name"
            signature = f"pub fn {item}(&self, {dim_arg}name: &str) -> Option<usize>"
            receiver = "&self"
            ownership = "borrows self and the lookup name; returns an optional position"
            fallibility = "contract panic for an inapplicable dimension selector" if not is_union else "infallible"
            rationale = "C -1 absence becomes Option; heterogeneous union lookup is narrowed structurally to parameters."
        elif suffix == "get_dim_id":
            item = "param_id" if is_union else "dim_id"
            signature = f"pub fn {item}(&self, {dim_arg}pos: usize) -> Option<Id>"
            receiver = "&self"
            ownership = "borrows self; returns an owned optional O(1) Id handle"
            fallibility = "contract panic for an invalid position or inapplicable dimension selector" if not is_union else "contract panic for an invalid parameter position"
            rationale = "Unnamed dimensions become Option; heterogeneous union access is parameter-only."
        elif suffix == "get_dim_name":
            item = "dim_name"
            signature = f"pub fn dim_name(&self, {dim_arg}pos: usize) -> Option<&str>"
            receiver = "&self"
            ownership = "borrows self and its stable stored dimension name"
            fallibility = "contract panic for an invalid position or inapplicable dimension selector"
            rationale = "Borrow the stable stored name and represent an unnamed dimension with Option."
        elif suffix == "has_dim_id":
            item = "has_dim_id"
            signature = f"pub fn has_dim_id(&self, {dim_arg}pos: usize) -> bool"
            receiver = "&self"
            ownership = "borrows self"
            fallibility = "contract panic for an invalid position or inapplicable dimension selector"
            rationale = "Keep the direct presence predicate for parity with other ID-bearing space metadata."
        elif suffix == "has_dim_name":
            item = "has_dim_name"
            signature = f"pub fn has_dim_name(&self, {dim_arg}pos: usize) -> bool"
            receiver = "&self"
            ownership = "borrows self"
            fallibility = "contract panic for an invalid position or inapplicable dimension selector"
            rationale = "Keep the direct name-presence predicate alongside the optional borrowed getter."
        elif suffix == "set_dim_id":
            item = "set_dim_id"
            signature = f"pub fn set_dim_id<'a>(self, {dim_arg}pos: usize, id: impl IntoIdArg<'a>) -> {return_type}"
            receiver = "self"
            ownership = "consumes self and the converted Id argument; returns the owned relabeled value"
            fallibility = "contract panic for mixed contexts, an invalid position, or an inapplicable dimension selector"
            rationale = "Ordinary dimension IDs are outside tuple type facts; IntoIdArg accepts an existing Id or interns a name in the receiver Context."
        elif suffix == "set_dim_name":
            item = "set_param_name" if is_union else "set_dim_name"
            signature = f"pub fn {item}<'a>(self, {dim_arg}pos: usize, name: impl IntoName<'a>) -> {return_type}"
            receiver = "self"
            ownership = "consumes self and the converted name; returns the owned relabeled value"
            fallibility = "contract panic for an invalid position or inapplicable dimension selector" if not is_union else "contract panic for an invalid parameter position"
            rationale = "Ordinary dimension names are outside tuple type facts; heterogeneous union mutation is parameter-only."
        else:
            raise RuntimeError(f"unhandled dimension metadata suffix {suffix}")
        add(
            symbol,
            supported(
                target_type,
                item,
                signature,
                receiver=receiver,
                ownership=ownership,
                tuple_equation=f"{tuple_desc} -> {tuple_desc}" if receiver == "self" else f"{tuple_desc} -> metadata",
                fallibility=fallibility,
                error_type="Never" if fallibility == "infallible" else "panic(contract)",
                component=component,
                phase=phase,
                oracle_id="core.dimension_metadata",
                rationale=rationale,
            ),
        )


CORE_TUPLE_METADATA_SYMBOLS: list[str] = []


def tuple_metadata(
    symbol: str,
    target_type: str,
    item: str,
    signature: str,
    *,
    tuple_equation: str,
    component: str,
    rationale: str,
    mutation: bool = False,
    fallibility: str = "infallible",
) -> None:
    if mutation:
        if "IntoIdArg" in signature:
            fallibility = "contract panic for a mixed-context Id argument"
        elif "IntoName" in signature:
            fallibility = "contract panic for an invalid tuple name"
        else:
            fallibility = "infallible"
    CORE_TUPLE_METADATA_SYMBOLS.append(symbol)
    add(
        symbol,
        supported(
            target_type,
            item,
            signature,
            receiver="self" if mutation else "&self",
            ownership=(
                "consumes self and any supplied converted tuple label; returns the owned relabeled value"
                if mutation
                else "borrows self and returns borrowed or O(1)-cloned optional tuple metadata"
            ),
            tuple_equation=tuple_equation,
            weakening=(
                "none; the affected endpoint must already be Dyn through explicit caller erasure"
                if mutation
                else "none"
            ),
            fallibility=fallibility,
            error_type="Never" if fallibility == "infallible" else "panic(contract)",
            parameter_alignment="none",
            component=component,
            phase="2" if component == "core-representations" else "3",
            oracle_id="core.tuple_metadata",
            rationale=rationale,
        ),
    )


CORE_TUPLE_QUERY_SPECS = (
    (
        "isl_basic_map_get_tuple_name",
        "BasicMap<D = Dyn, R = Dyn>",
        "tuple_name",
        "pub fn tuple_name(&self, tuple: SpaceTuple) -> Option<&str>",
        "(D, R) -> optional tuple name",
        "core-representations",
        "A read-only selector cannot invalidate endpoint facts; a missing tuple name becomes Option.",
    ),
    (
        "isl_basic_set_get_tuple_name",
        "BasicSet<S = Dyn>",
        "tuple_name",
        "pub fn tuple_name(&self) -> Option<&str>",
        "S -> optional tuple name",
        "core-representations",
        "A basic set has one tuple, so no selector is exposed and an absent name becomes Option.",
    ),
    (
        "isl_map_get_domain_tuple_id",
        "Map<D = Dyn, R = Dyn>",
        "domain_tuple_id",
        "pub fn domain_tuple_id(&self) -> Option<Id>",
        "(D, R) -> optional domain Id",
        "core-representations",
        "Keep the common side-specific query and return an O(1)-cloned optional Id handle.",
    ),
    (
        "isl_map_get_range_tuple_id",
        "Map<D = Dyn, R = Dyn>",
        "range_tuple_id",
        "pub fn range_tuple_id(&self) -> Option<Id>",
        "(D, R) -> optional range Id",
        "core-representations",
        "Keep the common side-specific query and return an O(1)-cloned optional Id handle.",
    ),
    (
        "isl_map_get_tuple_id",
        "Map<D = Dyn, R = Dyn>",
        "tuple_id",
        "pub fn tuple_id(&self, tuple: SpaceTuple) -> Option<Id>",
        "(D, R) -> optional tuple Id",
        "core-representations",
        "Read-only arbitrary-side inspection is safe for every tuple descriptor and absence becomes Option.",
    ),
    (
        "isl_map_get_tuple_name",
        "Map<D = Dyn, R = Dyn>",
        "tuple_name",
        "pub fn tuple_name(&self, tuple: SpaceTuple) -> Option<&str>",
        "(D, R) -> optional tuple name",
        "core-representations",
        "Read-only arbitrary-side inspection is safe for every tuple descriptor and borrows the stable stored name.",
    ),
    (
        "isl_map_has_domain_tuple_id",
        "Map<D = Dyn, R = Dyn>",
        "has_domain_tuple_id",
        "pub fn has_domain_tuple_id(&self) -> bool",
        "(D, R) -> bool",
        "core-representations",
        "Keep the common side-specific presence query.",
    ),
    (
        "isl_map_has_range_tuple_id",
        "Map<D = Dyn, R = Dyn>",
        "has_range_tuple_id",
        "pub fn has_range_tuple_id(&self) -> bool",
        "(D, R) -> bool",
        "core-representations",
        "Keep the common side-specific presence query.",
    ),
    (
        "isl_map_has_tuple_id",
        "Map<D = Dyn, R = Dyn>",
        "has_tuple_id",
        "pub fn has_tuple_id(&self, tuple: SpaceTuple) -> bool",
        "(D, R) -> bool",
        "core-representations",
        "Read-only arbitrary-side presence inspection is safe for every tuple descriptor.",
    ),
    (
        "isl_map_has_tuple_name",
        "Map<D = Dyn, R = Dyn>",
        "has_tuple_name",
        "pub fn has_tuple_name(&self, tuple: SpaceTuple) -> bool",
        "(D, R) -> bool",
        "core-representations",
        "Read-only arbitrary-side presence inspection is safe for every tuple descriptor.",
    ),
)
for spec in CORE_TUPLE_QUERY_SPECS:
    tuple_metadata(*spec[:4], tuple_equation=spec[4], component=spec[5], rationale=spec[6])


for stem, target_type, component in (
    ("multi_aff", "MultiAff<D = Dyn, R = Dyn>", "core-representations"),
    ("multi_pw_aff", "MultiPwAff<D = Dyn, R = Dyn>", "composite-lattice"),
    ("pw_multi_aff", "PwMultiAff<D = Dyn, R = Dyn>", "composite-lattice"),
):
    rust_type = target_type.split("<", 1)[0]
    for suffix, item, signature_tail, rationale in (
        (
            "get_range_tuple_id",
            "range_tuple_id",
            "pub fn range_tuple_id(&self) -> Option<Id>",
            "Keep the common result-side query and return an O(1)-cloned optional Id handle.",
        ),
        (
            "get_tuple_id",
            "tuple_id",
            "pub fn tuple_id(&self, tuple: SpaceTuple) -> Option<Id>",
            "Read-only arbitrary-side inspection is safe for every tuple descriptor and absence becomes Option.",
        ),
        (
            "get_tuple_name",
            "tuple_name",
            "pub fn tuple_name(&self, tuple: SpaceTuple) -> Option<&str>",
            "Read-only arbitrary-side inspection borrows an optional stable tuple name.",
        ),
        (
            "has_range_tuple_id",
            "has_range_tuple_id",
            "pub fn has_range_tuple_id(&self) -> bool",
            "Keep the common result-side presence query.",
        ),
        (
            "has_tuple_id",
            "has_tuple_id",
            "pub fn has_tuple_id(&self, tuple: SpaceTuple) -> bool",
            "Read-only arbitrary-side presence inspection is safe for every tuple descriptor.",
        ),
    ):
        symbol = f"isl_{stem}_{suffix}"
        tuple_metadata(
            symbol,
            target_type,
            item,
            signature_tail,
            tuple_equation="(D, R) -> tuple metadata",
            component=component,
            rationale=rationale,
        )
    if stem == "pw_multi_aff":
        tuple_metadata(
            "isl_pw_multi_aff_has_tuple_name",
            target_type,
            "has_tuple_name",
            "pub fn has_tuple_name(&self, tuple: SpaceTuple) -> bool",
            tuple_equation="(D, R) -> bool",
            component=component,
            rationale="Read-only arbitrary-side name-presence inspection is safe for every tuple descriptor.",
        )


for symbol, target_type, item, signature, equation, component, rationale in (
    (
        "isl_multi_union_pw_aff_get_range_tuple_id",
        "MultiUnionPwAff<D = Dyn, R = Dyn>",
        "range_tuple_id",
        "pub fn range_tuple_id(&self) -> Option<Id>",
        "(D, R) -> optional result Id",
        "composite-lattice",
        "The homogeneous stored tuple is the result R; heterogeneous domains do not admit tuple-side selection.",
    ),
    (
        "isl_multi_union_pw_aff_get_tuple_name",
        "MultiUnionPwAff<D = Dyn, R = Dyn>",
        "range_tuple_name",
        "pub fn range_tuple_name(&self) -> Option<&str>",
        "(D, R) -> optional result name",
        "composite-lattice",
        "Narrow the C set/out alias to the only homogeneous tuple, the result R.",
    ),
    (
        "isl_multi_union_pw_aff_has_range_tuple_id",
        "MultiUnionPwAff<D = Dyn, R = Dyn>",
        "has_range_tuple_id",
        "pub fn has_range_tuple_id(&self) -> bool",
        "(D, R) -> bool",
        "composite-lattice",
        "The homogeneous stored tuple is the result R; heterogeneous domains do not admit tuple-side selection.",
    ),
    (
        "isl_pw_aff_get_tuple_id",
        "PwAff<S = Dyn>",
        "domain_tuple_id",
        "pub fn domain_tuple_id(&self) -> Option<Id>",
        "S -> optional domain Id",
        "composite-lattice",
        "Expose only domain identity because the Rust scalar result is statically Anonymous.",
    ),
    (
        "isl_pw_aff_has_tuple_id",
        "PwAff<S = Dyn>",
        "has_domain_tuple_id",
        "pub fn has_domain_tuple_id(&self) -> bool",
        "S -> bool",
        "composite-lattice",
        "Expose only domain identity because the Rust scalar result is statically Anonymous.",
    ),
    (
        "isl_set_get_tuple_id",
        "Set<S = Dyn>",
        "tuple_id",
        "pub fn tuple_id(&self) -> Option<Id>",
        "S -> optional tuple Id",
        "core-representations",
        "A set has one tuple, so no selector is exposed and an absent Id becomes Option.",
    ),
    (
        "isl_set_get_tuple_name",
        "Set<S = Dyn>",
        "tuple_name",
        "pub fn tuple_name(&self) -> Option<&str>",
        "S -> optional tuple name",
        "core-representations",
        "A set has one tuple, so no selector is exposed and an absent name becomes Option.",
    ),
    (
        "isl_set_has_tuple_id",
        "Set<S = Dyn>",
        "has_tuple_id",
        "pub fn has_tuple_id(&self) -> bool",
        "S -> bool",
        "core-representations",
        "Keep the direct single-tuple Id presence query.",
    ),
    (
        "isl_set_has_tuple_name",
        "Set<S = Dyn>",
        "has_tuple_name",
        "pub fn has_tuple_name(&self) -> bool",
        "S -> bool",
        "core-representations",
        "Keep the direct single-tuple name presence query.",
    ),
):
    tuple_metadata(
        symbol,
        target_type,
        item,
        signature,
        tuple_equation=equation,
        component=component,
        rationale=rationale,
    )


TUPLE_METADATA_MUTATIONS = (
    (
        "isl_aff_set_tuple_id",
        "Aff<Dyn>",
        "set_domain_tuple_id",
        "impl Aff<Dyn> { pub fn set_domain_tuple_id<'a>(self, id: impl IntoIdArg<'a>) -> Aff<Dyn>; }",
        "Dyn -> Dyn",
        "core-representations",
        "C only admits the input tuple; requiring Aff<Dyn> prevents relabeling from invalidating Exact, Fixed, or Role claims.",
    ),
    (
        "isl_basic_map_set_tuple_id",
        "BasicMap<Dyn, R>; BasicMap<D, Dyn>",
        "set_domain_tuple_id; set_range_tuple_id",
        "impl<R: TupleSpec> BasicMap<Dyn, R> { pub fn set_domain_tuple_id<'a>(self, id: impl IntoIdArg<'a>) -> BasicMap<Dyn, R>; } impl<D: TupleSpec> BasicMap<D, Dyn> { pub fn set_range_tuple_id<'a>(self, id: impl IntoIdArg<'a>) -> BasicMap<D, Dyn>; }",
        "(Dyn, R) -> (Dyn, R); (D, Dyn) -> (D, Dyn)",
        "core-representations",
        "Split the C selector by endpoint so only the relabeled side requires explicit Dyn erasure.",
    ),
    (
        "isl_basic_map_set_tuple_name",
        "BasicMap<Dyn, R>; BasicMap<D, Dyn>",
        "set_domain_tuple_name; set_range_tuple_name",
        "impl<R: TupleSpec> BasicMap<Dyn, R> { pub fn set_domain_tuple_name<'a>(self, name: impl IntoName<'a>) -> BasicMap<Dyn, R>; } impl<D: TupleSpec> BasicMap<D, Dyn> { pub fn set_range_tuple_name<'a>(self, name: impl IntoName<'a>) -> BasicMap<D, Dyn>; }",
        "(Dyn, R) -> (Dyn, R); (D, Dyn) -> (D, Dyn)",
        "core-representations",
        "Split the C selector by endpoint so only the relabeled side requires explicit Dyn erasure.",
    ),
    (
        "isl_basic_set_set_tuple_id",
        "BasicSet<Dyn>",
        "set_tuple_id",
        "impl BasicSet<Dyn> { pub fn set_tuple_id<'a>(self, id: impl IntoIdArg<'a>) -> BasicSet<Dyn>; }",
        "Dyn -> Dyn",
        "core-representations",
        "Tuple Id mutation is available only after explicit erasure of static set-tuple facts.",
    ),
    (
        "isl_basic_set_set_tuple_name",
        "BasicSet<Dyn>",
        "set_tuple_name",
        "impl BasicSet<Dyn> { pub fn set_tuple_name<'a>(self, name: impl IntoName<'a>) -> BasicSet<Dyn>; }",
        "Dyn -> Dyn",
        "core-representations",
        "Tuple name mutation is available only after explicit erasure of static set-tuple facts.",
    ),
    (
        "isl_map_reset_tuple_id",
        "Map<Dyn, R>; Map<D, Dyn>",
        "reset_domain_tuple_id; reset_range_tuple_id",
        "impl<R: TupleSpec> Map<Dyn, R> { pub fn reset_domain_tuple_id(self) -> Map<Dyn, R>; } impl<D: TupleSpec> Map<D, Dyn> { pub fn reset_range_tuple_id(self) -> Map<D, Dyn>; }",
        "(Dyn, R) -> (Dyn, R); (D, Dyn) -> (D, Dyn)",
        "core-representations",
        "Dropping identity can invalidate Exact claims just like setting it, so each endpoint requires explicit Dyn erasure.",
    ),
    (
        "isl_map_set_domain_tuple_id",
        "Map<Dyn, R>",
        "set_domain_tuple_id",
        "impl<R: TupleSpec> Map<Dyn, R> { pub fn set_domain_tuple_id<'a>(self, id: impl IntoIdArg<'a>) -> Map<Dyn, R>; }",
        "(Dyn, R) -> (Dyn, R)",
        "core-representations",
        "Relabel only an explicitly erased domain while preserving the range descriptor R.",
    ),
    (
        "isl_map_set_range_tuple_id",
        "Map<D, Dyn>",
        "set_range_tuple_id",
        "impl<D: TupleSpec> Map<D, Dyn> { pub fn set_range_tuple_id<'a>(self, id: impl IntoIdArg<'a>) -> Map<D, Dyn>; }",
        "(D, Dyn) -> (D, Dyn)",
        "core-representations",
        "Relabel only an explicitly erased range while preserving the domain descriptor D.",
    ),
    (
        "isl_map_set_tuple_name",
        "Map<Dyn, R>; Map<D, Dyn>",
        "set_domain_tuple_name; set_range_tuple_name",
        "impl<R: TupleSpec> Map<Dyn, R> { pub fn set_domain_tuple_name<'a>(self, name: impl IntoName<'a>) -> Map<Dyn, R>; } impl<D: TupleSpec> Map<D, Dyn> { pub fn set_range_tuple_name<'a>(self, name: impl IntoName<'a>) -> Map<D, Dyn>; }",
        "(Dyn, R) -> (Dyn, R); (D, Dyn) -> (D, Dyn)",
        "core-representations",
        "Split the C selector by endpoint so tuple-name mutation preserves the unaffected descriptor.",
    ),
    (
        "isl_pw_aff_set_tuple_id",
        "PwAff<Dyn>",
        "set_domain_tuple_id",
        "impl PwAff<Dyn> { pub fn set_domain_tuple_id<'a>(self, id: impl IntoIdArg<'a>) -> PwAff<Dyn>; }",
        "Dyn -> Dyn",
        "composite-lattice",
        "Narrow the C selector to the domain: the scalar result is statically Anonymous, and domain relabeling requires explicit Dyn erasure.",
    ),
    (
        "isl_pw_aff_reset_tuple_id",
        "PwAff<Dyn>",
        "reset_domain_tuple_id",
        "impl PwAff<Dyn> { pub fn reset_domain_tuple_id(self) -> PwAff<Dyn>; }",
        "Dyn -> Dyn",
        "composite-lattice",
        "Narrow the C selector to the domain and require explicit erasure before dropping its identity.",
    ),
    (
        "isl_set_reset_tuple_id",
        "Set<Dyn>",
        "reset_tuple_id",
        "impl Set<Dyn> { pub fn reset_tuple_id(self) -> Set<Dyn>; }",
        "Dyn -> Dyn",
        "core-representations",
        "Dropping the tuple Id requires explicit erasure because Exact schemas may inspect it.",
    ),
    (
        "isl_set_set_tuple_id",
        "Set<Dyn>",
        "set_tuple_id",
        "impl Set<Dyn> { pub fn set_tuple_id<'a>(self, id: impl IntoIdArg<'a>) -> Set<Dyn>; }",
        "Dyn -> Dyn",
        "core-representations",
        "Tuple Id mutation is available only after explicit erasure of static set-tuple facts.",
    ),
    (
        "isl_set_set_tuple_name",
        "Set<Dyn>",
        "set_tuple_name",
        "impl Set<Dyn> { pub fn set_tuple_name<'a>(self, name: impl IntoName<'a>) -> Set<Dyn>; }",
        "Dyn -> Dyn",
        "core-representations",
        "Tuple name mutation is available only after explicit erasure of static set-tuple facts.",
    ),
)
for spec in TUPLE_METADATA_MUTATIONS:
    tuple_metadata(
        *spec[:4],
        tuple_equation=spec[4],
        component=spec[5],
        rationale=spec[6],
        mutation=True,
    )


for stem, rust_type, component in (
    ("multi_aff", "MultiAff", "core-representations"),
    ("multi_pw_aff", "MultiPwAff", "composite-lattice"),
):
    for suffix, target_type, item, signature, equation, rationale in (
        (
            "reset_range_tuple_id",
            f"{rust_type}<D, Dyn>",
            "reset_range_tuple_id",
            f"impl<D: TupleSpec> {rust_type}<D, Dyn> {{ pub fn reset_range_tuple_id(self) -> {rust_type}<D, Dyn>; }}",
            "(D, Dyn) -> (D, Dyn)",
            "Drop result identity only after explicit range erasure, preserving D.",
        ),
        (
            "reset_tuple_id",
            f"{rust_type}<Dyn, R>",
            "reset_domain_tuple_id",
            f"impl<R: TupleSpec> {rust_type}<Dyn, R> {{ pub fn reset_domain_tuple_id(self) -> {rust_type}<Dyn, R>; }}",
            "(Dyn, R) -> (Dyn, R)",
            "The specialized range owner leaves this C selector to domain identity; explicit domain erasure preserves R.",
        ),
        (
            "set_range_tuple_id",
            f"{rust_type}<D, Dyn>",
            "set_range_tuple_id",
            f"impl<D: TupleSpec> {rust_type}<D, Dyn> {{ pub fn set_range_tuple_id<'a>(self, id: impl IntoIdArg<'a>) -> {rust_type}<D, Dyn>; }}",
            "(D, Dyn) -> (D, Dyn)",
            "Relabel only an explicitly erased result tuple while preserving D.",
        ),
        (
            "set_tuple_id",
            f"{rust_type}<Dyn, R>",
            "set_domain_tuple_id",
            f"impl<R: TupleSpec> {rust_type}<Dyn, R> {{ pub fn set_domain_tuple_id<'a>(self, id: impl IntoIdArg<'a>) -> {rust_type}<Dyn, R>; }}",
            "(Dyn, R) -> (Dyn, R)",
            "The specialized range owner leaves this C selector to domain identity; explicit domain erasure preserves R.",
        ),
        (
            "set_tuple_name",
            f"{rust_type}<Dyn, R>; {rust_type}<D, Dyn>",
            "set_domain_tuple_name; set_range_tuple_name",
            f"impl<R: TupleSpec> {rust_type}<Dyn, R> {{ pub fn set_domain_tuple_name<'a>(self, name: impl IntoName<'a>) -> {rust_type}<Dyn, R>; }} impl<D: TupleSpec> {rust_type}<D, Dyn> {{ pub fn set_range_tuple_name<'a>(self, name: impl IntoName<'a>) -> {rust_type}<D, Dyn>; }}",
            "(Dyn, R) -> (Dyn, R); (D, Dyn) -> (D, Dyn)",
            "Split the C selector by endpoint so name mutation preserves the unaffected tuple descriptor.",
        ),
    ):
        tuple_metadata(
            f"isl_{stem}_{suffix}",
            target_type,
            item,
            signature,
            tuple_equation=equation,
            component=component,
            rationale=rationale,
            mutation=True,
        )


for suffix, target_type, item, signature, equation, rationale in (
    (
        "set_range_tuple_id",
        "PwMultiAff<D, Dyn>",
        "set_range_tuple_id",
        "impl<D: TupleSpec> PwMultiAff<D, Dyn> { pub fn set_range_tuple_id<'a>(self, id: impl IntoIdArg<'a>) -> PwMultiAff<D, Dyn>; }",
        "(D, Dyn) -> (D, Dyn)",
        "Relabel only an explicitly erased result tuple while preserving D.",
    ),
    (
        "set_tuple_id",
        "PwMultiAff<Dyn, R>",
        "set_domain_tuple_id",
        "impl<R: TupleSpec> PwMultiAff<Dyn, R> { pub fn set_domain_tuple_id<'a>(self, id: impl IntoIdArg<'a>) -> PwMultiAff<Dyn, R>; }",
        "(Dyn, R) -> (Dyn, R)",
        "The specialized range owner leaves this C selector to domain identity; explicit domain erasure preserves R.",
    ),
    (
        "reset_tuple_id",
        "PwMultiAff<Dyn, R>; PwMultiAff<D, Dyn>",
        "reset_domain_tuple_id; reset_range_tuple_id",
        "impl<R: TupleSpec> PwMultiAff<Dyn, R> { pub fn reset_domain_tuple_id(self) -> PwMultiAff<Dyn, R>; } impl<D: TupleSpec> PwMultiAff<D, Dyn> { pub fn reset_range_tuple_id(self) -> PwMultiAff<D, Dyn>; }",
        "(Dyn, R) -> (Dyn, R); (D, Dyn) -> (D, Dyn)",
        "Split the C selector by endpoint so dropping identity preserves the unaffected tuple descriptor.",
    ),
):
    tuple_metadata(
        f"isl_pw_multi_aff_{suffix}",
        target_type,
        item,
        signature,
        tuple_equation=equation,
        component="composite-lattice",
        rationale=rationale,
        mutation=True,
    )


for symbol, target_type, item, signature, equation, rationale in (
    (
        "isl_multi_union_pw_aff_reset_range_tuple_id",
        "MultiUnionPwAff<D, Dyn>",
        "reset_range_tuple_id",
        "impl<D: TupleSpec> MultiUnionPwAff<D, Dyn> { pub fn reset_range_tuple_id(self) -> MultiUnionPwAff<D, Dyn>; }",
        "(D, Dyn) -> (D, Dyn)",
        "The homogeneous result identity may be dropped only after explicit R erasure; heterogeneous domain role D is preserved.",
    ),
    (
        "isl_multi_union_pw_aff_set_range_tuple_id",
        "MultiUnionPwAff<D, Dyn>",
        "set_range_tuple_id",
        "impl<D: TupleSpec> MultiUnionPwAff<D, Dyn> { pub fn set_range_tuple_id<'a>(self, id: impl IntoIdArg<'a>) -> MultiUnionPwAff<D, Dyn>; }",
        "(D, Dyn) -> (D, Dyn)",
        "The homogeneous result may be relabeled only after explicit R erasure; heterogeneous domain role D is preserved.",
    ),
    (
        "isl_multi_union_pw_aff_set_tuple_name",
        "MultiUnionPwAff<D, Dyn>",
        "set_range_tuple_name",
        "impl<D: TupleSpec> MultiUnionPwAff<D, Dyn> { pub fn set_range_tuple_name<'a>(self, name: impl IntoName<'a>) -> MultiUnionPwAff<D, Dyn>; }",
        "(D, Dyn) -> (D, Dyn)",
        "Narrow the C set/out alias to the homogeneous result and require explicit R erasure.",
    ),
):
    tuple_metadata(
        symbol,
        target_type,
        item,
        signature,
        tuple_equation=equation,
        component="composite-lattice",
        rationale=rationale,
        mutation=True,
    )


for symbol, rationale in {
    "isl_map_set_tuple_id": "Dedicated domain/range setters own tuple-Id mutation and preserve the unaffected endpoint descriptor.",
    "isl_multi_union_pw_aff_get_tuple_id": "The specialized range getter owns the only homogeneous tuple; heterogeneous domains have no single tuple Id.",
    "isl_multi_union_pw_aff_has_tuple_id": "The specialized range predicate owns the only homogeneous tuple; heterogeneous domains have no single tuple Id.",
    "isl_multi_union_pw_aff_reset_tuple_id": "The specialized range reset owns the only homogeneous tuple and requires explicit R erasure.",
    "isl_multi_union_pw_aff_set_tuple_id": "The specialized range setter owns the only homogeneous tuple and requires explicit R erasure.",
}.items():
    CORE_TUPLE_METADATA_SYMBOLS.append(symbol)
    add(symbol, excluded(rationale))


def core_inspection(
    symbol: str,
    target_type: str,
    item: str,
    signature: str,
    *,
    receiver: str,
    ownership: str,
    tuple_equation: str,
    component: str,
    oracle_id: str,
    rationale: str,
    fallibility: str = "infallible",
    error_type: str = "Never",
    parameter_alignment: str = "none",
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
            fallibility=fallibility,
            error_type=error_type,
            parameter_alignment=parameter_alignment,
            component=component,
            phase="2" if component == "core-representations" else "3",
            oracle_id=oracle_id,
            rationale=rationale,
        ),
    )


CORE_AFF_INSPECTION_SYMBOLS: list[str] = []
for symbol, item, signature, ownership, equation, fallibility, rationale in (
    (
        "isl_aff_coefficient_sgn",
        "coefficient_sign",
        "pub fn coefficient_sign(&self, dim: AffCoeffDim, pos: usize) -> Ordering",
        "borrows self and returns the exact coefficient ordering against zero",
        "S -> Ordering",
        "contract panic for an invalid position or inapplicable coefficient selector",
        "Ordering expresses the exact three-way sign result without exposing C integer conventions.",
    ),
    (
        "isl_aff_get_coefficient_val",
        "coefficient",
        "pub fn coefficient(&self, dim: AffCoeffDim, pos: usize) -> Val",
        "borrows self and returns an owned exact Val",
        "S -> Val",
        "contract panic for an invalid position or inapplicable coefficient selector",
        "Object-specific coefficient selection preserves rational and NaN value semantics.",
    ),
    (
        "isl_aff_get_constant_val",
        "constant",
        "pub fn constant(&self) -> Val",
        "borrows self and returns an owned exact Val",
        "S -> Val",
        "infallible",
        "The scalar constant term is dedicated vocabulary; a NaN Aff returns Val::NaN.",
    ),
    (
        "isl_aff_get_denominator_val",
        "denominator",
        "pub fn denominator(&self) -> Val",
        "borrows self and returns an owned exact Val",
        "S -> Val",
        "infallible",
        "Preserve the normalized common denominator query; a NaN Aff returns Val::NaN.",
    ),
    (
        "isl_aff_get_div",
        "local_div",
        "pub fn local_div(&self, pos: usize) -> Aff<S>",
        "borrows self and returns an owned O(1)-cloned affine division definition",
        "S -> Aff<S>",
        "contract panic for an invalid local-division position",
        "A local division definition shares the affine domain S and remains an exact Aff.",
    ),
    (
        "isl_aff_get_domain_local_space",
        "domain_local_space",
        "pub fn domain_local_space(&self) -> LocalSpace",
        "borrows self and returns an owned dynamic LocalSpace handle",
        "S -> LocalSpace",
        "infallible",
        "LocalSpace remains a dynamic low-level object while retaining the affine domain layout and divisions.",
    ),
    (
        "isl_aff_get_domain_space",
        "domain_space",
        "pub fn domain_space(&self) -> SetSpace<S>",
        "borrows self and returns an owned typed domain-space handle",
        "S -> SetSpace<S>",
        "infallible",
        "The affine domain is a homogeneous set space and preserves S exactly.",
    ),
    (
        "isl_aff_get_local_space",
        "function_local_space",
        "pub fn function_local_space(&self) -> LocalSpace",
        "borrows self and returns an owned dynamic LocalSpace handle",
        "S -> LocalSpace",
        "infallible",
        "Expose the reconstructed scalar-function local space distinctly from the stored domain local space.",
    ),
    (
        "isl_aff_involves_dims",
        "involves_dims",
        "pub fn involves_dims(&self, dim: AffCoeffDim, range: impl RangeBounds<usize>) -> bool",
        "borrows self",
        "S -> bool",
        "contract panic for invalid bounds or an inapplicable coefficient selector",
        "The query includes direct coefficients and dependencies through active local divisions over an explicit range.",
    ),
    (
        "isl_aff_involves_locals",
        "involves_locals",
        "pub fn involves_locals(&self) -> bool",
        "borrows self",
        "S -> bool",
        "infallible",
        "Keep the direct presence query for integer local divisions.",
    ),
    (
        "isl_aff_set_coefficient_val",
        "set_coefficient",
        "pub fn set_coefficient(self, dim: AffCoeffDim, pos: usize, value: impl IntoVal) -> Aff<S>",
        "consumes self and the converted value; returns the owned updated Aff",
        "S -> S",
        "contract panic for mixed contexts, a non-rational value, invalid position, or inapplicable selector",
        "IntoVal owns the canonical rational coefficient setter while preserving the affine domain.",
    ),
    (
        "isl_aff_set_constant_val",
        "set_constant",
        "pub fn set_constant(self, value: impl IntoVal) -> Aff<S>",
        "consumes self and the converted value; returns the owned updated Aff",
        "S -> S",
        "contract panic for mixed contexts or a non-rational value",
        "IntoVal owns the canonical rational constant setter while preserving the affine domain.",
    ),
):
    CORE_AFF_INSPECTION_SYMBOLS.append(symbol)
    core_inspection(
        symbol,
        "Aff<S = Dyn>",
        item,
        signature,
        receiver="self" if item.startswith("set_") else "&self",
        ownership=ownership,
        tuple_equation=equation,
        component="core-representations",
        oracle_id="core.affine_inspection",
        rationale=rationale,
        fallibility=fallibility,
        error_type="Never" if fallibility == "infallible" else "panic(contract)",
    )
for symbol, rationale in {
    "isl_aff_set_coefficient_si": "Aff::set_coefficient owns the operation through IntoVal; the C integer-width overload is not public.",
    "isl_aff_set_constant_si": "Aff::set_constant owns the operation through IntoVal; the C integer-width overload is not public.",
}.items():
    CORE_AFF_INSPECTION_SYMBOLS.append(symbol)
    add(symbol, excluded(rationale))


CORE_LOCAL_INSPECTION_SYMBOLS: list[str] = []
for stem, target_type, selector, div_type, equation in (
    ("basic_map", "BasicMap<D = Dyn, R = Dyn>", "BasicMapDim", "Aff<Dyn>", "(D, R)"),
    ("basic_set", "BasicSet<S = Dyn>", "BasicSetDim", "Aff<S>", "S"),
):
    rust_type = target_type.split("<", 1)[0]
    div_signature = (
        "pub fn local_div(&self, pos: usize) -> Result<Aff<Dyn>, UnsupportedError>"
        if stem == "basic_map"
        else f"pub fn local_div(&self, pos: usize) -> {div_type}"
    )
    div_ownership = (
        "borrows self; this provisional always-error target remains absent pending explicit API disposition"
        if stem == "basic_map"
        else "borrows self and returns an owned O(1)-cloned affine division definition"
    )
    div_rationale = (
        "C forwards the map-shaped local space to isl_local_space_get_div, "
        "which rejects it because isl_aff cannot represent that domain; the "
        "former successful wrapped-domain result was invented and is removed."
        if stem == "basic_map"
        else "A BasicSet division definition preserves its set descriptor S."
    )
    for suffix, item, signature, ownership, rationale in (
        (
            "get_div",
            "local_div",
            div_signature,
            div_ownership,
            div_rationale,
        ),
        (
            "get_local_space",
            "local_space",
            "pub fn local_space(&self) -> LocalSpace",
            "borrows self and returns an owned dynamic LocalSpace handle",
            "The low-level LocalSpace retains exact division rows but deliberately has no public tuple generic.",
        ),
        (
            "involves_dims",
            "involves_dims",
            f"pub fn involves_dims(&self, dim: {selector}, range: impl RangeBounds<usize>) -> bool",
            "borrows self",
            "Object-specific selectors retain local-division capability without exposing isl_dim_type.",
        ),
    ):
        symbol = f"isl_{stem}_{suffix}"
        absent_redesign = stem == "basic_map" and suffix == "get_div"
        CORE_LOCAL_INSPECTION_SYMBOLS.append(symbol)
        core_inspection(
            symbol,
            target_type,
            item,
            signature,
            receiver="&self",
            ownership=ownership,
            tuple_equation=(
                "not applicable"
                if absent_redesign
                else f"{equation} -> {div_type if suffix == 'get_div' else ('LocalSpace' if suffix == 'get_local_space' else 'bool')}"
            ),
            component="core-representations",
            oracle_id="core.local_inspection",
            rationale=rationale,
            fallibility=(
                "not callable; C always rejects the map-shaped local space"
                if absent_redesign
                else "contract panic when any local division is unknown or the position is invalid"
                if suffix == "get_div"
                else (
                    "contract panic for invalid bounds or an inapplicable dimension selector"
                    if suffix == "involves_dims"
                    else "infallible"
                )
            ),
            error_type=(
                "UnsupportedError"
                if absent_redesign
                else "Never"
                if suffix == "get_local_space"
                else "panic(contract)"
            ),
        )


CORE_COMPONENT_ACCESS_SYMBOLS: list[str] = []
for stem, target_type, component_type, component, equation in (
    ("multi_aff", "MultiAff<D = Dyn, R = Dyn>", "Aff<D>", "core-representations", "(D, R)"),
    ("multi_pw_aff", "MultiPwAff<D = Dyn, R = Dyn>", "PwAff<D>", "composite-lattice", "(D, R)"),
    ("multi_union_pw_aff", "MultiUnionPwAff<D = Dyn, R = Dyn>", "UnionPwAff<D>", "composite-lattice", "(D, R)"),
):
    rust_type = target_type.split("<", 1)[0]
    for suffix, item, signature, receiver, ownership, alignment, rationale in (
        (
            "get_at",
            "component",
            f"pub fn component(&self, pos: usize) -> {component_type}",
            "&self",
            "borrows self and returns an owned O(1)-cloned component",
            "none",
            "Use one canonical index-based component getter with a checked result position.",
        ),
        (
            "get_list",
            "components",
            f"pub fn components(&self) -> impl ExactSizeIterator<Item = {component_type}> + '_",
            "&self",
            "borrows self; yielded components are owned O(1) clones",
            "none",
            "Replace the public C list handle with an exact-size Rust component iterator.",
        ),
        (
            "set_at",
            "set_component",
            f"pub fn set_component(self, pos: usize, value: {component_type}) -> {rust_type}<D, R>",
            "self",
            "consumes self and the component; returns the owned updated multi expression",
            "implicit named-parameter alignment",
            "Keep the canonical index-based setter; it aligns named parameters and checks the exact component domain.",
        ),
    ):
        symbol = f"isl_{stem}_{suffix}"
        CORE_COMPONENT_ACCESS_SYMBOLS.append(symbol)
        core_inspection(
            symbol,
            target_type,
            item,
            signature,
            receiver=receiver,
            ownership=ownership,
            tuple_equation=(
                f"{equation} -> {component_type}"
                if suffix == "get_at"
                else (
                    f"{equation} -> {component_type} components"
                    if suffix == "get_list"
                    else f"{equation} x {component_type} -> {equation}"
                )
            ),
            component=component,
            oracle_id="core.component_access",
            rationale=rationale,
            fallibility=(
                "contract panic for an invalid result position, mixed contexts, mismatched domains, or unnamed alignment parameters"
                if suffix == "set_at"
                else "contract panic for an invalid result position"
                if suffix == "get_at"
                else "infallible"
            ),
            error_type="Never" if suffix == "get_list" else "panic(contract)",
            parameter_alignment=alignment,
        )
    named = {"multi_aff": "aff", "multi_pw_aff": "pw_aff", "multi_union_pw_aff": "union_pw_aff"}[stem]
    for prefix in ("get", "set"):
        symbol = f"isl_{stem}_{prefix}_{named}"
        CORE_COMPONENT_ACCESS_SYMBOLS.append(symbol)
        add(
            symbol,
            excluded(
                f"{rust_type}::{('component' if prefix == 'get' else 'set_component')} owns this C alternative name."
            ),
        )

for symbol, item, signature, receiver, ownership, alignment, rationale in (
    (
        "isl_multi_aff_get_constant_multi_val",
        "constant",
        "pub fn constant(&self) -> MultiVal<R>",
        "&self",
        "borrows self and returns an owned result-typed MultiVal",
        "none",
        "Extract component constants only when the affine domain has no dimensions, preserving R exactly.",
    ),
    (
        "isl_pw_multi_aff_get_at",
        "component",
        "pub fn component(&self, pos: usize) -> PwAff<D>",
        "&self",
        "borrows self and returns an owned O(1)-cloned component",
        "none",
        "Use one canonical index-based component getter with a checked result position.",
    ),
    (
        "isl_pw_multi_aff_set_pw_aff",
        "set_component",
        "pub fn set_component(self, pos: usize, value: PwAff<D>) -> PwMultiAff<D, R>",
        "self",
        "consumes self and the component; returns the owned updated piecewise multi expression",
        "implicit named-parameter alignment",
        "This exported named setter owns the canonical Rust component setter and checks the shared piecewise domain.",
    ),
    (
        "isl_union_pw_multi_aff_get_union_pw_aff",
        "component",
        "pub fn component(&self, pos: usize) -> UnionPwAff<D>",
        "&self",
        "borrows self and returns an owned coordinate union expression",
        "none",
        "Coordinate extraction preserves the heterogeneous domain role D while selecting one result position.",
    ),
):
    CORE_COMPONENT_ACCESS_SYMBOLS.append(symbol)
    core_inspection(
        symbol,
        (
            "MultiAff<D = Dyn, R = Dyn>"
            if symbol.startswith("isl_multi_aff_")
            else "PwMultiAff<D = Dyn, R = Dyn>"
            if symbol.startswith("isl_pw_multi_aff_")
            else "UnionPwMultiAff<D = Dyn, R = Dyn>"
        ),
        item,
        signature,
        receiver=receiver,
        ownership=ownership,
        tuple_equation=(
            "(D, R) -> MultiVal<R>"
            if symbol == "isl_multi_aff_get_constant_multi_val"
            else "(D, R) -> PwAff<D>"
            if symbol == "isl_pw_multi_aff_get_at"
            else "(D, R) x PwAff<D> -> (D, R)"
            if symbol == "isl_pw_multi_aff_set_pw_aff"
            else "(D, R) -> UnionPwAff<D>"
        ),
        component=(
            "core-representations"
            if symbol == "isl_multi_aff_get_constant_multi_val"
            else "composite-lattice"
        ),
        oracle_id="core.component_access",
        rationale=rationale,
        fallibility=(
            "contract panic for a non-constant domain"
            if symbol == "isl_multi_aff_get_constant_multi_val"
            else "contract panic for an invalid result position, mixed contexts, mismatched domains, or unnamed alignment parameters"
            if receiver == "self"
            else "contract panic for an invalid result position"
        ),
        error_type="panic(contract)",
        parameter_alignment=alignment,
    )
for symbol, rationale in {
    "isl_pw_multi_aff_get_pw_aff": "PwMultiAff::component owns this C alternative name.",
}.items():
    CORE_COMPONENT_ACCESS_SYMBOLS.append(symbol)
    add(symbol, excluded(rationale))


CORE_DOMAIN_SPACE_SYMBOLS: list[str] = []
for stem, target_type, return_type, component in (
    ("multi_aff", "MultiAff<D = Dyn, R = Dyn>", "SetSpace<D>", "core-representations"),
    ("multi_pw_aff", "MultiPwAff<D = Dyn, R = Dyn>", "SetSpace<D>", "composite-lattice"),
    ("pw_aff", "PwAff<S = Dyn>", "SetSpace<S>", "composite-lattice"),
    ("pw_multi_aff", "PwMultiAff<D = Dyn, R = Dyn>", "SetSpace<D>", "composite-lattice"),
):
    symbol = f"isl_{stem}_get_domain_space"
    CORE_DOMAIN_SPACE_SYMBOLS.append(symbol)
    domain = "S" if stem == "pw_aff" else "D"
    core_inspection(
        symbol,
        target_type,
        "domain_space",
        f"pub fn domain_space(&self) -> {return_type}",
        receiver="&self",
        ownership="borrows self and returns an owned typed domain-space handle",
        tuple_equation=f"{domain} -> {return_type}",
        component=component,
        oracle_id="core.domain_inspection",
        rationale="The homogeneous function domain is a set space and preserves its tuple descriptor exactly.",
    )
CORE_DOMAIN_SPACE_SYMBOLS.append("isl_multi_union_pw_aff_get_domain_space")
add(
    "isl_multi_union_pw_aff_get_domain_space",
    excluded(
        "MultiUnionPwAff has heterogeneous explicit domains, while the template getter merely derives parameters from its set-shaped result space; use domain() or space().params()."
    ),
)


CORE_DEPENDENCY_SYMBOLS: list[str] = []
for symbol, target_type, item, signature, equation, component, fallibility, rationale in (
    ("isl_map_involves_dims", "Map<D = Dyn, R = Dyn>", "involves_dims", "pub fn involves_dims(&self, dim: MapDim, range: impl RangeBounds<usize>) -> bool", "(D, R) -> bool", "core-representations", "contract panic for invalid bounds or an inapplicable dimension selector", "Inspect direct and local-division dependencies through the map-specific selector."),
    ("isl_multi_aff_involves_dims", "MultiAff<D = Dyn, R = Dyn>", "involves_dims", "pub fn involves_dims(&self, dim: MapDim, range: impl RangeBounds<usize>) -> bool", "(D, R) -> bool", "core-representations", "contract panic for invalid bounds or an inapplicable dimension selector", "Inspect whether any component depends on the selected relation dimensions."),
    ("isl_multi_pw_aff_involves_dims", "MultiPwAff<D = Dyn, R = Dyn>", "involves_dims", "pub fn involves_dims(&self, dim: MapDim, range: impl RangeBounds<usize>) -> bool", "(D, R) -> bool", "composite-lattice", "contract panic for invalid bounds or an inapplicable dimension selector", "Inspect whether any piecewise component depends on the selected relation dimensions."),
    ("isl_pw_aff_involves_dims", "PwAff<S = Dyn>", "involves_dims", "pub fn involves_dims(&self, dim: MapDim, range: impl RangeBounds<usize>) -> bool", "S -> bool", "composite-lattice", "contract panic for invalid bounds or an inapplicable dimension selector", "Inspect all pieces using the external scalar-function map vocabulary."),
    ("isl_pw_multi_aff_involves_dims", "PwMultiAff<D = Dyn, R = Dyn>", "involves_dims", "pub fn involves_dims(&self, dim: MapDim, range: impl RangeBounds<usize>) -> bool", "(D, R) -> bool", "composite-lattice", "contract panic for invalid bounds or an inapplicable dimension selector", "Inspect every piece and component using the homogeneous function map vocabulary."),
    ("isl_set_involves_dims", "Set<S = Dyn>", "involves_dims", "pub fn involves_dims(&self, dim: SetDim, range: impl RangeBounds<usize>) -> bool", "S -> bool", "core-representations", "contract panic for invalid bounds or an inapplicable dimension selector", "Inspect direct and local-division dependencies through the set-specific selector."),
    ("isl_union_map_involves_dims", "UnionMap<D = Dyn, R = Dyn>", "involves_params", "pub fn involves_params(&self, range: impl RangeBounds<usize>) -> bool", "(D, R) -> bool", "composite-lattice", "contract panic for invalid parameter bounds", "C admits only parameters for heterogeneous union members, so the Rust method is structurally parameter-only."),
    ("isl_multi_aff_involves_locals", "MultiAff<D = Dyn, R = Dyn>", "involves_locals", "pub fn involves_locals(&self) -> bool", "(D, R) -> bool", "core-representations", "infallible", "Report whether any affine component uses integer local divisions."),
    ("isl_pw_multi_aff_involves_locals", "PwMultiAff<D = Dyn, R = Dyn>", "involves_locals", "pub fn involves_locals(&self) -> bool", "(D, R) -> bool", "composite-lattice", "infallible", "Report whether any piece/component uses integer local divisions."),
    ("isl_set_involves_locals", "Set<S = Dyn>", "involves_locals", "pub fn involves_locals(&self) -> bool", "S -> bool", "core-representations", "infallible", "Keep the direct representation query for existential integer divisions."),
    ("isl_union_pw_multi_aff_involves_locals", "UnionPwMultiAff<D = Dyn, R = Dyn>", "involves_locals", "pub fn involves_locals(&self) -> bool", "(D, R) -> bool", "composite-lattice", "infallible", "Report whether any heterogeneous member uses integer local divisions."),
):
    CORE_DEPENDENCY_SYMBOLS.append(symbol)
    core_inspection(
        symbol,
        target_type,
        item,
        signature,
        receiver="&self",
        ownership="borrows self",
        tuple_equation=equation,
        component=component,
        oracle_id="core.dependency_inspection",
        rationale=rationale,
        fallibility=fallibility,
        error_type="Never" if fallibility == "infallible" else "panic(contract)",
    )
for stem, target_type, equation in (
    ("multi_aff", "MultiAff<D = Dyn, R = Dyn>", "(D, R)"),
    ("multi_pw_aff", "MultiPwAff<D = Dyn, R = Dyn>", "(D, R)"),
    ("multi_union_pw_aff", "MultiUnionPwAff<D = Dyn, R = Dyn>", "(D, R)"),
    ("pw_aff", "PwAff<S = Dyn>", "S"),
    ("pw_multi_aff", "PwMultiAff<D = Dyn, R = Dyn>", "(D, R)"),
    ("union_pw_aff", "UnionPwAff<S = Dyn>", "S"),
    ("union_pw_multi_aff", "UnionPwMultiAff<D = Dyn, R = Dyn>", "(D, R)"),
):
    symbol = f"isl_{stem}_involves_nan"
    CORE_DEPENDENCY_SYMBOLS.append(symbol)
    core_inspection(
        symbol,
        target_type,
        "involves_nan",
        "pub fn involves_nan(&self) -> bool",
        receiver="&self",
        ownership="borrows self",
        tuple_equation=f"{equation} -> bool",
        component="composite-lattice",
        oracle_id="core.dependency_inspection",
        rationale="Preserve the aggregate NaN-presence query across all components and pieces.",
    )
for stem, target_type, equation in (
    ("multi_pw_aff", "MultiPwAff<D = Dyn, R = Dyn>", "(D, R)"),
    ("pw_aff", "PwAff<S = Dyn>", "S"),
    ("pw_multi_aff", "PwMultiAff<D = Dyn, R = Dyn>", "(D, R)"),
):
    symbol = f"isl_{stem}_involves_param_id"
    CORE_DEPENDENCY_SYMBOLS.append(symbol)
    core_inspection(
        symbol,
        target_type,
        "involves_param",
        "pub fn involves_param(&self, id: &Id) -> bool",
        receiver="&self",
        ownership="borrows self and Id",
        tuple_equation=f"{equation} -> bool",
        component="composite-lattice",
        oracle_id="core.dependency_inspection",
        rationale="Use context-local Id identity for the direct parameter-dependency query.",
        fallibility="contract panic for a mixed-context or non-parameter Id",
        error_type="panic(contract)",
    )
CORE_DEPENDENCY_SYMBOLS.append("isl_multi_pw_aff_involves_param_id_list")
core_inspection(
    "isl_multi_pw_aff_involves_param_id_list",
    "MultiPwAff<D = Dyn, R = Dyn>",
    "involves_any_param",
    "pub fn involves_any_param<'a>(&self, ids: impl IntoIterator<Item = &'a Id>) -> bool",
    receiver="&self",
    ownership="borrows self and each Id from the iterator",
    tuple_equation="(D, R) -> bool",
    component="composite-lattice",
    oracle_id="core.dependency_inspection",
    rationale="Replace IdList with IntoIterator while preserving identity-based any-parameter dependency semantics.",
    fallibility="contract panic for a mixed-context or non-parameter Id",
    error_type="panic(contract)",
)
for symbol, target_type, equation, component in (
    ("isl_multi_aff_plain_cmp", "MultiAff<D = Dyn, R = Dyn>", "(D, R)", "core-representations"),
    ("isl_pw_aff_plain_cmp", "PwAff<S = Dyn>", "S", "composite-lattice"),
    ("isl_set_plain_cmp", "Set<S = Dyn>", "S", "core-representations"),
):
    CORE_DEPENDENCY_SYMBOLS.append(symbol)
    value_type = target_type.split("<", 1)[0] + ("<D, R>" if "D =" in target_type else "<S>")
    core_inspection(
        symbol,
        target_type,
        "structural_cmp",
        f"pub fn structural_cmp(&self, other: &{value_type}) -> Ordering",
        receiver="&self",
        ownership="borrows both values",
        tuple_equation=f"{equation} x {equation} -> Ordering",
        component=component,
        oracle_id="core.structural_order",
        rationale="Keep the deterministic representation order as a named method; it is not semantic Ord and performs no alignment.",
        fallibility="contract panic for incompatible contexts or spaces",
        error_type="panic(contract)",
    )


CORE_RESET_USER_SYMBOLS: list[str] = []
for stem, target_type, signature, equation, component in (
    ("map", "Map<Dyn, Dyn>", "impl Map<Dyn, Dyn> { pub fn reset_user(self) -> Map<Dyn, Dyn>; }", "(Dyn, Dyn) -> (Dyn, Dyn)", "core-representations"),
    ("multi_aff", "MultiAff<Dyn, Dyn>", "impl MultiAff<Dyn, Dyn> { pub fn reset_user(self) -> MultiAff<Dyn, Dyn>; }", "(Dyn, Dyn) -> (Dyn, Dyn)", "core-representations"),
    ("multi_pw_aff", "MultiPwAff<Dyn, Dyn>", "impl MultiPwAff<Dyn, Dyn> { pub fn reset_user(self) -> MultiPwAff<Dyn, Dyn>; }", "(Dyn, Dyn) -> (Dyn, Dyn)", "composite-lattice"),
    ("multi_union_pw_aff", "MultiUnionPwAff<Dyn, Dyn>", "impl MultiUnionPwAff<Dyn, Dyn> { pub fn reset_user(self) -> MultiUnionPwAff<Dyn, Dyn>; }", "(Dyn, Dyn) -> (Dyn, Dyn)", "composite-lattice"),
    ("pw_aff", "PwAff<Dyn>", "impl PwAff<Dyn> { pub fn reset_user(self) -> PwAff<Dyn>; }", "Dyn -> Dyn", "composite-lattice"),
    ("pw_multi_aff", "PwMultiAff<Dyn, Dyn>", "impl PwMultiAff<Dyn, Dyn> { pub fn reset_user(self) -> PwMultiAff<Dyn, Dyn>; }", "(Dyn, Dyn) -> (Dyn, Dyn)", "composite-lattice"),
    ("set", "Set<Dyn>", "impl Set<Dyn> { pub fn reset_user(self) -> Set<Dyn>; }", "Dyn -> Dyn", "core-representations"),
    ("union_map", "UnionMap<Dyn, Dyn>", "impl UnionMap<Dyn, Dyn> { pub fn reset_user(self) -> UnionMap<Dyn, Dyn>; }", "(Dyn, Dyn) -> (Dyn, Dyn)", "composite-lattice"),
    ("union_pw_aff", "UnionPwAff<Dyn>", "impl UnionPwAff<Dyn> { pub fn reset_user(self) -> UnionPwAff<Dyn>; }", "Dyn -> Dyn", "composite-lattice"),
    ("union_pw_multi_aff", "UnionPwMultiAff<Dyn, Dyn>", "impl UnionPwMultiAff<Dyn, Dyn> { pub fn reset_user(self) -> UnionPwMultiAff<Dyn, Dyn>; }", "(Dyn, Dyn) -> (Dyn, Dyn)", "composite-lattice"),
    ("union_set", "UnionSet<Dyn>", "impl UnionSet<Dyn> { pub fn reset_user(self) -> UnionSet<Dyn>; }", "Dyn -> Dyn", "composite-lattice"),
):
    symbol = f"isl_{stem}_reset_user"
    CORE_RESET_USER_SYMBOLS.append(symbol)
    add(
        symbol,
        supported(
            target_type,
            "reset_user",
            signature,
            receiver="self",
            ownership="consumes self and returns the owned value with payload-bearing Ids replaced",
            tuple_equation=equation,
            weakening="none; every tuple endpoint must already be Dyn through explicit caller erasure",
            component=component,
            phase="2" if component == "core-representations" else "3",
            oracle_id="core.reset_user",
            rationale="Exact schemas may inspect context-local tuple Id payloads, so recursively stripping user data requires explicit full erasure.",
        ),
    )


CORE_ARTIFACT_SYMBOLS: list[str] = []
for symbol, rationale in {
    "isl_aff_get_hash": "The C representation hash is not a semantic Rust Hash contract; keep it private to internal hash tables.",
    "isl_map_get_hash": "The C representation hash is not a semantic Rust Hash contract; keep it private to internal hash tables.",
    "isl_multi_pw_aff_get_hash": "The C representation hash is not a semantic Rust Hash contract; keep it private to internal hash tables.",
    "isl_pw_aff_get_hash": "The C representation hash is not a semantic Rust Hash contract; keep it private to internal hash tables.",
    "isl_set_get_hash": "The C representation hash is not a semantic Rust Hash contract; keep it private to internal hash tables.",
    "isl_union_map_get_hash": "The C representation hash is not a semantic Rust Hash contract; keep it private to internal hash tables.",
    "isl_union_set_get_hash": "The C representation hash is not a semantic Rust Hash contract; keep it private to internal hash tables.",
    "isl_basic_map_print_internal": "Debug formatting owns diagnostics; the private constraint-layout printer is not a stable public format.",
    "isl_basic_set_print_internal": "Debug formatting owns diagnostics; the private constraint-layout printer is not a stable public format.",
    "isl_map_print_internal": "Debug formatting owns diagnostics; the private disjunct-layout printer is not a stable public format.",
    "isl_set_print_internal": "Debug formatting owns diagnostics; the private disjunct-layout printer is not a stable public format.",
    "isl_basic_map_read_from_file": "Parse::parse over caller-read UTF-8 owns textual construction; raw FILE plumbing is not public Rust API.",
    "isl_basic_set_read_from_file": "Parse::parse over caller-read UTF-8 owns textual construction; raw FILE plumbing is not public Rust API.",
    "isl_map_read_from_file": "Parse::parse over caller-read UTF-8 owns textual construction; raw FILE plumbing is not public Rust API.",
    "isl_set_read_from_file": "Parse::parse over caller-read UTF-8 owns textual construction; raw FILE plumbing is not public Rust API.",
    "isl_union_map_read_from_file": "Parse::parse over caller-read UTF-8 owns textual construction; raw FILE plumbing is not public Rust API.",
    "isl_union_set_read_from_file": "Parse::parse over caller-read UTF-8 owns textual construction; raw FILE plumbing is not public Rust API.",
    "isl_aff_to_list": "A one-element public list wrapper becomes ordinary vec![aff] and needs no duplicate method.",
    "isl_basic_map_to_list": "A one-element public list wrapper becomes ordinary vec![basic_map] and needs no duplicate method.",
    "isl_basic_set_to_list": "A one-element public list wrapper becomes ordinary vec![basic_set] and needs no duplicate method.",
    "isl_map_to_list": "A one-element public list wrapper becomes ordinary vec![map] and needs no duplicate method.",
    "isl_pw_aff_to_list": "A one-element public list wrapper becomes ordinary vec![pw_aff] and needs no duplicate method.",
    "isl_pw_multi_aff_to_list": "A one-element public list wrapper becomes ordinary vec![pw_multi_aff] and needs no duplicate method.",
    "isl_set_to_list": "A one-element public list wrapper becomes ordinary vec![set] and needs no duplicate method.",
    "isl_union_map_to_list": "A one-element public list wrapper becomes ordinary vec![union_map] and needs no duplicate method.",
    "isl_union_pw_aff_to_list": "A one-element public list wrapper becomes ordinary vec![union_pw_aff] and needs no duplicate method.",
    "isl_union_pw_multi_aff_to_list": "A one-element public list wrapper becomes ordinary vec![union_pw_multi_aff] and needs no duplicate method.",
    "isl_union_set_to_list": "A one-element public list wrapper becomes ordinary vec![union_set] and needs no duplicate method.",
    "isl_map_get_basic_map_list": "Map::basic_maps already exposes the semantic disjunct collection as an exact-size iterator.",
    "isl_set_get_basic_set_list": "Set::basic_sets already exposes the semantic disjunct collection as an exact-size iterator.",
    "isl_union_map_get_map_list": "UnionMap::maps already exposes homogeneous members as an exact-size iterator.",
    "isl_union_pw_aff_get_pw_aff_list": "UnionPwAff::pw_affs already exposes homogeneous members as an exact-size iterator.",
    "isl_union_pw_multi_aff_get_pw_multi_aff_list": "UnionPwMultiAff::pw_multi_affs already exposes homogeneous members as an exact-size iterator.",
    "isl_union_set_get_set_list": "UnionSet::sets already exposes homogeneous members as an exact-size iterator.",
    "isl_union_set_get_basic_set_list": "Use union_set.sets().flat_map(Set::basic_sets); no materialized public list or duplicate traversal is retained.",
}.items():
    CORE_ARTIFACT_SYMBOLS.append(symbol)
    add(symbol, excluded(rationale))


CORE_RESTRICTION_SYMBOLS: list[str] = []


def core_restriction(
    symbol: str,
    target_type: str,
    item: str,
    signature: str,
    *,
    tuple_equation: str,
    parameter_alignment: str,
    rationale: str,
) -> None:
    CORE_RESTRICTION_SYMBOLS.append(symbol)
    add(
        symbol,
        supported(
            target_type,
            item,
            signature,
            receiver="self",
            ownership="consumes self and the context/restriction operand; returns the owned transformed value",
            tuple_equation=tuple_equation,
            fallibility="contract panic for incompatible contexts/spaces or unnamed alignment parameters; cancellation/quota unwind",
            error_type="panic(contract); cancellation/quota unwind",
            parameter_alignment=parameter_alignment,
            component="feasibility-normalization",
            phase="4",
            oracle_id="core.restriction_algebra",
            rationale=rationale,
        ),
    )


STANDARD_RESTRICTION_SPECS = {
    "aff": (
        "Aff<S = Dyn>",
        "Aff<S>",
        "S",
        "none; equal domain space and parameter order required",
        (
            ("gist", "gist", "context", "Set<S>"),
            ("gist_params", "gist_params", "context", "Set<Anonymous>"),
        ),
    ),
    "basic_map": (
        "BasicMap<D = Dyn, R = Dyn>",
        "BasicMap<D, R>",
        "(D, R)",
        "none; equal parameters and applicable tuple spaces required",
        (
            ("gist", "gist", "context", "BasicMap<D, R>"),
            ("gist_domain", "gist_domain", "context", "BasicSet<D>"),
            ("intersect", "intersect", "other", "BasicMap<D, R>"),
            ("intersect_domain", "intersect_domain", "domain", "BasicSet<D>"),
            ("intersect_params", "intersect_params", "params", "BasicSet<Anonymous>"),
            ("intersect_range", "intersect_range", "range", "BasicSet<R>"),
        ),
    ),
    "basic_set": (
        "BasicSet<S = Dyn>",
        "BasicSet<S>",
        "S",
        "none; equal parameters and set tuple space required",
        (
            ("gist", "gist", "context", "BasicSet<S>"),
            ("intersect", "intersect", "other", "BasicSet<S>"),
            ("intersect_params", "intersect_params", "params", "BasicSet<Anonymous>"),
        ),
    ),
    "map": (
        "Map<D = Dyn, R = Dyn>",
        "Map<D, R>",
        "(D, R)",
        "implicit named-parameter alignment",
        (
            ("gist", "gist", "context", "Map<D, R>"),
            ("gist_domain", "gist_domain", "context", "Set<D>"),
            ("gist_params", "gist_params", "context", "Set<Anonymous>"),
            ("gist_range", "gist_range", "context", "Set<R>"),
            ("intersect", "intersect", "other", "Map<D, R>"),
            ("intersect_domain", "intersect_domain", "domain", "Set<D>"),
            ("intersect_params", "intersect_params", "params", "Set<Anonymous>"),
            ("intersect_range", "intersect_range", "range", "Set<R>"),
            ("subtract", "subtract", "other", "Map<D, R>"),
            ("subtract_domain", "subtract_domain", "domain", "Set<D>"),
            ("subtract_range", "subtract_range", "range", "Set<R>"),
        ),
    ),
    "multi_aff": (
        "MultiAff<D = Dyn, R = Dyn>",
        "MultiAff<D, R>",
        "(D, R)",
        "implicit named-parameter alignment",
        (
            ("gist", "gist", "context", "Set<D>"),
            ("gist_params", "gist_params", "context", "Set<Anonymous>"),
        ),
    ),
    "multi_pw_aff": (
        "MultiPwAff<D = Dyn, R = Dyn>",
        "MultiPwAff<D, R>",
        "(D, R)",
        "implicit named-parameter alignment",
        (
            ("gist", "gist", "context", "Set<D>"),
            ("gist_params", "gist_params", "context", "Set<Anonymous>"),
            ("intersect_domain", "intersect_domain", "domain", "Set<D>"),
            ("intersect_params", "intersect_params", "params", "Set<Anonymous>"),
        ),
    ),
    "multi_union_pw_aff": (
        "MultiUnionPwAff<D = Dyn, R = Dyn>",
        "MultiUnionPwAff<D, R>",
        "(D, R)",
        "implicit named-parameter alignment",
        (
            ("gist", "gist", "context", "UnionSet<D>"),
            ("gist_params", "gist_params", "context", "Set<Anonymous>"),
            ("intersect_domain", "intersect_domain", "domain", "UnionSet<D>"),
            ("intersect_params", "intersect_params", "params", "Set<Anonymous>"),
            ("intersect_range", "intersect_range", "range", "Set<R>"),
        ),
    ),
    "pw_aff": (
        "PwAff<S = Dyn>",
        "PwAff<S>",
        "S",
        "implicit named-parameter alignment",
        (
            ("gist", "gist", "context", "Set<S>"),
            ("gist_params", "gist_params", "context", "Set<Anonymous>"),
            ("intersect_domain", "intersect_domain", "domain", "Set<S>"),
            ("intersect_params", "intersect_params", "params", "Set<Anonymous>"),
            ("subtract_domain", "subtract_domain", "domain", "Set<S>"),
        ),
    ),
    "pw_multi_aff": (
        "PwMultiAff<D = Dyn, R = Dyn>",
        "PwMultiAff<D, R>",
        "(D, R)",
        "implicit named-parameter alignment",
        (
            ("gist", "gist", "context", "Set<D>"),
            ("gist_params", "gist_params", "context", "Set<Anonymous>"),
            ("intersect_domain", "intersect_domain", "domain", "Set<D>"),
            ("intersect_params", "intersect_params", "params", "Set<Anonymous>"),
            ("subtract_domain", "subtract_domain", "domain", "Set<D>"),
        ),
    ),
    "set": (
        "Set<S = Dyn>",
        "Set<S>",
        "S",
        "implicit named-parameter alignment",
        (
            ("gist", "gist", "context", "Set<S>"),
            ("gist_params", "gist_params", "context", "Set<Anonymous>"),
            ("intersect", "intersect", "other", "Set<S>"),
            ("intersect_params", "intersect_params", "params", "Set<Anonymous>"),
            ("subtract", "subtract", "other", "Set<S>"),
        ),
    ),
    "union_map": (
        "UnionMap<D = Dyn, R = Dyn>",
        "UnionMap<D, R>",
        "(D, R)",
        "implicit named-parameter alignment",
        (
            ("gist", "gist", "context", "UnionMap<D, R>"),
            ("gist_domain", "gist_domain", "context", "UnionSet<D>"),
            ("gist_params", "gist_params", "context", "Set<Anonymous>"),
            ("gist_range", "gist_range", "context", "UnionSet<R>"),
            ("intersect", "intersect", "other", "UnionMap<D, R>"),
            ("intersect_domain", "intersect_domain", "domain", "UnionSet<D>"),
            ("intersect_params", "intersect_params", "params", "Set<Anonymous>"),
            ("intersect_range", "intersect_range", "range", "UnionSet<R>"),
            ("subtract", "subtract", "other", "UnionMap<D, R>"),
            ("subtract_domain", "subtract_domain", "domain", "UnionSet<D>"),
            ("subtract_range", "subtract_range", "range", "UnionSet<R>"),
        ),
    ),
    "union_pw_aff": (
        "UnionPwAff<S = Dyn>",
        "UnionPwAff<S>",
        "S",
        "implicit named-parameter alignment",
        (
            ("gist", "gist", "context", "UnionSet<S>"),
            ("gist_params", "gist_params", "context", "Set<Anonymous>"),
            ("intersect_domain", "intersect_domain", "domain", "UnionSet<S>"),
            ("intersect_params", "intersect_params", "params", "Set<Anonymous>"),
            ("subtract_domain", "subtract_domain", "domain", "UnionSet<S>"),
        ),
    ),
    "union_pw_multi_aff": (
        "UnionPwMultiAff<D = Dyn, R = Dyn>",
        "UnionPwMultiAff<D, R>",
        "(D, R)",
        "implicit named-parameter alignment",
        (
            ("gist", "gist", "context", "UnionSet<D>"),
            ("gist_params", "gist_params", "context", "Set<Anonymous>"),
            ("intersect_domain", "intersect_domain", "domain", "UnionSet<D>"),
            ("intersect_params", "intersect_params", "params", "Set<Anonymous>"),
            ("subtract_domain", "subtract_domain", "domain", "UnionSet<D>"),
        ),
    ),
    "union_set": (
        "UnionSet<S = Dyn>",
        "UnionSet<S>",
        "S",
        "implicit named-parameter alignment",
        (
            ("gist", "gist", "context", "UnionSet<S>"),
            ("gist_params", "gist_params", "context", "Set<Anonymous>"),
            ("intersect", "intersect", "other", "UnionSet<S>"),
            ("intersect_params", "intersect_params", "params", "Set<Anonymous>"),
            ("subtract", "subtract", "other", "UnionSet<S>"),
        ),
    ),
}
for stem, spec in STANDARD_RESTRICTION_SPECS.items():
    target_type, return_type, equation, alignment, operations = spec
    for suffix, item, arg_name, arg_type in operations:
        symbol = f"isl_{stem}_{suffix}"
        if suffix.startswith("gist"):
            rationale = "Simplify the value under the supplied context without changing its denotation on that context or its tuple descriptors."
        elif suffix.startswith("intersect"):
            rationale = "Restrict the selected semantic domain while preserving every tuple descriptor and exact named-parameter alignment behavior."
        else:
            rationale = "Subtract the selected semantic domain while preserving tuple descriptors and the exact disjunctive result."
        core_restriction(
            symbol,
            target_type,
            item,
            f"pub fn {item}(self, {arg_name}: {arg_type}) -> {return_type}",
            tuple_equation=f"{equation} x {arg_type} -> {equation}",
            parameter_alignment=alignment,
            rationale=rationale,
        )


PAIR_RESTRICTION_SPECS = (
    ("isl_map_intersect_domain_factor_domain", "Map<Pair<A, B>, C>", "intersect_domain_factor_domain", "impl<A, B, C> Map<Pair<A, B>, C> { pub fn intersect_domain_factor_domain(self, factor: Map<A, C>) -> Map<Pair<A, B>, C>; }", "Map<Pair<A, B>, C> x Map<A, C> -> Map<Pair<A, B>, C>"),
    ("isl_map_intersect_domain_factor_range", "Map<Pair<A, B>, C>", "intersect_domain_factor_range", "impl<A, B, C> Map<Pair<A, B>, C> { pub fn intersect_domain_factor_range(self, factor: Map<B, C>) -> Map<Pair<A, B>, C>; }", "Map<Pair<A, B>, C> x Map<B, C> -> Map<Pair<A, B>, C>"),
    ("isl_map_intersect_domain_wrapped_domain", "Map<Pair<A, B>, C>", "intersect_domain_wrapped_domain", "impl<A, B, C> Map<Pair<A, B>, C> { pub fn intersect_domain_wrapped_domain(self, domain: Set<A>) -> Map<Pair<A, B>, C>; }", "Map<Pair<A, B>, C> x Set<A> -> Map<Pair<A, B>, C>"),
    ("isl_map_intersect_range_factor_domain", "Map<A, Pair<B, C>>", "intersect_range_factor_domain", "impl<A, B, C> Map<A, Pair<B, C>> { pub fn intersect_range_factor_domain(self, factor: Map<A, B>) -> Map<A, Pair<B, C>>; }", "Map<A, Pair<B, C>> x Map<A, B> -> Map<A, Pair<B, C>>"),
    ("isl_map_intersect_range_factor_range", "Map<A, Pair<B, C>>", "intersect_range_factor_range", "impl<A, B, C> Map<A, Pair<B, C>> { pub fn intersect_range_factor_range(self, factor: Map<A, C>) -> Map<A, Pair<B, C>>; }", "Map<A, Pair<B, C>> x Map<A, C> -> Map<A, Pair<B, C>>"),
    ("isl_map_intersect_range_wrapped_domain", "Map<A, Pair<B, C>>", "intersect_range_wrapped_domain", "impl<A, B, C> Map<A, Pair<B, C>> { pub fn intersect_range_wrapped_domain(self, domain: Set<B>) -> Map<A, Pair<B, C>>; }", "Map<A, Pair<B, C>> x Set<B> -> Map<A, Pair<B, C>>"),
    ("isl_pw_aff_intersect_domain_wrapped_domain", "PwAff<Pair<A, B>>", "intersect_domain_wrapped_domain", "impl<A, B> PwAff<Pair<A, B>> { pub fn intersect_domain_wrapped_domain(self, domain: Set<A>) -> PwAff<Pair<A, B>>; }", "PwAff<Pair<A, B>> x Set<A> -> PwAff<Pair<A, B>>"),
    ("isl_pw_aff_intersect_domain_wrapped_range", "PwAff<Pair<A, B>>", "intersect_domain_wrapped_range", "impl<A, B> PwAff<Pair<A, B>> { pub fn intersect_domain_wrapped_range(self, range: Set<B>) -> PwAff<Pair<A, B>>; }", "PwAff<Pair<A, B>> x Set<B> -> PwAff<Pair<A, B>>"),
    ("isl_pw_multi_aff_intersect_domain_wrapped_domain", "PwMultiAff<Pair<A, B>, R>", "intersect_domain_wrapped_domain", "impl<A, B, R> PwMultiAff<Pair<A, B>, R> { pub fn intersect_domain_wrapped_domain(self, domain: Set<A>) -> PwMultiAff<Pair<A, B>, R>; }", "PwMultiAff<Pair<A, B>, R> x Set<A> -> PwMultiAff<Pair<A, B>, R>"),
    ("isl_pw_multi_aff_intersect_domain_wrapped_range", "PwMultiAff<Pair<A, B>, R>", "intersect_domain_wrapped_range", "impl<A, B, R> PwMultiAff<Pair<A, B>, R> { pub fn intersect_domain_wrapped_range(self, range: Set<B>) -> PwMultiAff<Pair<A, B>, R>; }", "PwMultiAff<Pair<A, B>, R> x Set<B> -> PwMultiAff<Pair<A, B>, R>"),
    ("isl_set_intersect_factor_domain", "Set<Pair<A, B>>", "intersect_factor_domain", "impl<A, B> Set<Pair<A, B>> { pub fn intersect_factor_domain(self, domain: Set<A>) -> Set<Pair<A, B>>; }", "Set<Pair<A, B>> x Set<A> -> Set<Pair<A, B>>"),
    ("isl_set_intersect_factor_range", "Set<Pair<A, B>>", "intersect_factor_range", "impl<A, B> Set<Pair<A, B>> { pub fn intersect_factor_range(self, range: Set<B>) -> Set<Pair<A, B>>; }", "Set<Pair<A, B>> x Set<B> -> Set<Pair<A, B>>"),
    ("isl_union_map_intersect_domain_factor_domain", "UnionMap<Pair<A, B>, C>", "intersect_domain_factor_domain", "impl<A, B, C> UnionMap<Pair<A, B>, C> { pub fn intersect_domain_factor_domain(self, factor: UnionMap<A, C>) -> UnionMap<Pair<A, B>, C>; }", "UnionMap<Pair<A, B>, C> x UnionMap<A, C> -> UnionMap<Pair<A, B>, C>"),
    ("isl_union_map_intersect_domain_factor_range", "UnionMap<Pair<A, B>, C>", "intersect_domain_factor_range", "impl<A, B, C> UnionMap<Pair<A, B>, C> { pub fn intersect_domain_factor_range(self, factor: UnionMap<B, C>) -> UnionMap<Pair<A, B>, C>; }", "UnionMap<Pair<A, B>, C> x UnionMap<B, C> -> UnionMap<Pair<A, B>, C>"),
    ("isl_union_map_intersect_domain_wrapped_domain_union_set", "UnionMap<Pair<A, B>, C>", "intersect_domain_wrapped_domain", "impl<A, B, C> UnionMap<Pair<A, B>, C> { pub fn intersect_domain_wrapped_domain(self, domain: UnionSet<A>) -> UnionMap<Pair<A, B>, C>; }", "UnionMap<Pair<A, B>, C> x UnionSet<A> -> UnionMap<Pair<A, B>, C>"),
    ("isl_union_map_intersect_range_factor_domain", "UnionMap<A, Pair<B, C>>", "intersect_range_factor_domain", "impl<A, B, C> UnionMap<A, Pair<B, C>> { pub fn intersect_range_factor_domain(self, factor: UnionMap<A, B>) -> UnionMap<A, Pair<B, C>>; }", "UnionMap<A, Pair<B, C>> x UnionMap<A, B> -> UnionMap<A, Pair<B, C>>"),
    ("isl_union_map_intersect_range_factor_range", "UnionMap<A, Pair<B, C>>", "intersect_range_factor_range", "impl<A, B, C> UnionMap<A, Pair<B, C>> { pub fn intersect_range_factor_range(self, factor: UnionMap<A, C>) -> UnionMap<A, Pair<B, C>>; }", "UnionMap<A, Pair<B, C>> x UnionMap<A, C> -> UnionMap<A, Pair<B, C>>"),
    ("isl_union_map_intersect_range_wrapped_domain_union_set", "UnionMap<A, Pair<B, C>>", "intersect_range_wrapped_domain", "impl<A, B, C> UnionMap<A, Pair<B, C>> { pub fn intersect_range_wrapped_domain(self, domain: UnionSet<B>) -> UnionMap<A, Pair<B, C>>; }", "UnionMap<A, Pair<B, C>> x UnionSet<B> -> UnionMap<A, Pair<B, C>>"),
    ("isl_union_pw_aff_intersect_domain_wrapped_domain", "UnionPwAff<Pair<A, B>>", "intersect_domain_wrapped_domain", "impl<A, B> UnionPwAff<Pair<A, B>> { pub fn intersect_domain_wrapped_domain(self, domain: UnionSet<A>) -> UnionPwAff<Pair<A, B>>; }", "UnionPwAff<Pair<A, B>> x UnionSet<A> -> UnionPwAff<Pair<A, B>>"),
    ("isl_union_pw_aff_intersect_domain_wrapped_range", "UnionPwAff<Pair<A, B>>", "intersect_domain_wrapped_range", "impl<A, B> UnionPwAff<Pair<A, B>> { pub fn intersect_domain_wrapped_range(self, range: UnionSet<B>) -> UnionPwAff<Pair<A, B>>; }", "UnionPwAff<Pair<A, B>> x UnionSet<B> -> UnionPwAff<Pair<A, B>>"),
    ("isl_union_pw_multi_aff_intersect_domain_wrapped_domain", "UnionPwMultiAff<Pair<A, B>, R>", "intersect_domain_wrapped_domain", "impl<A, B, R> UnionPwMultiAff<Pair<A, B>, R> { pub fn intersect_domain_wrapped_domain(self, domain: UnionSet<A>) -> UnionPwMultiAff<Pair<A, B>, R>; }", "UnionPwMultiAff<Pair<A, B>, R> x UnionSet<A> -> UnionPwMultiAff<Pair<A, B>, R>"),
    ("isl_union_pw_multi_aff_intersect_domain_wrapped_range", "UnionPwMultiAff<Pair<A, B>, R>", "intersect_domain_wrapped_range", "impl<A, B, R> UnionPwMultiAff<Pair<A, B>, R> { pub fn intersect_domain_wrapped_range(self, range: UnionSet<B>) -> UnionPwMultiAff<Pair<A, B>, R>; }", "UnionPwMultiAff<Pair<A, B>, R> x UnionSet<B> -> UnionPwMultiAff<Pair<A, B>, R>"),
)
for symbol, target_type, item, signature, equation in PAIR_RESTRICTION_SPECS:
    core_restriction(
        symbol,
        target_type,
        item,
        signature,
        tuple_equation=equation,
        parameter_alignment="implicit named-parameter alignment",
        rationale="Preserve the C factor-specific restriction exactly and make the required nested tuple equation explicit with Pair.",
    )


for symbol, rationale in {
    "isl_map_gist_basic_map": "Map::gist owns semantic context simplification; callers may convert a BasicMap context without a second public method.",
    "isl_set_gist_basic_set": "Set::gist owns semantic context simplification; callers may convert a BasicSet context without a second public method.",
    "isl_union_map_intersect_domain_space": "Use intersect_domain with a UnionSet universe built from the desired SetSpace; raw dynamic Space overloads are not retained.",
    "isl_union_map_intersect_domain_union_set": "UnionMap::intersect_domain owns this exact C overload alias.",
    "isl_union_map_intersect_range_space": "Use intersect_range with a UnionSet universe built from the desired SetSpace; raw dynamic Space overloads are not retained.",
    "isl_union_map_intersect_range_union_set": "UnionMap::intersect_range owns this exact C overload alias.",
    "isl_union_pw_aff_intersect_domain_space": "Use intersect_domain with a UnionSet universe; raw dynamic Space overloads are not retained.",
    "isl_union_pw_aff_intersect_domain_union_set": "UnionPwAff::intersect_domain owns this exact C overload alias.",
    "isl_union_pw_aff_subtract_domain_space": "Use subtract_domain with a UnionSet universe; raw dynamic Space overloads are not retained.",
    "isl_union_pw_aff_subtract_domain_union_set": "UnionPwAff::subtract_domain owns this exact C overload alias.",
    "isl_union_pw_multi_aff_intersect_domain_space": "Use intersect_domain with a UnionSet universe; raw dynamic Space overloads are not retained.",
    "isl_union_pw_multi_aff_intersect_domain_union_set": "UnionPwMultiAff::intersect_domain owns this exact C overload alias.",
    "isl_union_pw_multi_aff_subtract_domain_space": "Use subtract_domain with a UnionSet universe; raw dynamic Space overloads are not retained.",
    "isl_union_pw_multi_aff_subtract_domain_union_set": "UnionPwMultiAff::subtract_domain owns this exact C overload alias.",
}.items():
    CORE_RESTRICTION_SYMBOLS.append(symbol)
    add(symbol, excluded(rationale))


CORE_CONVERSION_SYMBOLS: list[str] = []


def core_conversion(
    symbol: str,
    target_type: str,
    item: str,
    signature: str,
    *,
    receiver: str,
    ownership: str,
    tuple_equation: str,
    component: str,
    phase: str,
    rationale: str,
    fallibility: str = "infallible",
    error_type: str = "Never",
    parameter_alignment: str = "none",
    oracle_id: str = "core.conversion",
) -> None:
    CORE_CONVERSION_SYMBOLS.append(symbol)
    add(
        symbol,
        supported(
            target_type,
            item,
            signature,
            receiver=receiver,
            ownership=ownership,
            tuple_equation=tuple_equation,
            fallibility=fallibility,
            error_type=error_type,
            parameter_alignment=parameter_alignment,
            component=component,
            phase=phase,
            oracle_id=oracle_id,
            rationale=rationale,
        ),
    )


INFALLIBLE_CONVERSION_SPECS = (
    ("isl_map_from_basic_map", "Map<D = Dyn, R = Dyn>", "BasicMap<D, R>", "Map<D, R>", "core-representations", "2"),
    ("isl_set_from_basic_set", "Set<S = Dyn>", "BasicSet<S>", "Set<S>", "core-representations", "2"),
    ("isl_union_map_from_basic_map", "UnionMap<D = Dyn, R = Dyn>", "BasicMap<D, R>", "UnionMap<D, R>", "composite-lattice", "3"),
    ("isl_union_map_from_map", "UnionMap<D = Dyn, R = Dyn>", "Map<D, R>", "UnionMap<D, R>", "composite-lattice", "3"),
    ("isl_union_set_from_basic_set", "UnionSet<S = Dyn>", "BasicSet<S>", "UnionSet<S>", "composite-lattice", "3"),
    ("isl_union_set_from_set", "UnionSet<S = Dyn>", "Set<S>", "UnionSet<S>", "composite-lattice", "3"),
    ("isl_basic_set_from_point", "BasicSet<S = Dyn>", "Point<S>", "BasicSet<S>", "core-representations", "2"),
    ("isl_set_from_point", "Set<S = Dyn>", "Point<S>", "Set<S>", "core-representations", "2"),
    ("isl_union_set_from_point", "UnionSet<S = Dyn>", "Point<S>", "UnionSet<S>", "composite-lattice", "3"),
    ("isl_pw_aff_from_aff", "PwAff<S = Dyn>", "Aff<S>", "PwAff<S>", "composite-lattice", "3"),
    ("isl_union_pw_aff_from_aff", "UnionPwAff<S = Dyn>", "Aff<S>", "UnionPwAff<S>", "composite-lattice", "3"),
    ("isl_union_pw_aff_from_pw_aff", "UnionPwAff<S = Dyn>", "PwAff<S>", "UnionPwAff<S>", "composite-lattice", "3"),
    ("isl_multi_aff_from_aff", "MultiAff<D = Dyn, R = Dyn>", "Aff<D>", "MultiAff<D, Anonymous>", "core-representations", "2"),
    ("isl_multi_pw_aff_from_aff", "MultiPwAff<D = Dyn, R = Dyn>", "Aff<D>", "MultiPwAff<D, Anonymous>", "composite-lattice", "3"),
    ("isl_multi_pw_aff_from_multi_aff", "MultiPwAff<D = Dyn, R = Dyn>", "MultiAff<D, R>", "MultiPwAff<D, R>", "composite-lattice", "3"),
    ("isl_multi_pw_aff_from_pw_aff", "MultiPwAff<D = Dyn, R = Dyn>", "PwAff<D>", "MultiPwAff<D, Anonymous>", "composite-lattice", "3"),
    ("isl_multi_pw_aff_from_pw_multi_aff", "MultiPwAff<D = Dyn, R = Dyn>", "PwMultiAff<D, R>", "MultiPwAff<D, R>", "composite-lattice", "3"),
    ("isl_pw_multi_aff_from_multi_aff", "PwMultiAff<D = Dyn, R = Dyn>", "MultiAff<D, R>", "PwMultiAff<D, R>", "composite-lattice", "3"),
    ("isl_pw_multi_aff_from_multi_pw_aff", "PwMultiAff<D = Dyn, R = Dyn>", "MultiPwAff<D, R>", "PwMultiAff<D, R>", "composite-lattice", "3"),
    ("isl_pw_multi_aff_from_pw_aff", "PwMultiAff<D = Dyn, R = Dyn>", "PwAff<D>", "PwMultiAff<D, Anonymous>", "composite-lattice", "3"),
    ("isl_multi_union_pw_aff_from_multi_aff", "MultiUnionPwAff<D = Dyn, R = Dyn>", "MultiAff<D, R>", "MultiUnionPwAff<D, R>", "composite-lattice", "3"),
    ("isl_multi_union_pw_aff_from_multi_pw_aff", "MultiUnionPwAff<D = Dyn, R = Dyn>", "MultiPwAff<D, R>", "MultiUnionPwAff<D, R>", "composite-lattice", "3"),
    ("isl_multi_union_pw_aff_from_union_pw_aff", "MultiUnionPwAff<D = Dyn, R = Dyn>", "UnionPwAff<D>", "MultiUnionPwAff<D, Anonymous>", "composite-lattice", "3"),
    ("isl_union_pw_multi_aff_from_aff", "UnionPwMultiAff<D = Dyn, R = Dyn>", "Aff<D>", "UnionPwMultiAff<D, Anonymous>", "composite-lattice", "3"),
    ("isl_union_pw_multi_aff_from_multi_aff", "UnionPwMultiAff<D = Dyn, R = Dyn>", "MultiAff<D, R>", "UnionPwMultiAff<D, R>", "composite-lattice", "3"),
    ("isl_union_pw_multi_aff_from_multi_union_pw_aff", "UnionPwMultiAff<D = Dyn, R = Dyn>", "MultiUnionPwAff<D, R>", "UnionPwMultiAff<D, R>", "composite-lattice", "3"),
    ("isl_union_pw_multi_aff_from_pw_multi_aff", "UnionPwMultiAff<D = Dyn, R = Dyn>", "PwMultiAff<D, R>", "UnionPwMultiAff<D, R>", "composite-lattice", "3"),
    ("isl_union_pw_multi_aff_from_union_pw_aff", "UnionPwMultiAff<D = Dyn, R = Dyn>", "UnionPwAff<D>", "UnionPwMultiAff<D, Anonymous>", "composite-lattice", "3"),
)
for symbol, target_type, source_type, return_type, component, phase in INFALLIBLE_CONVERSION_SPECS:
    item = f"From<{source_type}>::from"
    core_conversion(
        symbol,
        target_type,
        item,
        f"impl From<{source_type}> for {return_type}",
        receiver="trait impl",
        ownership="consumes the source value and returns the owned exact conversion",
        tuple_equation=f"{source_type} -> {return_type}",
        component=component,
        phase=phase,
        rationale="This conversion is exact and total; model it as Rust From while preserving every representable tuple descriptor.",
    )


NARROWING_CONVERSION_SPECS = (
    ("multi_pw_aff", "MultiPwAff<D = Dyn, R = Dyn>", "MultiAff<D, R>", "multi_aff"),
    ("pw_aff", "PwAff<S = Dyn>", "Aff<S>", "aff"),
    ("pw_multi_aff", "PwMultiAff<D = Dyn, R = Dyn>", "MultiAff<D, R>", "multi_aff"),
    ("union_map", "UnionMap<D = Dyn, R = Dyn>", "Map<D, R>", "map"),
    ("union_pw_multi_aff", "UnionPwMultiAff<D = Dyn, R = Dyn>", "PwMultiAff<D, R>", "pw_multi_aff"),
    ("union_set", "UnionSet<S = Dyn>", "Set<S>", "set"),
)
for stem, target_type, return_type, name in NARROWING_CONVERSION_SPECS:
    rust_type = target_type.split("<", 1)[0]
    generics = "<D, R>" if "D =" in target_type else "<S>"
    receiver_type = f"{rust_type}{generics}"
    isa_symbol = f"isl_{stem}_isa_{name}"
    as_symbol = f"isl_{stem}_as_{name}"
    CORE_CONVERSION_SYMBOLS.extend((isa_symbol, as_symbol))
    core_inspection(
        isa_symbol,
        target_type,
        f"is_{name}",
        f"pub fn is_{name}(&self) -> bool",
        receiver="&self",
        ownership="borrows self",
        tuple_equation=f"{receiver_type} -> bool",
        component="composite-lattice",
        oracle_id="core.conversion",
        rationale="Keep the cheap paired predicate for the consuming, non-lossy representation refinement.",
    )
    add(
        as_symbol,
        supported(
            target_type,
            f"try_into_{name}",
            f"pub fn try_into_{name}(self) -> Result<{return_type}, Self>",
            receiver="self",
            ownership="consumes self; returns the exact narrower value or the unchanged source on mismatch",
            tuple_equation=f"{receiver_type} -> Result<{return_type}, {receiver_type}>",
            fallibility="representation mismatch is returned non-lossily",
            error_type=receiver_type,
            component="composite-lattice",
            phase="3",
            oracle_id="core.conversion",
            rationale="Turn the C predicate-plus-consuming conversion pair into a non-lossy owned refinement without a new error type.",
        ),
    )


GRAPH_CONVERSION_SPECS = (
    ("isl_basic_map_from_aff", "Aff<S = Dyn>", "try_into_basic_map", "pub fn try_into_basic_map(self) -> Result<BasicMap<S, Anonymous>, Self>", "S -> BasicMap<S, Anonymous>", "core-representations", "2", "NaN affine expression"),
    ("isl_basic_map_from_multi_aff", "MultiAff<D = Dyn, R = Dyn>", "try_into_basic_map", "pub fn try_into_basic_map(self) -> Result<BasicMap<D, R>, Self>", "(D, R) -> BasicMap<D, R>", "core-representations", "2", "NaN component"),
    ("isl_multi_aff_as_map", "MultiAff<D = Dyn, R = Dyn>", "try_into_map", "pub fn try_into_map(self) -> Result<Map<D, R>, Self>", "(D, R) -> Map<D, R>", "core-representations", "2", "NaN component"),
    ("isl_multi_pw_aff_as_map", "MultiPwAff<D = Dyn, R = Dyn>", "try_into_map", "pub fn try_into_map(self) -> Result<Map<D, R>, Self>", "(D, R) -> Map<D, R>", "composite-lattice", "3", "NaN component or incompatible component domains"),
    ("isl_pw_aff_as_map", "PwAff<S = Dyn>", "try_into_map", "pub fn try_into_map(self) -> Result<Map<S, Anonymous>, Self>", "S -> Map<S, Anonymous>", "composite-lattice", "3", "NaN piece"),
    ("isl_pw_multi_aff_as_map", "PwMultiAff<D = Dyn, R = Dyn>", "try_into_map", "pub fn try_into_map(self) -> Result<Map<D, R>, Self>", "(D, R) -> Map<D, R>", "composite-lattice", "3", "NaN piece"),
    ("isl_union_map_from_union_pw_aff", "UnionPwAff<S = Dyn>", "try_into_union_map", "pub fn try_into_union_map(self) -> Result<UnionMap<S, Anonymous>, Self>", "S -> UnionMap<S, Anonymous>", "composite-lattice", "3", "NaN member"),
    ("isl_union_map_from_multi_union_pw_aff", "MultiUnionPwAff<D = Dyn, R = Dyn>", "try_into_union_map", "pub fn try_into_union_map(self) -> Result<UnionMap<D, R>, Self>", "(D, R) -> UnionMap<D, R>", "composite-lattice", "3", "NaN member"),
    ("isl_union_pw_multi_aff_as_union_map", "UnionPwMultiAff<D = Dyn, R = Dyn>", "try_into_union_map", "pub fn try_into_union_map(self) -> Result<UnionMap<D, R>, Self>", "(D, R) -> UnionMap<D, R>", "composite-lattice", "3", "NaN member"),
)
for symbol, target_type, item, signature, equation, component, phase, mismatch in GRAPH_CONVERSION_SPECS:
    core_conversion(
        symbol,
        target_type,
        item,
        signature,
        receiver="self",
        ownership="consumes self; returns the exact graph relation or the unchanged source on mismatch",
        tuple_equation=equation,
        component=component,
        phase=phase,
        rationale="Graph construction preserves tuple descriptors and is non-lossy when the source cannot denote a graph relation.",
        fallibility=f"{mismatch} is returned non-lossily",
        error_type="Self",
    )


SOLVER_CONVERSION_SPECS = (
    ("isl_map_as_pw_multi_aff", "Map<D = Dyn, R = Dyn>", "try_into_pw_multi_aff", "pub fn try_into_pw_multi_aff(self) -> Result<PwMultiAff<D, R>, Self>", "Map<D, R> -> PwMultiAff<D, R>"),
    ("isl_union_map_as_multi_union_pw_aff", "UnionMap<D = Dyn, R = Dyn>", "try_into_multi_union_pw_aff", "pub fn try_into_multi_union_pw_aff(self) -> Result<MultiUnionPwAff<D, R>, Self>", "UnionMap<D, R> -> MultiUnionPwAff<D, R>"),
    ("isl_union_map_as_union_pw_multi_aff", "UnionMap<D = Dyn, R = Dyn>", "try_into_union_pw_multi_aff", "pub fn try_into_union_pw_multi_aff(self) -> Result<UnionPwMultiAff<D, R>, Self>", "UnionMap<D, R> -> UnionPwMultiAff<D, R>"),
)
for symbol, target_type, item, signature, equation in SOLVER_CONVERSION_SPECS:
    core_conversion(
        symbol,
        target_type,
        item,
        signature,
        receiver="self",
        ownership="consumes self; returns the exact single-valued function or the unchanged relation on mismatch",
        tuple_equation=equation,
        component="presburger-completion",
        phase="5",
        oracle_id="core.single_valued_conversion",
        rationale="The C conversion constructs an exact piecewise function only for single-valued relations; preserve the source on mismatch.",
        fallibility="non-single-valued relation is returned non-lossily; cancellation/quota unwind",
        error_type="Self; cancellation/quota unwind",
    )


core_conversion(
    "isl_union_pw_multi_aff_as_multi_union_pw_aff",
    "UnionPwMultiAff<D = Dyn, R = Dyn>",
    "try_into_multi_union_pw_aff",
    "pub fn try_into_multi_union_pw_aff(self) -> Result<MultiUnionPwAff<D, R>, Self>",
    receiver="self",
    ownership="consumes self; returns the coordinate representation or the unchanged source on mismatch",
    tuple_equation="UnionPwMultiAff<D, R> -> MultiUnionPwAff<D, R>",
    component="composite-lattice",
    phase="3",
    rationale="Coordinate transposition requires a non-empty input with one homogeneous range space; preserve the source when that representation does not apply.",
    fallibility="empty input or heterogeneous range space is returned non-lossily",
    error_type="Self",
)


for symbol, target_type, item, signature, equation in (
    ("isl_basic_map_from_aff_list", "BasicMap<D = Dyn, R = Dyn>", "from_affs", "pub fn from_affs(domain: SetSpace<D>, values: impl IntoIterator<Item = Aff<D>>) -> BasicMap<D, Anonymous>", "SetSpace<D> x Aff<D> components -> BasicMap<D, Anonymous>"),
    ("isl_multi_aff_from_aff_list", "MultiAff<D = Dyn, R = Dyn>", "from_components", "pub fn from_components(space: MapSpace<D, R>, values: impl IntoIterator<Item = Aff<D>>) -> MultiAff<D, R>", "MapSpace<D, R> x Aff<D> components -> MultiAff<D, R>"),
    ("isl_multi_pw_aff_from_pw_aff_list", "MultiPwAff<D = Dyn, R = Dyn>", "from_components", "pub fn from_components(space: MapSpace<D, R>, values: impl IntoIterator<Item = PwAff<D>>) -> MultiPwAff<D, R>", "MapSpace<D, R> x PwAff<D> components -> MultiPwAff<D, R>"),
    ("isl_multi_union_pw_aff_from_union_pw_aff_list", "MultiUnionPwAff<D = Dyn, R = Dyn>", "from_components", "pub fn from_components(space: SetSpace<R>, values: impl IntoIterator<Item = UnionPwAff<D>>) -> MultiUnionPwAff<D, R>", "SetSpace<R> x UnionPwAff<D> components -> MultiUnionPwAff<D, R>"),
):
    core_conversion(
        symbol,
        target_type,
        item,
        signature,
        receiver="associated",
        ownership="consumes the typed space witness and iterator elements; returns the owned constructed value",
        tuple_equation=equation,
        component="core-representations" if symbol.startswith(("isl_basic_map_", "isl_multi_aff_")) else "composite-lattice",
        phase="2" if symbol.startswith(("isl_basic_map_", "isl_multi_aff_")) else "3",
        rationale="Replace the public C list with IntoIterator while retaining the typed domain/result space witness and exact component order.",
        fallibility="contract panic for mixed contexts, mismatched component domains, result arity mismatch, or NaN graph components",
        error_type="panic(contract)",
    )


for symbol, target_type, item, signature, equation, component, phase in (
    ("isl_basic_map_from_constraint_matrices", "BasicMap<D = Dyn, R = Dyn>", "from_constraint_matrices", "pub fn from_constraint_matrices(space: MapSpace<D, R>, equalities: low_level::IntMat, inequalities: low_level::IntMat, order: MapMatrixOrder) -> BasicMap<D, R>", "MapSpace<D, R> x matrices -> BasicMap<D, R>", "core-representations", "2"),
    ("isl_basic_set_from_constraint_matrices", "BasicSet<S = Dyn>", "from_constraint_matrices", "pub fn from_constraint_matrices(space: SetSpace<S>, equalities: low_level::IntMat, inequalities: low_level::IntMat, order: SetMatrixOrder) -> BasicSet<S>", "SetSpace<S> x matrices -> BasicSet<S>", "core-representations", "2"),
    ("isl_basic_set_box_from_points", "BasicSet<S = Dyn>", "box_from_points", "pub fn box_from_points(lower: Point<S>, upper: Point<S>) -> BasicSet<S>", "Point<S> x Point<S> -> BasicSet<S>", "core-representations", "2"),
    ("isl_set_box_from_points", "Set<S = Dyn>", "box_from_points", "pub fn box_from_points(lower: Point<S>, upper: Point<S>) -> Set<S>", "Point<S> x Point<S> -> Set<S>", "core-representations", "2"),
):
    core_conversion(
        symbol,
        target_type,
        item,
        signature,
        receiver="associated",
        ownership="consumes every constructor input and returns the owned exact relation",
        tuple_equation=equation,
        component=component,
        phase=phase,
        rationale="Use typed space/point witnesses and validated matrix-order values instead of raw universal dimension selectors.",
        fallibility="contract panic for incompatible contexts, spaces, shapes, or matrix column orders",
        error_type="panic(contract)",
        oracle_id="core.structured_constructor",
    )


for symbol, target_type, item, signature, equation in (
    ("isl_map_unshifted_simple_hull_from_map_list", "Map<D = Dyn, R = Dyn>", "unshifted_simple_hull_with", "pub fn unshifted_simple_hull_with(self, contexts: impl IntoIterator<Item = Map<D, R>>) -> BasicMap<D, R>", "Map<D, R> x Map<D, R> contexts -> BasicMap<D, R>"),
    ("isl_set_unshifted_simple_hull_from_set_list", "Set<S = Dyn>", "unshifted_simple_hull_with", "pub fn unshifted_simple_hull_with(self, contexts: impl IntoIterator<Item = Set<S>>) -> BasicSet<S>", "Set<S> x Set<S> contexts -> BasicSet<S>"),
):
    core_conversion(
        symbol,
        target_type,
        item,
        signature,
        receiver="self",
        ownership="consumes self and every context iterator element; returns the owned hull",
        tuple_equation=equation,
        component="feasibility-normalization",
        phase="4",
        oracle_id="core.hull",
        rationale="Replace the public list with IntoIterator while preserving the C shared-context unshifted hull algorithm.",
        fallibility="contract panic for incompatible contexts/spaces or unnamed alignment parameters; cancellation/quota unwind",
        error_type="panic(contract); cancellation/quota unwind",
        parameter_alignment="implicit named-parameter alignment",
    )


for symbol, rationale in {
    "isl_aff_from_range": "Public Aff is map-shaped with an anonymous scalar result; the C set-shaped range bridge is internal representation plumbing.",
    "isl_pw_aff_from_range": "Public PwAff is map-shaped with an anonymous scalar result; the C set-shaped range bridge is internal representation plumbing.",
    "isl_basic_set_from_multi_aff": "Public MultiAff is map-shaped; the C constructor accepts only an internal set-shaped multi representation.",
    "isl_set_from_multi_aff": "Public MultiAff is map-shaped; the C constructor accepts only an internal set-shaped multi representation.",
    "isl_multi_aff_as_set": "Public MultiAff is map-shaped; this is the exported alias of the internal set-shaped bridge.",
    "isl_set_from_multi_pw_aff": "Public MultiPwAff is map-shaped; the C constructor accepts only an internal set-shaped multi representation.",
    "isl_multi_pw_aff_as_set": "Public MultiPwAff is map-shaped; this is the exported alias of the internal set-shaped bridge.",
    "isl_set_from_pw_multi_aff": "Public PwMultiAff is map-shaped; the C constructor accepts only an internal set-shaped multi representation.",
    "isl_pw_multi_aff_as_set": "Public PwMultiAff is map-shaped; this is the exported alias of the internal set-shaped bridge.",
    "isl_pw_multi_aff_from_set": "This produces C's set-shaped multi representation, which is absent from the public map-shaped Rust family.",
    "isl_set_as_pw_multi_aff": "This is the exported alias that produces C's internal set-shaped multi representation.",
    "isl_union_pw_multi_aff_from_union_set": "This produces C's set-shaped union multi representation, which is absent from the public map-shaped Rust family.",
    "isl_set_from_pw_aff": "Public PwAff is map-shaped; the C constructor accepts only an internal set-shaped piecewise scalar representation.",
    "isl_set_from_union_set": "UnionSet::try_into_set owns this exact C narrowing alias.",
    "isl_union_map_from_union_pw_multi_aff": "UnionPwMultiAff::try_into_union_map owns this exact C graph-conversion alias.",
    "isl_basic_set_to_set": "Set::from(BasicSet) owns this exact widening conversion.",
    "isl_map_to_union_map": "UnionMap::from(Map) owns this exact widening conversion.",
    "isl_set_to_union_set": "UnionSet::from(Set) owns this exact widening conversion.",
    "isl_point_to_set": "BasicSet::from(Point) owns the canonical singleton conversion; wider relation types compose through From.",
    "isl_pw_aff_to_union_pw_aff": "UnionPwAff::from(PwAff) owns this exact widening conversion.",
    "isl_pw_multi_aff_to_union_pw_multi_aff": "UnionPwMultiAff::from(PwMultiAff) owns this exact widening conversion.",
    "isl_map_from_aff": "Aff::try_into_basic_map followed by Map::from owns this graph conversion without duplicating NaN handling.",
    "isl_map_from_multi_aff": "MultiAff::try_into_map owns this exact C alias.",
    "isl_map_from_multi_pw_aff": "MultiPwAff::try_into_map owns this exact C alias.",
    "isl_map_from_pw_aff": "PwAff::try_into_map owns this exact C alias.",
    "isl_map_from_pw_multi_aff": "PwMultiAff::try_into_map owns this exact C alias.",
    "isl_map_from_union_map": "UnionMap::try_into_map owns this exact C alias.",
    "isl_pw_multi_aff_from_map": "Map::try_into_pw_multi_aff owns the single-valued conversion and returns the source non-lossily on failure.",
    "isl_multi_union_pw_aff_from_union_map": "UnionMap::try_into_multi_union_pw_aff owns the single-valued conversion.",
    "isl_union_pw_multi_aff_from_union_map": "UnionMap::try_into_union_pw_multi_aff owns the single-valued conversion.",
    "isl_multi_union_pw_aff_from_union_pw_multi_aff": "UnionPwMultiAff::try_into_multi_union_pw_aff owns coordinate conversion and its applicability check.",
    "isl_multi_aff_to_multi_pw_aff": "MultiPwAff::from(MultiAff) owns this exact widening alias.",
    "isl_multi_aff_to_multi_union_pw_aff": "MultiUnionPwAff::from(MultiAff) owns this exact widening alias.",
    "isl_multi_aff_to_pw_multi_aff": "PwMultiAff::from(MultiAff) owns this exact widening alias.",
    "isl_pw_multi_aff_to_multi_pw_aff": "MultiPwAff::from(PwMultiAff) owns this exact widening alias.",
}.items():
    CORE_CONVERSION_SYMBOLS.append(symbol)
    add(symbol, excluded(rationale))


for symbol, target_type, item, signature, equation in (
    ("isl_basic_set_from_params", "BasicSet<Anonymous>", "from_params", "pub fn from_params(params: BasicSet<Anonymous>) -> BasicSet<Anonymous>", "parameter BasicSet<Anonymous> -> zero-tuple BasicSet<Anonymous>"),
    ("isl_set_from_params", "Set<Anonymous>", "from_params", "pub fn from_params(params: Set<Anonymous>) -> Set<Anonymous>", "parameter Set<Anonymous> -> zero-tuple Set<Anonymous>"),
):
    core_conversion(
        symbol,
        target_type,
        item,
        signature,
        receiver="associated",
        ownership="consumes the parameter domain and returns an owned zero-tuple set domain",
        tuple_equation=equation,
        component="core-representations",
        phase="2",
        rationale="Keep the runtime space-kind conversion explicit even though both sides have a statically Anonymous zero-dimensional tuple.",
    )


CORE_COMPOSITION_SYMBOLS: list[str] = []


def core_composition(
    symbol: str,
    target_type: str,
    item: str,
    signature: str,
    tuple_equation: str,
    rationale: str,
    parameter_alignment: str = "implicit named-parameter alignment",
) -> None:
    CORE_COMPOSITION_SYMBOLS.append(symbol)
    add(
        symbol,
        supported(
            target_type,
            item,
            signature,
            receiver="self",
            ownership="consumes self and the composed function/relation; returns the owned exact result",
            tuple_equation=tuple_equation,
            fallibility="contract panic for incompatible contexts/spaces or unnamed alignment parameters; cancellation/quota unwind",
            error_type="panic(contract); cancellation/quota unwind",
            parameter_alignment=parameter_alignment,
            component="presburger-completion",
            phase="5",
            oracle_id="core.composition",
            rationale=rationale,
        ),
    )


for stem, target_type, relation_type, return_type in (
    ("basic_map", "BasicMap<D = Dyn, R = Dyn>", "BasicMap", "BasicMap"),
    ("map", "Map<D = Dyn, R = Dyn>", "Map", "Map"),
    ("union_map", "UnionMap<D = Dyn, R = Dyn>", "UnionMap", "UnionMap"),
):
    for side, operand, result, equation in (
        ("domain", f"{relation_type}<D, X>", f"{return_type}<X, R>", f"{return_type}<D, R> x {relation_type}<D, X> -> {return_type}<X, R>"),
        ("range", f"{relation_type}<R, X>", f"{return_type}<D, X>", f"{return_type}<D, R> x {relation_type}<R, X> -> {return_type}<D, X>"),
    ):
        core_composition(
            f"isl_{stem}_apply_{side}",
            target_type,
            f"apply_{side}",
            f"pub fn apply_{side}<X: TupleSpec>(self, transform: {operand}) -> {result}",
            equation,
            "Preserve relational composition direction exactly: domain application uses D -> X and range application uses R -> X.",
            parameter_alignment=(
                "none; equal parameters and applicable tuple spaces required"
                if stem == "basic_map"
                else "implicit named-parameter alignment"
            ),
        )
for stem, target_type, relation_type, return_type in (
    ("basic_set", "BasicSet<S = Dyn>", "BasicMap", "BasicSet"),
    ("set", "Set<S = Dyn>", "Map", "Set"),
    ("union_set", "UnionSet<S = Dyn>", "UnionMap", "UnionSet"),
):
    core_composition(
        f"isl_{stem}_apply",
        target_type,
        "apply",
        f"pub fn apply<R: TupleSpec>(self, relation: {relation_type}<S, R>) -> {return_type}<R>",
        f"{return_type}<S> x {relation_type}<S, R> -> {return_type}<R>",
        "Apply a relation to the set while preserving the relation range descriptor exactly.",
        parameter_alignment=(
            "none; equal parameters and applicable tuple spaces required"
            if stem == "basic_set"
            else "implicit named-parameter alignment"
        ),
    )
core_composition(
    "isl_union_pw_multi_aff_apply_union_pw_multi_aff",
    "UnionPwMultiAff<D = Dyn, R = Dyn>",
    "apply",
    "pub fn apply<X: TupleSpec>(self, next: UnionPwMultiAff<R, X>) -> UnionPwMultiAff<D, X>",
    "UnionPwMultiAff<D, R> x UnionPwMultiAff<R, X> -> UnionPwMultiAff<D, X>",
    "Compose heterogeneous piecewise functions by exact intermediate tuple identity.",
)


PREIMAGE_SPECS = (
    ("isl_basic_map_preimage_domain_multi_aff", "BasicMap<D = Dyn, R = Dyn>", "preimage_domain", "pub fn preimage_domain<X: TupleSpec>(self, function: MultiAff<X, D>) -> BasicMap<X, R>", "BasicMap<D, R> x MultiAff<X, D> -> BasicMap<X, R>"),
    ("isl_basic_map_preimage_range_multi_aff", "BasicMap<D = Dyn, R = Dyn>", "preimage_range", "pub fn preimage_range<X: TupleSpec>(self, function: MultiAff<X, R>) -> BasicMap<D, X>", "BasicMap<D, R> x MultiAff<X, R> -> BasicMap<D, X>"),
    ("isl_basic_set_preimage_multi_aff", "BasicSet<S = Dyn>", "preimage", "pub fn preimage<X: TupleSpec>(self, function: MultiAff<X, S>) -> BasicSet<X>", "BasicSet<S> x MultiAff<X, S> -> BasicSet<X>"),
    ("isl_map_preimage_domain_multi_aff", "Map<D = Dyn, R = Dyn>", "preimage_domain", "pub fn preimage_domain<X: TupleSpec>(self, function: MultiAff<X, D>) -> Map<X, R>", "Map<D, R> x MultiAff<X, D> -> Map<X, R>"),
    ("isl_map_preimage_domain_multi_pw_aff", "Map<D = Dyn, R = Dyn>", "preimage_domain_multi_pw", "pub fn preimage_domain_multi_pw<X: TupleSpec>(self, function: MultiPwAff<X, D>) -> Map<X, R>", "Map<D, R> x MultiPwAff<X, D> -> Map<X, R>"),
    ("isl_map_preimage_domain_pw_multi_aff", "Map<D = Dyn, R = Dyn>", "preimage_domain_pw_multi", "pub fn preimage_domain_pw_multi<X: TupleSpec>(self, function: PwMultiAff<X, D>) -> Map<X, R>", "Map<D, R> x PwMultiAff<X, D> -> Map<X, R>"),
    ("isl_map_preimage_range_multi_aff", "Map<D = Dyn, R = Dyn>", "preimage_range", "pub fn preimage_range<X: TupleSpec>(self, function: MultiAff<X, R>) -> Map<D, X>", "Map<D, R> x MultiAff<X, R> -> Map<D, X>"),
    ("isl_map_preimage_range_pw_multi_aff", "Map<D = Dyn, R = Dyn>", "preimage_range_pw_multi", "pub fn preimage_range_pw_multi<X: TupleSpec>(self, function: PwMultiAff<X, R>) -> Map<D, X>", "Map<D, R> x PwMultiAff<X, R> -> Map<D, X>"),
    ("isl_set_preimage_multi_aff", "Set<S = Dyn>", "preimage", "pub fn preimage<X: TupleSpec>(self, function: MultiAff<X, S>) -> Set<X>", "Set<S> x MultiAff<X, S> -> Set<X>"),
    ("isl_set_preimage_multi_pw_aff", "Set<S = Dyn>", "preimage_multi_pw", "pub fn preimage_multi_pw<X: TupleSpec>(self, function: MultiPwAff<X, S>) -> Set<X>", "Set<S> x MultiPwAff<X, S> -> Set<X>"),
    ("isl_set_preimage_pw_multi_aff", "Set<S = Dyn>", "preimage_pw_multi", "pub fn preimage_pw_multi<X: TupleSpec>(self, function: PwMultiAff<X, S>) -> Set<X>", "Set<S> x PwMultiAff<X, S> -> Set<X>"),
    ("isl_union_map_preimage_domain_multi_aff", "UnionMap<D = Dyn, R = Dyn>", "preimage_domain", "pub fn preimage_domain<X: TupleSpec>(self, function: MultiAff<X, D>) -> UnionMap<X, R>", "UnionMap<D, R> x MultiAff<X, D> -> UnionMap<X, R>"),
    ("isl_union_map_preimage_domain_multi_pw_aff", "UnionMap<D = Dyn, R = Dyn>", "preimage_domain_multi_pw", "pub fn preimage_domain_multi_pw<X: TupleSpec>(self, function: MultiPwAff<X, D>) -> UnionMap<X, R>", "UnionMap<D, R> x MultiPwAff<X, D> -> UnionMap<X, R>"),
    ("isl_union_map_preimage_domain_pw_multi_aff", "UnionMap<D = Dyn, R = Dyn>", "preimage_domain_pw_multi", "pub fn preimage_domain_pw_multi<X: TupleSpec>(self, function: PwMultiAff<X, D>) -> UnionMap<X, R>", "UnionMap<D, R> x PwMultiAff<X, D> -> UnionMap<X, R>"),
    ("isl_union_map_preimage_domain_union_pw_multi_aff", "UnionMap<D = Dyn, R = Dyn>", "preimage_domain_union", "pub fn preimage_domain_union<X: TupleSpec>(self, function: UnionPwMultiAff<X, D>) -> UnionMap<X, R>", "UnionMap<D, R> x UnionPwMultiAff<X, D> -> UnionMap<X, R>"),
    ("isl_union_map_preimage_range_multi_aff", "UnionMap<D = Dyn, R = Dyn>", "preimage_range", "pub fn preimage_range<X: TupleSpec>(self, function: MultiAff<X, R>) -> UnionMap<D, X>", "UnionMap<D, R> x MultiAff<X, R> -> UnionMap<D, X>"),
    ("isl_union_map_preimage_range_pw_multi_aff", "UnionMap<D = Dyn, R = Dyn>", "preimage_range_pw_multi", "pub fn preimage_range_pw_multi<X: TupleSpec>(self, function: PwMultiAff<X, R>) -> UnionMap<D, X>", "UnionMap<D, R> x PwMultiAff<X, R> -> UnionMap<D, X>"),
    ("isl_union_map_preimage_range_union_pw_multi_aff", "UnionMap<D = Dyn, R = Dyn>", "preimage_range_union", "pub fn preimage_range_union<X: TupleSpec>(self, function: UnionPwMultiAff<X, R>) -> UnionMap<D, X>", "UnionMap<D, R> x UnionPwMultiAff<X, R> -> UnionMap<D, X>"),
    ("isl_union_set_preimage_multi_aff", "UnionSet<S = Dyn>", "preimage", "pub fn preimage<X: TupleSpec>(self, function: MultiAff<X, S>) -> UnionSet<X>", "UnionSet<S> x MultiAff<X, S> -> UnionSet<X>"),
    ("isl_union_set_preimage_pw_multi_aff", "UnionSet<S = Dyn>", "preimage_pw_multi", "pub fn preimage_pw_multi<X: TupleSpec>(self, function: PwMultiAff<X, S>) -> UnionSet<X>", "UnionSet<S> x PwMultiAff<X, S> -> UnionSet<X>"),
    ("isl_union_set_preimage_union_pw_multi_aff", "UnionSet<S = Dyn>", "preimage_union", "pub fn preimage_union<X: TupleSpec>(self, function: UnionPwMultiAff<X, S>) -> UnionSet<X>", "UnionSet<S> x UnionPwMultiAff<X, S> -> UnionSet<X>"),
    ("isl_pw_multi_aff_preimage_domain_wrapped_domain_pw_multi_aff", "PwMultiAff<Pair<A, B>, R>", "preimage_domain_wrapped_domain", "impl<A, B, R> PwMultiAff<Pair<A, B>, R> { pub fn preimage_domain_wrapped_domain<X: TupleSpec>(self, function: PwMultiAff<X, A>) -> PwMultiAff<Pair<X, B>, R>; }", "PwMultiAff<Pair<A, B>, R> x PwMultiAff<X, A> -> PwMultiAff<Pair<X, B>, R>"),
    ("isl_union_pw_multi_aff_preimage_domain_wrapped_domain_union_pw_multi_aff", "UnionPwMultiAff<Pair<A, B>, R>", "preimage_domain_wrapped_domain", "impl<A, B, R> UnionPwMultiAff<Pair<A, B>, R> { pub fn preimage_domain_wrapped_domain<X: TupleSpec>(self, function: UnionPwMultiAff<X, A>) -> UnionPwMultiAff<Pair<X, B>, R>; }", "UnionPwMultiAff<Pair<A, B>, R> x UnionPwMultiAff<X, A> -> UnionPwMultiAff<Pair<X, B>, R>"),
)
for symbol, target_type, item, signature, equation in PREIMAGE_SPECS:
    core_composition(
        symbol,
        target_type,
        item,
        signature,
        equation,
        "Substitute an exact function into the selected relation endpoint while preserving the untouched endpoint and any nested Pair factor.",
        parameter_alignment=(
            "none; equal parameters and applicable tuple spaces required"
            if symbol.startswith(("isl_basic_map_", "isl_basic_set_"))
            else "implicit named-parameter alignment"
        ),
    )


PULLBACK_SPECS = (
    ("isl_aff_pullback_aff", "Aff<Anonymous>", "pullback_aff", "impl Aff<Anonymous> { pub fn pullback_aff<X: TupleSpec>(self, function: Aff<X>) -> Aff<X>; }", "Aff<Anonymous> x Aff<X> -> Aff<X>"),
    ("isl_aff_pullback_multi_aff", "Aff<D = Dyn>", "pullback", "pub fn pullback<X: TupleSpec>(self, function: MultiAff<X, D>) -> Aff<X>", "Aff<D> x MultiAff<X, D> -> Aff<X>"),
    ("isl_multi_aff_pullback_multi_aff", "MultiAff<D = Dyn, R = Dyn>", "pullback", "pub fn pullback<X: TupleSpec>(self, function: MultiAff<X, D>) -> MultiAff<X, R>", "MultiAff<D, R> x MultiAff<X, D> -> MultiAff<X, R>"),
    ("isl_multi_pw_aff_pullback_multi_aff", "MultiPwAff<D = Dyn, R = Dyn>", "pullback", "pub fn pullback<X: TupleSpec>(self, function: MultiAff<X, D>) -> MultiPwAff<X, R>", "MultiPwAff<D, R> x MultiAff<X, D> -> MultiPwAff<X, R>"),
    ("isl_multi_pw_aff_pullback_multi_pw_aff", "MultiPwAff<D = Dyn, R = Dyn>", "pullback_multi_pw", "pub fn pullback_multi_pw<X: TupleSpec>(self, function: MultiPwAff<X, D>) -> MultiPwAff<X, R>", "MultiPwAff<D, R> x MultiPwAff<X, D> -> MultiPwAff<X, R>"),
    ("isl_multi_pw_aff_pullback_pw_multi_aff", "MultiPwAff<D = Dyn, R = Dyn>", "pullback_pw_multi", "pub fn pullback_pw_multi<X: TupleSpec>(self, function: PwMultiAff<X, D>) -> MultiPwAff<X, R>", "MultiPwAff<D, R> x PwMultiAff<X, D> -> MultiPwAff<X, R>"),
    ("isl_pw_aff_pullback_multi_aff", "PwAff<D = Dyn>", "pullback", "pub fn pullback<X: TupleSpec>(self, function: MultiAff<X, D>) -> PwAff<X>", "PwAff<D> x MultiAff<X, D> -> PwAff<X>"),
    ("isl_pw_aff_pullback_multi_pw_aff", "PwAff<D = Dyn>", "pullback_multi_pw", "pub fn pullback_multi_pw<X: TupleSpec>(self, function: MultiPwAff<X, D>) -> PwAff<X>", "PwAff<D> x MultiPwAff<X, D> -> PwAff<X>"),
    ("isl_pw_aff_pullback_pw_multi_aff", "PwAff<D = Dyn>", "pullback_pw_multi", "pub fn pullback_pw_multi<X: TupleSpec>(self, function: PwMultiAff<X, D>) -> PwAff<X>", "PwAff<D> x PwMultiAff<X, D> -> PwAff<X>"),
    ("isl_pw_multi_aff_pullback_multi_aff", "PwMultiAff<D = Dyn, R = Dyn>", "pullback", "pub fn pullback<X: TupleSpec>(self, function: MultiAff<X, D>) -> PwMultiAff<X, R>", "PwMultiAff<D, R> x MultiAff<X, D> -> PwMultiAff<X, R>"),
    ("isl_pw_multi_aff_pullback_pw_multi_aff", "PwMultiAff<D = Dyn, R = Dyn>", "pullback_pw_multi", "pub fn pullback_pw_multi<X: TupleSpec>(self, function: PwMultiAff<X, D>) -> PwMultiAff<X, R>", "PwMultiAff<D, R> x PwMultiAff<X, D> -> PwMultiAff<X, R>"),
    ("isl_multi_union_pw_aff_pullback_union_pw_multi_aff", "MultiUnionPwAff<D = Dyn, R = Dyn>", "pullback", "pub fn pullback<X: TupleSpec>(self, function: UnionPwMultiAff<X, D>) -> MultiUnionPwAff<X, R>", "MultiUnionPwAff<D, R> x UnionPwMultiAff<X, D> -> MultiUnionPwAff<X, R>"),
    ("isl_union_pw_aff_pullback_union_pw_multi_aff", "UnionPwAff<D = Dyn>", "pullback", "pub fn pullback<X: TupleSpec>(self, function: UnionPwMultiAff<X, D>) -> UnionPwAff<X>", "UnionPwAff<D> x UnionPwMultiAff<X, D> -> UnionPwAff<X>"),
    ("isl_union_pw_multi_aff_pullback_union_pw_multi_aff", "UnionPwMultiAff<D = Dyn, R = Dyn>", "pullback", "pub fn pullback<X: TupleSpec>(self, function: UnionPwMultiAff<X, D>) -> UnionPwMultiAff<X, R>", "UnionPwMultiAff<D, R> x UnionPwMultiAff<X, D> -> UnionPwMultiAff<X, R>"),
)
for symbol, target_type, item, signature, equation in PULLBACK_SPECS:
    core_composition(
        symbol,
        target_type,
        item,
        signature,
        equation,
        "Substitute the supplied function for the receiver domain and preserve the receiver result descriptor exactly.",
    )


for symbol, item, operand, result, equation in (
    ("isl_multi_union_pw_aff_apply_aff", "apply_aff", "Aff<R>", "UnionPwAff<D>", "MultiUnionPwAff<D, R> x Aff<R> -> UnionPwAff<D>"),
    ("isl_multi_union_pw_aff_apply_multi_aff", "apply_multi", "MultiAff<R, X>", "MultiUnionPwAff<D, X>", "MultiUnionPwAff<D, R> x MultiAff<R, X> -> MultiUnionPwAff<D, X>"),
    ("isl_multi_union_pw_aff_apply_pw_aff", "apply_pw_aff", "PwAff<R>", "UnionPwAff<D>", "MultiUnionPwAff<D, R> x PwAff<R> -> UnionPwAff<D>"),
    ("isl_multi_union_pw_aff_apply_pw_multi_aff", "apply_pw_multi", "PwMultiAff<R, X>", "MultiUnionPwAff<D, X>", "MultiUnionPwAff<D, R> x PwMultiAff<R, X> -> MultiUnionPwAff<D, X>"),
):
    generic = "<X: TupleSpec>" if "X>" in result else ""
    core_composition(
        symbol,
        "MultiUnionPwAff<D = Dyn, R = Dyn>",
        item,
        f"pub fn {item}{generic}(self, function: {operand}) -> {result}",
        equation,
        "Apply a homogeneous affine function to the MUPA result tuple while retaining its heterogeneous domain role D.",
    )


CORE_DOMAIN_RESHAPE_SYMBOLS: list[str] = []
for symbol, target_type, item, signature, equation, component in (
    ("isl_aff_domain_reverse", "Aff<Pair<A, B>>", "domain_reverse", "impl<A, B> Aff<Pair<A, B>> { pub fn domain_reverse(self) -> Aff<Pair<B, A>>; }", "Aff<Pair<A, B>> -> Aff<Pair<B, A>>", "core-representations"),
    ("isl_map_domain_reverse", "Map<Pair<A, B>, R>", "domain_reverse", "impl<A, B, R> Map<Pair<A, B>, R> { pub fn domain_reverse(self) -> Map<Pair<B, A>, R>; }", "Map<Pair<A, B>, R> -> Map<Pair<B, A>, R>", "core-representations"),
    ("isl_map_range_reverse", "Map<D, Pair<A, B>>", "range_reverse", "impl<D, A, B> Map<D, Pair<A, B>> { pub fn range_reverse(self) -> Map<D, Pair<B, A>>; }", "Map<D, Pair<A, B>> -> Map<D, Pair<B, A>>", "core-representations"),
    ("isl_multi_aff_domain_reverse", "MultiAff<Pair<A, B>, R>", "domain_reverse", "impl<A, B, R> MultiAff<Pair<A, B>, R> { pub fn domain_reverse(self) -> MultiAff<Pair<B, A>, R>; }", "MultiAff<Pair<A, B>, R> -> MultiAff<Pair<B, A>, R>", "core-representations"),
    ("isl_multi_pw_aff_domain_reverse", "MultiPwAff<Pair<A, B>, R>", "domain_reverse", "impl<A, B, R> MultiPwAff<Pair<A, B>, R> { pub fn domain_reverse(self) -> MultiPwAff<Pair<B, A>, R>; }", "MultiPwAff<Pair<A, B>, R> -> MultiPwAff<Pair<B, A>, R>", "composite-lattice"),
    ("isl_pw_aff_domain_reverse", "PwAff<Pair<A, B>>", "domain_reverse", "impl<A, B> PwAff<Pair<A, B>> { pub fn domain_reverse(self) -> PwAff<Pair<B, A>>; }", "PwAff<Pair<A, B>> -> PwAff<Pair<B, A>>", "composite-lattice"),
    ("isl_pw_multi_aff_domain_reverse", "PwMultiAff<Pair<A, B>, R>", "domain_reverse", "impl<A, B, R> PwMultiAff<Pair<A, B>, R> { pub fn domain_reverse(self) -> PwMultiAff<Pair<B, A>, R>; }", "PwMultiAff<Pair<A, B>, R> -> PwMultiAff<Pair<B, A>, R>", "composite-lattice"),
    ("isl_union_map_domain_reverse", "UnionMap<Pair<A, B>, R>", "domain_reverse", "impl<A, B, R> UnionMap<Pair<A, B>, R> { pub fn domain_reverse(self) -> UnionMap<Pair<B, A>, R>; }", "UnionMap<Pair<A, B>, R> -> UnionMap<Pair<B, A>, R>", "composite-lattice"),
    ("isl_union_map_range_reverse", "UnionMap<D, Pair<A, B>>", "range_reverse", "impl<D, A, B> UnionMap<D, Pair<A, B>> { pub fn range_reverse(self) -> UnionMap<D, Pair<B, A>>; }", "UnionMap<D, Pair<A, B>> -> UnionMap<D, Pair<B, A>>", "composite-lattice"),
):
    CORE_DOMAIN_RESHAPE_SYMBOLS.append(symbol)
    add(
        symbol,
        supported(
            target_type,
            item,
            signature,
            receiver="self",
            ownership="consumes self and returns the owned tuple-rearranged value",
            tuple_equation=equation,
            component=component,
            phase="2" if component == "core-representations" else "3",
            oracle_id="core.domain_reshape",
            rationale="Reverse only the statically nested Pair endpoint and preserve every unaffected tuple descriptor.",
        ),
    )


for stem, target_type, return_type, equation in (
    ("aff", "Aff<D = Dyn>", "Aff<Anonymous>", "Aff<D> -> Aff<Anonymous>"),
    ("multi_aff", "MultiAff<D = Dyn, R = Dyn>", "MultiAff<Anonymous, R>", "MultiAff<D, R> -> MultiAff<Anonymous, R>"),
    ("multi_pw_aff", "MultiPwAff<D = Dyn, R = Dyn>", "MultiPwAff<Anonymous, R>", "MultiPwAff<D, R> -> MultiPwAff<Anonymous, R>"),
    ("pw_aff", "PwAff<D = Dyn>", "PwAff<Anonymous>", "PwAff<D> -> PwAff<Anonymous>"),
    ("pw_multi_aff", "PwMultiAff<D = Dyn, R = Dyn>", "PwMultiAff<Anonymous, R>", "PwMultiAff<D, R> -> PwMultiAff<Anonymous, R>"),
):
    symbol = f"isl_{stem}_project_domain_on_params"
    CORE_DOMAIN_RESHAPE_SYMBOLS.append(symbol)
    add(
        symbol,
        supported(
            target_type,
            "project_domain_on_params",
            f"pub fn project_domain_on_params(self) -> {return_type}",
            receiver="self",
            ownership="consumes self and returns the owned parameter-domain expression",
            tuple_equation=equation,
            weakening="domain descriptor is replaced by the statically zero-dimensional Anonymous parameter tuple",
            fallibility="contract panic for invalid space state; cancellation/quota unwind",
            error_type="panic(contract); cancellation/quota unwind",
            parameter_alignment="none",
            component="feasibility-normalization",
            phase="4",
            oracle_id="core.domain_projection",
            rationale="Project every domain coordinate existentially, then reset the function domain to its parameter space; the result is statically Anonymous rather than weakened D.",
        ),
    )


CORE_BINDING_SYMBOLS: list[str] = []


def core_binding(
    symbol: str,
    target_type: str,
    item: str,
    signature: str,
    equation: str,
    rationale: str,
) -> None:
    CORE_BINDING_SYMBOLS.append(symbol)
    add(
        symbol,
        supported(
            target_type,
            item,
            signature,
            receiver="self",
            ownership="consumes self and the Id tuple/space operand; returns the owned bound or unbound value",
            tuple_equation=equation,
            fallibility="contract panic for mixed contexts, mismatched tuple identity/arity, or invalid parameter binding; cancellation/quota unwind",
            error_type="panic(contract); cancellation/quota unwind",
            parameter_alignment="none; identity-based binding uses the receiver parameter order",
            component="presburger-completion",
            phase="5",
            oracle_id="core.binding",
            rationale=rationale,
        ),
    )


for symbol, target_type, item, signature, equation in (
    ("isl_aff_bind_id", "Aff<D = Dyn>", "bind_param", "pub fn bind_param<'a>(self, id: impl IntoIdArg<'a>) -> BasicSet<D>", "Aff<D> x Id -> BasicSet<D>"),
    ("isl_pw_aff_bind_id", "PwAff<D = Dyn>", "bind_param", "pub fn bind_param<'a>(self, id: impl IntoIdArg<'a>) -> Set<D>", "PwAff<D> x Id -> Set<D>"),
    ("isl_union_pw_aff_bind_id", "UnionPwAff<D = Dyn>", "bind_param", "pub fn bind_param<'a>(self, id: impl IntoIdArg<'a>) -> UnionSet<D>", "UnionPwAff<D> x Id -> UnionSet<D>"),
    ("isl_multi_aff_bind", "MultiAff<D = Dyn, R = Dyn>", "bind_result", "pub fn bind_result(self, ids: MultiId<R>) -> BasicSet<D>", "MultiAff<D, R> x MultiId<R> -> BasicSet<D>"),
    ("isl_multi_pw_aff_bind", "MultiPwAff<D = Dyn, R = Dyn>", "bind_result", "pub fn bind_result(self, ids: MultiId<R>) -> Set<D>", "MultiPwAff<D, R> x MultiId<R> -> Set<D>"),
    ("isl_multi_union_pw_aff_bind", "MultiUnionPwAff<D = Dyn, R = Dyn>", "bind_result", "pub fn bind_result(self, ids: MultiId<R>) -> UnionSet<D>", "MultiUnionPwAff<D, R> x MultiId<R> -> UnionSet<D>"),
):
    core_binding(
        symbol,
        target_type,
        item,
        signature,
        equation,
        "Equate the scalar/result coordinates to newly introduced parameter identities and return their exact locus over the original domain.",
    )


for symbol, target_type, item, signature, equation in (
    ("isl_map_bind_domain", "Map<D = Dyn, R = Dyn>", "bind_domain", "pub fn bind_domain(self, ids: MultiId<D>) -> Set<R>", "Map<D, R> x MultiId<D> -> Set<R>"),
    ("isl_map_bind_range", "Map<D = Dyn, R = Dyn>", "bind_range", "pub fn bind_range(self, ids: MultiId<R>) -> Set<D>", "Map<D, R> x MultiId<R> -> Set<D>"),
    ("isl_set_bind", "Set<S = Dyn>", "bind_tuple", "pub fn bind_tuple(self, ids: MultiId<S>) -> Set<Anonymous>", "Set<S> x MultiId<S> -> Set<Anonymous>"),
    ("isl_union_map_bind_range", "UnionMap<D = Dyn, R = Dyn>", "bind_range", "pub fn bind_range(self, ids: MultiId<R>) -> UnionSet<D>", "UnionMap<D, R> x MultiId<R> -> UnionSet<D>"),
    ("isl_multi_aff_bind_domain", "MultiAff<D = Dyn, R = Dyn>", "bind_domain", "pub fn bind_domain(self, ids: MultiId<D>) -> MultiAff<Anonymous, R>", "MultiAff<D, R> x MultiId<D> -> MultiAff<Anonymous, R>"),
    ("isl_multi_pw_aff_bind_domain", "MultiPwAff<D = Dyn, R = Dyn>", "bind_domain", "pub fn bind_domain(self, ids: MultiId<D>) -> MultiPwAff<Anonymous, R>", "MultiPwAff<D, R> x MultiId<D> -> MultiPwAff<Anonymous, R>"),
    ("isl_pw_aff_bind_domain", "PwAff<D = Dyn>", "bind_domain", "pub fn bind_domain(self, ids: MultiId<D>) -> PwAff<Anonymous>", "PwAff<D> x MultiId<D> -> PwAff<Anonymous>"),
    ("isl_pw_multi_aff_bind_domain", "PwMultiAff<D = Dyn, R = Dyn>", "bind_domain", "pub fn bind_domain(self, ids: MultiId<D>) -> PwMultiAff<Anonymous, R>", "PwMultiAff<D, R> x MultiId<D> -> PwMultiAff<Anonymous, R>"),
):
    core_binding(
        symbol,
        target_type,
        item,
        signature,
        equation,
        "Reinterpret/equate the selected tuple coordinates as parameters and remove exactly that tuple endpoint from the value equation.",
    )


for stem, target_type, return_type in (
    ("multi_aff", "MultiAff<Pair<A, B>, R>", "MultiAff<B, R>"),
    ("multi_pw_aff", "MultiPwAff<Pair<A, B>, R>", "MultiPwAff<B, R>"),
    ("pw_aff", "PwAff<Pair<A, B>>", "PwAff<B>"),
    ("pw_multi_aff", "PwMultiAff<Pair<A, B>, R>", "PwMultiAff<B, R>"),
):
    rust_type = target_type.split("<", 1)[0]
    symbol = f"isl_{stem}_bind_domain_wrapped_domain"
    core_binding(
        symbol,
        target_type,
        "bind_domain_wrapped_domain",
        f"impl<A, B, R> {rust_type}<Pair<A, B>, R> {{ pub fn bind_domain_wrapped_domain(self, ids: MultiId<A>) -> {return_type}; }}"
        if stem != "pw_aff"
        else "impl<A, B> PwAff<Pair<A, B>> { pub fn bind_domain_wrapped_domain(self, ids: MultiId<A>) -> PwAff<B>; }",
        f"{rust_type}<Pair<A, B>{', R' if stem != 'pw_aff' else ''}> x MultiId<A> -> {return_type}",
        "Bind only the wrapped domain factor A and preserve the wrapped range factor B plus the expression result R.",
    )


for stem, target_type, return_type, equation in (
    ("multi_aff", "MultiAff<Anonymous, R>", "MultiAff<D, R>", "MultiAff<Anonymous, R> x SetSpace<D> -> MultiAff<D, R>"),
    ("multi_pw_aff", "MultiPwAff<Anonymous, R>", "MultiPwAff<D, R>", "MultiPwAff<Anonymous, R> x SetSpace<D> -> MultiPwAff<D, R>"),
    ("pw_aff", "PwAff<Anonymous>", "PwAff<D>", "PwAff<Anonymous> x SetSpace<D> -> PwAff<D>"),
    ("pw_multi_aff", "PwMultiAff<Anonymous, R>", "PwMultiAff<D, R>", "PwMultiAff<Anonymous, R> x SetSpace<D> -> PwMultiAff<D, R>"),
):
    symbol = f"isl_{stem}_insert_domain"
    core_binding(
        symbol,
        target_type,
        "insert_domain",
        f"pub fn insert_domain<D: TupleSpec>(self, domain: SetSpace<D>) -> {return_type}",
        equation,
        "Attach an explicit typed domain to a parameter-domain expression without changing its result tuple.",
    )
core_binding(
    "isl_set_insert_domain",
    "Set<R = Dyn>",
    "insert_domain",
    "pub fn insert_domain<D: TupleSpec>(self, domain: SetSpace<D>) -> Map<D, R>",
    "Set<R> x SetSpace<D> -> Map<D, R>",
    "Treat the set tuple as a range and attach the supplied typed map domain exactly.",
)


for symbol, target_type, item, signature, equation in (
    ("isl_aff_unbind_params_insert_domain", "Aff<Anonymous>", "unbind_params_insert_domain", "pub fn unbind_params_insert_domain<D: TupleSpec>(self, ids: MultiId<D>) -> Aff<D>", "Aff<Anonymous> x MultiId<D> -> Aff<D>"),
    ("isl_multi_aff_unbind_params_insert_domain", "MultiAff<Anonymous, R>", "unbind_params_insert_domain", "pub fn unbind_params_insert_domain<D: TupleSpec>(self, ids: MultiId<D>) -> MultiAff<D, R>", "MultiAff<Anonymous, R> x MultiId<D> -> MultiAff<D, R>"),
    ("isl_multi_pw_aff_unbind_params_insert_domain", "MultiPwAff<Anonymous, R>", "unbind_params_insert_domain", "pub fn unbind_params_insert_domain<D: TupleSpec>(self, ids: MultiId<D>) -> MultiPwAff<D, R>", "MultiPwAff<Anonymous, R> x MultiId<D> -> MultiPwAff<D, R>"),
    ("isl_set_unbind_params", "Set<Anonymous>", "unbind_params", "pub fn unbind_params<D: TupleSpec>(self, ids: MultiId<D>) -> Set<D>", "Set<Anonymous> x MultiId<D> -> Set<D>"),
    ("isl_set_unbind_params_insert_domain", "Set<R = Dyn>", "unbind_params_insert_domain", "pub fn unbind_params_insert_domain<D: TupleSpec>(self, ids: MultiId<D>) -> Map<D, R>", "Set<R> x MultiId<D> -> Map<D, R>"),
):
    core_binding(
        symbol,
        target_type,
        item,
        signature,
        equation,
        "Move the identified parameters into a newly typed domain and preserve the existing result/set tuple descriptor.",
    )


CORE_AFFINE_LOCI_SYMBOLS: list[str] = []


def affine_locus(
    symbol: str,
    target_type: str,
    item: str,
    signature: str,
    equation: str,
    *,
    component: str,
    alignment: str,
    rationale: str,
) -> None:
    CORE_AFFINE_LOCI_SYMBOLS.append(symbol)
    binary = "other:" in signature
    fallibility = (
        "contract panic for mixed contexts, incompatible operand spaces, or unnamed parameter alignment"
        if binary and alignment == "implicit named-parameter alignment"
        else "contract panic for mixed contexts or incompatible operand spaces"
        if binary
        else "infallible"
    )
    add(
        symbol,
        supported(
            target_type,
            item,
            signature,
            receiver="self",
            ownership="consumes self and any owned operand; returns the exact comparison locus",
            tuple_equation=equation,
            fallibility=fallibility,
            error_type="panic(contract)" if binary else "Never",
            parameter_alignment=alignment,
            component=component,
            phase="2" if component == "core-representations" else "3",
            oracle_id="core.affine_locus",
            rationale=rationale,
        ),
    )


for suffix in ("eq", "ge", "gt", "le", "lt", "ne"):
    affine_locus(
        f"isl_aff_{suffix}_set",
        "Aff<D = Dyn>",
        f"{suffix}_set",
        f"pub fn {suffix}_set(self, other: Aff<D>) -> Set<D>",
        "Aff<D> x Aff<D> -> Set<D>",
        component="core-representations",
        alignment="none; equal domain local spaces required",
        rationale="Build the exact domain locus of the named affine comparison; NaN comparisons produce the empty set.",
    )
for suffix in ("eq", "ge", "gt", "le", "lt"):
    symbol = f"isl_aff_{suffix}_basic_set"
    CORE_AFFINE_LOCI_SYMBOLS.append(symbol)
    add(
        symbol,
        excluded(
            f"Aff::{suffix}_set is the canonical comparison-locus constructor; the internal BasicSet-returning primitive is a redundant representation-specific variant."
        ),
    )
for symbol, owner in (
    ("isl_aff_neg_basic_set", "Aff::lt_set against zero"),
    ("isl_aff_zero_basic_set", "Aff::eq_set against zero"),
):
    CORE_AFFINE_LOCI_SYMBOLS.append(symbol)
    add(
        symbol,
        excluded(
            f"{owner} owns this locus on the canonical Set surface; the internal BasicSet primitive is not a second public operation."
        ),
    )

for suffix in ("eq", "ge", "gt", "le", "lt", "ne"):
    affine_locus(
        f"isl_pw_aff_{suffix}_set",
        "PwAff<D = Dyn>",
        f"{suffix}_set",
        f"pub fn {suffix}_set(self, other: PwAff<D>) -> Set<D>",
        "PwAff<D> x PwAff<D> -> Set<D>",
        component="composite-lattice",
        alignment="implicit named-parameter alignment",
        rationale="Intersect piece domains and build the exact shared-domain comparison locus; NaN pieces satisfy no comparison.",
    )
for suffix in ("eq", "ge", "gt", "le", "lt"):
    affine_locus(
        f"isl_pw_aff_{suffix}_map",
        "PwAff<D = Dyn>",
        f"{suffix}_map",
        f"pub fn {suffix}_map<E: TupleSpec>(self, other: PwAff<E>) -> Map<D, E>",
        "PwAff<D> x PwAff<E> -> Map<D, E>",
        component="composite-lattice",
        alignment="implicit named-parameter alignment",
        rationale="Relate points from two independently typed domains whose piecewise-affine values satisfy the named comparison.",
    )
for suffix in ("pos_set", "nonneg_set", "zero_set", "non_zero_set"):
    affine_locus(
        f"isl_pw_aff_{suffix}",
        "PwAff<D = Dyn>",
        suffix,
        f"pub fn {suffix}(self) -> Set<D>",
        "PwAff<D> -> Set<D>",
        component="composite-lattice",
        alignment="none",
        rationale="Return the exact piece-domain locus selected by the named comparison against zero; NaN pieces contribute nothing.",
    )

for symbol, target_type, item, signature, equation, component, rationale in (
    (
        "isl_aff_eval",
        "Aff<D = Dyn>",
        "eval",
        "pub fn eval(self, point: Point<D>) -> Val",
        "Aff<D> x Point<D> -> Val",
        "core-representations",
        "Evaluate at an exactly matching point; affine NaN remains a Val::NaN value rather than an error.",
    ),
    (
        "isl_pw_aff_eval",
        "PwAff<D = Dyn>",
        "eval",
        "pub fn eval(self, point: Point<D>) -> Val",
        "PwAff<D> x Point<D> -> Val",
        "composite-lattice",
        "Evaluate the matching piece at the point and return Val::NaN when the point lies outside the piecewise domain.",
    ),
):
    CORE_AFFINE_LOCI_SYMBOLS.append(symbol)
    add(
        symbol,
        supported(
            target_type,
            item,
            signature,
            receiver="self",
            ownership="consumes self and any point operand; returns an owned value",
            tuple_equation=equation,
            fallibility="contract panic for a mixed Context or incompatible point/domain space",
            error_type="panic(contract)",
            parameter_alignment="none; exact domain space required",
            component=component,
            phase="2" if component == "core-representations" else "3",
            oracle_id="core.affine_evaluation",
            rationale=rationale,
        ),
    )
CORE_AFFINE_LOCI_SYMBOLS.append("isl_pw_aff_domain")
add(
    "isl_pw_aff_domain",
    supported(
        "PwAff<D = Dyn>",
        "domain",
        "pub fn domain(self) -> Set<D>",
        receiver="self",
        ownership="consumes self; returns the owned union of its piece domains",
        tuple_equation="PwAff<D> -> Set<D>",
        fallibility="infallible",
        error_type="Never",
        parameter_alignment="none",
        component="composite-lattice",
        phase="3",
        oracle_id="core.affine_evaluation",
        rationale="Return the union of all piece domains while preserving the exact affine domain descriptor.",
    ),
)


CORE_VALUE_CONSTRUCTOR_SYMBOLS: list[str] = []


def value_constructor(
    symbol: str,
    target_type: str,
    item: str,
    signature: str,
    equation: str,
    *,
    component: str,
    rationale: str,
) -> None:
    CORE_VALUE_CONSTRUCTOR_SYMBOLS.append(symbol)
    add(
        symbol,
        supported(
            target_type,
            item,
            signature,
            receiver="associated",
            ownership="consumes all owned space/domain/value witnesses; returns the owned constructed expression",
            tuple_equation=equation,
            fallibility="contract panic for an invalid space kind, selector, value domain, identifier, or mixed Context",
            error_type="panic(contract)",
            parameter_alignment="none",
            component=component,
            phase="2" if component == "core-representations" else "3",
            oracle_id="core.value_constructor",
            rationale=rationale,
        ),
    )


for symbol, item, signature, equation, rationale in (
    ("isl_aff_zero_on_domain", "zero_on_local_space", "pub fn zero_on_local_space(space: LocalSpace) -> Aff<Dyn>", "LocalSpace -> Aff<Dyn>", "Retain the low-level constructor that preserves supplied local-division definitions without claiming a typed tuple."),
    ("isl_aff_nan_on_domain", "nan_on_local_space", "pub fn nan_on_local_space(space: LocalSpace) -> Aff<Dyn>", "LocalSpace -> Aff<Dyn>", "Construct the value-domain NaN expression over an explicit local space."),
    ("isl_aff_val_on_domain", "val_on_local_space", "pub fn val_on_local_space(space: LocalSpace, value: impl IntoVal) -> Aff<Dyn>", "LocalSpace x Val -> Aff<Dyn>", "Construct a constant rational-or-NaN affine expression while preserving supplied local divisions."),
    ("isl_aff_var_on_domain", "var_on_local_space", "pub fn var_on_local_space(space: LocalSpace, dim: AffCoeffDim, pos: usize) -> Aff<Dyn>", "LocalSpace x AffCoeffDim x usize -> Aff<Dyn>", "Construct one affine coordinate using the object-specific coefficient selector; dynamic LocalSpace cannot prove a tuple descriptor."),
    ("isl_aff_zero_on_domain_space", "zero_on_domain", "pub fn zero_on_domain<D: TupleSpec>(space: SetSpace<D>) -> Aff<D>", "SetSpace<D> -> Aff<D>", "Use a checked set-space witness to construct typed affine zero."),
    ("isl_aff_nan_on_domain_space", "nan_on_domain", "pub fn nan_on_domain<D: TupleSpec>(space: SetSpace<D>) -> Aff<D>", "SetSpace<D> -> Aff<D>", "Use a checked set-space witness to construct typed affine NaN."),
    ("isl_aff_val_on_domain_space", "val_on_domain", "pub fn val_on_domain<D: TupleSpec>(space: SetSpace<D>, value: impl IntoVal) -> Aff<D>", "SetSpace<D> x Val -> Aff<D>", "Construct a typed constant rational-or-NaN affine expression over the supplied domain."),
    ("isl_aff_param_on_domain_space_id", "param_on_domain", "pub fn param_on_domain<'a, D: TupleSpec>(space: SetSpace<D>, id: impl IntoIdArg<'a>) -> Aff<D>", "SetSpace<D> x Id -> Aff<D>", "Resolve a named parameter in the supplied typed domain and construct its affine coordinate."),
):
    value_constructor(
        symbol,
        "Aff<Dyn>",
        item,
        signature,
        equation,
        component="core-representations",
        rationale=rationale,
    )

for symbol, item, signature, equation, rationale in (
    ("isl_pw_aff_alloc", "on_domain", "pub fn on_domain<D: TupleSpec>(domain: Set<D>, expression: Aff<D>) -> PwAff<D>", "Set<D> x Aff<D> -> PwAff<D>", "Construct one piece from an exactly typed domain and affine body without exposing allocation vocabulary."),
    ("isl_pw_aff_zero_on_domain", "zero_on_local_space", "pub fn zero_on_local_space(space: LocalSpace) -> PwAff<Dyn>", "LocalSpace -> PwAff<Dyn>", "Lift affine zero over an explicit local space into a one-piece expression."),
    ("isl_pw_aff_nan_on_domain", "nan_on_local_space", "pub fn nan_on_local_space(space: LocalSpace) -> PwAff<Dyn>", "LocalSpace -> PwAff<Dyn>", "Lift affine NaN over an explicit local space into a one-piece expression."),
    ("isl_pw_aff_var_on_domain", "var_on_local_space", "pub fn var_on_local_space(space: LocalSpace, dim: AffCoeffDim, pos: usize) -> PwAff<Dyn>", "LocalSpace x AffCoeffDim x usize -> PwAff<Dyn>", "Construct a one-piece coordinate expression without claiming tuple facts unavailable from dynamic LocalSpace."),
    ("isl_pw_aff_nan_on_domain_space", "nan_on_domain", "pub fn nan_on_domain<D: TupleSpec>(space: SetSpace<D>) -> PwAff<D>", "SetSpace<D> -> PwAff<D>", "Use a checked set-space witness to construct typed piecewise-affine NaN."),
    ("isl_pw_aff_val_on_domain", "val_on_domain", "pub fn val_on_domain<D: TupleSpec>(domain: Set<D>, value: impl IntoVal) -> PwAff<D>", "Set<D> x Val -> PwAff<D>", "Construct a constant value on exactly the supplied typed domain."),
    ("isl_pw_aff_param_on_domain_id", "param_on_domain", "pub fn param_on_domain<'a, D: TupleSpec>(domain: Set<D>, id: impl IntoIdArg<'a>) -> PwAff<D>", "Set<D> x Id -> PwAff<D>", "Construct the named parameter value and restrict it to exactly the supplied typed domain."),
):
    value_constructor(
        symbol,
        "PwAff<Dyn>",
        item,
        signature,
        equation,
        component="composite-lattice",
        rationale=rationale,
    )

for stem, rust_type in (
    ("multi_aff", "MultiAff"),
    ("multi_pw_aff", "MultiPwAff"),
    ("pw_multi_aff", "PwMultiAff"),
):
    value_constructor(
        f"isl_{stem}_zero",
        f"{rust_type}<D = Dyn, R = Dyn>",
        "zero",
        f"pub fn zero(space: MapSpace<D, R>) -> {rust_type}<D, R>",
        f"MapSpace<D, R> -> {rust_type}<D, R>",
        component="composite-lattice",
        rationale="Construct the componentwise zero function in exactly the supplied typed map space.",
    )
value_constructor(
    "isl_multi_union_pw_aff_zero",
    "MultiUnionPwAff<D = Dyn, R = Dyn>",
    "zero",
    "pub fn zero(space: SetSpace<Anonymous>) -> MultiUnionPwAff<Dyn, Anonymous>",
    "SetSpace<Anonymous> -> MultiUnionPwAff<Dyn, Anonymous>",
    component="composite-lattice",
    rationale="A heterogeneous union has no canonical domain for an empty result, so C permits zero only for an anonymous zero-dimensional result space and D remains dynamic.",
)

SPACE_CONSTRUCTOR_ALIASES = {
    "isl_space_domain_map_multi_aff": "MultiAff::domain_map",
    "isl_space_domain_map_pw_multi_aff": "PwMultiAff::domain_map",
    "isl_space_identity_multi_aff_on_domain": "MultiAff::identity_on_domain",
    "isl_space_identity_multi_pw_aff_on_domain": "MultiPwAff::identity_on_domain",
    "isl_space_identity_pw_multi_aff_on_domain": "PwMultiAff::identity_on_domain",
    "isl_space_multi_aff": "MultiAff::from_components",
    "isl_space_multi_aff_on_domain_multi_val": "MultiAff::multi_val_on_domain",
    "isl_space_multi_pw_aff": "MultiPwAff::from_components",
    "isl_space_multi_union_pw_aff": "MultiUnionPwAff::from_components",
    "isl_space_param_aff_on_domain_id": "Aff::param_on_domain",
    "isl_space_range_map_multi_aff": "MultiAff::range_map",
    "isl_space_range_map_pw_multi_aff": "PwMultiAff::range_map",
    "isl_space_universe_map": "Map::universe",
    "isl_space_universe_set": "Set::universe",
    "isl_space_zero_aff_on_domain": "Aff::zero_on_domain",
    "isl_space_zero_multi_aff": "MultiAff::zero",
    "isl_space_zero_multi_pw_aff": "MultiPwAff::zero",
    "isl_space_zero_multi_union_pw_aff": "MultiUnionPwAff::zero",
}
for symbol, owner in SPACE_CONSTRUCTOR_ALIASES.items():
    CORE_VALUE_CONSTRUCTOR_SYMBOLS.append(symbol)
    add(
        symbol,
        excluded(
            f"{owner} owns this operation on the constructed value type; the C Space-prefixed alternative is not a second Rust API."
        ),
    )


CORE_SCALAR_CONSTRAINT_SYMBOLS: list[str] = []


def scalar_constraint(
    symbol: str,
    target_type: str,
    item: str,
    signature: str,
    equation: str,
    *,
    component: str = "core-representations",
    alignment: str = "none",
    fallibility: str = "contract panic for an invalid selector/position, non-integer scalar, mismatched tuple, or mixed Context",
    rationale: str,
) -> None:
    CORE_SCALAR_CONSTRAINT_SYMBOLS.append(symbol)
    add(
        symbol,
        supported(
            target_type,
            item,
            signature,
            receiver="self",
            ownership="consumes self and any owned bound operand; returns the owned constrained value",
            tuple_equation=equation,
            fallibility=fallibility,
            error_type="panic(contract)" + ("; cancellation/quota unwind" if component == "feasibility-normalization" else ""),
            parameter_alignment=alignment,
            component=component,
            phase={"core-representations": "2", "composite-lattice": "3", "feasibility-normalization": "4"}[component],
            oracle_id="core.scalar_constraint",
            rationale=rationale,
        ),
    )


for stem, target_type, typed_type, selector, equation in (
    ("basic_map", "BasicMap<D = Dyn, R = Dyn>", "BasicMap<D, R>", "BasicMapDim", "(D, R)"),
    ("basic_set", "BasicSet<S = Dyn>", "BasicSet<S>", "BasicSetDim", "S"),
    ("map", "Map<D = Dyn, R = Dyn>", "Map<D, R>", "MapDim", "(D, R)"),
    ("set", "Set<S = Dyn>", "Set<S>", "SetDim", "S"),
):
    val_symbol = f"isl_{stem}_fix_val"
    si_symbol = f"isl_{stem}_fix_si"
    scalar_constraint(
        val_symbol,
        target_type,
        "fix",
        f"pub fn fix(self, dim: {selector}, pos: usize, value: impl IntoVal) -> {typed_type}",
        f"{equation} x {selector} x Val -> {equation}",
        rationale="Add an exact integer equality without changing the tuple layout; all scalar spellings collapse through IntoVal.",
    )
    CORE_SCALAR_CONSTRAINT_SYMBOLS.append(si_symbol)
    add(
        si_symbol,
        excluded(
            f"{typed_type.split('<', 1)[0]}::fix with IntoVal owns the scalar operation; the C signed-integer spelling is redundant."
        ),
    )
for symbol, owner in (
    ("isl_map_fix_input_si", "Map::fix(MapDim::In, ... )"),
    ("isl_set_fix_dim_si", "Set::fix(SetDim::Set, ... )"),
):
    CORE_SCALAR_CONSTRAINT_SYMBOLS.append(symbol)
    add(symbol, excluded(f"{owner} owns this selector-specialized signed-integer alias."))
scalar_constraint(
    "isl_pw_multi_aff_fix_si",
    "PwMultiAff<D = Dyn, R = Dyn>",
    "fix",
    "pub fn fix(self, dim: SetDim, pos: usize, value: impl IntoVal) -> PwMultiAff<D, R>",
    "(D, R) x SetDim x Val -> (D, R)",
    component="composite-lattice",
    rationale="Restrict only parameter/domain coordinates of every piece; SetDim makes the C prohibition on result fixing structural.",
)

for stem, target_type, typed_type, selector, equation in (
    ("basic_map", "BasicMap<D = Dyn, R = Dyn>", "BasicMap<D, R>", "BasicMapDim", "(D, R)"),
    ("map", "Map<D = Dyn, R = Dyn>", "Map<D, R>", "MapDim", "(D, R)"),
    ("set", "Set<S = Dyn>", "Set<S>", "SetDim", "S"),
):
    scalar_constraint(
        f"isl_{stem}_equate",
        target_type,
        "equate",
        f"pub fn equate(self, lhs: {selector}, lhs_pos: usize, rhs: {selector}, rhs_pos: usize) -> {typed_type}",
        f"{equation} x ({selector}, usize)^2 -> {equation}",
        rationale="Add an equality between two coordinates selected from the same typed relation without changing either endpoint descriptor.",
    )

for stem, target_type, typed_type, selector, equation, sources in (
    ("basic_map", "BasicMap<D = Dyn, R = Dyn>", "BasicMap<D, R>", "BasicMapDim", "(D, R)", {"lower_bound": "si", "upper_bound": "si"}),
    ("basic_set", "BasicSet<S = Dyn>", "BasicSet<S>", "BasicSetDim", "S", {"lower_bound": "val", "upper_bound": "val"}),
    ("map", "Map<D = Dyn, R = Dyn>", "Map<D, R>", "MapDim", "(D, R)", {"lower_bound": "val", "upper_bound": "val"}),
    ("set", "Set<S = Dyn>", "Set<S>", "SetDim", "S", {"lower_bound": "val", "upper_bound": "val"}),
):
    for item, owner_suffix in sources.items():
        owner_symbol = f"isl_{stem}_{item}_{owner_suffix}"
        scalar_constraint(
            owner_symbol,
            target_type,
            item,
            f"pub fn {item}(self, dim: {selector}, pos: usize, value: impl IntoVal) -> {typed_type}",
            f"{equation} x {selector} x Val -> {equation}",
            rationale="Add the named inclusive integer bound without changing tuple identity; available scalar spellings collapse through IntoVal.",
        )
        alias_suffix = "si" if owner_suffix == "val" and stem in ("map", "set") else None
        if alias_suffix is not None:
            alias_symbol = f"isl_{stem}_{item}_{alias_suffix}"
            CORE_SCALAR_CONSTRAINT_SYMBOLS.append(alias_symbol)
            add(
                alias_symbol,
                excluded(
                    f"{typed_type.split('<', 1)[0]}::{item} with IntoVal owns the scalar operation; the C signed-integer spelling is redundant."
                ),
            )

for symbol, target_type, item, signature, equation, alignment, rationale in (
    ("isl_map_lower_bound_multi_pw_aff", "Map<D = Dyn, R = Dyn>", "lower_bound_function", "pub fn lower_bound_function(self, bound: MultiPwAff<D, R>) -> Map<D, R>", "Map<D, R> x MultiPwAff<D, R> -> Map<D, R>", "implicit named-parameter alignment", "Restrict each output coordinate by the corresponding domain-dependent lower-bound function."),
    ("isl_map_upper_bound_multi_pw_aff", "Map<D = Dyn, R = Dyn>", "upper_bound_function", "pub fn upper_bound_function(self, bound: MultiPwAff<D, R>) -> Map<D, R>", "Map<D, R> x MultiPwAff<D, R> -> Map<D, R>", "implicit named-parameter alignment", "Restrict each output coordinate by the corresponding domain-dependent upper-bound function."),
    ("isl_set_lower_bound_multi_pw_aff", "Set<S = Dyn>", "lower_bound_function", "pub fn lower_bound_function(self, bound: MultiPwAff<Anonymous, S>) -> Set<S>", "Set<S> x MultiPwAff<Anonymous, S> -> Set<S>", "implicit named-parameter alignment", "Restrict each set coordinate by the corresponding parameter-only symbolic lower bound."),
    ("isl_set_upper_bound_multi_pw_aff", "Set<S = Dyn>", "upper_bound_function", "pub fn upper_bound_function(self, bound: MultiPwAff<Anonymous, S>) -> Set<S>", "Set<S> x MultiPwAff<Anonymous, S> -> Set<S>", "implicit named-parameter alignment", "Restrict each set coordinate by the corresponding parameter-only symbolic upper bound."),
):
    scalar_constraint(
        symbol,
        target_type,
        item,
        signature,
        equation,
        component="feasibility-normalization",
        alignment=alignment,
        fallibility="contract panic for mixed contexts, mismatched result tuples, or unnamed parameter alignment; cancellation/quota unwind",
        rationale=rationale,
    )
for item in ("lower_bound", "upper_bound"):
    scalar_constraint(
        f"isl_set_{item}_multi_val",
        "Set<S = Dyn>",
        f"{item}_values",
        f"pub fn {item}_values(self, bound: MultiVal<S>) -> Set<S>",
        "Set<S> x MultiVal<S> -> Set<S>",
        rationale="Apply the componentwise constant bound with an exact result-tuple match and no parameter alignment.",
    )

for symbol, target_type, signature, equation in (
    ("isl_basic_map_plain_get_val_if_fixed", "BasicMap<D = Dyn, R = Dyn>", "pub fn plain_fixed_value(&self, dim: BasicMapDim, pos: usize) -> Option<Val>", "(D, R) -> Option<Val>"),
    ("isl_map_plain_get_val_if_fixed", "Map<D = Dyn, R = Dyn>", "pub fn plain_fixed_value(&self, dim: MapDim, pos: usize) -> Option<Val>", "(D, R) -> Option<Val>"),
    ("isl_set_plain_get_val_if_fixed", "Set<S = Dyn>", "pub fn plain_fixed_value(&self, dim: SetDim, pos: usize) -> Option<Val>", "S -> Option<Val>"),
):
    CORE_SCALAR_CONSTRAINT_SYMBOLS.append(symbol)
    add(
        symbol,
        supported(
            target_type,
            "plain_fixed_value",
            signature,
            receiver="&self",
            ownership="borrows self; returns an owned exact value when structurally evident",
            tuple_equation=equation,
            fallibility="contract panic for an invalid selector or position",
            error_type="panic(contract)",
            component="core-representations",
            phase="2",
            oracle_id="core.fixed_value",
            rationale="Map the C NaN sentinel for 'not obviously fixed' to Option while preserving this cheap structural query's plain semantics.",
        ),
    )
CORE_SCALAR_CONSTRAINT_SYMBOLS.append("isl_set_get_plain_multi_val_if_fixed")
add(
    "isl_set_get_plain_multi_val_if_fixed",
    supported(
        "Set<S = Dyn>",
        "plain_fixed_values",
        "pub fn plain_fixed_values(&self) -> MultiVal<S>",
        receiver="&self",
        ownership="borrows self; returns an owned result-typed MultiVal",
        tuple_equation="S -> MultiVal<S>",
        fallibility="infallible",
        error_type="Never",
        component="core-representations",
        phase="2",
        oracle_id="core.fixed_value",
        rationale="Return one value per set coordinate, retaining Val::NaN in each component that is not structurally fixed.",
    ),
)
CORE_SCALAR_CONSTRAINT_SYMBOLS.append("isl_set_dim_residue_class_val")
add(
    "isl_set_dim_residue_class_val",
    supported(
        "Set<S = Dyn>",
        "dim_residue_class",
        "pub fn dim_residue_class(&self, pos: usize) -> (Val, Val)",
        receiver="&self",
        ownership="borrows self; returns owned (modulus, residue) exact values",
        tuple_equation="S x usize -> (Val modulus, Val residue)",
        fallibility="contract panic for an invalid set-coordinate position",
        error_type="panic(contract)",
        component="core-representations",
        phase="2",
        oracle_id="core.fixed_value",
        rationale="Replace two C out-parameters with a tuple; modulus one denotes no common class and modulus zero denotes a fixed value.",
    ),
)
for suffix in ("has_any_lower_bound", "has_any_upper_bound", "has_lower_bound", "has_upper_bound"):
    symbol = f"isl_set_dim_{suffix}"
    CORE_SCALAR_CONSTRAINT_SYMBOLS.append(symbol)
    add(
        symbol,
        supported(
            "Set<S = Dyn>",
            f"dim_{suffix}",
            f"pub fn dim_{suffix}(&self, dim: SetDim, pos: usize) -> bool",
            receiver="&self",
            ownership="borrows self",
            tuple_equation="S x SetDim x usize -> bool",
            fallibility="contract panic for an invalid selector or position",
            error_type="panic(contract)",
            component="core-representations",
            phase="2",
            oracle_id="core.bound_structure",
            rationale="Preserve whether any or every basic disjunct contains the named structural bound; this is not a semantic optimization query.",
        ),
    )

for symbol, target_type, typed_type, operand, equation, component in (
    ("isl_aff_mod_val", "Aff<D = Dyn>", "Aff<D>", "impl IntoVal", "Aff<D> x Val -> Aff<D>", "core-representations"),
    ("isl_pw_aff_mod_val", "PwAff<D = Dyn>", "PwAff<D>", "impl IntoVal", "PwAff<D> x Val -> PwAff<D>", "composite-lattice"),
    ("isl_union_pw_aff_mod_val", "UnionPwAff<D = Dyn>", "UnionPwAff<D>", "impl IntoVal", "UnionPwAff<D> x Val -> UnionPwAff<D>", "composite-lattice"),
    ("isl_multi_aff_mod_multi_val", "MultiAff<D = Dyn, R = Dyn>", "MultiAff<D, R>", "MultiVal<R>", "MultiAff<D, R> x MultiVal<R> -> MultiAff<D, R>", "composite-lattice"),
    ("isl_multi_pw_aff_mod_multi_val", "MultiPwAff<D = Dyn, R = Dyn>", "MultiPwAff<D, R>", "MultiVal<R>", "MultiPwAff<D, R> x MultiVal<R> -> MultiPwAff<D, R>", "composite-lattice"),
    ("isl_multi_union_pw_aff_mod_multi_val", "MultiUnionPwAff<D = Dyn, R = Dyn>", "MultiUnionPwAff<D, R>", "MultiVal<R>", "MultiUnionPwAff<D, R> x MultiVal<R> -> MultiUnionPwAff<D, R>", "composite-lattice"),
):
    scalar_constraint(
        symbol,
        target_type,
        "mod_floor",
        f"pub fn mod_floor(self, modulus: {operand}) -> {typed_type}",
        equation,
        component=component,
        fallibility="contract panic for a non-positive/non-integer modulus, mismatched result tuple, or mixed Context",
        rationale="Expose floored positive-integer remainder as a named method rather than Rust Rem, preserving domain and result descriptors.",
    )
scalar_constraint(
    "isl_map_floordiv_val",
    "Map<D = Dyn, R = Dyn>",
    "floor_div",
    "pub fn floor_div(self, divisor: impl IntoVal) -> Map<D, R>",
    "Map<D, R> x Val -> Map<D, R>",
    fallibility="contract panic for a non-integer divisor or mixed Context",
    rationale="Apply componentwise mathematical floor division to the range while retaining its tuple identity and arity.",
)


CORE_UNION_ALGEBRA_SYMBOLS: list[str] = []


def union_algebra(
    symbol: str,
    target_type: str,
    item: str,
    signature: str,
    equation: str,
    *,
    component: str,
    alignment: str,
    rationale: str,
    receiver: str = "self",
    ownership: str = "consumes self and the owned operand; returns the owned union result",
    fallibility: str | None = None,
) -> None:
    CORE_UNION_ALGEBRA_SYMBOLS.append(symbol)
    if fallibility is None:
        fallibility = (
            "contract panic for mixed contexts, incompatible spaces, or unnamed parameter alignment"
            if alignment == "implicit named-parameter alignment"
            else "contract panic for mixed contexts or incompatible spaces"
        )
    add(
        symbol,
        supported(
            target_type,
            item,
            signature,
            receiver=receiver,
            ownership=ownership,
            tuple_equation=equation,
            fallibility=fallibility,
            error_type="panic(contract)" if "contract panic" in fallibility else "Never",
            parameter_alignment=alignment,
            component=component,
            phase="2" if component == "core-representations" else "3" if component == "composite-lattice" else "4",
            oracle_id="core.union_algebra",
            rationale=rationale,
        ),
    )


union_algebra(
    "isl_basic_map_union",
    "BasicMap<D = Dyn, R = Dyn>",
    "union",
    "pub fn union(self, other: BasicMap<D, R>) -> Map<D, R>",
    "BasicMap<D, R> x BasicMap<D, R> -> Map<D, R>",
    component="core-representations",
    alignment="none; equal parameter order and endpoint spaces required",
    rationale="Union may cease to be convex, so two BasicMap operands widen exactly to Map without hiding that widening in an operator.",
)
union_algebra(
    "isl_basic_set_union",
    "BasicSet<S = Dyn>",
    "union; BitOr::bitor",
    "pub fn union(self, other: BasicSet<S>) -> Set<S>; impl BitOr<BasicSet<S>> for BasicSet<S>, Output = Set<S>",
    "BasicSet<S> x BasicSet<S> -> Set<S>",
    component="core-representations",
    alignment="none; equal parameter order and tuple space required",
    rationale="Union may cease to be convex, so BasicSet BitOr widens explicitly to the canonical Set result.",
)
for stem, target_type, typed_type, equation, selector in (
    ("map", "Map<D = Dyn, R = Dyn>", "Map<D, R>", "(D, R)", "Map<D, R>"),
    ("set", "Set<S = Dyn>", "Set<S>", "S", "Set<S>"),
    ("union_map", "UnionMap<D = Dyn, R = Dyn>", "UnionMap<D, R>", "(D, R)", "UnionMap<D, R>"),
    ("union_set", "UnionSet<S = Dyn>", "UnionSet<S>", "S", "UnionSet<S>"),
):
    component = "composite-lattice" if stem.startswith("union_") else "core-representations"
    symbol = f"isl_{stem}_union"
    union_algebra(
        symbol,
        target_type,
        "union; BitOr::bitor",
        f"pub fn union(self, other: {selector}) -> {typed_type}; impl BitOr<{selector}> for {typed_type}, Output = {typed_type}",
        f"{equation} x {equation} -> {equation}",
        component=component,
        alignment="implicit named-parameter alignment",
        rationale="Merge semantic disjuncts with named-parameter alignment; borrowed BitOr variants use O(1) handle clones.",
    )
for stem, target_type, typed_type, equation in (
    ("map", "Map<D = Dyn, R = Dyn>", "Map<D, R>", "(D, R)"),
    ("set", "Set<S = Dyn>", "Set<S>", "S"),
):
    union_algebra(
        f"isl_{stem}_union_disjoint",
        target_type,
        "union_disjoint",
        f"pub fn union_disjoint(self, other: {typed_type}) -> {typed_type}",
        f"{equation} x disjoint {equation} -> {equation}",
        component="core-representations",
        alignment="implicit named-parameter alignment",
        rationale="Retain the checked-by-contract disjoint fast path as named vocabulary distinct from general union.",
    )
for symbol, target_type, item, signature, equation, rationale in (
    ("isl_union_map_add_map", "UnionMap<D = Dyn, R = Dyn>", "insert_map", "pub fn insert_map(self, map: Map<D, R>) -> UnionMap<D, R>", "UnionMap<D, R> + Map<D, R> -> UnionMap<D, R>", "Insert or merge one homogeneous map member carrying the union's declared endpoint descriptors."),
    ("isl_union_set_add_set", "UnionSet<S = Dyn>", "insert_set", "pub fn insert_set(self, set: Set<S>) -> UnionSet<S>", "UnionSet<S> + Set<S> -> UnionSet<S>", "Insert or merge one homogeneous set member carrying the union's declared tuple descriptor."),
):
    union_algebra(
        symbol,
        target_type,
        item,
        signature,
        equation,
        component="composite-lattice",
        alignment="implicit named-parameter alignment",
        rationale=rationale,
    )

for stem, target_type, typed_type, operand, equation in (
    ("multi_pw_aff", "MultiPwAff<D = Dyn, R = Dyn>", "MultiPwAff<D, R>", "MultiPwAff<D, R>", "(D, R)"),
    ("multi_union_pw_aff", "MultiUnionPwAff<D = Dyn, R = Dyn>", "MultiUnionPwAff<D, R>", "MultiUnionPwAff<D, R>", "(D, R)"),
    ("pw_aff", "PwAff<D = Dyn>", "PwAff<D>", "PwAff<D>", "D"),
    ("pw_multi_aff", "PwMultiAff<D = Dyn, R = Dyn>", "PwMultiAff<D, R>", "PwMultiAff<D, R>", "(D, R)"),
    ("union_pw_aff", "UnionPwAff<D = Dyn>", "UnionPwAff<D>", "UnionPwAff<D>", "D"),
    ("union_pw_multi_aff", "UnionPwMultiAff<D = Dyn, R = Dyn>", "UnionPwMultiAff<D, R>", "UnionPwMultiAff<D, R>", "(D, R)"),
):
    union_algebra(
        f"isl_{stem}_union_add",
        target_type,
        "union_add",
        f"pub fn union_add(self, other: {operand}) -> {typed_type}",
        f"{equation} x {equation} -> {equation}",
        component="composite-lattice",
        alignment="implicit named-parameter alignment",
        rationale="Add values on overlapping domains and retain either value outside the overlap; this is distinct from same-domain arithmetic addition.",
    )

for symbol, target_type, item, signature, equation in (
    ("isl_union_map_contains", "UnionMap<D = Dyn, R = Dyn>", "contains_space", "pub fn contains_space<X: TupleSpec, Y: TupleSpec>(&self, space: &MapSpace<X, Y>) -> bool", "UnionMap<D, R> x MapSpace<X, Y> -> bool"),
    ("isl_union_set_contains", "UnionSet<S = Dyn>", "contains_space", "pub fn contains_space<X: TupleSpec>(&self, space: &SetSpace<X>) -> bool", "UnionSet<S> x SetSpace<X> -> bool"),
    ("isl_union_map_extract_map", "UnionMap<D = Dyn, R = Dyn>", "extract_map", "pub fn extract_map<X: TupleSpec, Y: TupleSpec>(&self, space: MapSpace<X, Y>) -> Map<X, Y>", "UnionMap<D, R> x MapSpace<X, Y> -> Map<X, Y>"),
    ("isl_union_set_extract_set", "UnionSet<S = Dyn>", "extract_set", "pub fn extract_set<X: TupleSpec>(&self, space: SetSpace<X>) -> Set<X>", "UnionSet<S> x SetSpace<X> -> Set<X>"),
    ("isl_union_pw_aff_extract_pw_aff", "UnionPwAff<D = Dyn>", "extract_pw_aff", "pub fn extract_pw_aff<X: TupleSpec>(&self, space: SetSpace<X>) -> PwAff<X>", "UnionPwAff<D> x SetSpace<X> -> PwAff<X>"),
    ("isl_union_pw_multi_aff_extract_pw_multi_aff", "UnionPwMultiAff<D = Dyn, R = Dyn>", "extract_pw_multi_aff", "pub fn extract_pw_multi_aff<X: TupleSpec, Y: TupleSpec>(&self, space: MapSpace<X, Y>) -> PwMultiAff<X, Y>", "UnionPwMultiAff<D, R> x MapSpace<X, Y> -> PwMultiAff<X, Y>"),
    ("isl_multi_union_pw_aff_extract_multi_pw_aff", "MultiUnionPwAff<D = Dyn, R = Dyn>", "extract_multi_pw_aff", "pub fn extract_multi_pw_aff<X: TupleSpec>(&self, domain: SetSpace<X>) -> MultiPwAff<X, R>", "MultiUnionPwAff<D, R> x SetSpace<X> -> MultiPwAff<X, R>"),
):
    CORE_UNION_ALGEBRA_SYMBOLS.append(symbol)
    add(
        symbol,
        supported(
            target_type,
            item,
            signature,
            receiver="&self",
            ownership="borrows self and any space witness; returns an owned empty-or-matching member for extraction",
            tuple_equation=equation,
            fallibility="contract panic for a mixed Context or invalid witness space kind",
            error_type="panic(contract)",
            parameter_alignment="receiver parameter space replaces/aligned with witness parameters; tuple identity ignores parameters",
            component="composite-lattice",
            phase="3",
            oracle_id="core.union_extraction",
            rationale="Use a checked typed space key; absence returns the empty value in that exact space rather than Option.",
        ),
    )

for symbol, target_type, return_type, equation in (
    ("isl_basic_set_params", "BasicSet<S = Dyn>", "BasicSet<Anonymous>", "BasicSet<S> -> BasicSet<Anonymous>"),
    ("isl_map_params", "Map<D = Dyn, R = Dyn>", "Set<Anonymous>", "Map<D, R> -> Set<Anonymous>"),
    ("isl_set_params", "Set<S = Dyn>", "Set<Anonymous>", "Set<S> -> Set<Anonymous>"),
    ("isl_union_map_params", "UnionMap<D = Dyn, R = Dyn>", "Set<Anonymous>", "UnionMap<D, R> -> Set<Anonymous>"),
    ("isl_union_set_params", "UnionSet<S = Dyn>", "Set<Anonymous>", "UnionSet<S> -> Set<Anonymous>"),
):
    CORE_UNION_ALGEBRA_SYMBOLS.append(symbol)
    add(
        symbol,
        supported(
            target_type,
            "parameter_domain",
            f"pub fn parameter_domain(self) -> {return_type}",
            receiver="self",
            ownership="consumes self; returns the owned existential parameter domain",
            tuple_equation=equation,
            weakening="all non-parameter endpoints are projected away and replaced by Anonymous",
            fallibility="active Context cancellation/quota unwind",
            error_type="private cancellation/quota unwind",
            parameter_alignment="semantic union forms preserve their receiver parameter order",
            component="feasibility-normalization",
            phase="4",
            oracle_id="core.parameter_domain",
            rationale="Project every non-parameter coordinate existentially and retain only the anonymous zero-dimensional parameter domain.",
        ),
    )
union_algebra(
    "isl_union_pw_aff_domain",
    "UnionPwAff<D = Dyn>",
    "domain",
    "pub fn domain(self) -> UnionSet<D>",
    "UnionPwAff<D> -> UnionSet<D>",
    component="composite-lattice",
    alignment="none",
    fallibility="infallible",
    rationale="Return the heterogeneous union of all piece domains while preserving D.",
)


CORE_DOMAIN_VALUE_CONSTRUCTOR_SYMBOLS: list[str] = []


def domain_value_constructor(
    symbol: str,
    target_type: str,
    item: str,
    signature: str,
    equation: str,
    *,
    alignment: str,
    rationale: str,
) -> None:
    CORE_DOMAIN_VALUE_CONSTRUCTOR_SYMBOLS.append(symbol)
    add(
        symbol,
        supported(
            target_type,
            item,
            signature,
            receiver="associated",
            ownership="consumes the domain and value/expression operands; returns the owned constructed function",
            tuple_equation=equation,
            fallibility="contract panic for mixed contexts, a non-parametric source expression, mismatched result tuples, or unnamed parameter alignment",
            error_type="panic(contract)",
            parameter_alignment=alignment,
            component="composite-lattice",
            phase="3",
            oracle_id="core.domain_value_constructor",
            rationale=rationale,
        ),
    )


domain_value_constructor(
    "isl_multi_aff_multi_val_on_domain_space",
    "MultiAff<D = Dyn, R = Dyn>",
    "multi_val_on_domain",
    "pub fn multi_val_on_domain<D: TupleSpec, R: TupleSpec>(domain: SetSpace<D>, value: MultiVal<R>) -> MultiAff<D, R>",
    "SetSpace<D> x MultiVal<R> -> MultiAff<D, R>",
    alignment="implicit named-parameter alignment",
    rationale="Construct the exact constant vector function over a checked domain space.",
)
CORE_DOMAIN_VALUE_CONSTRUCTOR_SYMBOLS.append("isl_multi_aff_multi_val_on_space")
add(
    "isl_multi_aff_multi_val_on_space",
    excluded("MultiAff::multi_val_on_domain owns this operation; the C on_space spelling is an explicit alternative alias."),
)
domain_value_constructor(
    "isl_pw_multi_aff_alloc",
    "PwMultiAff<D = Dyn, R = Dyn>",
    "on_domain",
    "pub fn on_domain<D: TupleSpec, R: TupleSpec>(domain: Set<D>, expression: MultiAff<D, R>) -> PwMultiAff<D, R>",
    "Set<D> x MultiAff<D, R> -> PwMultiAff<D, R>",
    alignment="none; exact domain space required",
    rationale="Construct one piece from an exactly typed domain and multi-affine body without exposing allocation vocabulary.",
)
domain_value_constructor(
    "isl_pw_multi_aff_multi_val_on_domain",
    "PwMultiAff<D = Dyn, R = Dyn>",
    "multi_val_on_domain",
    "pub fn multi_val_on_domain<D: TupleSpec, R: TupleSpec>(domain: Set<D>, value: MultiVal<R>) -> PwMultiAff<D, R>",
    "Set<D> x MultiVal<R> -> PwMultiAff<D, R>",
    alignment="implicit named-parameter alignment",
    rationale="Construct a constant vector value on exactly the supplied typed set domain.",
)
domain_value_constructor(
    "isl_union_pw_multi_aff_multi_val_on_domain",
    "UnionPwMultiAff<D = Dyn, R = Dyn>",
    "multi_val_on_domain",
    "pub fn multi_val_on_domain<D: TupleSpec, R: TupleSpec>(domain: UnionSet<D>, value: MultiVal<R>) -> UnionPwMultiAff<D, R>",
    "UnionSet<D> x MultiVal<R> -> UnionPwMultiAff<D, R>",
    alignment="implicit named-parameter alignment",
    rationale="Construct the same constant result vector on every member of the heterogeneous domain.",
)
for symbol, item, signature, equation, alignment, rationale in (
    ("isl_union_pw_aff_aff_on_domain", "aff_on_domain", "pub fn aff_on_domain<D: TupleSpec>(domain: UnionSet<D>, expression: Aff<Anonymous>) -> UnionPwAff<D>", "UnionSet<D> x Aff<Anonymous> -> UnionPwAff<D>", "implicit named-parameter alignment", "Replicate a parameter-only affine expression across every union-domain member."),
    ("isl_union_pw_aff_pw_aff_on_domain", "pw_aff_on_domain", "pub fn pw_aff_on_domain<D: TupleSpec>(domain: UnionSet<D>, expression: PwAff<Anonymous>) -> UnionPwAff<D>", "UnionSet<D> x PwAff<Anonymous> -> UnionPwAff<D>", "implicit named-parameter alignment", "Replicate a parameter-only piecewise expression across every union-domain member."),
    ("isl_union_pw_aff_param_on_domain_id", "param_on_domain", "pub fn param_on_domain<'a, D: TupleSpec>(domain: UnionSet<D>, id: impl IntoIdArg<'a>) -> UnionPwAff<D>", "UnionSet<D> x Id -> UnionPwAff<D>", "identity insertion followed by receiver-order alignment", "Ensure the identified parameter exists and replicate its value across every domain member."),
    ("isl_union_pw_aff_val_on_domain", "val_on_domain", "pub fn val_on_domain<D: TupleSpec>(domain: UnionSet<D>, value: impl IntoVal) -> UnionPwAff<D>", "UnionSet<D> x Val -> UnionPwAff<D>", "none", "Replicate one exact rational-or-NaN value across every domain member."),
):
    domain_value_constructor(
        symbol,
        "UnionPwAff<D = Dyn>",
        item,
        signature,
        equation,
        alignment=alignment,
        rationale=rationale,
    )
for symbol, item, operand, equation, rationale in (
    ("isl_multi_union_pw_aff_multi_val_on_domain", "multi_val_on_domain", "MultiVal<R>", "UnionSet<D> x MultiVal<R> -> MultiUnionPwAff<D, R>", "Construct a componentwise constant result across the union domain."),
    ("isl_multi_union_pw_aff_multi_aff_on_domain", "multi_aff_on_domain", "MultiAff<Anonymous, R>", "UnionSet<D> x MultiAff<Anonymous, R> -> MultiUnionPwAff<D, R>", "Replicate a parameter-only multi-affine expression across the union domain."),
    ("isl_multi_union_pw_aff_pw_multi_aff_on_domain", "pw_multi_aff_on_domain", "PwMultiAff<Anonymous, R>", "UnionSet<D> x PwMultiAff<Anonymous, R> -> MultiUnionPwAff<D, R>", "Replicate a parameter-only piecewise multi-affine expression across the union domain."),
):
    domain_value_constructor(
        symbol,
        "MultiUnionPwAff<D = Dyn, R = Dyn>",
        item,
        f"pub fn {item}<D: TupleSpec, R: TupleSpec>(domain: UnionSet<D>, expression: {operand}) -> MultiUnionPwAff<D, R>",
        equation,
        alignment="implicit named-parameter alignment",
        rationale=rationale,
    )
domain_value_constructor(
    "isl_union_set_identity_union_pw_multi_aff",
    "UnionPwMultiAff<D = Dyn, R = Dyn>",
    "identity_on_domain",
    "pub fn identity_on_domain<S: TupleSpec>(domain: UnionSet<S>) -> UnionPwMultiAff<S, S>",
    "UnionSet<S> -> UnionPwMultiAff<S, S>",
    alignment="none",
    rationale="Construct the exact identity function independently on every homogeneous set member.",
)
domain_value_constructor(
    "isl_union_map_domain_map_union_pw_multi_aff",
    "UnionPwMultiAff<D = Dyn, R = Dyn>",
    "domain_map_function",
    "pub fn domain_map_function<D: TupleSpec, R: TupleSpec>(relation: UnionMap<D, R>) -> UnionPwMultiAff<Pair<D, R>, D>",
    "UnionMap<D, R> -> UnionPwMultiAff<Pair<D, R>, D>",
    alignment="none",
    rationale="Represent projection from each wrapped relation element to its exact domain as a piecewise function.",
)
for symbol, owner in (
    ("isl_set_pw_multi_aff_on_domain_multi_val", "PwMultiAff::multi_val_on_domain"),
    ("isl_set_param_pw_aff_on_domain_id", "PwAff::param_on_domain"),
    ("isl_set_pw_aff_on_domain_val", "PwAff::val_on_domain"),
):
    CORE_DOMAIN_VALUE_CONSTRUCTOR_SYMBOLS.append(symbol)
    add(symbol, excluded(f"{owner} owns this operation; the C Set-prefixed spelling is a redundant export alias."))


CORE_RELATION_LOW_LEVEL_SYMBOLS: list[str] = []

FLAT_PRODUCT_OWNERS = {
    "isl_basic_map_flat_range_product": "BasicMap::range_product",
    "isl_map_flat_domain_product": "Map::domain_product",
    "isl_map_flat_range_product": "Map::range_product",
    "isl_multi_aff_flat_range_product": "MultiAff::range_product",
    "isl_multi_pw_aff_flat_range_product": "MultiPwAff::range_product",
    "isl_multi_union_pw_aff_flat_range_product": "MultiUnionPwAff::range_product",
    "isl_pw_multi_aff_flat_range_product": "PwMultiAff::range_product",
    "isl_union_map_flat_domain_product": "UnionMap::domain_product",
    "isl_union_map_flat_range_product": "UnionMap::range_product",
    "isl_union_pw_multi_aff_flat_range_product": "UnionPwMultiAff::range_product",
}
for symbol, owner in FLAT_PRODUCT_OWNERS.items():
    CORE_RELATION_LOW_LEVEL_SYMBOLS.append(symbol)
    add(
        symbol,
        excluded(
            f"{owner} preserves nested tuple identity with Pair; the C flat variant cannot bypass that public structure (call an explicit flatten operation when needed)."
        ),
    )

for symbol, target_type, item, equation, component in (
    ("isl_map_domain_is_wrapping", "Map<D = Dyn, R = Dyn>", "domain_is_wrapping", "(D, R) -> bool", "core-representations"),
    ("isl_map_range_is_wrapping", "Map<D = Dyn, R = Dyn>", "range_is_wrapping", "(D, R) -> bool", "core-representations"),
    ("isl_multi_aff_range_is_wrapping", "MultiAff<D = Dyn, R = Dyn>", "range_is_wrapping", "(D, R) -> bool", "composite-lattice"),
    ("isl_multi_pw_aff_range_is_wrapping", "MultiPwAff<D = Dyn, R = Dyn>", "range_is_wrapping", "(D, R) -> bool", "composite-lattice"),
    ("isl_multi_union_pw_aff_range_is_wrapping", "MultiUnionPwAff<D = Dyn, R = Dyn>", "range_is_wrapping", "(D, R) -> bool", "composite-lattice"),
):
    CORE_RELATION_LOW_LEVEL_SYMBOLS.append(symbol)
    add(
        symbol,
        supported(
            target_type,
            item,
            f"pub fn {item}(&self) -> bool",
            receiver="&self",
            ownership="borrows self",
            tuple_equation=equation,
            fallibility="infallible",
            error_type="Never",
            parameter_alignment="none",
            component=component,
            phase="2" if component == "core-representations" else "3",
            oracle_id="core.tuple_shape_predicate",
            rationale="Expose the cheap runtime nested-space shape check without weakening or claiming a specific Pair refinement.",
        ),
    )

for stem, target_type, typed_type, selector, equation in (
    ("basic_map", "BasicMap<D = Dyn, R = Dyn>", "BasicMap<D, R>", "BasicMapDim", "(D, R)"),
    ("basic_set", "BasicSet<S = Dyn>", "BasicSet<S>", "BasicSetDim", "S"),
    ("map", "Map<D = Dyn, R = Dyn>", "Map<D, R>", "MapDim", "(D, R)"),
    ("set", "Set<S = Dyn>", "Set<S>", "SetDim", "S"),
):
    for qualifier in ("involving", "not_involving"):
        symbol = f"isl_{stem}_drop_constraints_{qualifier}_dims"
        item = f"drop_constraints_{qualifier}"
        CORE_RELATION_LOW_LEVEL_SYMBOLS.append(symbol)
        add(
            symbol,
            supported(
                target_type,
                item,
                f"pub fn {item}(self, dim: {selector}, range: impl RangeBounds<usize>) -> {typed_type}",
                receiver="self",
                ownership="consumes self; returns the owned relation after constraint removal",
                tuple_equation=f"{equation} x {selector} range -> {equation}",
                fallibility="contract panic for an invalid selector/range",
                error_type="panic(contract)",
                parameter_alignment="none",
                component="core-representations",
                phase="2",
                oracle_id="core.constraint_filter",
                rationale="Remove whole constraints selected by coordinate involvement without changing the relation's space or tuple descriptors.",
            ),
        )

for stem, target_type, order, equation in (
    ("basic_map", "BasicMap<D = Dyn, R = Dyn>", "MapMatrixOrder", "(D, R)"),
    ("basic_set", "BasicSet<S = Dyn>", "SetMatrixOrder", "S"),
):
    for kind in ("equalities", "inequalities"):
        symbol = f"isl_{stem}_{kind}_matrix"
        CORE_RELATION_LOW_LEVEL_SYMBOLS.append(symbol)
        add(
            symbol,
            supported(
                target_type,
                f"{kind}_matrix",
                f"pub fn {kind}_matrix(&self, order: {order}) -> low_level::IntMat",
                receiver="&self",
                ownership="borrows self; returns an owned integer coefficient matrix",
                tuple_equation=f"{equation} x {order} -> IntMat",
                fallibility="contract panic for an invalid or duplicate coefficient-block order",
                error_type="panic(contract)",
                parameter_alignment="none",
                component="core-representations",
                phase="2",
                oracle_id="core.constraint_matrix",
                rationale="Replace five/four raw dimension-order arguments with one validated family-specific matrix order and keep backend integers private.",
            ),
        )
CORE_RELATION_LOW_LEVEL_SYMBOLS.append("isl_basic_set_dims_get_sign")
add(
    "isl_basic_set_dims_get_sign",
    supported(
        "BasicSet<S = Dyn>",
        "dim_signs",
        "pub fn dim_signs(&self, dim: BasicSetDim, range: impl RangeBounds<usize>) -> Vec<Ordering>",
        receiver="&self",
        ownership="borrows self; returns one owned sign result per selected coordinate",
        tuple_equation="S x BasicSetDim range -> Vec<Ordering>",
        fallibility="contract panic for an invalid selector/range",
        error_type="panic(contract)",
        parameter_alignment="none",
        component="core-representations",
        phase="2",
        oracle_id="core.constraint_signs",
        rationale="Replace the caller-owned integer output buffer with a sized Vec of exact three-way sign orderings.",
    ),
)


CORE_RELATION_TRANSFORM_SYMBOLS: list[str] = []


def relation_transform(
    symbol: str,
    target_type: str,
    item: str,
    signature: str,
    equation: str,
    *,
    component: str,
    alignment: str = "none",
    rationale: str,
    fallibility: str | None = None,
    weakening: str = "none",
) -> None:
    CORE_RELATION_TRANSFORM_SYMBOLS.append(symbol)
    if fallibility is None:
        fallibility = (
            "contract panic for mixed contexts, incompatible spaces, or unnamed parameter alignment; cancellation/quota unwind"
            if component == "feasibility-normalization"
            else "contract panic for mixed contexts, incompatible spaces, or unnamed parameter alignment"
            if alignment == "implicit named-parameter alignment"
            else "contract panic for an incompatible space or tuple shape"
        )
    add(
        symbol,
        supported(
            target_type,
            item,
            signature,
            receiver="self",
            ownership="consumes self and any owned operand; returns the owned transformed relation/expression",
            tuple_equation=equation,
            weakening=weakening,
            fallibility=fallibility,
            error_type=(
                "panic(contract); cancellation/quota unwind"
                if component == "feasibility-normalization"
                else "panic(contract)"
                if "contract panic" in fallibility
                else "Never"
            ),
            parameter_alignment=alignment,
            component=component,
            phase={"core-representations": "2", "composite-lattice": "3", "feasibility-normalization": "4"}[component],
            oracle_id="core.relation_transform",
            rationale=rationale,
        ),
    )


for stem, target_type, typed_type, equation in (
    ("basic_map", "BasicMap<D = Dyn, R = Dyn>", "BasicMap<D, R>", "(D, R)"),
    ("basic_set", "BasicSet<S = Dyn>", "BasicSet<S>", "S"),
    ("map", "Map<D = Dyn, R = Dyn>", "Map<D, R>", "(D, R)"),
    ("set", "Set<S = Dyn>", "Set<S>", "S"),
):
    relation_transform(
        f"isl_{stem}_neg",
        target_type,
        "neg",
        f"pub fn neg(self) -> {typed_type}",
        f"{equation} -> {equation}",
        component="core-representations",
        rationale="Negate represented set/range coordinates while retaining their tuple identity; no Neg trait is provided for relation types.",
    )
for stem, target_type, typed_type, equation in (
    ("map", "Map<D = Dyn, R = Dyn>", "Map<D, R>", "(D, R)"),
    ("set", "Set<S = Dyn>", "Set<S>", "S"),
):
    relation_transform(
        f"isl_{stem}_complement",
        target_type,
        "complement",
        f"pub fn complement(self) -> {typed_type}",
        f"{equation} -> {equation}",
        component="feasibility-normalization",
        rationale="Construct the exact Presburger complement explicitly without changing the ambient tuple space.",
    )
for stem, target_type, typed_type, equation, alignment in (
    ("basic_map", "BasicMap<D = Dyn, R = Dyn>", "BasicMap<D, R>", "(D, R)", "none; equal parameter order and spaces required"),
    ("map", "Map<D = Dyn, R = Dyn>", "Map<D, R>", "(D, R)", "implicit named-parameter alignment"),
    ("set", "Set<S = Dyn>", "Set<S>", "S", "implicit named-parameter alignment"),
):
    relation_transform(
        f"isl_{stem}_sum",
        target_type,
        "sum",
        f"pub fn sum(self, other: {typed_type}) -> {typed_type}",
        f"{equation} x {equation} -> {equation}",
        component="feasibility-normalization",
        alignment=alignment,
        rationale="Compute the coordinatewise Minkowski sum in a matching ambient space while preserving tuple descriptors.",
    )

for stem, basic, relation, set_type, map_type in (
    ("basic_map", True, "BasicMap", "BasicSet", "BasicMap"),
    ("map", False, "Map", "Set", "Map"),
):
    relation_transform(
        f"isl_{stem}_deltas",
        f"{relation}<S, S>",
        "deltas",
        f"pub fn deltas(self) -> {set_type}<S>",
        f"{relation}<S, S> -> {set_type}<S>",
        component="feasibility-normalization",
        rationale="Project a homogeneous relation to range minus domain; equal endpoint spaces are structural in the receiver type.",
    )
    relation_transform(
        f"isl_{stem}_deltas_map",
        f"{relation}<S, S>",
        "deltas_map",
        f"pub fn deltas_map(self) -> {map_type}<Pair<S, S>, S>",
        f"{relation}<S, S> -> {map_type}<Pair<S, S>, S>",
        component="feasibility-normalization",
        rationale="Retain each wrapped source relation element while mapping it to range minus domain.",
    )
relation_transform(
    "isl_union_map_deltas",
    "UnionMap<D = Dyn, R = Dyn>",
    "deltas",
    "pub fn deltas(self) -> UnionSet<D>",
    "UnionMap<D, R> -> UnionSet<D> for members with equal endpoint spaces",
    component="feasibility-normalization",
    alignment="implicit named-parameter alignment",
    rationale="Filter to members whose runtime endpoint spaces match, then return each range-minus-domain set under D.",
)
relation_transform(
    "isl_union_map_deltas_map",
    "UnionMap<D = Dyn, R = Dyn>",
    "deltas_map",
    "pub fn deltas_map(self) -> UnionMap<Pair<D, R>, D>",
    "UnionMap<D, R> -> UnionMap<Pair<D, R>, D> for members with equal endpoint spaces",
    component="feasibility-normalization",
    alignment="implicit named-parameter alignment",
    rationale="Filter to homogeneous endpoint members and retain each wrapped source alongside its delta.",
)
relation_transform(
    "isl_set_translation",
    "Set<S = Dyn>",
    "translation",
    "pub fn translation(self) -> Map<S, S>",
    "Set<S> -> Map<S, S>",
    component="feasibility-normalization",
    rationale="Construct all pairs whose range-minus-domain belongs to the supplied delta set.",
)
relation_transform(
    "isl_set_wrapped_reverse",
    "Set<Pair<A, B>>",
    "wrapped_reverse",
    "pub fn wrapped_reverse(self) -> Set<Pair<B, A>>",
    "Pair<A, B> -> Pair<B, A>",
    component="core-representations",
    rationale="Reverse the two factors of every wrapped set element without flattening nested tuple identity.",
)
relation_transform(
    "isl_set_flatten_map",
    "Set<S = Dyn>",
    "flatten_map",
    "pub fn flatten_map(self) -> Map<S, Anonymous>",
    "Set<S> -> Map<S, Anonymous>",
    component="core-representations",
    weakening="range nested structure is explicitly flattened to Anonymous",
    rationale="Return the exact relation from each original tuple to its explicitly flattened anonymous coordinate tuple.",
)
relation_transform(
    "isl_set_indicator_function",
    "Set<S = Dyn>",
    "indicator_function",
    "pub fn indicator_function(self) -> PwAff<S>",
    "Set<S> -> PwAff<S>",
    component="composite-lattice",
    rationale="Construct the total zero/one piecewise-affine characteristic function over the same ambient domain.",
)
relation_transform(
    "isl_pw_aff_cond",
    "PwAff<D = Dyn>",
    "select",
    "pub fn select(self, if_true: PwAff<D>, if_false: PwAff<D>) -> PwAff<D>",
    "condition PwAff<D> x PwAff<D> x PwAff<D> -> PwAff<D>",
    component="composite-lattice",
    alignment="implicit named-parameter alignment",
    rationale="Select between two expressions by zero/nonzero condition values; NaN conditions conservatively produce NaN.",
)
relation_transform(
    "isl_pw_aff_params",
    "PwAff<D = Dyn>",
    "parameter_domain",
    "pub fn parameter_domain(self) -> Set<Anonymous>",
    "PwAff<D> -> Set<Anonymous>",
    component="feasibility-normalization",
    weakening="domain coordinates are projected away and replaced by Anonymous",
    rationale="Project the piecewise domain onto its anonymous parameter domain, matching other consuming parameter_domain operations.",
)
for symbol, target_type, typed_type, equation in (
    ("isl_union_map_universe", "UnionMap<D = Dyn, R = Dyn>", "UnionMap<D, R>", "(D, R)"),
    ("isl_union_set_universe", "UnionSet<S = Dyn>", "UnionSet<S>", "S"),
):
    relation_transform(
        symbol,
        target_type,
        "universe",
        f"pub fn universe(self) -> {typed_type}",
        f"{equation} -> {equation}",
        component="composite-lattice",
        fallibility="infallible",
        rationale="Replace each existing homogeneous member by its universe while preserving the union's parameter and tuple descriptors.",
    )
for symbol, target_type, signature, equation in (
    ("isl_union_pw_aff_zero_union_set", "UnionPwAff<D = Dyn>", "pub fn zero_union_set(self) -> UnionSet<D>", "UnionPwAff<D> -> UnionSet<D>"),
    ("isl_multi_union_pw_aff_zero_union_set", "MultiUnionPwAff<D = Dyn, R = Dyn>", "pub fn zero_union_set(self) -> UnionSet<D>", "MultiUnionPwAff<D, R> -> UnionSet<D>"),
):
    relation_transform(
        symbol,
        target_type,
        "zero_union_set",
        signature,
        equation,
        component="composite-lattice",
        rationale="Return the heterogeneous domain locus where every represented result component equals zero.",
    )
relation_transform(
    "isl_set_reset_space",
    "Set<Dyn>",
    "reset_space",
    "pub fn reset_space<S: TupleSpec>(self, space: SetSpace<S>) -> Set<S>",
    "Set<Dyn> x SetSpace<S> -> Set<S>",
    component="core-representations",
    weakening="requires explicit prior Dyn erasure and installs the checked descriptor S",
    rationale="Relabel an equal-dimensional set space only after the caller explicitly erases any stale static tuple claim.",
)
relation_transform(
    "isl_set_split_dims",
    "Set<S = Dyn>",
    "split_dims",
    "pub fn split_dims(self, dim: SetDim, range: impl RangeBounds<usize>) -> Set<S>",
    "Set<S> x SetDim range -> Set<S>",
    component="feasibility-normalization",
    rationale="Partition selected coordinates into nonnegative/negative disjuncts without changing the ambient tuple space.",
)

CORE_RELATION_TRANSFORM_SYMBOLS.append("isl_union_map_remove_map_if")
add(
    "isl_union_map_remove_map_if",
    supported(
        "UnionMap<D = Dyn, R = Dyn>",
        "remove_maps_if; try_remove_maps_if",
        "pub fn remove_maps_if(self, predicate: impl FnMut(&Map<D, R>) -> bool) -> Self; pub fn try_remove_maps_if<E>(self, predicate: impl FnMut(&Map<D, R>) -> Result<bool, E>) -> Result<Self, E>",
        receiver="self",
        ownership="consumes self; each map is borrowed only for the immediate predicate call",
        tuple_equation="UnionMap<D, R> -> UnionMap<D, R>",
        fallibility="infallible bool callback or caller-defined E from the fallible variant; callback panic resumes after cleanup",
        error_type="E for try_remove_maps_if; panic resumes",
        parameter_alignment="none",
        callback_behavior="predicate is invoked immediately in unspecified member order; borrows cannot escape",
        user_error_behavior="fallible callback error E aborts filtering, cleans up, and returns unchanged ownership semantics",
        component="composite-lattice",
        phase="3",
        oracle_id="core.union_filter",
        rationale="Preserve remove-on-true semantics explicitly and replace the C callback/user pointer with safe immediate closures.",
    ),
)


CORE_ORDER_RELATION_SYMBOLS: list[str] = []


def order_relation(
    symbol: str,
    target_type: str,
    item: str,
    signature: str,
    equation: str,
    *,
    receiver: str,
    ownership: str,
    component: str,
    alignment: str,
    rationale: str,
    fallibility: str | None = None,
) -> None:
    CORE_ORDER_RELATION_SYMBOLS.append(symbol)
    if fallibility is None:
        if component in {"feasibility-normalization", "presburger-completion"}:
            fallibility = (
                "contract panic for mixed contexts, incompatible spaces, invalid coordinate bounds, or unnamed parameter alignment; "
                "cancellation/quota unwind"
            )
        elif alignment == "implicit named-parameter alignment":
            fallibility = (
                "contract panic for mixed contexts, incompatible spaces, invalid coordinate bounds, or unnamed parameter alignment"
            )
        else:
            fallibility = "contract panic for an incompatible space, tuple shape, or coordinate bound"
    add(
        symbol,
        supported(
            target_type,
            item,
            signature,
            receiver=receiver,
            ownership=ownership,
            tuple_equation=equation,
            fallibility=fallibility,
            error_type=(
                "panic(contract); cancellation/quota unwind"
                if "cancellation/quota unwind" in fallibility
                else "panic(contract)"
                if "contract panic" in fallibility
                else "Never"
            ),
            parameter_alignment=alignment,
            component=component,
            phase={
                "core-representations": "2",
                "composite-lattice": "3",
                "feasibility-normalization": "4",
                "presburger-completion": "5",
            }[component],
            oracle_id="core.order_relation",
            rationale=rationale,
        ),
    )


for symbol, item, signature, rationale in (
    (
        "isl_basic_map_equal",
        "equal_prefix",
        "pub fn equal_prefix(space: MapSpace<D, R>, n: usize) -> BasicMap<D, R>",
        "Construct the basic relation where the first n input and output coordinates are pairwise equal.",
    ),
    (
        "isl_basic_map_less_at",
        "less_at",
        "pub fn less_at(space: MapSpace<D, R>, pos: usize) -> BasicMap<D, R>",
        "Construct the strict lexicographic branch with an equal prefix before the selected input/output coordinate.",
    ),
    (
        "isl_basic_map_more_at",
        "more_at",
        "pub fn more_at(space: MapSpace<D, R>, pos: usize) -> BasicMap<D, R>",
        "Construct the reverse strict lexicographic branch with an equal prefix before the selected coordinate.",
    ),
):
    order_relation(
        symbol,
        "BasicMap<D = Dyn, R = Dyn>",
        item,
        signature,
        "MapSpace<D, R> -> BasicMap<D, R>",
        receiver="associated",
        ownership="consumes the checked map-space witness; returns an owned BasicMap",
        component="core-representations",
        alignment="none; the checked MapSpace fixes parameter order",
        rationale=rationale,
    )

for symbol, item in (
    ("isl_basic_map_order_ge", "order_ge"),
    ("isl_basic_map_order_gt", "order_gt"),
):
    order_relation(
        symbol,
        "BasicMap<D = Dyn, R = Dyn>",
        item,
        f"pub fn {item}(self, lhs: (BasicMapDim, usize), rhs: (BasicMapDim, usize)) -> BasicMap<D, R>",
        "BasicMap<D, R> x two BasicMapDim coordinates -> BasicMap<D, R>",
        receiver="self",
        ownership="consumes self; returns the owned relation with the additional coordinate order constraint",
        component="core-representations",
        alignment="none",
        rationale="Add the named integral coordinate inequality using an object-specific selector without changing either tuple descriptor.",
    )

for symbol, item in (
    ("isl_map_oppose", "oppose"),
    ("isl_map_order_ge", "order_ge"),
    ("isl_map_order_gt", "order_gt"),
    ("isl_map_order_le", "order_le"),
    ("isl_map_order_lt", "order_lt"),
):
    order_relation(
        symbol,
        "Map<D = Dyn, R = Dyn>",
        item,
        f"pub fn {item}(self, lhs: (MapDim, usize), rhs: (MapDim, usize)) -> Map<D, R>",
        "Map<D, R> x two MapDim coordinates -> Map<D, R>",
        receiver="self",
        ownership="consumes self; returns the owned relation with the additional coordinate constraint",
        component="core-representations",
        alignment="none",
        rationale=(
            "Constrain the selected integral coordinates to have opposite values without overloading arithmetic negation."
            if item == "oppose"
            else "Add the named integral coordinate inequality using an object-specific selector without changing either tuple descriptor."
        ),
    )

for order in ("lt", "le", "gt", "ge"):
    order_relation(
        f"isl_map_lex_{order}",
        "Map<S, S>",
        f"lex_{order}",
        f"pub fn lex_{order}(space: SetSpace<S>) -> Map<S, S>",
        "SetSpace<S> -> Map<S, S>",
        receiver="associated",
        ownership="consumes the checked set-space witness; returns the owned homogeneous lexicographic relation",
        component="core-representations",
        alignment="none; the checked SetSpace fixes parameter order",
        rationale="Construct the full lexicographic order relation over two copies of the checked set tuple.",
    )
    order_relation(
        f"isl_map_lex_{order}_first",
        "Map<D = Dyn, R = Dyn>",
        f"lex_{order}_first",
        f"pub fn lex_{order}_first(space: MapSpace<D, R>, n: usize) -> Map<D, R>",
        "MapSpace<D, R> x prefix length -> Map<D, R>",
        receiver="associated",
        ownership="consumes the checked map-space witness; returns the owned prefix-order relation",
        component="core-representations",
        alignment="none; the checked MapSpace fixes parameter order",
        rationale="Construct lexicographic order on exactly the first n input/output coordinates while preserving both tuple descriptors.",
    )

for order in ("lt", "le", "gt", "ge"):
    order_relation(
        f"isl_multi_aff_lex_{order}_set",
        "MultiAff<D = Dyn, R = Dyn>",
        f"lex_{order}_set",
        f"pub fn lex_{order}_set(self, other: MultiAff<D, R>) -> Set<D>",
        "MultiAff<D, R> x MultiAff<D, R> -> Set<D>",
        receiver="self",
        ownership="consumes both affine vectors; returns the owned comparison locus",
        component="composite-lattice",
        alignment="none; equal parameter order and spaces required",
        rationale="Return the exact common-domain locus where the two affine result tuples satisfy the named lexicographic order.",
    )

for item in ("eq", "lex_lt", "lex_le", "lex_gt", "lex_ge"):
    order_relation(
        f"isl_multi_pw_aff_{item}_map",
        "MultiPwAff<D = Dyn, R = Dyn>",
        f"{item}_map",
        f"pub fn {item}_map<E: TupleSpec>(self, other: MultiPwAff<E, R>) -> Map<D, E>",
        "MultiPwAff<D, R> x MultiPwAff<E, R> -> Map<D, E>",
        receiver="self",
        ownership="consumes both piecewise-affine vectors; returns the owned relation between their domains",
        component="composite-lattice",
        alignment="implicit named-parameter alignment",
        rationale="Relate independently typed domain points whose shared-result-space vectors satisfy the named equality or lexicographic order.",
    )

for order in ("lt", "le", "gt", "ge"):
    order_relation(
        f"isl_set_lex_{order}_set",
        "Set<S = Dyn>",
        f"lex_{order}_set",
        f"pub fn lex_{order}_set(self, other: Set<S>) -> Map<S, S>",
        "Set<S> x Set<S> -> Map<S, S>",
        receiver="self",
        ownership="consumes both sets; returns the owned restricted lexicographic relation",
        component="feasibility-normalization",
        alignment="implicit named-parameter alignment",
        rationale="Restrict the homogeneous lexicographic order relation to the two supplied set domains.",
    )
    order_relation(
        f"isl_map_lex_{order}_map",
        "Map<D = Dyn, R = Dyn>",
        f"lex_{order}_map",
        f"pub fn lex_{order}_map<E: TupleSpec>(self, other: Map<E, R>) -> Map<D, E>",
        "Map<D, R> x Map<E, R> -> Map<D, E>",
        receiver="self",
        ownership="consumes both relations; returns the owned relation between source domains",
        component="presburger-completion",
        alignment="implicit named-parameter alignment",
        rationale="Compose each relation with the order on their shared range tuple, preserving both independently typed domains.",
    )
    order_relation(
        f"isl_union_map_lex_{order}_union_map",
        "UnionMap<D = Dyn, R = Dyn>",
        f"lex_{order}_union_map",
        f"pub fn lex_{order}_union_map<E: TupleSpec>(self, other: UnionMap<E, R>) -> UnionMap<D, E>",
        "UnionMap<D, R> x UnionMap<E, R> -> UnionMap<D, E> for member pairs with matching range spaces",
        receiver="self",
        ownership="consumes both union relations; returns the owned memberwise comparison relation",
        component="presburger-completion",
        alignment="implicit named-parameter alignment",
        rationale="Compare range values for every member pair with matching concrete range spaces and relate their independently typed domains.",
    )
    order_relation(
        f"isl_union_set_lex_{order}_union_set",
        "UnionSet<S = Dyn>",
        f"lex_{order}_union_set",
        f"pub fn lex_{order}_union_set(self, other: UnionSet<S>) -> UnionMap<S, S>",
        "UnionSet<S> x UnionSet<S> -> UnionMap<S, S> for members with matching concrete set spaces",
        receiver="self",
        ownership="consumes both union sets; returns the owned memberwise restricted order relation",
        component="feasibility-normalization",
        alignment="implicit named-parameter alignment",
        rationale="Construct restricted lexicographic relations only between members with the same concrete set space under S.",
    )

for item in ("eq", "lex_lt", "lex_le", "lex_gt", "lex_ge"):
    order_relation(
        f"isl_map_{item}_at_multi_pw_aff",
        "Map<S, S>",
        f"{item}_at",
        f"pub fn {item}_at<V: TupleSpec>(self, values: MultiPwAff<S, V>) -> Map<S, S>",
        "Map<S, S> x MultiPwAff<S, V> -> Map<S, S>",
        receiver="self",
        ownership="consumes the relation and value function; returns the owned filtered relation",
        component="feasibility-normalization",
        alignment="implicit named-parameter alignment",
        rationale="Keep homogeneous relation pairs whose endpoint values satisfy the named equality or lexicographic order.",
    )
    order_relation(
        f"isl_union_map_{item}_at_multi_union_pw_aff",
        "UnionMap<D = Dyn, R = Dyn>",
        f"{item}_at",
        f"pub fn {item}_at<V: TupleSpec>(self, values: MultiUnionPwAff<Dyn, V>) -> UnionMap<D, R>",
        "UnionMap<D, R> x MultiUnionPwAff<Dyn, V> -> UnionMap<D, R>",
        receiver="self",
        ownership="consumes the union relation and domain-erased heterogeneous value function; returns the owned filtered union relation",
        component="presburger-completion",
        alignment="implicit named-parameter alignment; explicit Dyn domain erasure lets one function cover both endpoint roles",
        rationale="Filter every union-map member by values extracted independently for its concrete domain and range spaces without erasing D or R.",
    )


CORE_SOLVER_COMPLETION_SYMBOLS: list[str] = []


def solver_completion(
    symbol: str,
    target_type: str,
    item: str,
    signature: str,
    equation: str,
    *,
    receiver: str,
    ownership: str,
    component: str,
    rationale: str,
    alignment: str = "none",
    fallibility: str | None = None,
    error_type: str | None = None,
    callback_behavior: str = "none",
    user_error_behavior: str = "not applicable",
) -> None:
    CORE_SOLVER_COMPLETION_SYMBOLS.append(symbol)
    if fallibility is None:
        fallibility = (
            "contract panic for mixed contexts, incompatible spaces, invalid positions, unnamed parameter alignment, or an unbounded lexicographic optimum; "
            "cancellation/quota unwind"
            if component == "presburger-completion"
            else "contract panic for mixed contexts, incompatible spaces, invalid positions, or unnamed parameter alignment; cancellation/quota unwind"
            if component == "feasibility-normalization"
            else "contract panic for an invalid selector or position"
        )
    if error_type is None:
        error_type = (
            "panic(contract); cancellation/quota unwind"
            if "cancellation/quota unwind" in fallibility
            else "panic(contract)"
            if "contract panic" in fallibility
            else "Never"
        )
    add(
        symbol,
        supported(
            target_type,
            item,
            signature,
            receiver=receiver,
            ownership=ownership,
            tuple_equation=equation,
            fallibility=fallibility,
            error_type=error_type,
            parameter_alignment=alignment,
            callback_behavior=callback_behavior,
            user_error_behavior=user_error_behavior,
            component=component,
            phase={
                "core-representations": "2",
                "feasibility-normalization": "4",
                "presburger-completion": "5",
            }[component],
            oracle_id="core.solver_completion",
            rationale=rationale,
        ),
    )


for symbol, rationale in {
    "isl_basic_set_positive_orthant": "BasicSet::nat_universe already constructs the nonnegative orthant from the same checked SetSpace; this internal PIP alias has no distinct public contract.",
    "isl_basic_set_compare_at": "This disjoint-basic-set sorting heuristic has a fragile common-prefix precondition and an incomparable sentinel; the private scheduler/normalizer owns it rather than a public relation order.",
    "isl_set_follows_at": "This existential common-prefix ordering helper is private scheduler machinery, not a stable mathematical ordering or public Set operation.",
}.items():
    CORE_SOLVER_COMPLETION_SYMBOLS.append(symbol)
    add(symbol, excluded(rationale))

solver_completion(
    "isl_basic_map_image_is_bounded",
    "BasicMap<D = Dyn, R = Dyn>",
    "image_is_bounded",
    "pub fn image_is_bounded(&self) -> bool",
    "BasicMap<D, R> -> bool",
    receiver="&self",
    ownership="borrows self; temporary recession-cone/tableau state remains private",
    component="feasibility-normalization",
    rationale="Test whether every fiber image is bounded for fixed parameters and domain values without projecting away D.",
    fallibility="active Context cancellation/quota unwind",
    error_type="private cancellation/quota unwind",
)
solver_completion(
    "isl_set_dim_is_bounded",
    "Set<S = Dyn>",
    "dim_is_bounded",
    "pub fn dim_is_bounded(&self, dim: SetDim, pos: usize) -> bool",
    "Set<S> x SetDim coordinate -> bool",
    receiver="&self",
    ownership="borrows self",
    component="core-representations",
    rationale="Combine the stored lower/upper-bound involvement checks behind the set-specific selector used by the neighboring bound queries.",
)

for symbol, target_type, item, result_type, equation in (
    ("isl_basic_map_affine_hull", "BasicMap<D = Dyn, R = Dyn>", "affine_hull", "BasicMap<D, R>", "BasicMap<D, R> -> BasicMap<D, R>"),
    ("isl_basic_set_affine_hull", "BasicSet<S = Dyn>", "affine_hull", "BasicSet<S>", "BasicSet<S> -> BasicSet<S>"),
    ("isl_map_affine_hull", "Map<D = Dyn, R = Dyn>", "affine_hull", "BasicMap<D, R>", "Map<D, R> -> BasicMap<D, R>"),
    ("isl_map_convex_hull", "Map<D = Dyn, R = Dyn>", "convex_hull", "BasicMap<D, R>", "Map<D, R> -> BasicMap<D, R>"),
    ("isl_map_plain_unshifted_simple_hull", "Map<D = Dyn, R = Dyn>", "plain_unshifted_simple_hull", "BasicMap<D, R>", "Map<D, R> -> BasicMap<D, R>"),
    ("isl_map_polyhedral_hull", "Map<D = Dyn, R = Dyn>", "polyhedral_hull", "BasicMap<D, R>", "Map<D, R> -> BasicMap<D, R>"),
    ("isl_map_simple_hull", "Map<D = Dyn, R = Dyn>", "simple_hull", "BasicMap<D, R>", "Map<D, R> -> BasicMap<D, R>"),
    ("isl_map_unshifted_simple_hull", "Map<D = Dyn, R = Dyn>", "unshifted_simple_hull", "BasicMap<D, R>", "Map<D, R> -> BasicMap<D, R>"),
    ("isl_set_affine_hull", "Set<S = Dyn>", "affine_hull", "BasicSet<S>", "Set<S> -> BasicSet<S>"),
    ("isl_set_bounded_simple_hull", "Set<S = Dyn>", "bounded_simple_hull", "BasicSet<S>", "Set<S> -> BasicSet<S>"),
    ("isl_set_convex_hull", "Set<S = Dyn>", "convex_hull", "BasicSet<S>", "Set<S> -> BasicSet<S>"),
    ("isl_set_plain_unshifted_simple_hull", "Set<S = Dyn>", "plain_unshifted_simple_hull", "BasicSet<S>", "Set<S> -> BasicSet<S>"),
    ("isl_set_polyhedral_hull", "Set<S = Dyn>", "polyhedral_hull", "BasicSet<S>", "Set<S> -> BasicSet<S>"),
    ("isl_set_simple_hull", "Set<S = Dyn>", "simple_hull", "BasicSet<S>", "Set<S> -> BasicSet<S>"),
    ("isl_set_unshifted_simple_hull", "Set<S = Dyn>", "unshifted_simple_hull", "BasicSet<S>", "Set<S> -> BasicSet<S>"),
    ("isl_union_map_affine_hull", "UnionMap<D = Dyn, R = Dyn>", "affine_hull", "UnionMap<D, R>", "UnionMap<D, R> -> UnionMap<D, R>"),
    ("isl_union_map_plain_unshifted_simple_hull", "UnionMap<D = Dyn, R = Dyn>", "plain_unshifted_simple_hull", "UnionMap<D, R>", "UnionMap<D, R> -> UnionMap<D, R>"),
    ("isl_union_map_polyhedral_hull", "UnionMap<D = Dyn, R = Dyn>", "polyhedral_hull", "UnionMap<D, R>", "UnionMap<D, R> -> UnionMap<D, R>"),
    ("isl_union_map_simple_hull", "UnionMap<D = Dyn, R = Dyn>", "simple_hull", "UnionMap<D, R>", "UnionMap<D, R> -> UnionMap<D, R>"),
    ("isl_union_set_affine_hull", "UnionSet<S = Dyn>", "affine_hull", "UnionSet<S>", "UnionSet<S> -> UnionSet<S>"),
    ("isl_union_set_plain_unshifted_simple_hull", "UnionSet<S = Dyn>", "plain_unshifted_simple_hull", "UnionSet<S>", "UnionSet<S> -> UnionSet<S>"),
    ("isl_union_set_polyhedral_hull", "UnionSet<S = Dyn>", "polyhedral_hull", "UnionSet<S>", "UnionSet<S> -> UnionSet<S>"),
    ("isl_union_set_simple_hull", "UnionSet<S = Dyn>", "simple_hull", "UnionSet<S>", "UnionSet<S> -> UnionSet<S>"),
):
    solver_completion(
        symbol,
        target_type,
        item,
        f"pub fn {item}(self) -> {result_type}",
        equation,
        receiver="self",
        ownership="consumes self; returns the owned exact or named overapproximating hull",
        component="feasibility-normalization",
        rationale="Compute the named hull in the same ambient tuple space; widening to one Basic relation is explicit in the result type and union hulls remain memberwise.",
        fallibility="active Context cancellation/quota unwind",
        error_type="private cancellation/quota unwind",
    )

for symbol, target_type, result_type, equation in (
    ("isl_basic_map_sample", "BasicMap<D = Dyn, R = Dyn>", "BasicMap<D, R>", "BasicMap<D, R> -> singleton-or-empty BasicMap<D, R>"),
    ("isl_basic_set_sample", "BasicSet<S = Dyn>", "BasicSet<S>", "BasicSet<S> -> singleton-or-empty BasicSet<S>"),
    ("isl_map_sample", "Map<D = Dyn, R = Dyn>", "BasicMap<D, R>", "Map<D, R> -> singleton-or-empty BasicMap<D, R>"),
    ("isl_set_sample", "Set<S = Dyn>", "BasicSet<S>", "Set<S> -> singleton-or-empty BasicSet<S>"),
):
    solver_completion(
        symbol,
        target_type,
        "sample",
        f"pub fn sample(self) -> {result_type}",
        equation,
        receiver="self",
        ownership="consumes self; returns an owned singleton subset or an empty basic relation in the same space",
        component="feasibility-normalization",
        rationale="Preserve C's exact feasibility witness while representing an empty homogeneous input as an empty value in its known typed space.",
        fallibility="active Context cancellation/quota unwind",
        error_type="private cancellation/quota unwind",
    )

for symbol, target_type, signature, equation in (
    ("isl_basic_set_sample_point", "BasicSet<S = Dyn>", "pub fn sample_point(self) -> Option<Point<S>>", "BasicSet<S> -> Option<Point<S>>"),
    ("isl_set_sample_point", "Set<S = Dyn>", "pub fn sample_point(self) -> Option<Point<S>>", "Set<S> -> Option<Point<S>>"),
    ("isl_union_map_sample", "UnionMap<D = Dyn, R = Dyn>", "pub fn sample(self) -> Option<BasicMap<D, R>>", "UnionMap<D, R> -> Option<BasicMap<D, R>>"),
    ("isl_union_set_sample", "UnionSet<S = Dyn>", "pub fn sample(self) -> Option<BasicSet<S>>", "UnionSet<S> -> Option<BasicSet<S>>"),
    ("isl_union_set_sample_point", "UnionSet<S = Dyn>", "pub fn sample_point(self) -> Option<Point<S>>", "UnionSet<S> -> Option<Point<S>>"),
):
    solver_completion(
        symbol,
        target_type,
        "sample_point" if "sample_point" in symbol else "sample",
        signature,
        equation,
        receiver="self",
        ownership="consumes self; returns an owned arbitrary witness or None when no concrete member point exists",
        component="feasibility-normalization",
        rationale="Replace the C void/parameter-only empty sentinel with Option so empty heterogeneous unions never invent a tuple descriptor.",
        fallibility="active Context cancellation/quota unwind",
        error_type="private cancellation/quota unwind",
    )

for symbol, target_type, point_type in (
    ("isl_set_foreach_point", "Set<S = Dyn>", "Point<S>"),
    ("isl_union_set_foreach_point", "UnionSet<S = Dyn>", "Point<S>"),
):
    solver_completion(
        symbol,
        target_type,
        "points; try_for_each_point",
        f"pub fn points<'a, 's>(&'a self, scope: &'s CancelScope<'s>) -> PointIter<'a, 's, S>; pub fn try_for_each_point<E>(&self, scope: &CancelScope<'_>, f: impl FnMut({point_type}) -> Result<(), E>) -> Result<(), E>",
        f"{target_type.split('<', 1)[0]}<S> -> bounded lazy {point_type} scan",
        receiver="&self",
        ownership="borrows self and the lexical CancelScope; iterator items are owned Points",
        component="presburger-completion",
        rationale="Expose real disjointification/div computation/scan as a scope-bound lazy iterator and a fallible immediate helper.",
        fallibility="contract panic for an unbounded set; cancellation/quota unwinds to the owning scope; caller-defined E from try_for_each_point",
        error_type="panic(contract); private cancellation unwind; E",
        callback_behavior="points are produced lazily in unspecified scan/member order; the iterator cannot outlive its CancelScope",
        user_error_behavior="try_for_each_point returns E immediately after cleaning up scan state; unrelated panics resume",
    )

solver_completion(
    "isl_set_count_val",
    "Set<S = Dyn>",
    "count",
    "pub fn count(&self) -> Val",
    "Set<S> -> exact finite Val cardinality",
    receiver="&self",
    ownership="borrows self; returns an owned exact integer Val",
    component="presburger-completion",
    rationale="Count a bounded integer set exactly without truncating to a machine usize.",
    fallibility="contract panic for an unbounded set; active Context cancellation/quota unwind",
    error_type="panic(contract); cancellation/quota unwind",
)

for stem, target_type, typed_type in (
    ("pw_aff", "PwAff<D = Dyn>", "PwAff<D>"),
    ("multi_pw_aff", "MultiPwAff<D = Dyn, R = Dyn>", "MultiPwAff<D, R>"),
):
    for item in ("min", "max"):
        solver_completion(
            f"isl_{stem}_{item}",
            target_type,
            item,
            f"pub fn {item}(self, other: {typed_type}) -> {typed_type}",
            f"{typed_type} x {typed_type} -> {typed_type} on the shared domain",
            receiver="self",
            ownership="consumes both expressions; returns the owned pointwise extremum",
            component="feasibility-normalization",
            alignment="implicit named-parameter alignment",
            rationale="Compute the pointwise extremum on the shared definition domain, preserving NaN as a value state and all tuple descriptors.",
        )
for item in ("min", "max"):
    solver_completion(
        f"isl_pw_aff_union_{item}",
        "PwAff<D = Dyn>",
        f"union_{item}",
        f"pub fn union_{item}(self, other: PwAff<D>) -> PwAff<D>",
        "PwAff<D> x PwAff<D> -> PwAff<D> on the union domain",
        receiver="self",
        ownership="consumes both expressions; returns the owned union-domain pointwise extremum",
        component="feasibility-normalization",
        alignment="implicit named-parameter alignment",
        rationale="Keep the single defined branch off the overlap and choose the pointwise extremum where both expressions are defined.",
    )
    solver_completion(
        f"isl_pw_multi_aff_union_lex{item}",
        "PwMultiAff<D = Dyn, R = Dyn>",
        f"union_lex{item}",
        f"pub fn union_lex{item}(self, other: PwMultiAff<D, R>) -> PwMultiAff<D, R>",
        "PwMultiAff<D, R> x PwMultiAff<D, R> -> PwMultiAff<D, R> on the union domain",
        receiver="self",
        ownership="consumes both functions; returns the owned union-domain lexicographic extremum",
        component="feasibility-normalization",
        alignment="implicit named-parameter alignment",
        rationale="Keep the single defined vector off the overlap and choose the lexicographic extremum where both functions are defined.",
    )

for order in ("min", "max"):
    for stem, target_type, result_type, equation in (
        ("basic_map", "BasicMap<D = Dyn, R = Dyn>", "Map<D, R>", "BasicMap<D, R> -> Map<D, R>"),
        ("basic_set", "BasicSet<S = Dyn>", "Set<S>", "BasicSet<S> -> Set<S>"),
        ("map", "Map<D = Dyn, R = Dyn>", "Map<D, R>", "Map<D, R> -> Map<D, R>"),
        ("set", "Set<S = Dyn>", "Set<S>", "Set<S> -> Set<S>"),
        ("union_map", "UnionMap<D = Dyn, R = Dyn>", "UnionMap<D, R>", "UnionMap<D, R> -> UnionMap<D, R> memberwise"),
        ("union_set", "UnionSet<S = Dyn>", "UnionSet<S>", "UnionSet<S> -> UnionSet<S> memberwise"),
    ):
        solver_completion(
            f"isl_{stem}_lex{order}",
            target_type,
            f"lex{order}",
            f"pub fn lex{order}(self) -> {result_type}",
            equation,
            receiver="self",
            ownership="consumes self; returns the owned finite lexicographic optimum relation",
            component="presburger-completion",
            rationale="Compute the finite lexicographic optimum for each domain/parameter value; union forms optimize each concrete member space independently.",
            alignment="semantic union members retain their parameter order" if stem.startswith("union_") else "none",
        )

for order in ("min", "max"):
    for stem, target_type, signature, equation in (
        ("map", "Map<D = Dyn, R = Dyn>", f"pub fn lex{order}_pw_multi_aff(self) -> PwMultiAff<D, R>", f"Map<D, R> -> PwMultiAff<D, R>"),
        ("set", "Set<S = Dyn>", f"pub fn lex{order}_pw_multi_aff(self) -> PwMultiAff<Anonymous, S>", f"Set<S> -> PwMultiAff<Anonymous, S>"),
    ):
        solver_completion(
            f"isl_{stem}_lex{order}_pw_multi_aff",
            target_type,
            f"lex{order}_pw_multi_aff",
            signature,
            equation,
            receiver="self",
            ownership="consumes self; returns the owned single-valued optimum function",
            component="presburger-completion",
            rationale="Return the same finite lexicographic optimum as a piecewise multi-affine function with the exact source/result descriptors.",
        )

solver_completion(
    "isl_basic_map_lexmin_pw_multi_aff",
    "BasicMap<D = Dyn, R = Dyn>",
    "lexmin_pw_multi_aff",
    "pub fn lexmin_pw_multi_aff(self) -> PwMultiAff<D, R>",
    "BasicMap<D, R> -> PwMultiAff<D, R>",
    receiver="self",
    ownership="consumes self; returns the owned single-valued optimum function",
    component="presburger-completion",
    rationale="Return the finite basic-map lexicographic minimum as a typed piecewise multi-affine function.",
)

for order in ("min", "max"):
    for stem, target_type, domain_type, result_type, equation, alignment in (
        ("basic_map", "BasicMap<D = Dyn, R = Dyn>", "BasicSet<D>", "Map<D, R>", "BasicMap<D, R> x BasicSet<D> -> (Map<D, R>, Set<D>)", "none; equal parameter order required"),
        ("map", "Map<D = Dyn, R = Dyn>", "Set<D>", "Map<D, R>", "Map<D, R> x Set<D> -> (Map<D, R>, Set<D>)", "implicit named-parameter alignment"),
        ("basic_set", "BasicSet<S = Dyn>", "BasicSet<Anonymous>", "Set<S>", "BasicSet<S> x BasicSet<Anonymous> -> (Set<S>, Set<Anonymous>)", "none; equal parameter order required"),
        ("set", "Set<S = Dyn>", "Set<Anonymous>", "Set<S>", "Set<S> x Set<Anonymous> -> (Set<S>, Set<Anonymous>)", "implicit named-parameter alignment"),
    ):
        empty_type = "Set<D>" if "map" in stem else "Set<Anonymous>"
        solver_completion(
            f"isl_{stem}_partial_lex{order}",
            target_type,
            f"partial_lex{order}",
            f"pub fn partial_lex{order}(self, domain: {domain_type}) -> ({result_type}, {empty_type})",
            equation,
            receiver="self",
            ownership="consumes self and the requested domain; returns the owned optimum plus the exact no-image subset",
            component="presburger-completion",
            alignment=alignment,
            rationale="Convert the C empty out-parameter into a tuple and preserve the source domain separately from the optimized result tuple.",
        )

for order in ("min", "max"):
    for stem, target_type, domain_type, result_type, empty_type, equation in (
        ("basic_map", "BasicMap<D = Dyn, R = Dyn>", "BasicSet<D>", "PwMultiAff<D, R>", "Set<D>", "BasicMap<D, R> x BasicSet<D> -> (PwMultiAff<D, R>, Set<D>)"),
        ("basic_set", "BasicSet<S = Dyn>", "BasicSet<Anonymous>", "PwMultiAff<Anonymous, S>", "Set<Anonymous>", "BasicSet<S> x BasicSet<Anonymous> -> (PwMultiAff<Anonymous, S>, Set<Anonymous>)"),
    ):
        solver_completion(
            f"isl_{stem}_partial_lex{order}_pw_multi_aff",
            target_type,
            f"partial_lex{order}_pw_multi_aff",
            f"pub fn partial_lex{order}_pw_multi_aff(self, domain: {domain_type}) -> ({result_type}, {empty_type})",
            equation,
            receiver="self",
            ownership="consumes self and the requested basic domain; returns the owned optimum function plus the exact no-image subset",
            component="presburger-completion",
            alignment="none; equal parameter order required",
            rationale="Return partial lexicographic optimization as a typed function while converting the empty-domain out-parameter into the second tuple element.",
        )

for order in ("min", "max"):
    for stem, target_type, result_type, equation in (
        ("map", "Map<D = Dyn, R = Dyn>", "MultiPwAff<D, R>", "Map<D, R> -> MultiPwAff<D, R>"),
        ("set", "Set<S = Dyn>", "MultiPwAff<Anonymous, S>", "Set<S> -> MultiPwAff<Anonymous, S>"),
    ):
        solver_completion(
            f"isl_{stem}_{order}_multi_pw_aff",
            target_type,
            f"{order}_multi_pw_aff",
            f"pub fn {order}_multi_pw_aff(self) -> {result_type}",
            equation,
            receiver="self",
            ownership="consumes self; returns the owned componentwise parametric extrema",
            component="presburger-completion",
            rationale="Optimize each result coordinate independently while preserving the function source and result tuple descriptors.",
        )

for order in ("min", "max"):
    for stem, target_type, result_type, equation in (
        ("map", "Map<D = Dyn, R = Dyn>", "PwAff<D>", "Map<D, R> x range position -> PwAff<D>"),
        ("set", "Set<S = Dyn>", "PwAff<Anonymous>", "Set<S> x set position -> PwAff<Anonymous>"),
    ):
        solver_completion(
            f"isl_{stem}_dim_{order}",
            target_type,
            f"dim_{order}",
            f"pub fn dim_{order}(self, pos: usize) -> {result_type}",
            equation,
            receiver="self",
            ownership="consumes self; returns the owned parametric scalar extremum",
            component="presburger-completion",
            rationale="Optimize the selected result/set coordinate independently; the C API fixes the tuple side, so only a checked position is exposed.",
        )

for symbol, target_type, item, signature, equation, rationale in (
    ("isl_map_get_range_stride_info", "Map<D = Dyn, R = Dyn>", "range_stride_info", "pub fn range_stride_info(&self, pos: usize) -> StrideInfo<D>", "Map<D, R> x range position -> StrideInfo<D>", "Return a valid stride and affine offset over the map domain for one range coordinate."),
    ("isl_set_get_stride_info", "Set<S = Dyn>", "stride_info", "pub fn stride_info(&self, pos: usize) -> StrideInfo<S>", "Set<S> x set position -> StrideInfo<S>", "Return a valid stride and affine offset over the set space for one set coordinate."),
    ("isl_set_get_stride", "Set<S = Dyn>", "stride", "pub fn stride(&self, pos: usize) -> Val", "Set<S> x set position -> Val", "Compute only the exact valid stride when the affine offset is not needed."),
    ("isl_map_get_range_lattice_tile", "Map<D = Dyn, R = Dyn>", "range_lattice_tile", "pub fn range_lattice_tile(&self) -> FixedBox<D, R>", "Map<D, R> -> valid FixedBox<D, R>", "Collect per-range stride facts into an always-valid rectangular lattice tile."),
    ("isl_set_get_lattice_tile", "Set<S = Dyn>", "lattice_tile", "pub fn lattice_tile(&self) -> FixedBox<Anonymous, S>", "Set<S> -> valid FixedBox<Anonymous, S>", "Collect per-set-coordinate stride facts into an always-valid parameter-dependent lattice tile."),
    ("isl_map_get_range_simple_fixed_box_hull", "Map<D = Dyn, R = Dyn>", "range_simple_fixed_box_hull", "pub fn range_simple_fixed_box_hull(&self) -> Option<FixedBox<D, R>>", "Map<D, R> -> Option<FixedBox<D, R>>", "Convert the C invalid-box value into None when no fixed-size range approximation exists."),
    ("isl_set_get_simple_fixed_box_hull", "Set<S = Dyn>", "simple_fixed_box_hull", "pub fn simple_fixed_box_hull(&self) -> Option<FixedBox<Anonymous, S>>", "Set<S> -> Option<FixedBox<Anonymous, S>>", "Convert the C invalid-box value into None while retaining the parameter-only offset domain."),
):
    solver_completion(
        symbol,
        target_type,
        item,
        signature,
        equation,
        receiver="&self",
        ownership="borrows self; returns an owned analysis result",
        component="presburger-completion",
        rationale=rationale,
        fallibility="contract panic for an invalid coordinate position; active Context cancellation/quota unwind",
        error_type="panic(contract); cancellation/quota unwind",
    )

for stem, target_type, relation_type in (
    ("map", "Map<S, S>", "Map"),
    ("union_map", "UnionMap<S, S>", "UnionMap"),
):
    solver_completion(
        f"isl_{stem}_fixed_power_val",
        target_type,
        "fixed_power",
        f"pub fn fixed_power(self, exponent: impl IntoVal) -> {relation_type}<S, S>",
        f"{relation_type}<S, S> x nonzero integer -> {relation_type}<S, S>",
        receiver="self",
        ownership="consumes self and the converted exponent; returns the owned exact positive or inverse power",
        component="presburger-completion",
        rationale="Require a homogeneous transformation statically and preserve S through repeated composition; negative exponents reverse first.",
        fallibility="contract panic for a mixed Context, non-integer/zero exponent, or runtime endpoint mismatch; cancellation/quota unwind",
        error_type="panic(contract); cancellation/quota unwind",
    )
    solver_completion(
        f"isl_{stem}_power",
        target_type,
        "power",
        f"pub fn power(self) -> ({relation_type}<Anonymous, Pair<S, S>>, bool)",
        f"{relation_type}<S, S> -> ({relation_type}<Anonymous, Pair<S, S>>, exact)",
        receiver="self",
        ownership="consumes self; returns the owned positive-power relation and exactness flag",
        component="presburger-completion",
        rationale="Turn the power exponent into an anonymous source tuple and retain each original edge endpoint as Pair<S, S>; inexact overapproximation is a value, not an error.",
        fallibility="contract panic for a runtime endpoint mismatch; cancellation/quota unwind",
        error_type="panic(contract); cancellation/quota unwind",
    )
    solver_completion(
        f"isl_{stem}_transitive_closure",
        target_type,
        "transitive_closure",
        f"pub fn transitive_closure(self) -> ({relation_type}<S, S>, bool)",
        f"{relation_type}<S, S> -> ({relation_type}<S, S>, exact)",
        receiver="self",
        ownership="consumes self; returns the owned closure/overapproximation and exactness flag",
        component="presburger-completion",
        rationale="Preserve the homogeneous endpoint descriptor and expose C's exactness out-parameter as the second tuple element.",
        fallibility="contract panic for a runtime endpoint mismatch; cancellation/quota unwind",
        error_type="panic(contract); cancellation/quota unwind",
    )

solver_completion(
    "isl_map_reaching_path_lengths",
    "Map<S, S>",
    "reaching_path_lengths",
    "pub fn reaching_path_lengths(self) -> (Map<S, Anonymous>, bool)",
    "Map<S, S> -> (Map<S, Anonymous>, exact)",
    receiver="self",
    ownership="consumes self; returns the owned range-to-path-length relation and exactness flag",
    component="presburger-completion",
    rationale="The original range becomes the typed source S and the single path-length coordinate has an anonymous result tuple.",
    fallibility="contract panic for a runtime endpoint mismatch; cancellation/quota unwind",
    error_type="panic(contract); cancellation/quota unwind",
)


CORE_LIFT_DUAL_SYMBOLS: list[str] = []

for symbol, owner in (
    ("isl_multi_aff_range_splice", "MultiAff::from_components with an explicit typed space"),
    ("isl_multi_aff_splice", "MultiAff::from_components with an explicit typed space"),
    ("isl_multi_pw_aff_range_splice", "MultiPwAff::from_components with an explicit typed space"),
    ("isl_multi_pw_aff_splice", "MultiPwAff::from_components with an explicit typed space"),
    ("isl_multi_union_pw_aff_range_splice", "MultiUnionPwAff::from_components with an explicit typed space"),
):
    CORE_LIFT_DUAL_SYMBOLS.append(symbol)
    add(
        symbol,
        excluded(
            f"{owner} owns stable reconstruction; the C raw positional splice flattens tuple structure and cannot express a sound Pair equation."
        ),
    )

for symbol, target_type, signature, equation in (
    ("isl_basic_set_lift", "BasicSet<S = Dyn>", "pub fn lift(self) -> BasicSet<S::Weakened>", "BasicSet<S> -> BasicSet<S::Weakened>"),
    ("isl_set_lift", "Set<S = Dyn>", "pub fn lift(self) -> Set<S::Weakened>", "Set<S> -> Set<S::Weakened>"),
    ("isl_union_set_lift", "UnionSet<S = Dyn>", "pub fn lift(self) -> UnionSet<S::Weakened>", "UnionSet<S> -> UnionSet<S::Weakened>"),
    ("isl_multi_aff_lift", "MultiAff<D = Dyn, R = Dyn>", "pub fn lift(self) -> (MultiAff<D::Weakened, R>, LocalSpace)", "MultiAff<D, R> -> (MultiAff<D::Weakened, R>, LocalSpace)"),
):
    CORE_LIFT_DUAL_SYMBOLS.append(symbol)
    add(
        symbol,
        supported(
            target_type,
            "lift",
            signature,
            receiver="self",
            ownership="consumes self; returns the owned lifted value and any explicit local-space out-value",
            tuple_equation=equation,
            weakening="a runtime-dependent number of local divisions becomes explicit domain/set coordinates",
            fallibility="active Context cancellation/quota unwind",
            error_type="private cancellation/quota unwind",
            parameter_alignment="none",
            component="feasibility-normalization",
            phase="4",
            oracle_id="core.lift",
            rationale="Eliminate existential local divisions by making them explicit coordinates; runtime arity growth weakens only the affected domain/set descriptor.",
        ),
    )

for stem, target_type, return_type in (
    ("basic_set", "BasicSet<S = Dyn>", "BasicSet<Dyn>"),
    ("set", "Set<S = Dyn>", "BasicSet<Dyn>"),
    ("union_set", "UnionSet<S = Dyn>", "UnionSet<Dyn>"),
):
    for item in ("coefficients", "solutions"):
        symbol = f"isl_{stem}_{item}"
        CORE_LIFT_DUAL_SYMBOLS.append(symbol)
        add(
            symbol,
            supported(
                target_type,
                item,
                f"pub fn {item}(self) -> {return_type}",
                receiver="self",
                ownership="consumes self; returns the owned rational Farkas-dual relation",
                tuple_equation=f"{target_type.split('<', 1)[0]}<S> -> {return_type}",
                weakening="coefficient-space dualization moves parameters and tuple coordinates into a derived wrapped layout, so the result is Dyn",
                fallibility="contract panic when coefficients input contains local divisions or has an invalid coefficient-space shape; cancellation/quota unwind",
                error_type="panic(contract); cancellation/quota unwind",
                parameter_alignment="semantic union members retain receiver parameter order before dualization",
                component="presburger-completion",
                phase="5",
                oracle_id="core.farkas_dual",
                rationale="Expose the exact rational Farkas coefficient/solution dual while refusing a false static tuple equation for its derived coefficient space.",
            ),
        )
CORE_LIFT_DUAL_SYMBOLS.append("isl_basic_set_reduced_basis")
add(
    "isl_basic_set_reduced_basis",
    supported(
        "BasicSet<S = Dyn>",
        "reduced_basis",
        "pub fn reduced_basis(&self) -> low_level::IntMat",
        receiver="&self",
        ownership="borrows self; returns an owned reduced integer lattice basis",
        tuple_equation="S -> IntMat",
        fallibility="active Context cancellation/quota unwind",
        error_type="private cancellation/quota unwind",
        parameter_alignment="none",
        component="presburger-completion",
        phase="5",
        oracle_id="core.reduced_basis",
        rationale="Keep lattice-basis computation as an explicit solver query returning private-backend IntMat.",
    ),
)


REVIEWED_FAMILIES = {
    "fixed_box": (12, Counter({"SUPPORTED": 9, "EXCLUDED": 3})),
    "id_to_pw_aff": (15, Counter({"EXCLUDED": 15})),
    "ilp": (17, Counter({"SUPPORTED": 17})),
    "map_to_basic_set": (15, Counter({"EXCLUDED": 15})),
    "point": (15, Counter({"SUPPORTED": 8, "EXCLUDED": 7})),
    "stride_info": (5, Counter({"SUPPORTED": 3, "EXCLUDED": 2})),
}
REVIEWED_PREFIX_GROUPS = {
    "aff_lists": (
        tuple(f"isl_{stem}_list_" for stem in AFF_LIST_SPECS),
        137,
        Counter({"SUPPORTED": 8, "EXCLUDED": 129}),
    ),
    "core_lists": (
        tuple(f"isl_{stem}_list_" for stem in CORE_LIST_SPECS),
        158,
        Counter({"SUPPORTED": 4, "EXCLUDED": 154}),
    ),
    "core_printer_entries": (
        ("isl_printer_print_",),
        27,
        Counter({"EXCLUDED": 27}),
    ),
}
REVIEWED_SYMBOL_GROUPS = {
    "core_handle_lifecycle": (
        frozenset(CORE_LIFECYCLE_SYMBOLS),
        Counter({"EXCLUDED": 28}),
    ),
    "core_text": (
        frozenset(CORE_TEXT_SYMBOLS),
        Counter({"SUPPORTED": 42}),
    ),
    "core_introspection": (
        frozenset(CORE_INTROSPECTION_SYMBOLS),
        Counter({"SUPPORTED": 28}),
    ),
    "core_dimensions": (
        frozenset(CORE_DIMENSION_SYMBOLS),
        Counter({"SUPPORTED": 16, "EXCLUDED": 5}),
    ),
    "core_collection_reflection": (
        frozenset(CORE_COLLECTION_SYMBOLS),
        Counter({"SUPPORTED": 19, "EXCLUDED": 9}),
    ),
    "core_predicates": (
        frozenset(CORE_PREDICATE_SYMBOLS),
        Counter({"SUPPORTED": 95}),
    ),
    "core_constructors": (
        frozenset(CORE_CONSTRUCTOR_SYMBOLS),
        Counter({"SUPPORTED": 22, "EXCLUDED": 4}),
    ),
    "core_tuple_algebra": (
        frozenset(CORE_STRUCTURAL_SYMBOLS),
        Counter({"SUPPORTED": 45, "EXCLUDED": 4}),
    ),
    "core_tuple_factors_and_unions": (
        frozenset(CORE_FACTOR_SYMBOLS),
        Counter({"SUPPORTED": 33}),
    ),
    "core_multi_tuple_algebra": (
        frozenset(CORE_MULTI_STRUCTURAL_SYMBOLS),
        Counter({"SUPPORTED": 37, "EXCLUDED": 9}),
    ),
    "core_simplification_hygiene": (
        frozenset(CORE_HYGIENE_SYMBOLS),
        Counter({"SUPPORTED": 49}),
    ),
    "core_affine_arithmetic": (
        frozenset(CORE_AFFINE_ARITHMETIC_SYMBOLS),
        Counter({"SUPPORTED": 73, "EXCLUDED": 4}),
    ),
    "core_dimension_surgery": (
        frozenset(CORE_DIMENSION_SURGERY_SYMBOLS),
        Counter({"SUPPORTED": 36}),
    ),
    "core_projection_elimination": (
        frozenset(CORE_PROJECTION_SYMBOLS),
        Counter({"SUPPORTED": 23, "EXCLUDED": 6}),
    ),
    "core_parameter_alignment": (
        frozenset(CORE_PARAM_ALIGNMENT_SYMBOLS),
        Counter({"SUPPORTED": 14}),
    ),
    "core_dimension_metadata": (
        frozenset(CORE_DIM_METADATA_SYMBOLS),
        Counter({"SUPPORTED": 57}),
    ),
    "core_tuple_metadata": (
        frozenset(CORE_TUPLE_METADATA_SYMBOLS),
        Counter({"SUPPORTED": 65, "EXCLUDED": 5}),
    ),
    "core_affine_inspection": (
        frozenset(CORE_AFF_INSPECTION_SYMBOLS),
        Counter({"SUPPORTED": 12, "EXCLUDED": 2}),
    ),
    "core_local_inspection": (
        frozenset(CORE_LOCAL_INSPECTION_SYMBOLS),
        Counter({"SUPPORTED": 6}),
    ),
    "core_component_access": (
        frozenset(CORE_COMPONENT_ACCESS_SYMBOLS),
        Counter({"SUPPORTED": 13, "EXCLUDED": 7}),
    ),
    "core_domain_space": (
        frozenset(CORE_DOMAIN_SPACE_SYMBOLS),
        Counter({"SUPPORTED": 4, "EXCLUDED": 1}),
    ),
    "core_dependency_inspection": (
        frozenset(CORE_DEPENDENCY_SYMBOLS),
        Counter({"SUPPORTED": 25}),
    ),
    "core_reset_user": (
        frozenset(CORE_RESET_USER_SYMBOLS),
        Counter({"SUPPORTED": 11}),
    ),
    "core_artifact_exclusions": (
        frozenset(CORE_ARTIFACT_SYMBOLS),
        Counter({"EXCLUDED": 35}),
    ),
    "core_restriction_algebra": (
        frozenset(CORE_RESTRICTION_SYMBOLS),
        Counter({"SUPPORTED": 96, "EXCLUDED": 14}),
    ),
    "core_conversions": (
        frozenset(CORE_CONVERSION_SYMBOLS),
        Counter({"SUPPORTED": 65, "EXCLUDED": 35}),
    ),
    "core_composition": (
        frozenset(CORE_COMPOSITION_SYMBOLS),
        Counter({"SUPPORTED": 51}),
    ),
    "core_domain_reshape": (
        frozenset(CORE_DOMAIN_RESHAPE_SYMBOLS),
        Counter({"SUPPORTED": 14}),
    ),
    "core_binding": (
        frozenset(CORE_BINDING_SYMBOLS),
        Counter({"SUPPORTED": 28}),
    ),
    "core_affine_loci": (
        frozenset(CORE_AFFINE_LOCI_SYMBOLS),
        Counter({"SUPPORTED": 24, "EXCLUDED": 7}),
    ),
    "core_value_constructors": (
        frozenset(CORE_VALUE_CONSTRUCTOR_SYMBOLS),
        Counter({"SUPPORTED": 19, "EXCLUDED": 18}),
    ),
    "core_scalar_constraints": (
        frozenset(CORE_SCALAR_CONSTRAINT_SYMBOLS),
        Counter({"SUPPORTED": 38, "EXCLUDED": 10}),
    ),
    "core_union_algebra": (
        frozenset(CORE_UNION_ALGEBRA_SYMBOLS),
        Counter({"SUPPORTED": 29}),
    ),
    "core_domain_value_constructors": (
        frozenset(CORE_DOMAIN_VALUE_CONSTRUCTOR_SYMBOLS),
        Counter({"SUPPORTED": 13, "EXCLUDED": 4}),
    ),
    "core_relation_low_level": (
        frozenset(CORE_RELATION_LOW_LEVEL_SYMBOLS),
        Counter({"SUPPORTED": 18, "EXCLUDED": 10}),
    ),
    "core_relation_transforms": (
        frozenset(CORE_RELATION_TRANSFORM_SYMBOLS),
        Counter({"SUPPORTED": 28}),
    ),
    "core_order_relations": (
        frozenset(CORE_ORDER_RELATION_SYMBOLS),
        Counter({"SUPPORTED": 53}),
    ),
    "core_solver_completion": (
        frozenset(CORE_SOLVER_COMPLETION_SYMBOLS),
        Counter({"SUPPORTED": 96, "EXCLUDED": 3}),
    ),
    "core_lift_dual": (
        frozenset(CORE_LIFT_DUAL_SYMBOLS),
        Counter({"SUPPORTED": 11, "EXCLUDED": 5}),
    ),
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
    core_rows = [row for row in rows if row["review_lane"] == LANE]
    if len(core_rows) != 1932:
        errors.append(f"expected 1932 {LANE} rows, found {len(core_rows)}")

    reviewed_rows = [
        row
        for row in core_rows
        if row["c_family"] in REVIEWED_FAMILIES
        or any(
            row["c_symbol"].startswith(prefixes)
            for prefixes, _, _ in REVIEWED_PREFIX_GROUPS.values()
        )
        or any(
            row["c_symbol"] in symbols
            for symbols, _ in REVIEWED_SYMBOL_GROUPS.values()
        )
    ]
    symbols = {row["c_symbol"] for row in reviewed_rows}
    missing = sorted(symbols - DECISIONS.keys())
    extra = sorted(DECISIONS.keys() - symbols)
    if missing or extra:
        errors.append(f"reviewed decision universe differs: missing={missing!r}, extra={extra!r}")

    for family, (expected_count, expected_statuses) in REVIEWED_FAMILIES.items():
        family_rows = [row for row in reviewed_rows if row["c_family"] == family]
        if len(family_rows) != expected_count:
            errors.append(f"{family}: expected {expected_count} rows, found {len(family_rows)}")
        actual_statuses = Counter(DECISIONS[row["c_symbol"]]["status"] for row in family_rows)
        if actual_statuses != expected_statuses:
            errors.append(
                f"{family}: expected statuses {expected_statuses!r}, found {actual_statuses!r}"
            )
    for group, (prefixes, expected_count, expected_statuses) in REVIEWED_PREFIX_GROUPS.items():
        group_rows = [row for row in core_rows if row["c_symbol"].startswith(prefixes)]
        if len(group_rows) != expected_count:
            errors.append(f"{group}: expected {expected_count} rows, found {len(group_rows)}")
        actual_statuses = Counter(DECISIONS[row["c_symbol"]]["status"] for row in group_rows)
        if actual_statuses != expected_statuses:
            errors.append(
                f"{group}: expected statuses {expected_statuses!r}, found {actual_statuses!r}"
            )
    for group, (symbols, expected_statuses) in REVIEWED_SYMBOL_GROUPS.items():
        group_rows = [row for row in core_rows if row["c_symbol"] in symbols]
        missing_symbols = sorted(symbols - {row["c_symbol"] for row in group_rows})
        if missing_symbols:
            errors.append(f"{group}: missing symbols {missing_symbols!r}")
        actual_statuses = Counter(DECISIONS[row["c_symbol"]]["status"] for row in group_rows)
        if actual_statuses != expected_statuses:
            errors.append(
                f"{group}: expected statuses {expected_statuses!r}, found {actual_statuses!r}"
            )

    migration = json.loads(MIGRATION_PATH.read_text(encoding="utf-8"))
    authoritative_components = {
        component["id"]: str(component["phase"])
        for component in migration["components"]
    }
    target_owners: dict[tuple[str, str], list[str]] = {}
    for symbol, decision in DECISIONS.items():
        if decision["status"] != "SUPPORTED":
            continue
        component = decision["component"]
        if authoritative_components.get(component) != decision["phase"]:
            errors.append(f"{symbol}: component/phase differs from migration DAG")
        signature = decision["target_signature"]
        for token in ("isl_", "*mut ", "*const ", "void *", "rug::", "gmp"):
            if token in signature.lower():
                errors.append(f"{symbol}: forbidden C/backend token {token!r}")
        key = (decision["target_type"], decision["target_item"])
        target_owners.setdefault(key, []).append(symbol)
    duplicates = {key: value for key, value in target_owners.items() if len(value) > 1}
    if duplicates:
        errors.append(f"reviewed target ownership is duplicated: {duplicates!r}")

    for symbol in ("isl_point_void", "isl_point_is_void"):
        if DECISIONS[symbol]["status"] != "EXCLUDED":
            errors.append(f"{symbol}: Point's invalid sentinel must be represented by Option")
    for symbol in ("isl_point_get_coordinate_val", "isl_point_set_coordinate_val"):
        if "SetDim" not in DECISIONS[symbol]["target_signature"]:
            errors.append(f"{symbol}: point coordinates require the set-specific selector")
    if DECISIONS["isl_point_get_space"]["target_signature"] != (
        "pub fn space(&self) -> &SetSpace<S>"
    ):
        errors.append("isl_point_get_space: Point must expose its checked stored set space")
    if DECISIONS["isl_stride_info_get_offset"]["target_signature"] != (
        "pub fn offset(&self) -> &Aff<S>"
    ):
        errors.append("isl_stride_info_get_offset: offset domain must preserve S")
    if DECISIONS["isl_fixed_box_get_offset"]["target_signature"] != (
        "pub fn offset(&self) -> &MultiAff<D, R>"
    ):
        errors.append("isl_fixed_box_get_offset: offset must preserve D -> R")
    if DECISIONS["isl_fixed_box_get_size"]["target_signature"] != (
        "pub fn size(&self) -> &MultiVal<R>"
    ):
        errors.append("isl_fixed_box_get_size: size must preserve only R")
    if DECISIONS["isl_fixed_box_get_space"]["target_signature"] != (
        "pub fn space(&self) -> &Space"
    ):
        errors.append("isl_fixed_box_get_space: parsed full space must remain dynamic")
    for symbol, decision in DECISIONS.items():
        if symbol.startswith(("isl_id_to_pw_aff_", "isl_map_to_basic_set_")):
            if decision["status"] != "EXCLUDED":
                errors.append(f"{symbol}: generated public hmap wrapper must be excluded")
    semantic_pw_aff_list = {
        "isl_pw_aff_list_eq_set",
        "isl_pw_aff_list_ne_set",
        "isl_pw_aff_list_le_set",
        "isl_pw_aff_list_lt_set",
        "isl_pw_aff_list_ge_set",
        "isl_pw_aff_list_gt_set",
        "isl_pw_aff_list_min",
        "isl_pw_aff_list_max",
    }
    for symbol, decision in DECISIONS.items():
        if not symbol.startswith(tuple(f"isl_{stem}_list_" for stem in AFF_LIST_SPECS)):
            continue
        expected = "SUPPORTED" if symbol in semantic_pw_aff_list else "EXCLUDED"
        if decision["status"] != expected:
            errors.append(f"{symbol}: list replacement policy must be {expected}")
    for symbol in ("isl_pw_aff_list_min", "isl_pw_aff_list_max"):
        decision = DECISIONS[symbol]
        if decision["component"] != "feasibility-normalization" or decision["phase"] != "4":
            errors.append(f"{symbol}: pointwise reduction must wait for phase-4 set subtraction")
        if "cancellation/quota unwind" not in decision["fallibility"]:
            errors.append(f"{symbol}: pointwise reduction lost cancellation semantics")
    semantic_core_lists = {
        "isl_basic_map_list_intersect",
        "isl_basic_set_list_intersect",
        "isl_set_list_union",
        "isl_union_set_list_union",
    }
    for symbol, decision in DECISIONS.items():
        if not symbol.startswith(tuple(f"isl_{stem}_list_" for stem in CORE_LIST_SPECS)):
            continue
        expected = "SUPPORTED" if symbol in semantic_core_lists else "EXCLUDED"
        if decision["status"] != expected:
            errors.append(f"{symbol}: core list replacement policy must be {expected}")
    for symbol in ("isl_basic_map_list_intersect", "isl_basic_set_list_intersect"):
        decision = DECISIONS[symbol]
        if decision["component"] != "feasibility-normalization" or decision["phase"] != "4":
            errors.append(f"{symbol}: basic intersection reduction must remain in phase 4")
        if decision["parameter_alignment"] != "none; equal parameter order and spaces required across input elements":
            errors.append(f"{symbol}: basic intersection reduction must not align parameters")
    if "params: Space" not in DECISIONS["isl_union_set_list_union"]["target_signature"]:
        errors.append("isl_union_set_list_union: empty union accumulation needs a parameter witness")
    for stem in CORE_TEXT_TYPES:
        symbol = f"isl_{stem}_read_from_str"
        decision = DECISIONS[symbol]
        if decision["error_type"] != "ParseError" or "impl Parse" not in decision["target_signature"]:
            errors.append(f"{symbol}: runtime parser must use Parse and ParseError")
        if "Dyn" not in decision["target_signature"]:
            errors.append(f"{symbol}: runtime parser must return dynamic tuple descriptors")
        if "macro" in decision["target_signature"].lower() or "FromStr" in decision["target_signature"]:
            errors.append(f"{symbol}: v1 parser must not expose FromStr or a literal macro")
    expected_dimension_selectors = {
        "isl_aff_dim": "AffCoeffDim",
        "isl_basic_map_dim": "BasicMapDim",
        "isl_basic_set_dim": "BasicSetDim",
        "isl_map_dim": "MapDim",
        "isl_multi_aff_dim": "MapDim",
        "isl_multi_pw_aff_dim": "MapDim",
        "isl_multi_union_pw_aff_dim": "SetDim",
        "isl_pw_aff_dim": "MapDim",
        "isl_pw_multi_aff_dim": "MapDim",
        "isl_set_dim": "SetDim",
    }
    for symbol, selector in expected_dimension_selectors.items():
        signature = DECISIONS[symbol]["target_signature"]
        if selector not in signature or "isl_dim_type" in signature:
            errors.append(f"{symbol}: expected object-specific selector {selector}")
    for symbol in (
        "isl_union_map_dim",
        "isl_union_pw_aff_dim",
        "isl_union_pw_multi_aff_dim",
        "isl_union_set_dim",
    ):
        decision = DECISIONS[symbol]
        if decision["target_item"] != "n_params" or "Dim" in decision["target_signature"]:
            errors.append(f"{symbol}: heterogeneous union dimensions must expose only n_params")
    for symbol in (
        "isl_basic_set_n_dim",
        "isl_map_domain_tuple_dim",
        "isl_map_range_tuple_dim",
        "isl_set_n_dim",
        "isl_set_tuple_dim",
    ):
        if DECISIONS[symbol]["status"] != "EXCLUDED":
            errors.append(f"{symbol}: redundant dimension alias must be excluded")
    if "MapDim" in DECISIONS["isl_multi_union_pw_aff_dim"]["target_signature"]:
        errors.append("isl_multi_union_pw_aff_dim: heterogeneous domains cannot form a MapDim side")
    for symbol, _, _, _, _ in CORE_ITERATOR_SPECS:
        decision = DECISIONS[symbol]
        signature = decision["target_signature"]
        if "Iterator<Item =" not in signature or "callback" in signature.lower():
            errors.append(f"{symbol}: immediate traversal must be represented by an iterator")
    for symbol in (
        "isl_pw_aff_every_piece",
        "isl_pw_multi_aff_every_piece",
        "isl_union_map_every_map",
        "isl_union_pw_aff_every_pw_aff",
        "isl_union_pw_multi_aff_every_pw_multi_aff",
        "isl_union_set_every_set",
    ):
        if DECISIONS[symbol]["status"] != "EXCLUDED":
            errors.append(f"{symbol}: every callback must defer to iterator all/try_fold")
    if DECISIONS["isl_set_size"]["status"] != "EXCLUDED":
        errors.append("isl_set_size: representation-dependent encoding size must stay private")
    for symbol in CORE_PREDICATE_SYMBOLS:
        decision = DECISIONS[symbol]
        if "PartialEq" in decision["target_signature"]:
            errors.append(f"{symbol}: semantic/structural relation predicates must remain named")
        suffix = next(
            suffix
            for stem, suffixes in CORE_PREDICATE_SUFFIXES.items()
            for suffix in suffixes
            if symbol == f"isl_{stem}_{suffix}"
        )
        if suffix.startswith("plain_") and decision["parameter_alignment"] != "none":
            errors.append(f"{symbol}: plain predicate must not perform parameter alignment")
        if suffix in CORE_ALIGNED_PREDICATES and symbol not in CORE_UNALIGNED_SEMANTIC_PREDICATES:
            if decision["parameter_alignment"] != "implicit named-parameter alignment":
                errors.append(f"{symbol}: semantic binary predicate lost parameter alignment")
        if symbol in CORE_UNALIGNED_SEMANTIC_PREDICATES:
            if decision["parameter_alignment"] != "none; equal parameter order and spaces required":
                errors.append(f"{symbol}: basic disjointness must not align parameters")
        if suffix == "is_cst" and decision["target_item"] != "is_constant":
            errors.append(f"{symbol}: C abbreviation must expand to is_constant")
        if symbol in CORE_PREDICATE_PHASE4:
            if decision["component"] != "feasibility-normalization" or decision["phase"] != "4":
                errors.append(f"{symbol}: feasibility predicate must remain in phase 4")
            if "cancellation/quota unwind" not in decision["fallibility"]:
                errors.append(f"{symbol}: feasibility predicate lost cancellation semantics")
        elif symbol in CORE_PREDICATE_PHASE5:
            if decision["component"] != "presburger-completion" or decision["phase"] != "5":
                errors.append(f"{symbol}: PIP/subset predicate must remain in phase 5")
            if "cancellation/quota unwind" not in decision["fallibility"]:
                errors.append(f"{symbol}: PIP/subset predicate lost cancellation semantics")
        elif decision["component"] not in {"core-representations", "composite-lattice"} or decision["phase"] not in {"2", "3"}:
            errors.append(f"{symbol}: structural predicate must remain with its representation phase")
    if CORE_PREDICATE_PHASE4 & CORE_PREDICATE_PHASE5:
        errors.append("predicate phase sets overlap")
    if not (CORE_PREDICATE_PHASE4 | CORE_PREDICATE_PHASE5) <= set(CORE_PREDICATE_SYMBOLS):
        errors.append("predicate phase set contains an unreviewed symbol")
    predicate_phase_counts = Counter(
        (DECISIONS[symbol]["component"], DECISIONS[symbol]["phase"])
        for symbol in CORE_PREDICATE_SYMBOLS
    )
    expected_predicate_phase_counts = Counter({
        ("core-representations", "2"): 34,
        ("composite-lattice", "3"): 16,
        ("feasibility-normalization", "4"): 12,
        ("presburger-completion", "5"): 33,
    })
    if predicate_phase_counts != expected_predicate_phase_counts:
        errors.append(
            f"predicate phase matrix differs: expected {expected_predicate_phase_counts}, found {predicate_phase_counts}"
        )
    for symbol, _, _, space_type, return_type, _ in CORE_SPACE_CONSTRUCTORS:
        signature = DECISIONS[symbol]["target_signature"]
        if f"space: {space_type}" not in signature or f"-> {return_type}" not in signature:
            errors.append(f"{symbol}: constructor lost its typed space witness")
    for stem in CORE_UNION_EMPTY_TYPES:
        empty = DECISIONS[f"isl_{stem}_empty"]
        empty_ctx = DECISIONS[f"isl_{stem}_empty_ctx"]
        alias = DECISIONS[f"isl_{stem}_empty_space"]
        if "params: Space" not in empty["target_signature"]:
            errors.append(f"isl_{stem}_empty: empty union requires a parameter-space witness")
        if "ctx: &Context" not in empty_ctx["target_signature"]:
            errors.append(f"isl_{stem}_empty_ctx: zero-parameter convenience must borrow Context")
        if alias["status"] != "EXCLUDED":
            errors.append(f"isl_{stem}_empty_space: redundant constructor alias must be excluded")
    for stem in ("basic_map", "map", "basic_set", "set"):
        symbol = f"isl_{stem}_flat_product"
        if DECISIONS[symbol]["status"] != "EXCLUDED":
            errors.append(f"{symbol}: flat product must be replaced by Pair-preserving product")
    for symbol in (
        "isl_basic_map_product",
        "isl_basic_map_domain_product",
        "isl_basic_map_range_product",
        "isl_map_product",
        "isl_map_domain_product",
        "isl_map_range_product",
        "isl_set_product",
        "isl_basic_map_wrap",
        "isl_map_wrap",
    ):
        if "Pair<" not in DECISIONS[symbol]["target_signature"]:
            errors.append(f"{symbol}: tuple product/wrap must preserve Pair structure")
    for symbol in (
        "isl_basic_map_flatten",
        "isl_basic_map_flatten_domain",
        "isl_basic_map_flatten_range",
        "isl_basic_set_flatten",
        "isl_map_flatten",
        "isl_map_flatten_domain",
        "isl_map_flatten_range",
        "isl_set_flatten",
        "isl_basic_map_from_domain",
        "isl_basic_map_from_range",
        "isl_map_from_domain",
        "isl_map_from_range",
    ):
        if "Anonymous" not in DECISIONS[symbol]["target_signature"]:
            errors.append(f"{symbol}: statically anonymous tuple endpoint was erased")
    for stem in ("basic_map", "map"):
        for suffix in ("curry", "uncurry", "zip"):
            symbol = f"isl_{stem}_{suffix}"
            decision = DECISIONS[symbol]
            if "Pair<" not in decision["target_type"] or "Pair<" not in decision["target_signature"]:
                errors.append(f"{symbol}: specialized Pair receiver/equation is required")
    for symbol in CORE_FACTOR_SYMBOLS:
        decision = DECISIONS[symbol]
        if decision["target_item"] in {
            "curry",
            "domain_factor_domain",
            "domain_factor_range",
            "domain_map",
            "domain_product",
            "factor_domain",
            "factor_range",
            "product",
            "range_curry",
            "range_factor_domain",
            "range_factor_range",
            "range_map",
            "range_product",
            "uncurry",
            "wrap",
            "zip",
        } and "Pair<" not in decision["target_type"] + decision["target_signature"]:
            errors.append(f"{symbol}: union/factor tuple algebra lost Pair structure")
    for suffix in ("product", "domain_product", "range_product", "from_domain_and_range"):
        symbol = f"isl_union_map_{suffix}"
        if DECISIONS[symbol]["parameter_alignment"] != "implicit named-parameter alignment":
            errors.append(f"{symbol}: union binary construction lost parameter alignment")
    for symbol in ("isl_union_map_from_domain", "isl_union_map_from_range"):
        if "Anonymous" not in DECISIONS[symbol]["target_signature"]:
            errors.append(f"{symbol}: zero-dimensional endpoint must remain Anonymous")
    if DECISIONS["isl_union_set_product"]["parameter_alignment"] != (
        "implicit named-parameter alignment"
    ):
        errors.append("isl_union_set_product: semantic union product lost parameter alignment")
    for symbol in ("isl_union_set_product", "isl_union_set_unwrap", "isl_union_set_wrapped_domain_map"):
        if "Pair<" not in DECISIONS[symbol]["target_type"] + DECISIONS[symbol]["target_signature"]:
            errors.append(f"{symbol}: union-set tuple algebra lost Pair structure")
    for symbol in (
        "isl_basic_map_identity",
        "isl_map_identity",
        "isl_multi_aff_identity",
        "isl_multi_pw_aff_identity",
        "isl_pw_multi_aff_identity",
    ):
        decision = DECISIONS[symbol]
        if "MapSpace<D, R>" not in decision["target_signature"]:
            errors.append(f"{symbol}: positional identity must preserve distinct endpoint descriptors")
        if "equal arities" not in decision["tuple_equation"] or decision["error_type"] != "panic(contract)":
            errors.append(f"{symbol}: equal-arity identity contract is incomplete")
    for symbol in (
        "isl_multi_aff_product",
        "isl_multi_aff_range_product",
        "isl_multi_pw_aff_product",
        "isl_multi_pw_aff_range_product",
        "isl_multi_union_pw_aff_range_product",
        "isl_pw_multi_aff_product",
        "isl_pw_multi_aff_range_product",
        "isl_union_pw_multi_aff_range_product",
    ):
        decision = DECISIONS[symbol]
        if "Pair<" not in decision["target_signature"]:
            errors.append(f"{symbol}: multi product lost Pair result structure")
        if decision["parameter_alignment"] != "implicit named-parameter alignment":
            errors.append(f"{symbol}: multi product lost parameter alignment")
    for symbol in (
        "isl_multi_aff_factor_range",
        "isl_multi_aff_from_range",
        "isl_multi_aff_identity_multi_aff",
        "isl_multi_pw_aff_factor_range",
        "isl_multi_pw_aff_from_range",
        "isl_multi_pw_aff_identity_multi_pw_aff",
        "isl_multi_union_pw_aff_from_range",
        "isl_multi_union_pw_aff_range_factor_domain",
        "isl_multi_union_pw_aff_range_factor_range",
    ):
        if DECISIONS[symbol]["status"] != "EXCLUDED":
            errors.append(f"{symbol}: inapplicable/redundant C multi bridge must be excluded")
    if DECISIONS["isl_multi_union_pw_aff_factor_range"]["status"] != "SUPPORTED":
        errors.append("isl_multi_union_pw_aff_factor_range: set-shaped result factor must be supported")
    for symbol in (
        "isl_multi_aff_flatten_domain",
        "isl_multi_aff_flatten_range",
        "isl_multi_pw_aff_flatten_range",
        "isl_multi_union_pw_aff_flatten_range",
        "isl_pw_multi_aff_from_domain",
        "isl_union_pw_multi_aff_from_domain",
    ):
        if "Anonymous" not in DECISIONS[symbol]["target_signature"]:
            errors.append(f"{symbol}: statically anonymous multi tuple endpoint was erased")
    for symbol in CORE_HYGIENE_SYMBOLS:
        decision = DECISIONS[symbol]
        if decision["component"] != "feasibility-normalization" or decision["phase"] != "4":
            errors.append(f"{symbol}: simplification hygiene must be owned by the atomic phase-4 kernel")
        if "Result<" in decision["target_signature"] or decision["target_item"].startswith("try_"):
            errors.append(f"{symbol}: active cancellation must not create a duplicate try surface")
        if "cancellation/quota unwind" not in decision["error_type"]:
            errors.append(f"{symbol}: active Context cancellation contract is missing")
    for symbol in CORE_AFFINE_ARITHMETIC_SYMBOLS:
        decision = DECISIONS[symbol]
        if decision["status"] != "SUPPORTED":
            continue
        if decision["component"] == "core-representations":
            if decision["phase"] != "2":
                errors.append(f"{symbol}: core affine arithmetic must remain in phase 2")
        elif decision["component"] == "composite-lattice":
            if decision["phase"] != "3":
                errors.append(f"{symbol}: composite affine arithmetic must remain in phase 3")
        else:
            errors.append(f"{symbol}: affine arithmetic has an unexpected component owner")
        if "Result<" in decision["target_signature"] or decision["target_item"].startswith("try_"):
            errors.append(f"{symbol}: affine arithmetic must use the unified contract-panic surface")
    for symbol in (
        "isl_aff_add_coefficient_si",
        "isl_aff_add_constant_num_si",
        "isl_aff_add_constant_si",
        "isl_aff_scale_down_ui",
    ):
        if DECISIONS[symbol]["status"] != "EXCLUDED":
            errors.append(f"{symbol}: scalar/representation alias must be excluded")
    for symbol in (
        "isl_aff_add_coefficient_val",
        "isl_aff_add_constant_val",
        "isl_aff_scale_val",
        "isl_aff_scale_down_val",
        "isl_pw_aff_add_constant_val",
        "isl_pw_aff_scale_val",
        "isl_pw_aff_scale_down_val",
    ):
        if "IntoVal" not in DECISIONS[symbol]["target_signature"]:
            errors.append(f"{symbol}: canonical scalar arithmetic owner must use IntoVal")
    for stem in ("aff", "pw_aff"):
        for suffix, trait in (
            ("add", "Add::add"),
            ("sub", "Sub::sub"),
            ("mul", "Mul::mul"),
            ("div", "Div::div"),
            ("neg", "Neg::neg"),
        ):
            symbol = f"isl_{stem}_{suffix}"
            decision = DECISIONS[symbol]
            if trait not in decision["target_item"] or "impl " not in decision["target_signature"]:
                errors.append(f"{symbol}: named and standard operator spellings must share one owner")
    for suffix in ("add", "sub", "mul", "div"):
        symbol = f"isl_aff_{suffix}"
        if DECISIONS[symbol]["parameter_alignment"] != "none":
            errors.append(f"{symbol}: plain Aff arithmetic must require an equal local space")
    for suffix in ("add", "sub", "mul", "div", "tdiv_q", "tdiv_r"):
        symbol = f"isl_pw_aff_{suffix}"
        if DECISIONS[symbol]["parameter_alignment"] != "implicit named-parameter alignment":
            errors.append(f"{symbol}: piecewise binary arithmetic lost named-parameter alignment")
    if DECISIONS["isl_pw_aff_tdiv_q"]["target_item"] != "trunc_div":
        errors.append("isl_pw_aff_tdiv_q: truncation-toward-zero quotient name is not explicit")
    if DECISIONS["isl_pw_aff_tdiv_r"]["target_item"] != "trunc_rem":
        errors.append("isl_pw_aff_tdiv_r: truncation-toward-zero remainder name is not explicit")
    for stem, suffixes in MULTI_ARITHMETIC_SUFFIXES.items():
        for suffix in suffixes:
            symbol = f"isl_{stem}_{suffix}"
            decision = DECISIONS[symbol]
            if suffix in {"add", "sub"} and decision["parameter_alignment"] != (
                "implicit named-parameter alignment"
            ):
                errors.append(f"{symbol}: binary multi arithmetic lost named-parameter alignment")
            if suffix.endswith("multi_val"):
                if "MultiVal<R>" not in decision["target_signature"]:
                    errors.append(f"{symbol}: component arithmetic lost the R-typed MultiVal operand")
                if decision["target_item"] not in {
                    "add_constant_multi",
                    "scale_down_multi",
                    "scale_multi",
                }:
                    errors.append(f"{symbol}: vector/scalar arithmetic names are no longer distinct")
                if decision["parameter_alignment"] != (
                    "MultiVal parameters ignored after Context/result-tuple checks"
                ):
                    errors.append(f"{symbol}: component MultiVal parameter metadata must remain irrelevant")
    for stem, piece_suffix in (
        ("union_pw_aff", "add_pw_aff"),
        ("union_pw_multi_aff", "add_pw_multi_aff"),
    ):
        symbol = f"isl_{stem}_{piece_suffix}"
        decision = DECISIONS[symbol]
        if decision["target_item"] != "add_piece" or decision["parameter_alignment"] != "none":
            errors.append(f"{symbol}: disjoint piece insertion must stay distinct and unaligned")
        if "overlapping piece domain" not in decision["error_type"] + decision["fallibility"]:
            errors.append(f"{symbol}: disjoint-domain insertion contract is missing")
    if DECISIONS["isl_union_pw_multi_aff_scale_multi_val"]["parameter_alignment"] != (
        "implicit named-parameter alignment"
    ):
        errors.append("isl_union_pw_multi_aff_scale_multi_val: union component scaling lost alignment")
    for symbol in (
        "isl_aff_scale_down_val",
        "isl_pw_aff_scale_down_val",
        "isl_multi_aff_scale_down_val",
        "isl_multi_aff_scale_down_multi_val",
        "isl_multi_pw_aff_scale_down_val",
        "isl_multi_pw_aff_scale_down_multi_val",
        "isl_multi_union_pw_aff_scale_down_val",
        "isl_multi_union_pw_aff_scale_down_multi_val",
        "isl_pw_multi_aff_scale_down_val",
        "isl_pw_multi_aff_scale_down_multi_val",
        "isl_union_pw_aff_scale_down_val",
        "isl_union_pw_multi_aff_scale_down_val",
    ):
        decision = DECISIONS[symbol]
        if "zero" not in decision["fallibility"]:
            errors.append(f"{symbol}: scale-down zero-divisor contract is missing")
    for symbol in CORE_DIMENSION_SURGERY_SYMBOLS:
        decision = DECISIONS[symbol]
        signature = decision["target_signature"]
        if "isl_dim_type" in signature:
            errors.append(f"{symbol}: dimension surgery must not expose the C selector")
        if decision["weakening"] in {"", "none"}:
            errors.append(f"{symbol}: dimension surgery needs an explicit weakening decision")
        if "RangeBounds<usize>" in signature and "range:" not in signature and "src:" not in signature:
            errors.append(f"{symbol}: dimension ranges need a named range/source argument")
        if decision["component"] == "core-representations":
            if decision["phase"] != "2":
                errors.append(f"{symbol}: structural core dimension surgery must remain in phase 2")
        elif decision["component"] == "composite-lattice":
            if decision["phase"] != "3":
                errors.append(f"{symbol}: composite dimension surgery must remain in phase 3")
        elif decision["component"] == "feasibility-normalization":
            if decision["phase"] != "4":
                errors.append(f"{symbol}: elimination-backed removal must remain in phase 4")
        else:
            errors.append(f"{symbol}: dimension surgery has an unexpected component owner")
    for stem in ("basic_map", "map"):
        symbol = f"isl_{stem}_move_dims"
        decision = DECISIONS[symbol]
        if "MapDim" not in decision["target_signature"]:
            errors.append(f"{symbol}: map movement requires MapDim")
        if "D::Weakened, R::Weakened" not in decision["target_signature"]:
            errors.append(f"{symbol}: general map movement must weaken both endpoints")
    for stem in ("basic_set", "set"):
        symbol = f"isl_{stem}_move_dims"
        decision = DECISIONS[symbol]
        if "SetDim" not in decision["target_signature"] or "S::Weakened" not in decision["target_signature"]:
            errors.append(f"{symbol}: set movement requires SetDim and weakened S")
    for stem in ("aff", "multi_aff", "multi_pw_aff", "pw_aff"):
        symbol = f"isl_{stem}_move_dims"
        decision = DECISIONS[symbol]
        if decision["target_item"] != "move_params_to_domain; move_domain_to_params":
            errors.append(f"{symbol}: only directional parameter/domain moves are supported")
        if "Dim" in decision["target_signature"]:
            errors.append(f"{symbol}: directional affine moves must not admit a selector")
    for stem in ("multi_aff", "multi_pw_aff"):
        for suffix in ("add_dims", "insert_dims"):
            symbol = f"isl_{stem}_{suffix}"
            decision = DECISIONS[symbol]
            if "range" in decision["target_item"] or "R::Weakened" in decision["target_signature"]:
                errors.append(f"{symbol}: multi templates do not support result insertion")
        symbol = f"isl_{stem}_drop_dims"
        if "drop_range_dims" not in DECISIONS[symbol]["target_item"]:
            errors.append(f"{symbol}: multi component dropping must remain available")
    for symbol in (
        "isl_aff_add_dims",
        "isl_aff_insert_dims",
        "isl_aff_drop_dims",
    ):
        decision = DECISIONS[symbol]
        if "local_divs" not in decision["target_item"] or "AffCoeffDim" in decision["target_signature"]:
            errors.append(f"{symbol}: affine local-div surgery must be explicit and side-specific")
    for symbol in (
        "isl_basic_map_remove_dims",
        "isl_basic_set_remove_dims",
        "isl_map_remove_dims",
        "isl_set_remove_dims",
    ):
        decision = DECISIONS[symbol]
        if decision["component"] != "feasibility-normalization" or decision["phase"] != "4":
            errors.append(f"{symbol}: elimination-backed removal has the wrong owner")
        if "cancellation/quota unwind" not in decision["fallibility"]:
            errors.append(f"{symbol}: elimination-backed removal lost cancellation semantics")
        if "project_out" in decision["target_item"]:
            errors.append(f"{symbol}: approximate removal must stay distinct from exact projection")
    for symbol in (
        "isl_union_pw_aff_drop_dims",
        "isl_union_pw_multi_aff_drop_dims",
    ):
        decision = DECISIONS[symbol]
        if decision["target_item"] != "drop_params" or "Weakened" in decision["target_signature"]:
            errors.append(f"{symbol}: heterogeneous union dropping must remain parameter-only")
    decision = DECISIONS["isl_multi_union_pw_aff_drop_dims"]
    if decision["target_item"] != "drop_params; drop_range_dims":
        errors.append("isl_multi_union_pw_aff_drop_dims: set-shaped multi result policy changed")
    if "D, R::Weakened" not in decision["target_signature"]:
        errors.append("isl_multi_union_pw_aff_drop_dims: result dropping must preserve D and weaken R")
    for symbol in CORE_PROJECTION_SYMBOLS:
        decision = DECISIONS[symbol]
        if decision["status"] != "SUPPORTED":
            continue
        signature = decision["target_signature"]
        if "isl_dim_type" in signature:
            errors.append(f"{symbol}: projection/elimination must not expose the C selector")
        if "Result<" in signature or decision["target_item"].startswith("try_"):
            errors.append(f"{symbol}: projection/elimination must use the unified contract-panic surface")
        if decision["component"] == "feasibility-normalization":
            if decision["phase"] != "4":
                errors.append(f"{symbol}: solver-backed projection/elimination must remain in phase 4")
            if "cancellation/quota unwind" not in decision["fallibility"]:
                errors.append(f"{symbol}: solver-backed projection/elimination lost cancellation semantics")
        elif decision["component"] == "core-representations":
            if decision["phase"] != "2":
                errors.append(f"{symbol}: structural projection constructor must remain in phase 2")
        elif decision["component"] == "composite-lattice":
            if decision["phase"] != "3":
                errors.append(f"{symbol}: composite projection constructor must remain in phase 3")
        else:
            errors.append(f"{symbol}: projection/elimination has an unexpected component owner")
    for stem in ("basic_map", "map"):
        project = DECISIONS[f"isl_{stem}_project_out"]
        if project["target_item"] != "project_out_params; project_out_domain; project_out_range":
            errors.append(f"isl_{stem}_project_out: map projection sides are incomplete")
        if "D::Weakened, R" not in project["target_signature"] or "D, R::Weakened" not in project["target_signature"]:
            errors.append(f"isl_{stem}_project_out: endpoint-specific weakening is incomplete")
    for stem in ("basic_set", "set"):
        project = DECISIONS[f"isl_{stem}_project_out"]
        if project["target_item"] != "project_out_params; project_out_set":
            errors.append(f"isl_{stem}_project_out: set projection sides are incomplete")
        if "S::Weakened" not in project["target_signature"]:
            errors.append(f"isl_{stem}_project_out: set projection must weaken S")
    for stem in ("basic_map", "map", "basic_set", "set"):
        eliminate = DECISIONS[f"isl_{stem}_eliminate"]
        if "Weakened" in eliminate["target_signature"] or not eliminate["weakening"].startswith("none;"):
            errors.append(f"isl_{stem}_eliminate: tuple layout must be restored without weakening")
        if "local_divs" in eliminate["target_item"]:
            errors.append(f"isl_{stem}_eliminate: integer local-div elimination is not supported by C")
        remove_divs = DECISIONS[f"isl_{stem}_remove_divs_involving_dims"]
        if "Weakened" in remove_divs["target_signature"] or not remove_divs["weakening"].startswith("none;"):
            errors.append(f"isl_{stem}_remove_divs_involving_dims: dependency cleanup must preserve tuple shape")
    for stem in ("basic_map", "basic_set"):
        decision = DECISIONS[f"isl_{stem}_remove_divs_involving_dims"]
        if "remove_local_divs_involving_local_divs" not in decision["target_item"]:
            errors.append(f"isl_{stem}_remove_divs_involving_dims: Basic relation lost local-div selection")
    for stem in ("map", "set", "union_map"):
        scalar = DECISIONS[f"isl_{stem}_project_out_param_id"]
        plural = DECISIONS[f"isl_{stem}_project_out_param_id_list"]
        if scalar["target_item"] != "project_out_named_param" or "id: &Id" not in scalar["target_signature"]:
            errors.append(f"isl_{stem}_project_out_param_id: identity-based scalar projection changed")
        if plural["target_item"] != "project_out_named_params" or "IntoIterator<Item = Id>" not in plural["target_signature"]:
            errors.append(f"isl_{stem}_project_out_param_id_list: IdList must become IntoIterator")
    for stem in ("union_map", "union_set"):
        decision = DECISIONS[f"isl_{stem}_project_out"]
        if decision["target_item"] != "project_out_params" or "Weakened" in decision["target_signature"]:
            errors.append(f"isl_{stem}_project_out: heterogeneous union projection must remain parameter-only")
    for symbol in ("isl_multi_aff_project_out_map", "isl_pw_multi_aff_project_out_map"):
        decision = DECISIONS[symbol]
        if "SetSpace<S>" not in decision["target_signature"] or "S::Weakened" not in decision["target_signature"]:
            errors.append(f"{symbol}: typed coordinate projection equation is incomplete")
        if decision["receiver"] != "associated":
            errors.append(f"{symbol}: projection-map construction must be associated")
    if "Map<S, S::Weakened>" not in DECISIONS["isl_set_project_onto_map"]["target_signature"]:
        errors.append("isl_set_project_onto_map: coordinate-selection map must preserve domain S and weaken its result")
    for symbol in (
        "isl_map_project_out_all_params",
        "isl_map_remove_inputs",
        "isl_set_eliminate_dims",
        "isl_set_project_out_all_params",
        "isl_union_map_project_out_all_params",
        "isl_union_set_project_out_all_params",
    ):
        if DECISIONS[symbol]["status"] != "EXCLUDED":
            errors.append(f"{symbol}: redundant side/all-range alias must be excluded")
    for symbol in CORE_PARAM_ALIGNMENT_SYMBOLS:
        decision = DECISIONS[symbol]
        if decision["target_item"] != "align_params" or "model: Space" not in decision["target_signature"]:
            errors.append(f"{symbol}: explicit alignment must consume one Space model")
        if decision["parameter_alignment"] != (
            "explicit alignment to model parameter order; all parameters must be named"
        ):
            errors.append(f"{symbol}: explicit alignment contract changed")
        if decision["error_type"] != "panic(contract)" or "unnamed parameters" not in decision["fallibility"]:
            errors.append(f"{symbol}: alignment naming/context contract is incomplete")
        if decision["component"] == "core-representations":
            if decision["phase"] != "2":
                errors.append(f"{symbol}: core alignment must remain in phase 2")
        elif decision["component"] == "composite-lattice":
            if decision["phase"] != "3":
                errors.append(f"{symbol}: composite alignment must remain in phase 3")
        else:
            errors.append(f"{symbol}: alignment has an unexpected component owner")
    expected_metadata_selectors = {
        "aff": "AffCoeffDim",
        "basic_map": "BasicMapDim",
        "basic_set": "BasicSetDim",
        "map": "MapDim",
        "multi_aff": "MapDim",
        "multi_pw_aff": "MapDim",
        "multi_union_pw_aff": "SetDim",
        "pw_aff": "MapDim",
        "pw_multi_aff": "MapDim",
        "set": "SetDim",
    }
    for symbol in CORE_DIM_METADATA_SYMBOLS:
        decision = DECISIONS[symbol]
        signature = decision["target_signature"]
        stem = next(
            stem
            for stem in sorted(DIM_METADATA_SPECS, key=len, reverse=True)
            if symbol.startswith(f"isl_{stem}_")
        )
        if "isl_dim_type" in signature:
            errors.append(f"{symbol}: dimension metadata must not expose the C selector")
        if stem in expected_metadata_selectors:
            selector = expected_metadata_selectors[stem]
            if selector not in signature:
                errors.append(f"{symbol}: expected object-specific selector {selector}")
        else:
            if "Dim" in signature:
                errors.append(f"{symbol}: heterogeneous union metadata must be parameter-only")
            if decision["target_item"] not in {
                "find_param_by_name",
                "param_id",
                "set_param_name",
            }:
                errors.append(f"{symbol}: heterogeneous union metadata has a non-parameter name")
        suffix = symbol.removeprefix(f"isl_{stem}_")
        if suffix.startswith("find_dim_by_") and "Option<usize>" not in signature:
            errors.append(f"{symbol}: C -1 lookup absence must become Option<usize>")
        if suffix == "get_dim_id" and "Option<Id>" not in signature:
            errors.append(f"{symbol}: unnamed dimension ID must become Option<Id>")
        if suffix == "get_dim_name" and "Option<&str>" not in signature:
            errors.append(f"{symbol}: unnamed dimension name must become Option<&str>")
        if suffix == "set_dim_id" and "IntoIdArg" not in signature:
            errors.append(f"{symbol}: Id mutation must use IntoIdArg")
        if suffix == "set_dim_name" and "IntoName" not in signature:
            errors.append(f"{symbol}: name mutation must use IntoName")
        if suffix.startswith("set_dim_"):
            if "Weakened" in signature or decision["weakening"] != "none":
                errors.append(f"{symbol}: ordinary dimension labels must preserve tuple type facts")
        if decision["component"] == "core-representations":
            if decision["phase"] != "2":
                errors.append(f"{symbol}: core dimension metadata must remain in phase 2")
        elif decision["component"] == "composite-lattice":
            if decision["phase"] != "3":
                errors.append(f"{symbol}: composite dimension metadata must remain in phase 3")
        else:
            errors.append(f"{symbol}: dimension metadata has an unexpected component owner")
    tuple_mutation_symbols = {
        symbol
        for symbol in CORE_TUPLE_METADATA_SYMBOLS
        if DECISIONS[symbol]["status"] == "SUPPORTED"
        and DECISIONS[symbol]["receiver"] == "self"
    }
    for symbol in CORE_TUPLE_METADATA_SYMBOLS:
        decision = DECISIONS[symbol]
        if decision["status"] != "SUPPORTED":
            continue
        signature = decision["target_signature"]
        if decision["component"] == "core-representations":
            if decision["phase"] != "2":
                errors.append(f"{symbol}: core tuple metadata must remain in phase 2")
        elif decision["component"] == "composite-lattice":
            if decision["phase"] != "3":
                errors.append(f"{symbol}: composite tuple metadata must remain in phase 3")
        else:
            errors.append(f"{symbol}: tuple metadata has an unexpected component owner")
        if symbol in tuple_mutation_symbols:
            if "impl" not in signature or "Dyn" not in signature:
                errors.append(f"{symbol}: tuple identity mutation must require an explicitly erased Dyn endpoint")
            if "SpaceTuple" in signature:
                errors.append(f"{symbol}: tuple identity mutation must use side-specific methods")
            if "Weakened" in signature:
                errors.append(f"{symbol}: tuple identity mutation must require prior erasure, not weaken implicitly")
            if decision["weakening"] != (
                "none; the affected endpoint must already be Dyn through explicit caller erasure"
            ):
                errors.append(f"{symbol}: tuple identity mutation lost its explicit-erasure contract")
            target_methods = [item.strip() for item in decision["target_item"].split(";")]
            if any(item.startswith("set_") and item.endswith("tuple_id") for item in target_methods) and "IntoIdArg" not in signature:
                errors.append(f"{symbol}: tuple Id mutation must use IntoIdArg")
            if any(item.startswith("set_") and item.endswith("tuple_name") for item in target_methods) and "IntoName" not in signature:
                errors.append(f"{symbol}: tuple name mutation must use IntoName")
            item = decision["target_item"]
            if "domain_tuple" in item and any(
                family in decision["target_type"]
                for family in ("BasicMap", "Map<", "MultiAff", "MultiPwAff", "PwMultiAff")
            ):
                if "<Dyn, R>" not in signature:
                    errors.append(f"{symbol}: domain relabeling must preserve R and require only D = Dyn")
            if "range_tuple" in item and any(
                family in decision["target_type"]
                for family in ("BasicMap", "Map<", "MultiAff", "MultiPwAff", "PwMultiAff", "MultiUnionPwAff")
            ):
                if "<D, Dyn>" not in signature:
                    errors.append(f"{symbol}: range relabeling must preserve D and require only R = Dyn")
        else:
            if decision["weakening"] != "none" or decision["receiver"] != "&self":
                errors.append(f"{symbol}: tuple metadata inspection must borrow without weakening")
            if "get_tuple_id" in symbol and "Option<Id>" not in signature:
                errors.append(f"{symbol}: absent tuple Id must become Option<Id>")
            if "get_tuple_name" in symbol and "Option<&str>" not in signature:
                errors.append(f"{symbol}: absent tuple name must become Option<&str>")
    for symbol in (
        "isl_map_set_tuple_id",
        "isl_multi_union_pw_aff_get_tuple_id",
        "isl_multi_union_pw_aff_has_tuple_id",
        "isl_multi_union_pw_aff_reset_tuple_id",
        "isl_multi_union_pw_aff_set_tuple_id",
    ):
        if DECISIONS[symbol]["status"] != "EXCLUDED":
            errors.append(f"{symbol}: redundant arbitrary-tuple alias must be excluded")
    for symbol in ("isl_pw_aff_get_tuple_id", "isl_pw_aff_has_tuple_id"):
        decision = DECISIONS[symbol]
        if "domain_tuple" not in decision["target_item"] or "SpaceTuple" in decision["target_signature"]:
            errors.append(f"{symbol}: scalar PwAff tuple inspection must remain domain-only")
    for symbol in ("isl_pw_aff_set_tuple_id", "isl_pw_aff_reset_tuple_id"):
        decision = DECISIONS[symbol]
        if "domain_tuple" not in decision["target_item"] or "PwAff<Dyn>" not in decision["target_signature"]:
            errors.append(f"{symbol}: scalar PwAff mutation must require erased domain and preserve anonymous result")
    for symbol in (
        "isl_multi_union_pw_aff_get_range_tuple_id",
        "isl_multi_union_pw_aff_get_tuple_name",
        "isl_multi_union_pw_aff_has_range_tuple_id",
        "isl_multi_union_pw_aff_reset_range_tuple_id",
        "isl_multi_union_pw_aff_set_range_tuple_id",
        "isl_multi_union_pw_aff_set_tuple_name",
    ):
        decision = DECISIONS[symbol]
        if "range_tuple" not in decision["target_item"] or "SpaceTuple" in decision["target_signature"]:
            errors.append(f"{symbol}: MultiUnionPwAff metadata must address only homogeneous result R")
    for symbol in CORE_AFF_INSPECTION_SYMBOLS:
        decision = DECISIONS[symbol]
        if decision["status"] != "SUPPORTED":
            continue
        if decision["component"] != "core-representations" or decision["phase"] != "2":
            errors.append(f"{symbol}: affine coefficient/local inspection must remain in phase 2")
        signature = decision["target_signature"]
        if any(term in symbol for term in ("coefficient_sgn", "coefficient_val")):
            if "AffCoeffDim" not in signature or "isl_dim_type" in signature:
                errors.append(f"{symbol}: affine coefficients require AffCoeffDim")
    for symbol in ("isl_aff_set_coefficient_val", "isl_aff_set_constant_val"):
        if "IntoVal" not in DECISIONS[symbol]["target_signature"]:
            errors.append(f"{symbol}: canonical Aff setter must collapse scalar overloads through IntoVal")
    for symbol in ("isl_aff_set_coefficient_si", "isl_aff_set_constant_si"):
        if DECISIONS[symbol]["status"] != "EXCLUDED":
            errors.append(f"{symbol}: C integer-width Aff setter overload must be excluded")
    if "-> Aff<S>" not in DECISIONS["isl_aff_get_div"]["target_signature"]:
        errors.append("isl_aff_get_div: affine local division must preserve S")
    if "SetSpace<S>" not in DECISIONS["isl_aff_get_domain_space"]["target_signature"]:
        errors.append("isl_aff_get_domain_space: affine domain space must preserve S")
    for symbol in CORE_LOCAL_INSPECTION_SYMBOLS:
        decision = DECISIONS[symbol]
        if decision["component"] != "core-representations" or decision["phase"] != "2":
            errors.append(f"{symbol}: Basic relation local inspection must remain in phase 2")
        signature = decision["target_signature"]
        if symbol.endswith("involves_dims"):
            selector = "BasicMapDim" if "basic_map" in symbol else "BasicSetDim"
            if selector not in signature or "RangeBounds<usize>" not in signature:
                errors.append(f"{symbol}: local dependency inspection needs {selector} and RangeBounds")
    if (
        DECISIONS["isl_basic_map_get_div"]["target_signature"]
        != "pub fn local_div(&self, pos: usize) -> Result<Aff<Dyn>, UnsupportedError>"
    ):
        errors.append("isl_basic_map_get_div: only the provisional always-error signature is allowed")
    if "-> Aff<S>" not in DECISIONS["isl_basic_set_get_div"]["target_signature"]:
        errors.append("isl_basic_set_get_div: a set-local division must preserve S")
    component_aliases = {
        "isl_multi_aff_get_aff",
        "isl_multi_aff_set_aff",
        "isl_multi_pw_aff_get_pw_aff",
        "isl_multi_pw_aff_set_pw_aff",
        "isl_multi_union_pw_aff_get_union_pw_aff",
        "isl_multi_union_pw_aff_set_union_pw_aff",
        "isl_pw_multi_aff_get_pw_aff",
    }
    for symbol in CORE_COMPONENT_ACCESS_SYMBOLS:
        decision = DECISIONS[symbol]
        if symbol in component_aliases:
            if decision["status"] != "EXCLUDED":
                errors.append(f"{symbol}: type-named multi component alias must be excluded")
            continue
        if decision["status"] != "SUPPORTED":
            errors.append(f"{symbol}: canonical component operation must be supported")
            continue
        signature = decision["target_signature"]
        if symbol.endswith("_get_list"):
            if "ExactSizeIterator<Item =" not in signature or "List" in signature:
                errors.append(f"{symbol}: public component list must become ExactSizeIterator")
        if symbol.endswith("_get_at") and decision["target_item"] != "component":
            errors.append(f"{symbol}: canonical component getter name changed")
        if symbol.endswith("_set_at") or symbol == "isl_pw_multi_aff_set_pw_aff":
            if decision["target_item"] != "set_component":
                errors.append(f"{symbol}: canonical component setter name changed")
            if decision["parameter_alignment"] != "implicit named-parameter alignment":
                errors.append(f"{symbol}: component setter lost named-parameter alignment")
    expected_components = {
        "isl_multi_aff_get_at": "Aff<D>",
        "isl_multi_pw_aff_get_at": "PwAff<D>",
        "isl_multi_union_pw_aff_get_at": "UnionPwAff<D>",
        "isl_pw_multi_aff_get_at": "PwAff<D>",
        "isl_union_pw_multi_aff_get_union_pw_aff": "UnionPwAff<D>",
    }
    for symbol, component_type in expected_components.items():
        if f"-> {component_type}" not in DECISIONS[symbol]["target_signature"]:
            errors.append(f"{symbol}: component extraction lost {component_type}")
    if "MultiVal<R>" not in DECISIONS["isl_multi_aff_get_constant_multi_val"]["target_signature"]:
        errors.append("isl_multi_aff_get_constant_multi_val: constant vector must preserve result R")
    for symbol in CORE_DOMAIN_SPACE_SYMBOLS:
        decision = DECISIONS[symbol]
        if symbol == "isl_multi_union_pw_aff_get_domain_space":
            if decision["status"] != "EXCLUDED":
                errors.append(f"{symbol}: heterogeneous explicit domain cannot be represented by one SetSpace")
            continue
        if "SetSpace<" not in decision["target_signature"]:
            errors.append(f"{symbol}: homogeneous function domain must return typed SetSpace")
    expected_dependency_selectors = {
        "isl_map_involves_dims": "MapDim",
        "isl_multi_aff_involves_dims": "MapDim",
        "isl_multi_pw_aff_involves_dims": "MapDim",
        "isl_pw_aff_involves_dims": "MapDim",
        "isl_pw_multi_aff_involves_dims": "MapDim",
        "isl_set_involves_dims": "SetDim",
    }
    for symbol in CORE_DEPENDENCY_SYMBOLS:
        decision = DECISIONS[symbol]
        signature = decision["target_signature"]
        if "isl_dim_type" in signature:
            errors.append(f"{symbol}: dependency inspection must not expose the C selector")
        if symbol in expected_dependency_selectors:
            selector = expected_dependency_selectors[symbol]
            if selector not in signature or "RangeBounds<usize>" not in signature:
                errors.append(f"{symbol}: expected {selector} and RangeBounds")
        if symbol.endswith("plain_cmp"):
            if decision["target_item"] != "structural_cmp" or "Ordering" not in signature or "Ord::" in signature:
                errors.append(f"{symbol}: representation order must remain a named structural_cmp")
            if decision["parameter_alignment"] != "none":
                errors.append(f"{symbol}: structural comparison must not align parameters")
    union_dims = DECISIONS["isl_union_map_involves_dims"]
    if union_dims["target_item"] != "involves_params" or "Dim" in union_dims["target_signature"]:
        errors.append("isl_union_map_involves_dims: heterogeneous union dependency inspection must be parameter-only")
    param_list = DECISIONS["isl_multi_pw_aff_involves_param_id_list"]
    if "IntoIterator<Item = &'a Id>" not in param_list["target_signature"] or "List" in param_list["target_signature"]:
        errors.append("isl_multi_pw_aff_involves_param_id_list: IdList must become an iterator of borrowed Ids")
    for symbol in CORE_RESET_USER_SYMBOLS:
        decision = DECISIONS[symbol]
        signature = decision["target_signature"]
        if (
            " = Dyn" in decision["target_type"]
            or "<D," in signature
            or "<D>" in signature
            or "<S>" in signature
            or "TupleSpec" in signature
        ):
            errors.append(f"{symbol}: reset_user must require complete explicit Dyn erasure")
        if decision["weakening"] != (
            "none; every tuple endpoint must already be Dyn through explicit caller erasure"
        ):
            errors.append(f"{symbol}: reset_user lost its full-erasure contract")
        if decision["target_item"] != "reset_user" or "impl" not in signature:
            errors.append(f"{symbol}: reset_user must be an erasure-gated consuming method")
    for symbol in CORE_ARTIFACT_SYMBOLS:
        if DECISIONS[symbol]["status"] != "EXCLUDED":
            errors.append(f"{symbol}: C representation/list/FILE artifact must be excluded")
    for symbol in CORE_ARTIFACT_SYMBOLS:
        if symbol.endswith("get_hash") and "Hash" in DECISIONS[symbol]["target_signature"]:
            errors.append(f"{symbol}: representation hash must not become Rust Hash")
    restriction_aliases = {
        "isl_map_gist_basic_map",
        "isl_set_gist_basic_set",
        "isl_union_map_intersect_domain_space",
        "isl_union_map_intersect_domain_union_set",
        "isl_union_map_intersect_range_space",
        "isl_union_map_intersect_range_union_set",
        "isl_union_pw_aff_intersect_domain_space",
        "isl_union_pw_aff_intersect_domain_union_set",
        "isl_union_pw_aff_subtract_domain_space",
        "isl_union_pw_aff_subtract_domain_union_set",
        "isl_union_pw_multi_aff_intersect_domain_space",
        "isl_union_pw_multi_aff_intersect_domain_union_set",
        "isl_union_pw_multi_aff_subtract_domain_space",
        "isl_union_pw_multi_aff_subtract_domain_union_set",
    }
    for symbol in CORE_RESTRICTION_SYMBOLS:
        decision = DECISIONS[symbol]
        if symbol in restriction_aliases:
            if decision["status"] != "EXCLUDED":
                errors.append(f"{symbol}: redundant restriction overload/fast path must be excluded")
            continue
        if decision["status"] != "SUPPORTED":
            errors.append(f"{symbol}: semantic restriction operation must be supported")
            continue
        if decision["component"] != "feasibility-normalization" or decision["phase"] != "4":
            errors.append(f"{symbol}: restriction algebra must remain in the atomic phase-4 kernel")
        if "cancellation/quota unwind" not in decision["fallibility"] + decision["error_type"]:
            errors.append(f"{symbol}: restriction algebra lost active Context cancellation semantics")
        if decision["receiver"] != "self" or "Result<" in decision["target_signature"]:
            errors.append(f"{symbol}: restriction algebra must use consuming contract-panic methods")
        if decision["weakening"] != "none" or "Weakened" in decision["target_signature"]:
            errors.append(f"{symbol}: semantic restriction must preserve tuple descriptors")
    for stem in ("aff", "basic_map", "basic_set"):
        _, _, _, expected_alignment, operations = STANDARD_RESTRICTION_SPECS[stem]
        for suffix, _, _, _ in operations:
            symbol = f"isl_{stem}_{suffix}"
            if DECISIONS[symbol]["parameter_alignment"] != expected_alignment:
                errors.append(f"{symbol}: low-level compatible-space operation must not align parameters")
    for stem, spec in STANDARD_RESTRICTION_SPECS.items():
        if stem in {"aff", "basic_map", "basic_set"}:
            continue
        _, _, _, expected_alignment, operations = spec
        for suffix, _, _, _ in operations:
            symbol = f"isl_{stem}_{suffix}"
            if DECISIONS[symbol]["parameter_alignment"] != expected_alignment:
                errors.append(f"{symbol}: semantic restriction lost named-parameter alignment")
    for stem, (_, _, _, _, operations) in STANDARD_RESTRICTION_SPECS.items():
        for suffix, _, _, arg_type in operations:
            if suffix.endswith("params"):
                signature = DECISIONS[f"isl_{stem}_{suffix}"]["target_signature"]
                if "<Anonymous>" not in signature or arg_type not in signature:
                    errors.append(f"isl_{stem}_{suffix}: parameter context must be a zero-tuple Anonymous set")
    for symbol, target_type, _, signature, equation in PAIR_RESTRICTION_SPECS:
        decision = DECISIONS[symbol]
        if decision["target_type"] != target_type or decision["target_signature"] != signature:
            errors.append(f"{symbol}: Pair-specialized restriction signature changed")
        if "Pair<" not in decision["target_type"] + decision["target_signature"] + decision["tuple_equation"]:
            errors.append(f"{symbol}: nested factor restriction lost Pair structure")
        if decision["tuple_equation"] != equation:
            errors.append(f"{symbol}: factor restriction tuple equation changed")
        if decision["parameter_alignment"] != "implicit named-parameter alignment":
            errors.append(f"{symbol}: factor restriction lost named-parameter alignment")
    for symbol in (
        "isl_map_intersect_domain_factor_domain",
        "isl_map_intersect_domain_factor_range",
        "isl_map_intersect_range_factor_domain",
        "isl_map_intersect_range_factor_range",
        "isl_union_map_intersect_domain_factor_domain",
        "isl_union_map_intersect_domain_factor_range",
        "isl_union_map_intersect_range_factor_domain",
        "isl_union_map_intersect_range_factor_range",
    ):
        signature = DECISIONS[symbol]["target_signature"]
        if "factor: Map<" not in signature and "factor: UnionMap<" not in signature:
            errors.append(f"{symbol}: C factor relation operand was incorrectly collapsed to a set")
    for symbol, target_type, source_type, return_type, component, phase in INFALLIBLE_CONVERSION_SPECS:
        decision = DECISIONS[symbol]
        if decision["status"] != "SUPPORTED":
            errors.append(f"{symbol}: exact lattice widening must be supported")
            continue
        if decision["target_item"] != f"From<{source_type}>::from":
            errors.append(f"{symbol}: exact conversion must have source-specific From ownership")
        if "Result<" in decision["target_signature"] or decision["fallibility"] != "infallible":
            errors.append(f"{symbol}: total conversion must not become fallible")
        if decision["component"] != component or decision["phase"] != phase:
            errors.append(f"{symbol}: exact conversion has the wrong component/phase owner")
    for stem, target_type, return_type, name in NARROWING_CONVERSION_SPECS:
        isa_symbol = f"isl_{stem}_isa_{name}"
        as_symbol = f"isl_{stem}_as_{name}"
        if DECISIONS[isa_symbol]["target_item"] != f"is_{name}":
            errors.append(f"{isa_symbol}: narrowing predicate changed")
        decision = DECISIONS[as_symbol]
        if decision["target_item"] != f"try_into_{name}" or f"Result<{return_type}, Self>" not in decision["target_signature"]:
            errors.append(f"{as_symbol}: representation refinement must return the unchanged source on mismatch")
        if decision["error_type"] == "panic(contract)":
            errors.append(f"{as_symbol}: ordinary representation mismatch must not panic")
    for symbol, target_type, item, signature, equation, component, phase, _ in GRAPH_CONVERSION_SPECS:
        decision = DECISIONS[symbol]
        if decision["target_signature"] != signature or "Result<" not in signature or ", Self>" not in signature:
            errors.append(f"{symbol}: graph conversion must be a non-lossy owned refinement")
        if decision["component"] != component or decision["phase"] != phase:
            errors.append(f"{symbol}: graph conversion has the wrong component/phase owner")
    for symbol, target_type, item, signature, equation in SOLVER_CONVERSION_SPECS:
        decision = DECISIONS[symbol]
        if decision["component"] != "presburger-completion" or decision["phase"] != "5":
            errors.append(f"{symbol}: single-valued relation conversion must remain in phase 5")
        if "Result<" not in decision["target_signature"] or ", Self>" not in decision["target_signature"]:
            errors.append(f"{symbol}: single-valued mismatch must return the source non-lossily")
        if "cancellation/quota unwind" not in decision["fallibility"] + decision["error_type"]:
            errors.append(f"{symbol}: solver conversion lost active Context cancellation semantics")
    scalar_conversion_symbols = (
        "isl_multi_aff_from_aff",
        "isl_multi_pw_aff_from_aff",
        "isl_multi_pw_aff_from_pw_aff",
        "isl_pw_multi_aff_from_pw_aff",
        "isl_multi_union_pw_aff_from_union_pw_aff",
        "isl_union_pw_aff_from_aff",
        "isl_union_pw_multi_aff_from_aff",
        "isl_union_pw_multi_aff_from_union_pw_aff",
    )
    for symbol in scalar_conversion_symbols:
        if "Anonymous>" not in DECISIONS[symbol]["target_signature"] and symbol != "isl_union_pw_aff_from_aff":
            errors.append(f"{symbol}: scalar-to-multi conversion must preserve an anonymous unary result tuple")
    for symbol in (
        "isl_basic_map_from_aff_list",
        "isl_multi_aff_from_aff_list",
        "isl_multi_pw_aff_from_pw_aff_list",
        "isl_multi_union_pw_aff_from_union_pw_aff_list",
    ):
        signature = DECISIONS[symbol]["target_signature"]
        if "IntoIterator<Item =" not in signature or "List" in signature:
            errors.append(f"{symbol}: public component list must become IntoIterator")
        if "Space<" not in signature:
            errors.append(f"{symbol}: iterator construction needs a typed space witness")
    matrix_constructors = {
        "isl_basic_map_from_constraint_matrices": "MapMatrixOrder",
        "isl_basic_set_from_constraint_matrices": "SetMatrixOrder",
    }
    for symbol, order in matrix_constructors.items():
        signature = DECISIONS[symbol]["target_signature"]
        if "low_level::IntMat" not in signature or order not in signature or "isl_dim_type" in signature:
            errors.append(f"{symbol}: raw matrix selectors must become IntMat plus {order}")
    set_shaped_multi_bridges = {
        "isl_aff_from_range",
        "isl_pw_aff_from_range",
        "isl_basic_set_from_multi_aff",
        "isl_set_from_multi_aff",
        "isl_multi_aff_as_set",
        "isl_set_from_multi_pw_aff",
        "isl_multi_pw_aff_as_set",
        "isl_set_from_pw_multi_aff",
        "isl_pw_multi_aff_as_set",
        "isl_pw_multi_aff_from_set",
        "isl_set_as_pw_multi_aff",
        "isl_union_pw_multi_aff_from_union_set",
        "isl_set_from_pw_aff",
    }
    for symbol in set_shaped_multi_bridges:
        if DECISIONS[symbol]["status"] != "EXCLUDED":
            errors.append(f"{symbol}: internal C set-shaped multi bridge must be excluded")
    conversion_aliases = {
        symbol
        for symbol in CORE_CONVERSION_SYMBOLS
        if DECISIONS[symbol]["status"] == "EXCLUDED"
    } - set_shaped_multi_bridges
    for symbol in conversion_aliases:
        if not DECISIONS[symbol]["rationale"]:
            errors.append(f"{symbol}: excluded conversion alias needs an owning-method rationale")
    decision = DECISIONS["isl_union_pw_multi_aff_as_multi_union_pw_aff"]
    if "Result<MultiUnionPwAff<D, R>, Self>" not in decision["target_signature"]:
        errors.append("isl_union_pw_multi_aff_as_multi_union_pw_aff: empty/heterogeneous range conversion must be non-lossy")
    for symbol in ("isl_basic_set_from_params", "isl_set_from_params"):
        signature = DECISIONS[symbol]["target_signature"]
        if signature.count("Anonymous") != 2:
            errors.append(f"{symbol}: parameter-domain kind conversion must retain an anonymous zero tuple")
    for symbol in CORE_COMPOSITION_SYMBOLS:
        decision = DECISIONS[symbol]
        if decision["component"] != "presburger-completion" or decision["phase"] != "5":
            errors.append(f"{symbol}: cross-type composition must remain in phase 5")
        if "cancellation/quota unwind" not in decision["fallibility"] + decision["error_type"]:
            errors.append(f"{symbol}: composition lost active Context cancellation semantics")
        if decision["receiver"] != "self" or "Result<" in decision["target_signature"]:
            errors.append(f"{symbol}: composition must be a consuming contract-panic operation")
        if decision["weakening"] != "none" or "Weakened" in decision["target_signature"]:
            errors.append(f"{symbol}: exact composition must not weaken tuple descriptors")
        expected_alignment = (
            "none; equal parameters and applicable tuple spaces required"
            if symbol.startswith(("isl_basic_map_", "isl_basic_set_"))
            else "implicit named-parameter alignment"
        )
        if decision["parameter_alignment"] != expected_alignment:
            errors.append(f"{symbol}: composition parameter-alignment behavior changed")
    apply_equations = {
        "isl_basic_map_apply_domain": "BasicMap<D, R> x BasicMap<D, X> -> BasicMap<X, R>",
        "isl_basic_map_apply_range": "BasicMap<D, R> x BasicMap<R, X> -> BasicMap<D, X>",
        "isl_map_apply_domain": "Map<D, R> x Map<D, X> -> Map<X, R>",
        "isl_map_apply_range": "Map<D, R> x Map<R, X> -> Map<D, X>",
        "isl_union_map_apply_domain": "UnionMap<D, R> x UnionMap<D, X> -> UnionMap<X, R>",
        "isl_union_map_apply_range": "UnionMap<D, R> x UnionMap<R, X> -> UnionMap<D, X>",
    }
    for symbol, equation in apply_equations.items():
        if DECISIONS[symbol]["tuple_equation"] != equation:
            errors.append(f"{symbol}: relational application direction changed")
    for symbol, target_type, item, signature, equation in PREIMAGE_SPECS:
        decision = DECISIONS[symbol]
        if decision["target_signature"] != signature or decision["tuple_equation"] != equation:
            errors.append(f"{symbol}: preimage tuple equation/signature changed")
        if "wrapped_domain" in symbol and "Pair<" not in signature:
            errors.append(f"{symbol}: wrapped-domain preimage lost nested Pair structure")
    for symbol, target_type, item, signature, equation in PULLBACK_SPECS:
        decision = DECISIONS[symbol]
        if decision["target_signature"] != signature or decision["tuple_equation"] != equation:
            errors.append(f"{symbol}: pullback tuple equation/signature changed")
    aff_pullback = DECISIONS["isl_aff_pullback_aff"]
    if aff_pullback["target_type"] != "Aff<Anonymous>" or "function: Aff<X>" not in aff_pullback["target_signature"]:
        errors.append("isl_aff_pullback_aff: scalar pullback requires an anonymous unary receiver domain")
    for symbol in (
        "isl_multi_union_pw_aff_apply_aff",
        "isl_multi_union_pw_aff_apply_multi_aff",
        "isl_multi_union_pw_aff_apply_pw_aff",
        "isl_multi_union_pw_aff_apply_pw_multi_aff",
    ):
        decision = DECISIONS[symbol]
        if "<D" not in decision["target_signature"].split("->", 1)[1]:
            errors.append(f"{symbol}: applying on MUPA results must preserve heterogeneous domain D")
    for symbol in CORE_DOMAIN_RESHAPE_SYMBOLS:
        decision = DECISIONS[symbol]
        signature = decision["target_signature"]
        if symbol.endswith(("domain_reverse", "range_reverse")):
            if "Pair<" not in decision["target_type"] + signature + decision["tuple_equation"]:
                errors.append(f"{symbol}: tuple reversal lost nested Pair structure")
            if "Weakened" in signature or decision["weakening"] != "none":
                errors.append(f"{symbol}: exact Pair reversal must not weaken tuple facts")
            expected_phase = "2" if decision["component"] == "core-representations" else "3"
            if decision["phase"] != expected_phase:
                errors.append(f"{symbol}: structural tuple reversal has the wrong phase")
        else:
            if decision["target_item"] != "project_domain_on_params" or "Anonymous" not in signature:
                errors.append(f"{symbol}: parameter-domain projection must produce an Anonymous domain")
            if decision["component"] != "feasibility-normalization" or decision["phase"] != "4":
                errors.append(f"{symbol}: domain projection must remain in the phase-4 solver kernel")
            if "cancellation/quota unwind" not in decision["fallibility"] + decision["error_type"]:
                errors.append(f"{symbol}: domain projection lost active Context cancellation semantics")
            if "Weakened" in signature or "replaced" not in decision["weakening"]:
                errors.append(f"{symbol}: domain projection must replace D with Anonymous, not weaken it")
    for symbol in CORE_BINDING_SYMBOLS:
        decision = DECISIONS[symbol]
        if decision["component"] != "presburger-completion" or decision["phase"] != "5":
            errors.append(f"{symbol}: binding must remain in phase 5")
        if decision["receiver"] != "self" or "Result<" in decision["target_signature"]:
            errors.append(f"{symbol}: binding must be a consuming contract-panic operation")
        if decision["weakening"] != "none" or "Weakened" in decision["target_signature"]:
            errors.append(f"{symbol}: exact binding must not weaken tuple descriptors")
        if decision["parameter_alignment"] != "none; identity-based binding uses the receiver parameter order":
            errors.append(f"{symbol}: binding parameter-order contract changed")
        if "cancellation/quota unwind" not in decision["fallibility"] + decision["error_type"]:
            errors.append(f"{symbol}: binding lost active Context cancellation semantics")
    binding_equations = {
        "isl_aff_bind_id": "Aff<D> x Id -> BasicSet<D>",
        "isl_pw_aff_bind_id": "PwAff<D> x Id -> Set<D>",
        "isl_union_pw_aff_bind_id": "UnionPwAff<D> x Id -> UnionSet<D>",
        "isl_multi_aff_bind": "MultiAff<D, R> x MultiId<R> -> BasicSet<D>",
        "isl_multi_pw_aff_bind": "MultiPwAff<D, R> x MultiId<R> -> Set<D>",
        "isl_multi_union_pw_aff_bind": "MultiUnionPwAff<D, R> x MultiId<R> -> UnionSet<D>",
        "isl_map_bind_domain": "Map<D, R> x MultiId<D> -> Set<R>",
        "isl_map_bind_range": "Map<D, R> x MultiId<R> -> Set<D>",
        "isl_set_bind": "Set<S> x MultiId<S> -> Set<Anonymous>",
        "isl_union_map_bind_range": "UnionMap<D, R> x MultiId<R> -> UnionSet<D>",
        "isl_multi_aff_bind_domain": "MultiAff<D, R> x MultiId<D> -> MultiAff<Anonymous, R>",
        "isl_multi_pw_aff_bind_domain": "MultiPwAff<D, R> x MultiId<D> -> MultiPwAff<Anonymous, R>",
        "isl_pw_aff_bind_domain": "PwAff<D> x MultiId<D> -> PwAff<Anonymous>",
        "isl_pw_multi_aff_bind_domain": "PwMultiAff<D, R> x MultiId<D> -> PwMultiAff<Anonymous, R>",
        "isl_multi_aff_bind_domain_wrapped_domain": "MultiAff<Pair<A, B>, R> x MultiId<A> -> MultiAff<B, R>",
        "isl_multi_pw_aff_bind_domain_wrapped_domain": "MultiPwAff<Pair<A, B>, R> x MultiId<A> -> MultiPwAff<B, R>",
        "isl_pw_aff_bind_domain_wrapped_domain": "PwAff<Pair<A, B>> x MultiId<A> -> PwAff<B>",
        "isl_pw_multi_aff_bind_domain_wrapped_domain": "PwMultiAff<Pair<A, B>, R> x MultiId<A> -> PwMultiAff<B, R>",
        "isl_multi_aff_insert_domain": "MultiAff<Anonymous, R> x SetSpace<D> -> MultiAff<D, R>",
        "isl_multi_pw_aff_insert_domain": "MultiPwAff<Anonymous, R> x SetSpace<D> -> MultiPwAff<D, R>",
        "isl_pw_aff_insert_domain": "PwAff<Anonymous> x SetSpace<D> -> PwAff<D>",
        "isl_pw_multi_aff_insert_domain": "PwMultiAff<Anonymous, R> x SetSpace<D> -> PwMultiAff<D, R>",
        "isl_set_insert_domain": "Set<R> x SetSpace<D> -> Map<D, R>",
        "isl_aff_unbind_params_insert_domain": "Aff<Anonymous> x MultiId<D> -> Aff<D>",
        "isl_multi_aff_unbind_params_insert_domain": "MultiAff<Anonymous, R> x MultiId<D> -> MultiAff<D, R>",
        "isl_multi_pw_aff_unbind_params_insert_domain": "MultiPwAff<Anonymous, R> x MultiId<D> -> MultiPwAff<D, R>",
        "isl_set_unbind_params": "Set<Anonymous> x MultiId<D> -> Set<D>",
        "isl_set_unbind_params_insert_domain": "Set<R> x MultiId<D> -> Map<D, R>",
    }
    if set(binding_equations) != set(CORE_BINDING_SYMBOLS):
        errors.append("core binding equation coverage differs from the reviewed symbol group")
    for symbol, equation in binding_equations.items():
        if DECISIONS[symbol]["tuple_equation"] != equation:
            errors.append(f"{symbol}: binding tuple equation changed")
    for symbol in (
        "isl_aff_bind_id",
        "isl_pw_aff_bind_id",
        "isl_union_pw_aff_bind_id",
    ):
        if "impl IntoIdArg<'a>" not in DECISIONS[symbol]["target_signature"]:
            errors.append(f"{symbol}: scalar parameter binding must use IntoIdArg")
    for symbol in CORE_BINDING_SYMBOLS:
        decision = DECISIONS[symbol]
        if "insert_domain" in symbol and "unbind_params" not in symbol:
            if "SetSpace<D>" not in decision["target_signature"]:
                errors.append(f"{symbol}: domain insertion needs a typed SetSpace witness")
        elif "_bind_id" not in symbol and "MultiId<" not in decision["target_signature"]:
            errors.append(f"{symbol}: tuple binding/unbinding needs a typed MultiId witness")
        if "wrapped_domain" in symbol and "Pair<A, B>" not in decision["target_type"]:
            errors.append(f"{symbol}: wrapped-domain binding lost Pair structure")
    affine_basic_locus_symbols = {
        "isl_aff_eq_basic_set",
        "isl_aff_ge_basic_set",
        "isl_aff_gt_basic_set",
        "isl_aff_le_basic_set",
        "isl_aff_lt_basic_set",
        "isl_aff_neg_basic_set",
        "isl_aff_zero_basic_set",
    }
    for symbol in affine_basic_locus_symbols:
        if DECISIONS[symbol]["status"] != "EXCLUDED":
            errors.append(f"{symbol}: redundant internal BasicSet locus must be excluded")
    for symbol in CORE_AFFINE_LOCI_SYMBOLS:
        decision = DECISIONS[symbol]
        if decision["status"] != "SUPPORTED":
            continue
        expected_component = (
            "core-representations"
            if decision["target_type"].startswith("Aff<")
            else "composite-lattice"
        )
        expected_phase = "2" if expected_component == "core-representations" else "3"
        if decision["component"] != expected_component or decision["phase"] != expected_phase:
            errors.append(f"{symbol}: affine locus/evaluation has the wrong owning layer")
        if decision["receiver"] != "self" or decision["weakening"] != "none":
            errors.append(f"{symbol}: affine locus/evaluation must consume self without weakening")
    for suffix in ("eq", "ge", "gt", "le", "lt", "ne"):
        aff_symbol = f"isl_aff_{suffix}_set"
        aff_decision = DECISIONS[aff_symbol]
        if aff_decision["target_signature"] != f"pub fn {suffix}_set(self, other: Aff<D>) -> Set<D>":
            errors.append(f"{aff_symbol}: affine comparison locus signature changed")
        if aff_decision["parameter_alignment"] != "none; equal domain local spaces required":
            errors.append(f"{aff_symbol}: Aff comparison must not align parameters")
        pw_symbol = f"isl_pw_aff_{suffix}_set"
        pw_decision = DECISIONS[pw_symbol]
        if pw_decision["target_signature"] != f"pub fn {suffix}_set(self, other: PwAff<D>) -> Set<D>":
            errors.append(f"{pw_symbol}: piecewise comparison locus signature changed")
        if pw_decision["parameter_alignment"] != "implicit named-parameter alignment":
            errors.append(f"{pw_symbol}: semantic piecewise comparison must align named parameters")
    for suffix in ("eq", "ge", "gt", "le", "lt"):
        symbol = f"isl_pw_aff_{suffix}_map"
        decision = DECISIONS[symbol]
        expected_signature = f"pub fn {suffix}_map<E: TupleSpec>(self, other: PwAff<E>) -> Map<D, E>"
        if decision["target_signature"] != expected_signature:
            errors.append(f"{symbol}: cross-domain comparison must preserve independent D and E")
        if decision["tuple_equation"] != "PwAff<D> x PwAff<E> -> Map<D, E>":
            errors.append(f"{symbol}: cross-domain comparison tuple equation changed")
    for suffix in ("pos_set", "nonneg_set", "zero_set", "non_zero_set"):
        symbol = f"isl_pw_aff_{suffix}"
        decision = DECISIONS[symbol]
        if decision["fallibility"] != "infallible" or decision["parameter_alignment"] != "none":
            errors.append(f"{symbol}: unary zero locus must be infallible and unaligned")
    for symbol, signature in {
        "isl_aff_eval": "pub fn eval(self, point: Point<D>) -> Val",
        "isl_pw_aff_eval": "pub fn eval(self, point: Point<D>) -> Val",
        "isl_pw_aff_domain": "pub fn domain(self) -> Set<D>",
    }.items():
        if DECISIONS[symbol]["target_signature"] != signature:
            errors.append(f"{symbol}: affine evaluation/domain signature changed")
    if DECISIONS["isl_pw_aff_domain"]["fallibility"] != "infallible":
        errors.append("isl_pw_aff_domain: domain extraction must remain infallible")
    for symbol in CORE_VALUE_CONSTRUCTOR_SYMBOLS:
        decision = DECISIONS[symbol]
        if decision["status"] != "SUPPORTED":
            continue
        if decision["receiver"] != "associated" or decision["weakening"] != "none":
            errors.append(f"{symbol}: value constructor must be associated and exact")
        expected_component = (
            "core-representations"
            if decision["target_type"].startswith("Aff<")
            else "composite-lattice"
        )
        expected_phase = "2" if expected_component == "core-representations" else "3"
        if decision["component"] != expected_component or decision["phase"] != expected_phase:
            errors.append(f"{symbol}: value constructor has the wrong owning layer")
    for symbol in (
        "isl_aff_zero_on_domain",
        "isl_aff_nan_on_domain",
        "isl_aff_val_on_domain",
        "isl_aff_var_on_domain",
        "isl_pw_aff_zero_on_domain",
        "isl_pw_aff_nan_on_domain",
        "isl_pw_aff_var_on_domain",
    ):
        signature = DECISIONS[symbol]["target_signature"]
        if "LocalSpace" not in signature or "Dyn>" not in signature:
            errors.append(f"{symbol}: dynamic LocalSpace constructor must return Dyn")
    for symbol in (
        "isl_aff_zero_on_domain_space",
        "isl_aff_nan_on_domain_space",
        "isl_aff_val_on_domain_space",
        "isl_aff_param_on_domain_space_id",
        "isl_pw_aff_nan_on_domain_space",
    ):
        signature = DECISIONS[symbol]["target_signature"]
        if "SetSpace<D>" not in signature or "<D>" not in signature.split("->", 1)[1]:
            errors.append(f"{symbol}: checked SetSpace constructor must preserve D")
    for symbol in (
        "isl_aff_val_on_domain",
        "isl_aff_val_on_domain_space",
        "isl_pw_aff_val_on_domain",
    ):
        if "impl IntoVal" not in DECISIONS[symbol]["target_signature"]:
            errors.append(f"{symbol}: scalar constructor must collapse through IntoVal")
    for symbol in (
        "isl_aff_param_on_domain_space_id",
        "isl_pw_aff_param_on_domain_id",
    ):
        if "impl IntoIdArg<'a>" not in DECISIONS[symbol]["target_signature"]:
            errors.append(f"{symbol}: parameter constructor must use context-aware IntoIdArg")
    for stem in ("multi_aff", "multi_pw_aff", "pw_multi_aff"):
        symbol = f"isl_{stem}_zero"
        if "MapSpace<D, R>" not in DECISIONS[symbol]["target_signature"]:
            errors.append(f"{symbol}: multi zero requires an exact typed map-space witness")
    mupa_zero = DECISIONS["isl_multi_union_pw_aff_zero"]
    if mupa_zero["target_signature"] != (
        "pub fn zero(space: SetSpace<Anonymous>) -> MultiUnionPwAff<Dyn, Anonymous>"
    ):
        errors.append("isl_multi_union_pw_aff_zero: heterogeneous zero must remain 0D with dynamic domain")
    for symbol in SPACE_CONSTRUCTOR_ALIASES:
        if DECISIONS[symbol]["status"] != "EXCLUDED":
            errors.append(f"{symbol}: Space-prefixed constructor alias must be excluded")
    scalar_aliases = {
        "isl_basic_map_fix_si",
        "isl_basic_set_fix_si",
        "isl_map_fix_si",
        "isl_map_fix_input_si",
        "isl_set_fix_si",
        "isl_set_fix_dim_si",
        "isl_map_lower_bound_si",
        "isl_map_upper_bound_si",
        "isl_set_lower_bound_si",
        "isl_set_upper_bound_si",
    }
    for symbol in scalar_aliases:
        if DECISIONS[symbol]["status"] != "EXCLUDED":
            errors.append(f"{symbol}: redundant scalar/selector alias must be excluded")
    for symbol in CORE_SCALAR_CONSTRAINT_SYMBOLS:
        decision = DECISIONS[symbol]
        if decision["status"] != "SUPPORTED" or decision["oracle_id"] != "core.scalar_constraint":
            continue
        if decision["receiver"] != "self" or decision["weakening"] != "none":
            errors.append(f"{symbol}: scalar constraint transform must consume self without weakening")
        if "Result<" in decision["target_signature"]:
            errors.append(f"{symbol}: scalar constraint applicability is a contract, not Result")
    fix_specs = {
        "isl_basic_map_fix_val": ("BasicMapDim", "BasicMap<D, R>"),
        "isl_basic_set_fix_val": ("BasicSetDim", "BasicSet<S>"),
        "isl_map_fix_val": ("MapDim", "Map<D, R>"),
        "isl_set_fix_val": ("SetDim", "Set<S>"),
        "isl_pw_multi_aff_fix_si": ("SetDim", "PwMultiAff<D, R>"),
    }
    for symbol, (selector, return_type) in fix_specs.items():
        signature = DECISIONS[symbol]["target_signature"]
        if selector not in signature or "impl IntoVal" not in signature or f"-> {return_type}" not in signature:
            errors.append(f"{symbol}: fix must use {selector}, IntoVal, and preserve its tuple type")
    if "MapDim" in DECISIONS["isl_pw_multi_aff_fix_si"]["target_signature"]:
        errors.append("isl_pw_multi_aff_fix_si: piecewise function result coordinates cannot be fixed")
    for stem, selector in (
        ("basic_map", "BasicMapDim"),
        ("map", "MapDim"),
        ("set", "SetDim"),
    ):
        symbol = f"isl_{stem}_equate"
        signature = DECISIONS[symbol]["target_signature"]
        if signature.count(selector) != 2 or DECISIONS[symbol]["weakening"] != "none":
            errors.append(f"{symbol}: equate must select two coordinates without weakening")
    for stem, selector, owner_suffix in (
        ("basic_map", "BasicMapDim", "si"),
        ("basic_set", "BasicSetDim", "val"),
        ("map", "MapDim", "val"),
        ("set", "SetDim", "val"),
    ):
        for item in ("lower_bound", "upper_bound"):
            symbol = f"isl_{stem}_{item}_{owner_suffix}"
            signature = DECISIONS[symbol]["target_signature"]
            if selector not in signature or "impl IntoVal" not in signature:
                errors.append(f"{symbol}: scalar bound must use {selector} plus IntoVal")
    for symbol in (
        "isl_map_lower_bound_multi_pw_aff",
        "isl_map_upper_bound_multi_pw_aff",
        "isl_set_lower_bound_multi_pw_aff",
        "isl_set_upper_bound_multi_pw_aff",
    ):
        decision = DECISIONS[symbol]
        if decision["component"] != "feasibility-normalization" or decision["phase"] != "4":
            errors.append(f"{symbol}: symbolic bound intersection must remain in phase 4")
        if "cancellation/quota unwind" not in decision["fallibility"] + decision["error_type"]:
            errors.append(f"{symbol}: symbolic bound lost active Context cancellation semantics")
        if decision["parameter_alignment"] != "implicit named-parameter alignment":
            errors.append(f"{symbol}: symbolic bound must align named parameters")
    for symbol in (
        "isl_set_lower_bound_multi_pw_aff",
        "isl_set_upper_bound_multi_pw_aff",
    ):
        if "MultiPwAff<Anonymous, S>" not in DECISIONS[symbol]["target_signature"]:
            errors.append(f"{symbol}: set symbolic bound must be parameter-only with result S")
    for symbol in (
        "isl_set_lower_bound_multi_val",
        "isl_set_upper_bound_multi_val",
    ):
        decision = DECISIONS[symbol]
        if "MultiVal<S>" not in decision["target_signature"] or decision["parameter_alignment"] != "none":
            errors.append(f"{symbol}: constant vector bound must match S without alignment")
    for symbol in (
        "isl_basic_map_plain_get_val_if_fixed",
        "isl_map_plain_get_val_if_fixed",
        "isl_set_plain_get_val_if_fixed",
    ):
        decision = DECISIONS[symbol]
        if "-> Option<Val>" not in decision["target_signature"] or decision["receiver"] != "&self":
            errors.append(f"{symbol}: unknown plain fixed value must be borrowed Option<Val>")
    multi_fixed = DECISIONS["isl_set_get_plain_multi_val_if_fixed"]
    if "-> MultiVal<S>" not in multi_fixed["target_signature"] or "Option" in multi_fixed["target_signature"]:
        errors.append("isl_set_get_plain_multi_val_if_fixed: per-coordinate NaNs require MultiVal<S>, not Option")
    residue = DECISIONS["isl_set_dim_residue_class_val"]
    if "-> (Val, Val)" not in residue["target_signature"] or "modulus" not in residue["tuple_equation"]:
        errors.append("isl_set_dim_residue_class_val: two out-values must become (modulus, residue)")
    for symbol in (
        "isl_aff_mod_val",
        "isl_pw_aff_mod_val",
        "isl_union_pw_aff_mod_val",
        "isl_multi_aff_mod_multi_val",
        "isl_multi_pw_aff_mod_multi_val",
        "isl_multi_union_pw_aff_mod_multi_val",
    ):
        decision = DECISIONS[symbol]
        if decision["target_item"] != "mod_floor" or "non-positive/non-integer" not in decision["fallibility"]:
            errors.append(f"{symbol}: floored modulus must stay named and require a positive integer")
        if "Rem" in decision["target_signature"] or "%" in decision["target_signature"]:
            errors.append(f"{symbol}: floored modulus must not claim Rust remainder semantics")
    floor_div = DECISIONS["isl_map_floordiv_val"]
    if "impl IntoVal" not in floor_div["target_signature"] or "-> Map<D, R>" not in floor_div["target_signature"]:
        errors.append("isl_map_floordiv_val: floor division must collapse the scalar and preserve endpoints")
    basic_map_union = DECISIONS["isl_basic_map_union"]
    if "-> Map<D, R>" not in basic_map_union["target_signature"] or "BitOr" in basic_map_union["target_signature"]:
        errors.append("isl_basic_map_union: nonconvex result must widen to named Map union without BitOr")
    basic_set_union = DECISIONS["isl_basic_set_union"]
    if "-> Set<S>" not in basic_set_union["target_signature"] or "BitOr" not in basic_set_union["target_signature"]:
        errors.append("isl_basic_set_union: nonconvex result must widen to Set through named/BitOr union")
    for symbol in (
        "isl_map_union",
        "isl_set_union",
        "isl_union_map_union",
        "isl_union_set_union",
    ):
        decision = DECISIONS[symbol]
        if "BitOr" not in decision["target_signature"] or decision["parameter_alignment"] != "implicit named-parameter alignment":
            errors.append(f"{symbol}: semantic union must retain BitOr plus named alignment")
        if decision["weakening"] != "none" or decision["receiver"] != "self":
            errors.append(f"{symbol}: union must consume self and preserve tuple descriptors")
    for symbol in ("isl_map_union_disjoint", "isl_set_union_disjoint"):
        decision = DECISIONS[symbol]
        if decision["target_item"] != "union_disjoint" or "BitOr" in decision["target_signature"]:
            errors.append(f"{symbol}: disjoint fast path must remain named and distinct from BitOr")
    insert_specs = {
        "isl_union_map_add_map": "pub fn insert_map(self, map: Map<D, R>) -> UnionMap<D, R>",
        "isl_union_set_add_set": "pub fn insert_set(self, set: Set<S>) -> UnionSet<S>",
    }
    for symbol, signature in insert_specs.items():
        if DECISIONS[symbol]["target_signature"] != signature:
            errors.append(f"{symbol}: inserted member must carry the union's declared tuple descriptors")
    for stem in (
        "multi_pw_aff",
        "multi_union_pw_aff",
        "pw_aff",
        "pw_multi_aff",
        "union_pw_aff",
        "union_pw_multi_aff",
    ):
        symbol = f"isl_{stem}_union_add"
        decision = DECISIONS[symbol]
        if decision["target_item"] != "union_add" or decision["component"] != "composite-lattice" or decision["phase"] != "3":
            errors.append(f"{symbol}: union-add value semantics must remain in phase 3")
        if decision["parameter_alignment"] != "implicit named-parameter alignment":
            errors.append(f"{symbol}: union-add must align named parameters")
    extraction_specs = {
        "isl_union_map_extract_map": ("MapSpace<X, Y>", "Map<X, Y>"),
        "isl_union_set_extract_set": ("SetSpace<X>", "Set<X>"),
        "isl_union_pw_aff_extract_pw_aff": ("SetSpace<X>", "PwAff<X>"),
        "isl_union_pw_multi_aff_extract_pw_multi_aff": ("MapSpace<X, Y>", "PwMultiAff<X, Y>"),
        "isl_multi_union_pw_aff_extract_multi_pw_aff": ("SetSpace<X>", "MultiPwAff<X, R>"),
    }
    for symbol, (witness, result) in extraction_specs.items():
        decision = DECISIONS[symbol]
        signature = decision["target_signature"]
        if witness not in signature or f"-> {result}" not in signature:
            errors.append(f"{symbol}: extraction must return the exact witness-typed member")
        if decision["receiver"] != "&self" or "Option<" in signature:
            errors.append(f"{symbol}: extraction borrows and returns an empty exact member on absence")
        if "ignores parameters" not in decision["parameter_alignment"]:
            errors.append(f"{symbol}: extraction key must ignore parameters and adopt receiver order")
    for symbol in ("isl_union_map_contains", "isl_union_set_contains"):
        decision = DECISIONS[symbol]
        if decision["receiver"] != "&self" or "Space<" not in decision["target_signature"]:
            errors.append(f"{symbol}: contains-space must borrow a checked typed witness")
    for symbol in (
        "isl_basic_set_params",
        "isl_map_params",
        "isl_set_params",
        "isl_union_map_params",
        "isl_union_set_params",
    ):
        decision = DECISIONS[symbol]
        if decision["target_item"] != "parameter_domain" or "Anonymous" not in decision["target_signature"]:
            errors.append(f"{symbol}: parameter projection must be named parameter_domain and return Anonymous")
        if decision["component"] != "feasibility-normalization" or decision["phase"] != "4":
            errors.append(f"{symbol}: parameter-domain projection must remain in phase 4")
        if "cancellation/quota unwind" not in decision["fallibility"] + decision["error_type"]:
            errors.append(f"{symbol}: parameter-domain projection lost cancellation semantics")
    for symbol in ("isl_union_map_get_space", "isl_union_set_get_space"):
        if DECISIONS[symbol]["target_item"] != "params" or DECISIONS[symbol]["receiver"] != "&self":
            errors.append(f"{symbol}: borrowed parameter-space accessor must remain params(&self)")
    upa_domain = DECISIONS["isl_union_pw_aff_domain"]
    if upa_domain["target_signature"] != "pub fn domain(self) -> UnionSet<D>" or upa_domain["fallibility"] != "infallible":
        errors.append("isl_union_pw_aff_domain: union domain extraction must preserve D and remain infallible")
    for symbol in CORE_DOMAIN_VALUE_CONSTRUCTOR_SYMBOLS:
        decision = DECISIONS[symbol]
        if decision["status"] != "SUPPORTED":
            continue
        if decision["receiver"] != "associated" or decision["component"] != "composite-lattice" or decision["phase"] != "3":
            errors.append(f"{symbol}: domain/value constructor must be an associated phase-3 operation")
        if decision["weakening"] != "none" or "Result<" in decision["target_signature"]:
            errors.append(f"{symbol}: domain/value constructor must preserve exact descriptors under contract panics")
    for symbol in (
        "isl_multi_aff_multi_val_on_domain_space",
        "isl_pw_multi_aff_multi_val_on_domain",
        "isl_union_pw_multi_aff_multi_val_on_domain",
        "isl_multi_union_pw_aff_multi_val_on_domain",
    ):
        signature = DECISIONS[symbol]["target_signature"]
        if "MultiVal<R>" not in signature or "<D, R>" not in signature.split("->", 1)[1]:
            errors.append(f"{symbol}: constant vector constructor must preserve D and R")
    for symbol in (
        "isl_union_pw_aff_aff_on_domain",
        "isl_union_pw_aff_pw_aff_on_domain",
        "isl_multi_union_pw_aff_multi_aff_on_domain",
        "isl_multi_union_pw_aff_pw_multi_aff_on_domain",
    ):
        if "Anonymous" not in DECISIONS[symbol]["target_signature"].split("->", 1)[0]:
            errors.append(f"{symbol}: replicated expression must be parameter-only")
    if "impl IntoIdArg<'a>" not in DECISIONS["isl_union_pw_aff_param_on_domain_id"]["target_signature"]:
        errors.append("isl_union_pw_aff_param_on_domain_id: parameter construction needs IntoIdArg")
    if "impl IntoVal" not in DECISIONS["isl_union_pw_aff_val_on_domain"]["target_signature"]:
        errors.append("isl_union_pw_aff_val_on_domain: scalar construction needs IntoVal")
    for symbol in (
        "isl_multi_aff_multi_val_on_space",
        "isl_set_pw_multi_aff_on_domain_multi_val",
        "isl_set_param_pw_aff_on_domain_id",
        "isl_set_pw_aff_on_domain_val",
    ):
        if DECISIONS[symbol]["status"] != "EXCLUDED":
            errors.append(f"{symbol}: alternative constructor alias must be excluded")
    identity_function = DECISIONS["isl_union_set_identity_union_pw_multi_aff"]
    if "UnionSet<S> -> UnionPwMultiAff<S, S>" != identity_function["tuple_equation"]:
        errors.append("isl_union_set_identity_union_pw_multi_aff: identity must preserve S on both sides")
    domain_map_function = DECISIONS["isl_union_map_domain_map_union_pw_multi_aff"]
    if "UnionPwMultiAff<Pair<D, R>, D>" not in domain_map_function["target_signature"]:
        errors.append("isl_union_map_domain_map_union_pw_multi_aff: functional projection lost Pair<D, R> -> D")
    for symbol in FLAT_PRODUCT_OWNERS:
        if DECISIONS[symbol]["status"] != "EXCLUDED":
            errors.append(f"{symbol}: flat product must not bypass Pair-preserving tuple algebra")
    for symbol in (
        "isl_map_domain_is_wrapping",
        "isl_map_range_is_wrapping",
        "isl_multi_aff_range_is_wrapping",
        "isl_multi_pw_aff_range_is_wrapping",
        "isl_multi_union_pw_aff_range_is_wrapping",
    ):
        decision = DECISIONS[symbol]
        if decision["receiver"] != "&self" or decision["target_signature"].split("->", 1)[1].strip() != "bool":
            errors.append(f"{symbol}: wrapping inspection must be a borrowed bool predicate")
        if decision["weakening"] != "none" or decision["parameter_alignment"] != "none":
            errors.append(f"{symbol}: wrapping inspection must not transform tuple facts")
    relation_filter_specs = {
        "basic_map": ("BasicMapDim", "BasicMap<D, R>"),
        "basic_set": ("BasicSetDim", "BasicSet<S>"),
        "map": ("MapDim", "Map<D, R>"),
        "set": ("SetDim", "Set<S>"),
    }
    for stem, (selector, result) in relation_filter_specs.items():
        for qualifier in ("involving", "not_involving"):
            symbol = f"isl_{stem}_drop_constraints_{qualifier}_dims"
            decision = DECISIONS[symbol]
            signature = decision["target_signature"]
            if selector not in signature or "RangeBounds<usize>" not in signature or f"-> {result}" not in signature:
                errors.append(f"{symbol}: constraint filtering must use {selector}/RangeBounds and preserve the type")
            if decision["receiver"] != "self" or decision["weakening"] != "none":
                errors.append(f"{symbol}: dropping constraints must consume self without changing tuple layout")
            if decision["component"] != "core-representations" or decision["phase"] != "2":
                errors.append(f"{symbol}: direct constraint filtering must remain in phase 2")
    for stem, order in (("basic_map", "MapMatrixOrder"), ("basic_set", "SetMatrixOrder")):
        for kind in ("equalities", "inequalities"):
            symbol = f"isl_{stem}_{kind}_matrix"
            signature = DECISIONS[symbol]["target_signature"]
            if order not in signature or "low_level::IntMat" not in signature or "isl_dim_type" in signature:
                errors.append(f"{symbol}: constraint matrix requires IntMat plus validated {order}")
    dim_signs = DECISIONS["isl_basic_set_dims_get_sign"]
    if "BasicSetDim" not in dim_signs["target_signature"] or "Vec<Ordering>" not in dim_signs["target_signature"]:
        errors.append("isl_basic_set_dims_get_sign: C sign buffer must become Vec<Ordering>")
    if dim_signs["receiver"] != "&self" or "RangeBounds<usize>" not in dim_signs["target_signature"]:
        errors.append("isl_basic_set_dims_get_sign: sign scan must borrow and validate a coordinate range")
    for stem in ("basic_map", "basic_set", "map", "set"):
        symbol = f"isl_{stem}_neg"
        decision = DECISIONS[symbol]
        if decision["target_item"] != "neg" or "impl Neg" in decision["target_signature"]:
            errors.append(f"{symbol}: coordinate negation must remain named and not implement Neg")
        if decision["component"] != "core-representations" or decision["phase"] != "2":
            errors.append(f"{symbol}: direct coordinate negation must remain in phase 2")
    for symbol in ("isl_map_complement", "isl_set_complement"):
        decision = DECISIONS[symbol]
        if decision["component"] != "feasibility-normalization" or decision["phase"] != "4":
            errors.append(f"{symbol}: complement must remain in the phase-4 normalization kernel")
        if "cancellation/quota unwind" not in decision["fallibility"] + decision["error_type"]:
            errors.append(f"{symbol}: complement lost active Context cancellation semantics")
    for stem in ("basic_map", "map", "set"):
        symbol = f"isl_{stem}_sum"
        decision = DECISIONS[symbol]
        if decision["target_item"] != "sum" or decision["weakening"] != "none":
            errors.append(f"{symbol}: Minkowski sum must remain named and preserve tuple descriptors")
        if decision["component"] != "feasibility-normalization" or decision["phase"] != "4":
            errors.append(f"{symbol}: Minkowski sum must remain in phase 4")
    delta_specs = {
        "isl_basic_map_deltas": "BasicMap<S, S> -> BasicSet<S>",
        "isl_basic_map_deltas_map": "BasicMap<S, S> -> BasicMap<Pair<S, S>, S>",
        "isl_map_deltas": "Map<S, S> -> Set<S>",
        "isl_map_deltas_map": "Map<S, S> -> Map<Pair<S, S>, S>",
        "isl_union_map_deltas": "UnionMap<D, R> -> UnionSet<D> for members with equal endpoint spaces",
        "isl_union_map_deltas_map": "UnionMap<D, R> -> UnionMap<Pair<D, R>, D> for members with equal endpoint spaces",
    }
    for symbol, equation in delta_specs.items():
        decision = DECISIONS[symbol]
        if decision["tuple_equation"] != equation:
            errors.append(f"{symbol}: delta tuple equation changed")
        if decision["component"] != "feasibility-normalization" or decision["phase"] != "4":
            errors.append(f"{symbol}: delta projection must remain in phase 4")
    if DECISIONS["isl_set_translation"]["target_signature"] != "pub fn translation(self) -> Map<S, S>":
        errors.append("isl_set_translation: translation must invert deltas as Set<S> -> Map<S, S>")
    wrapped_reverse = DECISIONS["isl_set_wrapped_reverse"]
    if wrapped_reverse["tuple_equation"] != "Pair<A, B> -> Pair<B, A>" or "Weakened" in wrapped_reverse["target_signature"]:
        errors.append("isl_set_wrapped_reverse: wrapped reversal must swap Pair factors exactly")
    flatten_map = DECISIONS["isl_set_flatten_map"]
    if "-> Map<S, Anonymous>" not in flatten_map["target_signature"] or "flattened" not in flatten_map["weakening"]:
        errors.append("isl_set_flatten_map: explicit flatten relation must map S to Anonymous")
    indicator = DECISIONS["isl_set_indicator_function"]
    if indicator["target_signature"] != "pub fn indicator_function(self) -> PwAff<S>":
        errors.append("isl_set_indicator_function: indicator must preserve the set domain S")
    select = DECISIONS["isl_pw_aff_cond"]
    if select["target_signature"] != "pub fn select(self, if_true: PwAff<D>, if_false: PwAff<D>) -> PwAff<D>":
        errors.append("isl_pw_aff_cond: conditional selection must use three PwAff<D> operands")
    if select["parameter_alignment"] != "implicit named-parameter alignment":
        errors.append("isl_pw_aff_cond: conditional selection must align named parameters")
    pw_params = DECISIONS["isl_pw_aff_params"]
    if pw_params["target_item"] != "parameter_domain" or "-> Set<Anonymous>" not in pw_params["target_signature"]:
        errors.append("isl_pw_aff_params: consuming projection must be parameter_domain -> Set<Anonymous>")
    if pw_params["component"] != "feasibility-normalization" or "cancellation/quota unwind" not in pw_params["fallibility"]:
        errors.append("isl_pw_aff_params: parameter-domain projection must retain phase-4 cancellation")
    for symbol in ("isl_union_map_universe", "isl_union_set_universe"):
        decision = DECISIONS[symbol]
        if decision["fallibility"] != "infallible" or decision["component"] != "composite-lattice":
            errors.append(f"{symbol}: memberwise universe must remain an infallible phase-3 transform")
    for symbol in ("isl_union_pw_aff_zero_union_set", "isl_multi_union_pw_aff_zero_union_set"):
        if "-> UnionSet<D>" not in DECISIONS[symbol]["target_signature"]:
            errors.append(f"{symbol}: zero locus must preserve union domain D")
    reset_space = DECISIONS["isl_set_reset_space"]
    if reset_space["target_type"] != "Set<Dyn>" or "SetSpace<S>" not in reset_space["target_signature"] or "-> Set<S>" not in reset_space["target_signature"]:
        errors.append("isl_set_reset_space: relabeling requires explicit Dyn erasure plus checked SetSpace<S>")
    split_dims = DECISIONS["isl_set_split_dims"]
    if "SetDim" not in split_dims["target_signature"] or "RangeBounds<usize>" not in split_dims["target_signature"]:
        errors.append("isl_set_split_dims: orthant splitting needs SetDim plus RangeBounds")
    remove_if = DECISIONS["isl_union_map_remove_map_if"]
    if "remove_maps_if" not in remove_if["target_signature"] or "try_remove_maps_if<E>" not in remove_if["target_signature"]:
        errors.append("isl_union_map_remove_map_if: safe filter needs infallible and user-error variants")
    if "immediately" not in remove_if["callback_behavior"] or "E" not in remove_if["user_error_behavior"]:
        errors.append("isl_union_map_remove_map_if: callback lifetime/error cleanup contract is incomplete")
    for symbol in (
        "isl_basic_map_equal",
        "isl_basic_map_less_at",
        "isl_basic_map_more_at",
    ):
        decision = DECISIONS[symbol]
        if decision["receiver"] != "associated" or "MapSpace<D, R>" not in decision["target_signature"]:
            errors.append(f"{symbol}: prefix constructor must consume a checked MapSpace<D, R>")
        if "-> BasicMap<D, R>" not in decision["target_signature"] or decision["component"] != "core-representations":
            errors.append(f"{symbol}: prefix constructor must preserve D/R in phase 2")
    for stem, selector in (("basic_map", "BasicMapDim"), ("map", "MapDim")):
        suffixes = ("order_ge", "order_gt") if stem == "basic_map" else ("oppose", "order_ge", "order_gt", "order_le", "order_lt")
        for suffix in suffixes:
            symbol = f"isl_{stem}_{suffix}"
            decision = DECISIONS[symbol]
            if decision["receiver"] != "self" or decision["target_signature"].count(selector) != 2:
                errors.append(f"{symbol}: coordinate order must consume self and use two {selector} coordinates")
            if decision["component"] != "core-representations" or decision["weakening"] != "none":
                errors.append(f"{symbol}: direct coordinate constraint must preserve tuples in phase 2")
    for order in ("lt", "le", "gt", "ge"):
        static = DECISIONS[f"isl_map_lex_{order}"]
        if static["target_signature"] != f"pub fn lex_{order}(space: SetSpace<S>) -> Map<S, S>":
            errors.append(f"isl_map_lex_{order}: full lex order must be SetSpace<S> -> Map<S, S>")
        first = DECISIONS[f"isl_map_lex_{order}_first"]
        if "MapSpace<D, R>" not in first["target_signature"] or "-> Map<D, R>" not in first["target_signature"]:
            errors.append(f"isl_map_lex_{order}_first: prefix order must preserve checked D/R")
        ma = DECISIONS[f"isl_multi_aff_lex_{order}_set"]
        if ma["target_signature"] != f"pub fn lex_{order}_set(self, other: MultiAff<D, R>) -> Set<D>":
            errors.append(f"isl_multi_aff_lex_{order}_set: affine comparison must preserve the common D/R equation")
        set_order = DECISIONS[f"isl_set_lex_{order}_set"]
        if set_order["target_signature"] != f"pub fn lex_{order}_set(self, other: Set<S>) -> Map<S, S>":
            errors.append(f"isl_set_lex_{order}_set: set comparison must produce Map<S, S>")
        if set_order["component"] != "feasibility-normalization" or set_order["phase"] != "4":
            errors.append(f"isl_set_lex_{order}_set: restricted set order must stay in phase 4")
        map_order = DECISIONS[f"isl_map_lex_{order}_map"]
        if "other: Map<E, R>" not in map_order["target_signature"] or "-> Map<D, E>" not in map_order["target_signature"]:
            errors.append(f"isl_map_lex_{order}_map: relation comparison lost shared R or independent D/E")
        union_order = DECISIONS[f"isl_union_map_lex_{order}_union_map"]
        if "other: UnionMap<E, R>" not in union_order["target_signature"] or "-> UnionMap<D, E>" not in union_order["target_signature"]:
            errors.append(f"isl_union_map_lex_{order}_union_map: union comparison lost shared R or independent D/E")
        for symbol in (f"isl_map_lex_{order}_map", f"isl_union_map_lex_{order}_union_map"):
            decision = DECISIONS[symbol]
            if decision["component"] != "presburger-completion" or decision["phase"] != "5":
                errors.append(f"{symbol}: compositional relation builder must remain in phase 5")
        union_set = DECISIONS[f"isl_union_set_lex_{order}_union_set"]
        if "-> UnionMap<S, S>" not in union_set["target_signature"] or "matching concrete set spaces" not in union_set["tuple_equation"]:
            errors.append(f"isl_union_set_lex_{order}_union_set: memberwise set order equation is incomplete")
    for item in ("eq", "lex_lt", "lex_le", "lex_gt", "lex_ge"):
        mpa = DECISIONS[f"isl_multi_pw_aff_{item}_map"]
        if "other: MultiPwAff<E, R>" not in mpa["target_signature"] or "-> Map<D, E>" not in mpa["target_signature"]:
            errors.append(f"isl_multi_pw_aff_{item}_map: comparison must share R and preserve independent domains")
        map_at = DECISIONS[f"isl_map_{item}_at_multi_pw_aff"]
        if map_at["target_type"] != "Map<S, S>" or "MultiPwAff<S, V>" not in map_at["target_signature"]:
            errors.append(f"isl_map_{item}_at_multi_pw_aff: one value function requires a homogeneous Map<S, S>")
        if map_at["component"] != "feasibility-normalization" or "-> Map<S, S>" not in map_at["target_signature"]:
            errors.append(f"isl_map_{item}_at_multi_pw_aff: map filtering must preserve S in phase 4")
        union_at = DECISIONS[f"isl_union_map_{item}_at_multi_union_pw_aff"]
        if "MultiUnionPwAff<Dyn, V>" not in union_at["target_signature"] or "-> UnionMap<D, R>" not in union_at["target_signature"]:
            errors.append(f"isl_union_map_{item}_at_multi_union_pw_aff: heterogeneous endpoint coverage requires explicit Dyn while preserving D/R")
        if "explicit Dyn domain erasure" not in union_at["parameter_alignment"]:
            errors.append(f"isl_union_map_{item}_at_multi_union_pw_aff: union endpoint erasure contract is missing")
    for symbol in CORE_ORDER_RELATION_SYMBOLS:
        decision = DECISIONS[symbol]
        if decision["status"] != "SUPPORTED" or decision["weakening"] != "none":
            errors.append(f"{symbol}: order relation must be supported without weakening")
        if "Result<" in decision["target_signature"]:
            errors.append(f"{symbol}: order relation contract failures must not become recoverable Results")
    for symbol in (
        "isl_basic_set_positive_orthant",
        "isl_basic_set_compare_at",
        "isl_set_follows_at",
    ):
        if DECISIONS[symbol]["status"] != "EXCLUDED":
            errors.append(f"{symbol}: duplicate/internal ordering helper must remain excluded")
    image_bounded = DECISIONS["isl_basic_map_image_is_bounded"]
    if image_bounded["target_signature"] != "pub fn image_is_bounded(&self) -> bool" or image_bounded["component"] != "feasibility-normalization":
        errors.append("isl_basic_map_image_is_bounded: fiber-boundedness must be a borrowed phase-4 predicate")
    dim_bounded = DECISIONS["isl_set_dim_is_bounded"]
    if "SetDim" not in dim_bounded["target_signature"] or dim_bounded["component"] != "core-representations":
        errors.append("isl_set_dim_is_bounded: stored-bound query must use SetDim in phase 2")
    hull_symbols = [
        symbol
        for symbol in CORE_SOLVER_COMPLETION_SYMBOLS
        if "hull" in symbol and "fixed_box" not in symbol
    ]
    if len(hull_symbols) != 23:
        errors.append(f"solver completion: expected 23 hull operations, found {len(hull_symbols)}")
    for symbol in hull_symbols:
        decision = DECISIONS[symbol]
        if decision["component"] != "feasibility-normalization" or decision["phase"] != "4":
            errors.append(f"{symbol}: hull must remain in the atomic phase-4 kernel")
        if decision["receiver"] != "self" or decision["weakening"] != "none":
            errors.append(f"{symbol}: hull must consume self and preserve tuple descriptors")
        if symbol.startswith(("isl_map_", "isl_set_")) and not symbol.startswith(("isl_union_",)):
            if "-> Basic" not in decision["target_signature"]:
                errors.append(f"{symbol}: homogeneous semantic hull must return one Basic relation")
    sample_signatures = {
        "isl_basic_map_sample": "-> BasicMap<D, R>",
        "isl_basic_set_sample": "-> BasicSet<S>",
        "isl_map_sample": "-> BasicMap<D, R>",
        "isl_set_sample": "-> BasicSet<S>",
        "isl_basic_set_sample_point": "-> Option<Point<S>>",
        "isl_set_sample_point": "-> Option<Point<S>>",
        "isl_union_map_sample": "-> Option<BasicMap<D, R>>",
        "isl_union_set_sample": "-> Option<BasicSet<S>>",
        "isl_union_set_sample_point": "-> Option<Point<S>>",
    }
    for symbol, result in sample_signatures.items():
        decision = DECISIONS[symbol]
        if result not in decision["target_signature"]:
            errors.append(f"{symbol}: sample result must contain {result}")
        if decision["component"] != "feasibility-normalization" or decision["receiver"] != "self":
            errors.append(f"{symbol}: eager sampling must consume self in phase 4")
    for symbol in ("isl_set_foreach_point", "isl_union_set_foreach_point"):
        decision = DECISIONS[symbol]
        signature = decision["target_signature"]
        if "CancelScope<'s>" not in signature or "PointIter<'a, 's, S>" not in signature:
            errors.append(f"{symbol}: lazy point scan must be lifetime-bound to CancelScope")
        if "try_for_each_point<E>" not in signature or "Result<(), E>" not in signature:
            errors.append(f"{symbol}: point scan must retain a fallible immediate helper")
        if "cannot outlive" not in decision["callback_behavior"] or "returns E" not in decision["user_error_behavior"]:
            errors.append(f"{symbol}: scan lifetime/user-error cleanup contract is incomplete")
    count = DECISIONS["isl_set_count_val"]
    if count["target_signature"] != "pub fn count(&self) -> Val" or "unbounded" not in count["fallibility"]:
        errors.append("isl_set_count_val: exact count must borrow, return Val, and require bounded input")
    for symbol in (
        "isl_pw_aff_min",
        "isl_pw_aff_max",
        "isl_pw_aff_union_min",
        "isl_pw_aff_union_max",
        "isl_multi_pw_aff_min",
        "isl_multi_pw_aff_max",
        "isl_pw_multi_aff_union_lexmin",
        "isl_pw_multi_aff_union_lexmax",
    ):
        decision = DECISIONS[symbol]
        if decision["component"] != "feasibility-normalization" or decision["parameter_alignment"] != "implicit named-parameter alignment":
            errors.append(f"{symbol}: affine extrema must align in phase 4")
    for order in ("min", "max"):
        for stem in ("basic_map", "basic_set", "map", "set", "union_map", "union_set"):
            symbol = f"isl_{stem}_lex{order}"
            decision = DECISIONS[symbol]
            if decision["component"] != "presburger-completion" or decision["phase"] != "5":
                errors.append(f"{symbol}: lexicographic optimization must remain in phase 5")
            if "Result<" in decision["target_signature"] or "unbounded lexicographic optimum" not in decision["fallibility"]:
                errors.append(f"{symbol}: finite-optimum precondition must be a contract, not Result")
        for stem, result in (("map", "PwMultiAff<D, R>"), ("set", "PwMultiAff<Anonymous, S>")):
            symbol = f"isl_{stem}_lex{order}_pw_multi_aff"
            if f"-> {result}" not in DECISIONS[symbol]["target_signature"]:
                errors.append(f"{symbol}: function-form optimum lost its exact domain/result descriptors")
        for stem, domain, result, empty in (
            ("basic_map", "BasicSet<D>", "Map<D, R>", "Set<D>"),
            ("map", "Set<D>", "Map<D, R>", "Set<D>"),
            ("basic_set", "BasicSet<Anonymous>", "Set<S>", "Set<Anonymous>"),
            ("set", "Set<Anonymous>", "Set<S>", "Set<Anonymous>"),
        ):
            symbol = f"isl_{stem}_partial_lex{order}"
            signature = DECISIONS[symbol]["target_signature"]
            if f"domain: {domain}" not in signature or f"-> ({result}, {empty})" not in signature:
                errors.append(f"{symbol}: partial lexopt must return typed optimum and no-image domain")
        for stem, domain, result, empty in (
            ("basic_map", "BasicSet<D>", "PwMultiAff<D, R>", "Set<D>"),
            ("basic_set", "BasicSet<Anonymous>", "PwMultiAff<Anonymous, S>", "Set<Anonymous>"),
        ):
            symbol = f"isl_{stem}_partial_lex{order}_pw_multi_aff"
            signature = DECISIONS[symbol]["target_signature"]
            if f"domain: {domain}" not in signature or f"-> ({result}, {empty})" not in signature:
                errors.append(f"{symbol}: function-form partial lexopt equation is incomplete")
        for stem, result in (("map", "MultiPwAff<D, R>"), ("set", "MultiPwAff<Anonymous, S>")):
            symbol = f"isl_{stem}_{order}_multi_pw_aff"
            if f"-> {result}" not in DECISIONS[symbol]["target_signature"]:
                errors.append(f"{symbol}: componentwise extrema lost source/result descriptors")
        for stem, result in (("map", "PwAff<D>"), ("set", "PwAff<Anonymous>")):
            symbol = f"isl_{stem}_dim_{order}"
            if f"-> {result}" not in DECISIONS[symbol]["target_signature"]:
                errors.append(f"{symbol}: scalar parametric extrema lost their source descriptor")
    if DECISIONS["isl_basic_map_lexmin_pw_multi_aff"]["target_signature"] != "pub fn lexmin_pw_multi_aff(self) -> PwMultiAff<D, R>":
        errors.append("isl_basic_map_lexmin_pw_multi_aff: basic map optimum function must preserve D/R")
    fixed_box_specs = {
        "isl_map_get_range_lattice_tile": "-> FixedBox<D, R>",
        "isl_set_get_lattice_tile": "-> FixedBox<Anonymous, S>",
        "isl_map_get_range_simple_fixed_box_hull": "-> Option<FixedBox<D, R>>",
        "isl_set_get_simple_fixed_box_hull": "-> Option<FixedBox<Anonymous, S>>",
    }
    for symbol, result in fixed_box_specs.items():
        decision = DECISIONS[symbol]
        if result not in decision["target_signature"]:
            errors.append(f"{symbol}: fixed-box validity/domain equation must contain {result}")
        if decision["receiver"] != "&self" or decision["component"] != "presburger-completion":
            errors.append(f"{symbol}: fixed-box analysis must be a borrowed phase-5 query")
    if "-> StrideInfo<D>" not in DECISIONS["isl_map_get_range_stride_info"]["target_signature"]:
        errors.append("isl_map_get_range_stride_info: offset domain must be D")
    if "-> StrideInfo<S>" not in DECISIONS["isl_set_get_stride_info"]["target_signature"]:
        errors.append("isl_set_get_stride_info: offset domain must be S")
    closure_specs = {
        "isl_map_fixed_power_val": "-> Map<S, S>",
        "isl_union_map_fixed_power_val": "-> UnionMap<S, S>",
        "isl_map_power": "-> (Map<Anonymous, Pair<S, S>>, bool)",
        "isl_union_map_power": "-> (UnionMap<Anonymous, Pair<S, S>>, bool)",
        "isl_map_transitive_closure": "-> (Map<S, S>, bool)",
        "isl_union_map_transitive_closure": "-> (UnionMap<S, S>, bool)",
        "isl_map_reaching_path_lengths": "-> (Map<S, Anonymous>, bool)",
    }
    for symbol, result in closure_specs.items():
        decision = DECISIONS[symbol]
        if result not in decision["target_signature"] or "<S, S>" not in decision["target_type"]:
            errors.append(f"{symbol}: closure/power homogeneous equation must contain {result}")
        if decision["component"] != "presburger-completion" or "cancellation/quota unwind" not in decision["fallibility"]:
            errors.append(f"{symbol}: closure/power must retain phase-5 cancellation")
    completion_counts = Counter(
        (decision["status"], decision["component"])
        for symbol in CORE_SOLVER_COMPLETION_SYMBOLS
        for decision in (DECISIONS[symbol],)
    )
    expected_completion_counts = Counter({
        ("SUPPORTED", "presburger-completion"): 54,
        ("SUPPORTED", "feasibility-normalization"): 41,
        ("SUPPORTED", "core-representations"): 1,
        ("EXCLUDED", ""): 3,
    })
    if completion_counts != expected_completion_counts:
        errors.append(
            f"solver completion: phase/status matrix differs: expected {expected_completion_counts}, found {completion_counts}"
        )
    for symbol in CORE_SOLVER_COMPLETION_SYMBOLS:
        decision = DECISIONS[symbol]
        if decision["status"] == "SUPPORTED" and decision["weakening"] != "none":
            errors.append(f"{symbol}: solver completion must preserve/rearrange exact descriptors without weakening")
    for symbol in (
        "isl_multi_aff_range_splice",
        "isl_multi_aff_splice",
        "isl_multi_pw_aff_range_splice",
        "isl_multi_pw_aff_splice",
        "isl_multi_union_pw_aff_range_splice",
    ):
        if DECISIONS[symbol]["status"] != "EXCLUDED":
            errors.append(f"{symbol}: raw flat positional splice must remain excluded")
    lift_specs = {
        "isl_basic_set_lift": "BasicSet<S::Weakened>",
        "isl_set_lift": "Set<S::Weakened>",
        "isl_union_set_lift": "UnionSet<S::Weakened>",
        "isl_multi_aff_lift": "(MultiAff<D::Weakened, R>, LocalSpace)",
    }
    for symbol, result in lift_specs.items():
        decision = DECISIONS[symbol]
        if f"-> {result}" not in decision["target_signature"]:
            errors.append(f"{symbol}: lift must weaken exactly the runtime-grown domain/set descriptor")
        if decision["component"] != "feasibility-normalization" or decision["phase"] != "4":
            errors.append(f"{symbol}: lift must remain in phase 4")
        if "runtime-dependent" not in decision["weakening"] or "cancellation/quota unwind" not in decision["fallibility"]:
            errors.append(f"{symbol}: lift weakening/cancellation contract is incomplete")
    for stem, result in (
        ("basic_set", "BasicSet<Dyn>"),
        ("set", "BasicSet<Dyn>"),
        ("union_set", "UnionSet<Dyn>"),
    ):
        for item in ("coefficients", "solutions"):
            symbol = f"isl_{stem}_{item}"
            decision = DECISIONS[symbol]
            if f"-> {result}" not in decision["target_signature"] or "Dyn" not in decision["weakening"]:
                errors.append(f"{symbol}: coefficient-space dual must return derived Dyn layout")
            if decision["component"] != "presburger-completion" or decision["phase"] != "5":
                errors.append(f"{symbol}: Farkas dual must remain in phase 5")
            if "cancellation/quota unwind" not in decision["fallibility"] + decision["error_type"]:
                errors.append(f"{symbol}: Farkas dual lost active Context cancellation semantics")
    reduced_basis = DECISIONS["isl_basic_set_reduced_basis"]
    if reduced_basis["receiver"] != "&self" or "low_level::IntMat" not in reduced_basis["target_signature"]:
        errors.append("isl_basic_set_reduced_basis: reduced basis must be a borrowed IntMat solver query")
    if reduced_basis["component"] != "presburger-completion" or reduced_basis["phase"] != "5":
        errors.append("isl_basic_set_reduced_basis: lattice reduction must remain in phase 5")
    if "-> Map<D, R>" not in DECISIONS["isl_basic_map_compute_divs"]["target_signature"]:
        errors.append("isl_basic_map_compute_divs: resolving divisions may split into Map parts")
    if "-> Set<S>" not in DECISIONS["isl_basic_set_compute_divs"]["target_signature"]:
        errors.append("isl_basic_set_compute_divs: resolving divisions may split into Set parts")
    for symbol, decision in DECISIONS.items():
        if decision["oracle_id"] != "presburger.ilp":
            continue
        if "Result<" in decision["target_signature"]:
            errors.append(f"{symbol}: NaN/infinity ILP answers are values, not Result errors")
        if "NaN/infinity" not in decision["error_type"]:
            errors.append(f"{symbol}: ILP value-domain error contract is incomplete")

    for row in core_rows:
        if row["c_symbol"] in DECISIONS:
            continue
        if row["status"] != "UNCLASSIFIED":
            errors.append(
                f"{row['c_symbol']}: classified outside review_core_api.py's reviewed families"
            )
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
        writer = csv.DictWriter(
            output,
            fieldnames=columns,
            delimiter="\t",
            lineterminator="\n",
        )
        writer.writeheader()
        writer.writerows(rows)
    destination.replace(API_PATH)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--write",
        action="store_true",
        help="write reviewed core decisions before verifying them",
    )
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
    remaining = 1932 - len(DECISIONS)
    verb = "wrote" if args.write else "verified"
    print(
        f"{verb} {len(DECISIONS)} API-core decisions "
        f"(SUPPORTED={counts['SUPPORTED']}, EXCLUDED={counts['EXCLUDED']}, "
        f"remaining={remaining})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
