#!/usr/bin/env python3
"""Populate and review the Gate-A API-runtime decisions in api.tsv."""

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
LANE = "API-runtime"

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
    ownership: str | None = None,
    tuple_equation: str = "not applicable",
    weakening: str = "none",
    fallibility: str = "infallible",
    error_type: str = "Never",
    parameter_alignment: str = "not applicable",
    callback_behavior: str = "none",
    user_error_behavior: str = "not applicable",
    feature: str = "default",
    component: str,
    phase: str,
    oracle_id: str,
    rationale: str,
) -> dict[str, str]:
    if ownership is None:
        if receiver == "self":
            ownership = "consumes self; returned handle is owned"
        elif receiver == "&self":
            ownership = "borrows self; returned handles are owned unless the signature borrows"
        elif receiver == "associated(&Context)":
            ownership = "borrows Context; returned handle is owned"
        elif receiver == "trait impl":
            ownership = "trait-defined borrowing/ownership"
        else:
            ownership = "ownership is explicit in the Rust signature"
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
REPLACEMENT_OVERRIDES = {
    "isl_id_read_from_str": "",
    "isl_val_read_from_str": "rust.parse.trait",
}


def add(symbol: str, decision: dict[str, str]) -> None:
    if symbol in DECISIONS:
        raise RuntimeError(f"duplicate runtime decision for {symbol}")
    DECISIONS[symbol] = decision


def ctx(
    symbol: str,
    item: str,
    signature: str,
    *,
    receiver: str = "&self",
    ownership: str | None = None,
    fallibility: str = "infallible",
    error_type: str = "Never",
    callback_behavior: str = "none",
    user_error_behavior: str = "not applicable",
    rationale: str,
) -> None:
    add(
        symbol,
        supported(
            "Context",
            item,
            signature,
            receiver=receiver,
            ownership=ownership,
            fallibility=fallibility,
            error_type=error_type,
            callback_behavior=callback_behavior,
            user_error_behavior=user_error_behavior,
            component="runtime-scalars",
            phase="0",
            oracle_id="runtime.context",
            rationale=rationale,
        ),
    )


ctx(
    "isl_ctx_alloc",
    "new",
    "pub fn new() -> Context",
    receiver="associated",
    ownership="returns a new owned Context handle",
    rationale="The final safe constructor replaces raw context allocation.",
)
ctx(
    "isl_ctx_abort",
    "abort",
    "pub fn abort(&self)",
    ownership="borrows the Context and mutates its retained abort flag through interior mutability",
    rationale="Sets the persistent Context abort flag exactly like isl_ctx_abort; token-based cancellation remains a separate Rust-only convenience.",
)
ctx(
    "isl_ctx_aborted",
    "is_aborted",
    "pub fn is_aborted(&self) -> bool",
    ownership="borrows the Context",
    rationale="Reads the persistent Context abort flag exactly like isl_ctx_aborted.",
)
ctx(
    "isl_ctx_set_max_operations",
    "set_max_operations",
    "pub fn set_max_operations(&self, max_operations: u64)",
    ownership="borrows the Context; this provisional exact target remains absent pending explicit API disposition",
    fallibility="not callable",
    error_type="not applicable",
    rationale="This is only the syntactic target for an exact port. C mutates a persistent allocation/pivot counter; the former lexical Rust checkpoint budget counted different events and is private. No method is callable until exact implementation or explicit exclusion approval.",
)
for symbol, reason in {
    "isl_bool_not": "Rust bool negation replaces the C tri-state helper.",
    "isl_bool_ok": "Rust bool values replace the C tri-state construction helper.",
    "isl_stat_non_error_bool": "Focused Result boundaries replace conversion between C sentinels.",
    "isl_stat_non_null": "Safe Rust handles cannot be null.",
    "isl_calloc_or_die": "Allocation is private Rust container/backend plumbing, never public raw memory API.",
    "isl_malloc_or_die": "Allocation is private Rust container/backend plumbing, never public raw memory API.",
    "isl_realloc_or_die": "Allocation is private Rust container/backend plumbing, never public raw memory API.",
    "isl_ctx_alloc_with_options": "The isl_arg/raw-options constructor is replaced by Context::new plus typed accessors.",
    "isl_ctx_deref": "Clone and Drop replace manual context reference counting.",
    "isl_ctx_free": "Clone and Drop replace manual context reference counting.",
    "isl_ctx_get_max_operations": "This getter is explicitly excluded and absent from the public API; no operation-limit substitute is exposed.",
    "isl_ctx_ref": "Clone and Drop replace manual context reference counting.",
    "isl_ctx_last_error": "The mutable context error slot is deliberately not ported; focused errors cross API boundaries.",
    "isl_ctx_last_error_file": "The mutable context error slot is deliberately not ported; focused errors cross API boundaries.",
    "isl_ctx_last_error_line": "The mutable context error slot is deliberately not ported; focused errors cross API boundaries.",
    "isl_ctx_last_error_msg": "The mutable context error slot is deliberately not ported; focused errors cross API boundaries.",
    "isl_ctx_reset_error": "The mutable context error slot is deliberately not ported; focused errors cross API boundaries.",
    "isl_ctx_set_error": "The mutable context error slot is deliberately not ported; focused errors cross API boundaries.",
    "isl_handle_error": "Internal Rust panics and focused errors replace the public C error dispatcher.",
    "isl_ctx_options": "Opaque typed Context option accessors replace the raw options struct.",
    "isl_ctx_parse_options": "isl_arg command-line parsing is deliberately replaced by Rust CLI tooling.",
    "isl_ctx_peek_options": "Opaque typed Context option accessors replace raw isl_args lookup.",
    "isl_ctx_reset_operations": "No operation-limit API is callable pending exact implementation or explicit disposition.",
    "isl_ctx_resume": "CancelToken cancellation is intentionally sticky; lexical scopes replace resume.",
    "isl_map_align_divs": "Deprecated C entry point is explicitly excluded by API design section 2.19.",
    "isl_set_align_divs": "Deprecated C entry point is explicitly excluded by API design section 2.19.",
    "isl_space_drop_inputs": "Deprecated C entry point is explicitly excluded by API design section 2.19.",
    "isl_space_drop_outputs": "Deprecated C entry point is explicitly excluded by API design section 2.19.",
    "isl_space_extend": "Deprecated C entry point is explicitly excluded by API design section 2.19.",
    "isl_space_match": "Deprecated C entry point is explicitly excluded by API design section 2.19.",
}.items():
    add(symbol, excluded(reason))


def space(
    symbol: str,
    item: str,
    signature: str,
    *,
    receiver: str,
    ownership: str | None = None,
    tuple_equation: str = "dynamic Space shape",
    weakening: str = "none",
    fallibility: str = "infallible",
    error_type: str = "Never",
    parameter_alignment: str = "not applicable",
    rationale: str,
    target_type: str = "Space",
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
            component="space-coefficients",
            phase="1",
            oracle_id="space.dynamic",
            rationale=rationale,
        ),
    )


space(
    "isl_space_unit",
    "unit",
    "pub fn unit(ctx: &Context) -> Space",
    receiver="associated(&Context)",
    rationale="Construct the canonical zero-dimensional unit space.",
)
space(
    "isl_space_alloc",
    "MapSpace::anonymous",
    "pub fn anonymous(ctx: &Context, n_params: usize, n_domain: usize, n_range: usize) -> MapSpace<Dyn, Dyn>",
    receiver="associated(&Context)",
    tuple_equation="counts -> MapSpace<Dyn, Dyn>",
    rationale="Safe typed map-space construction replaces raw n_in/n_out allocation.",
    target_type="MapSpace<D = Dyn, R = Dyn>",
)
space(
    "isl_space_set_alloc",
    "SetSpace::anonymous",
    "pub fn anonymous(ctx: &Context, n_params: usize, n_set: usize) -> SetSpace<Dyn>",
    receiver="associated(&Context)",
    tuple_equation="counts -> SetSpace<Dyn>",
    rationale="Safe typed set-space construction keeps set/map distinction explicit.",
    target_type="SetSpace<S = Dyn>",
)
space(
    "isl_space_params_alloc",
    "parameter_space",
    "pub fn parameter_space(ctx: &Context, n_params: usize) -> Space",
    receiver="associated(&Context)",
    rationale="Construct an explicit parameter space without guessing a tuple kind.",
)

for symbol, item, signature in (
    ("isl_space_add_dims", "add_dims", "pub fn add_dims(self, dim: SpaceDim, n: usize) -> Space"),
    ("isl_space_insert_dims", "insert_dims", "pub fn insert_dims(self, dim: SpaceDim, pos: usize, n: usize) -> Space"),
    ("isl_space_drop_dims", "drop_dims", "pub fn drop_dims(self, dim: SpaceDim, range: impl RangeBounds<usize>) -> Space"),
    ("isl_space_move_dims", "move_dims", "pub fn move_dims(self, dst: (SpaceDim, usize), src: (SpaceDim, usize), n: usize) -> Space"),
):
    space(
        symbol,
        item,
        signature,
        receiver="self",
        fallibility="contract panic",
        error_type="panic(contract)",
        rationale="Dynamic Space uses its deliberate SpaceDim exception; range and applicability checks are contracts.",
    )

space(
    "isl_space_drop_all_params",
    "project_out_all_params",
    "pub fn project_out_all_params(self) -> Space",
    receiver="self",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="The all-parameters compatibility entry point gets an explicit name; range-based projection is owned by the general dimension operation.",
)
space(
    "isl_space_add_param_id",
    "add_param",
    "pub fn add_param<'a>(self, id: impl IntoIdArg<'a>) -> Space",
    receiver="self",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="Name-or-Id conversion resolves in the receiver Context and checks supplied Id identity.",
)
space(
    "isl_space_add_named_tuple_id_ui",
    "add_named_tuple",
    "pub fn add_named_tuple<'a>(self, id: impl IntoIdArg<'a>, arity: usize) -> Space",
    receiver="self",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="Dynamic builder operation retains the C semantics with context-aware tuple identity.",
)
space(
    "isl_space_add_unnamed_tuple_ui",
    "add_unnamed_tuple",
    "pub fn add_unnamed_tuple(self, arity: usize) -> Space",
    receiver="self",
    rationale="Dynamic builder operation retains anonymous tuple construction.",
)
space(
    "isl_space_align_params",
    "align_params",
    "pub fn align_params(self, model: &Space) -> Space",
    receiver="self",
    fallibility="contract panic",
    error_type="panic(contract)",
    parameter_alignment="explicit alignment to model parameter order; all parameters must be named",
    rationale="Expose explicit alignment while ordinary binary algebra invokes the same private algorithm implicitly.",
)

for symbol, item in (
    ("isl_space_can_curry", "can_curry"),
    ("isl_space_can_range_curry", "can_range_curry"),
    ("isl_space_can_uncurry", "can_uncurry"),
    ("isl_space_can_zip", "can_zip"),
    ("isl_space_domain_is_wrapping", "domain_is_wrapping"),
    ("isl_space_range_is_wrapping", "range_is_wrapping"),
    ("isl_space_is_product", "is_product"),
    ("isl_space_is_wrapping", "is_wrapping"),
):
    space(
        symbol,
        item,
        f"pub fn {item}(&self) -> bool",
        receiver="&self",
        rationale="Named runtime reflection supports safe applicability checks on dynamic spaces.",
    )

for symbol, item, signature, equation in (
    ("isl_space_curry", "curry", "impl<A, B, C> MapSpace<Pair<A, B>, C> { pub fn curry(self) -> MapSpace<A, Pair<B, C>>; }", "MapSpace<Pair<A, B>, C> -> MapSpace<A, Pair<B, C>>"),
    ("isl_space_range_curry", "range_curry", "impl<A, B, C, D> MapSpace<A, Pair<Pair<B, C>, D>> { pub fn range_curry(self) -> MapSpace<A, Pair<B, Pair<C, D>>>; }", "MapSpace<A, Pair<Pair<B, C>, D>> -> MapSpace<A, Pair<B, Pair<C, D>>>"),
    ("isl_space_uncurry", "uncurry", "impl<A, B, C> MapSpace<A, Pair<B, C>> { pub fn uncurry(self) -> MapSpace<Pair<A, B>, C>; }", "MapSpace<A, Pair<B, C>> -> MapSpace<Pair<A, B>, C>"),
    ("isl_space_zip", "zip", "impl<A, B, C, D> MapSpace<Pair<A, B>, Pair<C, D>> { pub fn zip(self) -> MapSpace<Pair<A, C>, Pair<B, D>>; }", "MapSpace<Pair<A, B>, Pair<C, D>> -> MapSpace<Pair<A, C>, Pair<B, D>>"),
):
    space(
        symbol,
        item,
        signature,
        receiver="self",
        tuple_equation=equation,
        fallibility="contract panic",
        error_type="panic(contract)",
        rationale="Preserve the exact C tuple rearrangement; can_* exposes applicability without broad try_ twins.",
    )

space(
    "isl_space_dim",
    "dim; total_dim",
    "pub fn dim(&self, dim: SpaceDim) -> usize; pub fn total_dim(&self) -> usize",
    receiver="&self",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="Object-specific selectors replace isl_dim_type; isl_dim_all becomes total_dim rather than a selectable kind.",
)
space(
    "isl_space_get_ctx",
    "ctx",
    "pub fn ctx(&self) -> &Context",
    receiver="&self",
    rationale="Borrow the retained Context.",
)
for symbol, item, signature in (
    ("isl_space_find_dim_by_id", "find_dim_by_id", "pub fn find_dim_by_id(&self, dim: SpaceDim, id: &Id) -> Option<usize>"),
    ("isl_space_find_dim_by_name", "find_dim_by_name", "pub fn find_dim_by_name(&self, dim: SpaceDim, name: &str) -> Option<usize>"),
):
    space(
        symbol,
        item,
        signature,
        receiver="&self",
        fallibility="contract panic",
        error_type="panic(contract)",
        rationale="C -1 absence becomes Option while invalid selector/context input remains a contract violation.",
    )
for symbol, item, signature in (
    ("isl_space_get_dim_id", "dim_id", "pub fn dim_id(&self, dim: SpaceDim, pos: usize) -> Option<Id>"),
    ("isl_space_get_dim_name", "dim_name", "pub fn dim_name(&self, dim: SpaceDim, pos: usize) -> Option<&str>"),
    ("isl_space_get_tuple_id", "tuple_id", "pub fn tuple_id(&self, tuple: SpaceTuple) -> Option<Id>"),
    ("isl_space_get_tuple_name", "tuple_name", "pub fn tuple_name(&self, tuple: SpaceTuple) -> Option<&str>"),
    ("isl_space_get_domain_tuple_id", "domain_tuple_id", "pub fn domain_tuple_id(&self) -> Option<Id>"),
    ("isl_space_get_range_tuple_id", "range_tuple_id", "pub fn range_tuple_id(&self) -> Option<Id>"),
):
    space(
        symbol,
        item,
        signature,
        receiver="&self",
        fallibility="contract panic",
        error_type="panic(contract)",
        rationale="Semantic absence becomes Option; selector and position applicability remain contracts.",
    )

for symbol, item, signature in (
    ("isl_space_has_dim_id", "has_dim_id", "pub fn has_dim_id(&self, dim: SpaceDim, pos: usize) -> bool"),
    ("isl_space_has_dim_name", "has_dim_name", "pub fn has_dim_name(&self, dim: SpaceDim, pos: usize) -> bool"),
    ("isl_space_has_tuple_id", "has_tuple_id", "pub fn has_tuple_id(&self, tuple: SpaceTuple) -> bool"),
    ("isl_space_has_tuple_name", "has_tuple_name", "pub fn has_tuple_name(&self, tuple: SpaceTuple) -> bool"),
    ("isl_space_has_domain_tuple_id", "has_domain_tuple_id", "pub fn has_domain_tuple_id(&self) -> bool"),
    ("isl_space_has_range_tuple_id", "has_range_tuple_id", "pub fn has_range_tuple_id(&self) -> bool"),
):
    space(
        symbol,
        item,
        signature,
        receiver="&self",
        fallibility="contract panic",
        error_type="panic(contract)",
        rationale="Keep explicit presence reflection with typed tuple/dimension selectors.",
    )

space(
    "isl_space_is_params",
    "is_params",
    "pub fn is_params(&self) -> bool",
    receiver="&self",
    rationale="Dynamic Space retains kind reflection.",
)
space(
    "isl_space_is_set",
    "is_set; try_into_set; TupleSpec vocabulary; SetSpace refinements",
    "pub struct Dyn; pub struct Role<R>; pub struct Fixed<R, const N: usize>; pub struct Exact<S>; pub struct Pair<A, B>; pub struct Anonymous; pub trait TupleSpec: private::Sealed { type Weakened: TupleSpec; } pub trait TupleSchema: 'static { type Role: 'static; fn matches(space: &Space, tuple: SpaceTuple) -> bool; } pub fn is_set(&self) -> bool; pub fn try_into_set(self) -> Result<SetSpace<Dyn>, Space>; impl<S: TupleSpec> SetSpace<S> { pub fn erase(self) -> SetSpace<Dyn>; } impl<S: TupleSchema> SetSpace<Exact<S>> { pub fn widen_roles(self) -> SetSpace<Role<S::Role>>; } impl<R> SetSpace<Role<R>> { pub fn try_fix_arity<const N: usize>(self) -> Result<SetSpace<Fixed<R, N>>, TupleMismatch>; } impl SetSpace<Dyn> { pub fn try_exact<S: TupleSchema>(self) -> Result<SetSpace<Exact<S>>, TupleMismatch>; pub fn assume_role<R>(self) -> SetSpace<Role<R>>; }",
    receiver="&self / consuming refinements",
    fallibility="kind/refinement Result",
    error_type="original Space on kind mismatch / TupleMismatch",
    rationale="Freeze explicit kind conversion that returns the original on mismatch and the final erase/widen/check/assert refinement vocabulary; no implicit Dyn wildcard exists.",
    target_type="Space / SetSpace<S>",
)
space(
    "isl_space_is_map",
    "is_map; try_into_map; MapSpace refinements",
    "pub fn is_map(&self) -> bool; pub fn try_into_map(self) -> Result<MapSpace<Dyn, Dyn>, Space>; impl<D: TupleSpec, R: TupleSpec> MapSpace<D, R> { pub fn erase(self) -> MapSpace<Dyn, Dyn>; } impl<DS: TupleSchema, RS: TupleSchema> MapSpace<Exact<DS>, Exact<RS>> { pub fn widen_roles(self) -> MapSpace<Role<DS::Role>, Role<RS::Role>>; } impl<DR, RR> MapSpace<Role<DR>, Role<RR>> { pub fn try_fix_arities<const ND: usize, const NR: usize>(self) -> Result<MapSpace<Fixed<DR, ND>, Fixed<RR, NR>>, TupleMismatch>; } impl MapSpace<Dyn, Dyn> { pub fn try_exact<DS: TupleSchema, RS: TupleSchema>(self) -> Result<MapSpace<Exact<DS>, Exact<RS>>, TupleMismatch>; pub fn assume_roles<D, R>(self) -> MapSpace<Role<D>, Role<R>>; }",
    receiver="&self / consuming refinements",
    fallibility="kind/refinement Result",
    error_type="original Space on kind mismatch / TupleMismatch",
    rationale="Freeze explicit map-kind conversion that returns the original on mismatch and final two-endpoint refinement vocabulary without implicit weakening.",
    target_type="Space / MapSpace<D, R>",
)

space(
    "isl_space_is_equal",
    "PartialEq::eq; Eq",
    "impl PartialEq for Space; impl Eq for Space",
    receiver="trait impl",
    tuple_equation="structural comparison only",
    rationale="Exact isl_space_is_equal semantics: no alignment or context panic; dimension IDs ignored; anonymous cross-context spaces may compare equal and named Ids compare by identity.",
)
for symbol, item, signature, rationale in (
    ("isl_space_has_equal_params", "has_equal_params", "pub fn has_equal_params(&self, other: &Space) -> bool", "Keep the narrower positional parameter identity predicate; it performs no alignment."),
    ("isl_space_has_equal_tuples", "has_equal_tuples", "pub fn has_equal_tuples(&self, other: &Space) -> bool", "Keep the tuple-shape relation distinct from Eq."),
    ("isl_space_tuple_is_equal", "tuple_is_equal", "pub fn tuple_is_equal(&self, tuple: SpaceTuple, other: &Space, other_tuple: SpaceTuple) -> bool", "Keep arbitrary tuple comparison as a named reflection predicate."),
    ("isl_space_is_domain", "is_domain_of", "pub fn is_domain_of(&self, other: &Space) -> bool", "Use directional naming for the C domain relation."),
    ("isl_space_is_range", "is_range_of", "pub fn is_range_of(&self, other: &Space) -> bool", "Use directional naming for the C range relation."),
):
    space(
        symbol,
        item,
        signature,
        receiver="&self",
        tuple_equation="named structural relation",
        rationale=rationale,
    )

for symbol, item, signature, equation in (
    ("isl_space_domain", "domain", "impl<D, R> MapSpace<D, R> { pub fn domain(self) -> SetSpace<D>; }", "MapSpace<D, R> -> SetSpace<D>"),
    ("isl_space_range", "range", "impl<D, R> MapSpace<D, R> { pub fn range(self) -> SetSpace<R>; }", "MapSpace<D, R> -> SetSpace<R>"),
    ("isl_space_reverse", "reverse", "impl<D, R> MapSpace<D, R> { pub fn reverse(self) -> MapSpace<R, D>; }", "MapSpace<D, R> -> MapSpace<R, D>"),
    ("isl_space_wrap", "wrap", "impl<D, R> MapSpace<D, R> { pub fn wrap(self) -> SetSpace<Pair<D, R>>; }", "MapSpace<D, R> -> SetSpace<Pair<D, R>>"),
    ("isl_space_unwrap", "unwrap", "impl<D, R> SetSpace<Pair<D, R>> { pub fn unwrap(self) -> MapSpace<D, R>; }", "SetSpace<Pair<D, R>> -> MapSpace<D, R>"),
):
    space(
        symbol,
        item,
        signature,
        receiver="self",
        tuple_equation=equation,
        fallibility="contract panic",
        error_type="panic(contract)",
        rationale="Typed space wrappers preserve the exact tuple equation; dynamic Space offers the same operation with runtime checks.",
        target_type="Space / SetSpace<S> / MapSpace<D, R>",
    )

for symbol, item, signature, equation, weakening in (
    ("isl_space_factor_domain", "factor_domain", "impl<A, B> SetSpace<Pair<A, B>> { pub fn factor_domain(self) -> SetSpace<A>; } impl<A, B, C, D> MapSpace<Pair<A, B>, Pair<C, D>> { pub fn factor_domain(self) -> MapSpace<A, C>; }", "SetSpace<Pair<A, B>> -> SetSpace<A>; MapSpace<Pair<A, B>, Pair<C, D>> -> MapSpace<A, C>", "none"),
    ("isl_space_factor_range", "factor_range", "impl<A, B> SetSpace<Pair<A, B>> { pub fn factor_range(self) -> SetSpace<B>; } impl<A, B, C, D> MapSpace<Pair<A, B>, Pair<C, D>> { pub fn factor_range(self) -> MapSpace<B, D>; }", "SetSpace<Pair<A, B>> -> SetSpace<B>; MapSpace<Pair<A, B>, Pair<C, D>> -> MapSpace<B, D>", "none"),
    ("isl_space_domain_factor_domain", "domain_factor_domain", "impl<A, B, R> MapSpace<Pair<A, B>, R> { pub fn domain_factor_domain(self) -> MapSpace<A, R>; }", "MapSpace<Pair<A, B>, R> -> MapSpace<A, R>", "none"),
    ("isl_space_domain_factor_range", "domain_factor_range", "impl<A, B, R> MapSpace<Pair<A, B>, R> { pub fn domain_factor_range(self) -> MapSpace<B, R>; }", "MapSpace<Pair<A, B>, R> -> MapSpace<B, R>", "none"),
    ("isl_space_range_factor_domain", "range_factor_domain", "impl<D, A, B> MapSpace<D, Pair<A, B>> { pub fn range_factor_domain(self) -> MapSpace<D, A>; }", "MapSpace<D, Pair<A, B>> -> MapSpace<D, A>", "none"),
    ("isl_space_range_factor_range", "range_factor_range", "impl<D, A, B> MapSpace<D, Pair<A, B>> { pub fn range_factor_range(self) -> MapSpace<D, B>; }", "MapSpace<D, Pair<A, B>> -> MapSpace<D, B>", "none"),
    ("isl_space_flatten_domain", "flatten_domain", "impl<D, R> MapSpace<D, R> { pub fn flatten_domain(self) -> MapSpace<Dyn, R>; }", "MapSpace<D, R> -> MapSpace<Dyn, R>", "domain erased to Dyn"),
    ("isl_space_flatten_range", "flatten_range", "impl<D, R> MapSpace<D, R> { pub fn flatten_range(self) -> MapSpace<D, Dyn>; }", "MapSpace<D, R> -> MapSpace<D, Dyn>", "range erased to Dyn"),
):
    space(
        symbol,
        item,
        signature,
        receiver="self",
        tuple_equation=equation,
        weakening=weakening,
        fallibility="contract panic",
        error_type="panic(contract)",
        rationale="Preserve typed pair extraction; flattening explicitly erases facts destroyed by runtime shape flattening.",
        target_type="Space / SetSpace<S> / MapSpace<D, R>",
    )

for symbol, item, signature, equation in (
    ("isl_space_domain_wrapped_domain", "domain_wrapped_domain", "impl<A, B, R> MapSpace<Pair<A, B>, R> { pub fn domain_wrapped_domain(self) -> SetSpace<A>; }", "MapSpace<Pair<A, B>, R> -> SetSpace<A>"),
    ("isl_space_domain_wrapped_range", "domain_wrapped_range", "impl<A, B, R> MapSpace<Pair<A, B>, R> { pub fn domain_wrapped_range(self) -> SetSpace<B>; }", "MapSpace<Pair<A, B>, R> -> SetSpace<B>"),
    ("isl_space_range_wrapped_domain", "range_wrapped_domain", "impl<D, A, B> MapSpace<D, Pair<A, B>> { pub fn range_wrapped_domain(self) -> SetSpace<A>; }", "MapSpace<D, Pair<A, B>> -> SetSpace<A>"),
    ("isl_space_range_wrapped_range", "range_wrapped_range", "impl<D, A, B> MapSpace<D, Pair<A, B>> { pub fn range_wrapped_range(self) -> SetSpace<B>; }", "MapSpace<D, Pair<A, B>> -> SetSpace<B>"),
):
    space(
        symbol,
        item,
        signature,
        receiver="self",
        tuple_equation=equation,
        fallibility="contract panic",
        error_type="panic(contract)",
        rationale="Typed nested-tuple extraction preserves the exact selected endpoint.",
        target_type="Space / MapSpace<D, R>",
    )

for symbol, item, signature, equation in (
    ("isl_space_product", "product", "impl<A> SetSpace<A> { pub fn product<C>(self, other: SetSpace<C>) -> SetSpace<Pair<A, C>>; } impl<A, B> MapSpace<A, B> { pub fn product<C, D>(self, other: MapSpace<C, D>) -> MapSpace<Pair<A, C>, Pair<B, D>>; }", "SetSpace<A> x SetSpace<C> -> SetSpace<Pair<A, C>>; MapSpace<A, B> x MapSpace<C, D> -> MapSpace<Pair<A, C>, Pair<B, D>>"),
    ("isl_space_domain_product", "domain_product", "impl<A, R> MapSpace<A, R> { pub fn domain_product<B>(self, other: MapSpace<B, R>) -> MapSpace<Pair<A, B>, R>; }", "MapSpace<A, R> x MapSpace<B, R> -> MapSpace<Pair<A, B>, R>"),
    ("isl_space_range_product", "range_product", "impl<D, A> MapSpace<D, A> { pub fn range_product<B>(self, other: MapSpace<D, B>) -> MapSpace<D, Pair<A, B>>; }", "MapSpace<D, A> x MapSpace<D, B> -> MapSpace<D, Pair<A, B>>"),
    ("isl_space_join", "join", "impl<A, B> MapSpace<A, B> { pub fn join<C>(self, right: MapSpace<B, C>) -> MapSpace<A, C>; }", "MapSpace<A, B> x MapSpace<B, C> -> MapSpace<A, C>"),
):
    space(
        symbol,
        item,
        signature,
        receiver="associated / self",
        tuple_equation=equation,
        fallibility="contract panic",
        error_type="panic(contract)",
        parameter_alignment="implicit named-parameter alignment",
        rationale="Binary space algebra preserves its tuple equation and uses the shared parameter-alignment contract.",
        target_type="Space / MapSpace<D, R>",
    )

space(
    "isl_space_map_from_domain_and_range",
    "MapSpace::from_domain_and_range",
    "pub fn from_domain_and_range<D, R>(domain: SetSpace<D>, range: SetSpace<R>) -> MapSpace<D, R>",
    receiver="associated",
    tuple_equation="SetSpace<D> x SetSpace<R> -> MapSpace<D, R>",
    fallibility="contract panic",
    error_type="panic(contract)",
    parameter_alignment="implicit named-parameter alignment",
    rationale="Typed witnesses construct a map space without erasing endpoint descriptors.",
    target_type="MapSpace<D, R>",
)
space(
    "isl_space_map_from_set",
    "MapSpace::from_set",
    "pub fn from_set<S>(space: SetSpace<S>) -> MapSpace<S, S>",
    receiver="associated",
    tuple_equation="SetSpace<S> -> MapSpace<S, S>",
    rationale="Preserve the C diagonal map-space conversion with the set descriptor on both endpoints.",
    target_type="MapSpace<D, R>",
)

for symbol, item, signature, equation in (
    ("isl_space_from_domain", "from_domain", "pub fn from_domain<D>(space: SetSpace<D>) -> MapSpace<D, Anonymous>", "SetSpace<D> -> MapSpace<D, Anonymous>"),
    ("isl_space_from_range", "from_range", "pub fn from_range<R>(space: SetSpace<R>) -> MapSpace<Anonymous, R>", "SetSpace<R> -> MapSpace<Anonymous, R>"),
    ("isl_space_domain_map", "domain_map", "impl<D, R> MapSpace<D, R> { pub fn domain_map(self) -> MapSpace<Pair<D, R>, D>; }", "MapSpace<D, R> -> MapSpace<Pair<D, R>, D>"),
    ("isl_space_range_map", "range_map", "impl<D, R> MapSpace<D, R> { pub fn range_map(self) -> MapSpace<Pair<D, R>, R>; }", "MapSpace<D, R> -> MapSpace<Pair<D, R>, R>"),
    ("isl_space_params", "params", "pub fn params(self) -> Space", "any Space -> parameter Space"),
    ("isl_space_set_from_params", "set_from_params", "pub fn set_from_params(self) -> SetSpace<Anonymous>", "parameter Space -> SetSpace<Anonymous>"),
):
    space(
        symbol,
        item,
        signature,
        receiver="self / associated",
        tuple_equation=equation,
        fallibility="contract panic",
        error_type="panic(contract)",
        rationale="Use Anonymous for the statically known zero-dimensional endpoint and preserve known tuple relationships.",
        target_type="Space / SetSpace<S> / MapSpace<D, R>",
    )

for symbol, item, signature, equation in (
    ("isl_space_domain_reverse", "domain_reverse", "impl<A, B, R> MapSpace<Pair<A, B>, R> { pub fn domain_reverse(self) -> MapSpace<Pair<B, A>, R>; }", "MapSpace<Pair<A, B>, R> -> MapSpace<Pair<B, A>, R>"),
    ("isl_space_range_reverse", "range_reverse", "impl<D, A, B> MapSpace<D, Pair<A, B>> { pub fn range_reverse(self) -> MapSpace<D, Pair<B, A>>; }", "MapSpace<D, Pair<A, B>> -> MapSpace<D, Pair<B, A>>"),
    ("isl_space_wrapped_reverse", "wrapped_reverse", "impl<A, B> SetSpace<Pair<A, B>> { pub fn wrapped_reverse(self) -> SetSpace<Pair<B, A>>; }", "SetSpace<Pair<A, B>> -> SetSpace<Pair<B, A>>"),
):
    space(
        symbol,
        item,
        signature,
        receiver="self",
        tuple_equation=equation,
        fallibility="contract panic",
        error_type="panic(contract)",
        rationale="Preserve the named nested-space rearrangement with runtime checks on dynamic Space.",
    )

for symbol, item, signature in (
    ("isl_space_set_dim_id", "set_dim_id", "pub fn set_dim_id<'a>(self, dim: SpaceDim, pos: usize, id: impl IntoIdArg<'a>) -> Space"),
    ("isl_space_set_dim_name", "set_dim_name", "pub fn set_dim_name<'a>(self, dim: SpaceDim, pos: usize, name: impl IntoName<'a>) -> Space"),
    ("isl_space_set_tuple_id", "set_tuple_id", "pub fn set_tuple_id<'a>(self, tuple: SpaceTuple, id: impl IntoIdArg<'a>) -> Space"),
    ("isl_space_set_tuple_name", "set_tuple_name", "pub fn set_tuple_name<'a>(self, tuple: SpaceTuple, name: impl IntoName<'a>) -> Space"),
    ("isl_space_set_domain_tuple_id", "set_domain_tuple_id", "pub fn set_domain_tuple_id<'a>(self, id: impl IntoIdArg<'a>) -> Space"),
    ("isl_space_set_range_tuple_id", "set_range_tuple_id", "pub fn set_range_tuple_id<'a>(self, id: impl IntoIdArg<'a>) -> Space"),
):
    space(
        symbol,
        item,
        signature,
        receiver="self",
        fallibility="contract panic",
        error_type="panic(contract)",
        rationale="Context-aware Id/name conversion and owner-specific selectors replace raw pointers and isl_dim_type.",
    )
space(
    "isl_space_reset_tuple_id",
    "reset_tuple_id",
    "pub fn reset_tuple_id(self, tuple: SpaceTuple) -> Space",
    receiver="self",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="Explicit tuple selection removes the nullable tuple Id.",
)
add(
    "isl_space_reset_user",
    excluded("Removing an identity token creates a different ID and drops owner associations; the C-shaped operation has no native contract and is explicitly excluded."),
)
space(
    "isl_space_read_from_str",
    "parse_prefix",
    "pub fn parse_prefix(ctx: &Context, text: &str) -> Result<Space, ParseError>",
    receiver="associated(&Context)",
    tuple_equation="runtime text -> dynamic Space",
    fallibility="recoverable parsing",
    error_type="ParseError",
    rationale="The C-mapped method parses one dynamic space and ignores trailing input; strict Parse::parse remains an explicitly Rust-only convenience.",
)
space(
    "isl_space_to_str",
    "Display::fmt",
    "impl Display for Space",
    receiver="trait impl",
    rationale="Canonical ISL text uses Display.",
)
space(
    "isl_space_dump",
    "dump",
    "pub fn dump(&self)",
    receiver="&self",
    ownership="borrows the space",
    rationale="Writes the exact isl_space_dump representation and trailing newline to standard error.",
)

for symbol, reason in {
    "isl_space_copy": "Clone is the O(1) COW handle operation.",
    "isl_space_free": "Drop replaces manual release.",
    "isl_printer_print_space": "The generic Printer/format trait owns explicit printing; per-type entry points are redundant.",
}.items():
    add(symbol, excluded(reason))


def option(
    stem: str,
    rust_stem: str,
    value_type: str,
    *,
    feature: str = "default",
) -> None:
    ctx(
        f"isl_options_get_{stem}",
        rust_stem,
        f"pub fn {rust_stem}(&self) -> {value_type}",
        rationale="Typed Context getter for a frozen option slot.",
    )
    DECISIONS[f"isl_options_get_{stem}"]["feature"] = feature
    ctx(
        f"isl_options_set_{stem}",
        f"set_{rust_stem}",
        f"pub fn set_{rust_stem}(&self, value: {value_type})",
        rationale="Typed Context setter for a frozen option slot; interior mutability matches C context options.",
    )
    DECISIONS[f"isl_options_set_{stem}"]["feature"] = feature


option("bound", "bound_algorithm", "BoundAlgorithm", feature="polynomial")
option("coalesce_bounded_wrapping", "coalesce_bounded_wrapping", "bool")
option("coalesce_preserve_locals", "coalesce_preserve_locals", "bool")
option("gbr_only_first", "gbr_only_first", "bool")
option("pip_symmetry", "pip_symmetry", "bool")
option("schedule_algorithm", "schedule_algorithm", "ScheduleAlgorithm")
add(
    "isl_options_get_on_error",
    excluded("C on_error modes disappear with focused Result boundaries and contract/internal panics."),
)
add(
    "isl_options_set_on_error",
    excluded("C on_error modes disappear with focused Result boundaries and contract/internal panics."),
)


def id_method(
    symbol: str,
    item: str,
    signature: str,
    *,
    receiver: str,
    ownership: str | None = None,
    fallibility: str = "infallible",
    error_type: str = "Never",
    rationale: str,
) -> None:
    add(
        symbol,
        supported(
            "Id",
            item,
            signature,
            receiver=receiver,
            ownership=ownership,
            fallibility=fallibility,
            error_type=error_type,
            component="runtime-scalars",
            phase="0",
            oracle_id="runtime.id",
            rationale=rationale,
        ),
    )


id_method(
    "isl_id_alloc",
    "id; anonymous_id; id_with_token; anonymous_id_with_token; IdToken; IdArg/IntoIdArg/IntoName",
    "pub struct IdToken; Context::id; Context::anonymous_id; Context::id_with_token; Context::anonymous_id_with_token; Id::token; IdArg/IntoIdArg/IntoName",
    receiver="associated(&Context)",
    ownership="borrows Context; returned Id owns identity/name data only and owner registries retain application data",
    rationale="Preserves native name/token interning while IdToken plus owner-scoped HashMap registries replace C payload identity and ownership.",
)
id_method(
    "isl_id_get_ctx",
    "ctx",
    "pub fn ctx(&self) -> &Context",
    receiver="&self",
    rationale="Objects retain and borrow their originating Context.",
)
add(
    "isl_id_get_hash",
    excluded("The raw C pointer-derived hash is not a public representation-independent identity contract and is explicitly excluded."),
)
id_method(
    "isl_id_get_name",
    "name",
    "pub fn name(&self) -> Option<&str>",
    receiver="&self",
    rationale="Anonymous Ids are represented by Option rather than a null C string.",
)
for symbol, reason in {
    "isl_id_get_user": "Raw payload retrieval is absent from the public identity-only core and is explicitly excluded.",
    "isl_id_read_from_str": "No public external ID text-key contract exists; the C parser is explicitly excluded.",
    "isl_id_to_str": "No public external ID text-key contract exists; the C string operation is explicitly excluded.",
    "isl_id_dump": "No public external ID text-key contract exists; the C dump operation is explicitly excluded.",
}.items():
    add(symbol, excluded(reason))

for symbol, reason in {
    "isl_id_copy": "Clone is the O(1) refcount operation.",
    "isl_id_free": "Drop replaces manual release.",
    "isl_id_get_free_user": "Owner-scoped registries, not core Id, own and drop application data.",
    "isl_id_set_free_user": "Owner-scoped registries, not core Id, own and drop application data.",
    "isl_printer_print_id": "The generic Printer/format trait owns explicit printing; per-type C printer entry points are redundant.",
}.items():
    add(symbol, excluded(reason))


ID_LIST_SYMBOLS = {
    "isl_id_list_add",
    "isl_id_list_alloc",
    "isl_id_list_clear",
    "isl_id_list_concat",
    "isl_id_list_copy",
    "isl_id_list_drop",
    "isl_id_list_dump",
    "isl_id_list_every",
    "isl_id_list_foreach",
    "isl_id_list_free",
    "isl_id_list_from_id",
    "isl_id_list_get_at",
    "isl_id_list_get_ctx",
    "isl_id_list_get_id",
    "isl_id_list_insert",
    "isl_id_list_map",
    "isl_id_list_n_id",
    "isl_id_list_read_from_str",
    "isl_id_list_reverse",
    "isl_id_list_set_at",
    "isl_id_list_set_id",
    "isl_id_list_size",
    "isl_id_list_sort",
    "isl_id_list_swap",
    "isl_id_list_to_str",
    "isl_id_to_list",
    "isl_printer_print_id_list",
}
for symbol in ID_LIST_SYMBOLS:
    add(
        symbol,
        excluded("Public isl list wrappers are replaced by Vec/iterators and ordinary slice operations."),
    )

add(
    "isl_id_list_foreach_scc",
    supported(
        "crate",
        "sccs_by; try_sccs_by",
        "pub fn sccs_by<T>(items: impl IntoIterator<Item = T>, follows: impl FnMut(&T, &T) -> bool) -> Vec<Vec<T>>; pub fn try_sccs_by<T, E>(items: impl IntoIterator<Item = T>, follows: impl FnMut(&T, &T) -> Result<bool, E>) -> Result<Vec<Vec<T>>, E>",
        receiver="free function",
        ownership="consumes iterator items; borrows items during the immediate callback; owns grouped output",
        fallibility="user callback Result",
        error_type="E",
        callback_behavior="immediate monomorphized FnMut; no stored or dynamic dispatch",
        user_error_behavior="return E unchanged; arbitrary panics unwind normally",
        component="substrate",
        phase="0",
        oracle_id="runtime.scc",
        rationale="The generic fallible SCC helper subsumes concrete list callback instantiations; sccs_by is its infallible companion.",
    ),
)


for symbol in (
    "isl_id_to_id_alloc",
    "isl_id_to_id_copy",
    "isl_id_to_id_drop",
    "isl_id_to_id_dump",
    "isl_id_to_id_every",
    "isl_id_to_id_foreach",
    "isl_id_to_id_free",
    "isl_id_to_id_get",
    "isl_id_to_id_get_ctx",
    "isl_id_to_id_has",
    "isl_id_to_id_is_equal",
    "isl_id_to_id_read_from_str",
    "isl_id_to_id_set",
    "isl_id_to_id_to_str",
    "isl_id_to_id_try_get",
):
    add(
        symbol,
        excluded("Public isl hmap wrappers are replaced by inert HashMap<Id, Id>; isl consumers validate contexts at their boundary."),
    )


def multi_id(
    symbol: str,
    item: str,
    signature: str,
    *,
    receiver: str,
    ownership: str | None = None,
    tuple_equation: str,
    weakening: str = "none",
    fallibility: str = "infallible",
    error_type: str = "Never",
    parameter_alignment: str = "not applicable",
    rationale: str,
) -> None:
    add(
        symbol,
        supported(
            "MultiId<S = Dyn>",
            item,
            signature,
            receiver=receiver,
            ownership=ownership,
            tuple_equation=tuple_equation,
            weakening=weakening,
            fallibility=fallibility,
            error_type=error_type,
            parameter_alignment=parameter_alignment,
            component="space-coefficients",
            phase="1",
            oracle_id="space.multi_id",
            rationale=rationale,
        ),
    )


multi_id(
    "isl_multi_id_align_params",
    "align_params",
    "pub fn align_params(self, model: Space) -> MultiId<S>",
    receiver="self",
    tuple_equation="S -> S",
    parameter_alignment="explicit alignment to model parameter order; all parameters must be named",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="Keep the explicit alignment primitive while ordinary binary operations align implicitly.",
)
multi_id(
    "isl_multi_id_from_id_list",
    "from_iter",
    "pub fn from_iter(space: SetSpace<S>, ids: impl IntoIterator<Item = Id>) -> MultiId<S>",
    receiver="associated",
    tuple_equation="SetSpace<S> -> MultiId<S>",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="An explicit typed space defines empty input and validates the number and contexts of Ids.",
)
multi_id(
    "isl_multi_id_get_at",
    "at",
    "pub fn at(&self, pos: usize) -> Id",
    receiver="&self",
    tuple_equation="S -> Id",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="Bounds are a caller contract; the returned Id is an O(1) owned clone.",
)
multi_id(
    "isl_multi_id_get_ctx",
    "ctx",
    "pub fn ctx(&self) -> &Context",
    receiver="&self",
    tuple_equation="S -> Context",
    rationale="Borrow the retained context.",
)
multi_id(
    "isl_multi_id_get_domain_space",
    "domain_space",
    "pub fn domain_space(&self) -> Space",
    receiver="&self",
    tuple_equation="S -> parameter Space",
    rationale="MultiId has only a parameter domain, so no second tuple parameter is exposed.",
)
multi_id(
    "isl_multi_id_get_list",
    "iter",
    "pub fn iter(&self) -> impl ExactSizeIterator<Item = Id> + '_",
    receiver="&self",
    tuple_equation="S -> Id elements",
    rationale="A zero-allocation iterator replaces allocation of an isl_id_list wrapper.",
)
multi_id(
    "isl_multi_id_get_space",
    "space",
    "pub fn space(&self) -> Space",
    receiver="&self",
    tuple_equation="S -> dynamic Space with result tuple S",
    rationale="Return the complete owned space: from_range can turn the initial set-shaped space into a map-shaped space while S continues to describe only its result tuple.",
)
multi_id(
    "isl_multi_id_plain_is_equal",
    "plain_is_equal",
    "pub fn plain_is_equal(&self, other: &MultiId<S>) -> bool",
    receiver="&self",
    tuple_equation="S x S -> bool",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="Keep the named structural predicate; MultiId does not receive implicit algebraic PartialEq semantics.",
)
multi_id(
    "isl_multi_id_range_is_wrapping",
    "range_is_wrapping",
    "pub fn range_is_wrapping(&self) -> bool",
    receiver="&self",
    tuple_equation="S -> bool",
    rationale="Runtime reflection remains named because S may be Dyn or Pair.",
)
multi_id(
    "isl_multi_id_read_from_str",
    "parse_prefix",
    "pub fn parse_prefix(ctx: &Context, text: &str) -> Result<MultiId<Dyn>, ParseError>",
    receiver="associated(&Context)",
    tuple_equation="runtime text -> Dyn",
    fallibility="recoverable parsing",
    error_type="ParseError",
    rationale="The C-mapped method parses one dynamic identifier tuple and ignores trailing input; strict Parse::parse remains an explicitly Rust-only convenience.",
)
add(
    "isl_multi_id_reset_user",
    excluded("Removing identity tokens would create different IDs and discard owner associations; the C reset_user operation is explicitly excluded."),
)
multi_id(
    "isl_multi_id_set_at",
    "set_at",
    "pub fn set_at(self, pos: usize, id: Id) -> MultiId<S>",
    receiver="self",
    tuple_equation="S -> S",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="Position, context, and range shape are checked contracts; output arity is unchanged.",
)
multi_id(
    "isl_multi_id_size",
    "len; is_empty",
    "pub fn len(&self) -> usize; pub fn is_empty(&self) -> bool",
    receiver="&self",
    tuple_equation="S -> usize/bool",
    rationale="Rust collection vocabulary replaces C size accessors.",
)
multi_id(
    "isl_multi_id_to_str",
    "Display::fmt",
    "impl<S: TupleSpec> Display for MultiId<S>",
    receiver="trait impl",
    tuple_equation="preserves S",
    rationale="Canonical ISL text uses Display.",
)
multi_id(
    "isl_multi_id_dump",
    "dump",
    "pub fn dump(&self)",
    receiver="&self",
    ownership="borrows the identifier tuple",
    tuple_equation="preserves S",
    rationale="Writes the exact isl_multi_id_dump representation and trailing newline to standard error.",
)

for symbol, item, signature, equation, rationale in (
    (
        "isl_multi_id_range_product",
        "range_product",
        "pub fn range_product<X>(self, other: MultiId<X>) -> MultiId<Pair<S, X>>",
        "S x X -> Pair<S, X>",
        "The C operation creates a wrapped pair of the two result tuples.",
    ),
    (
        "isl_multi_id_flat_range_product",
        "flat_range_product",
        "pub fn flat_range_product<X>(self, other: MultiId<X>) -> MultiId<Dyn>",
        "S x X -> Dyn",
        "Flattening the result pair erases nested identity and role.",
    ),
):
    multi_id(
        symbol,
        item,
        signature,
        receiver="self",
        tuple_equation=equation,
        weakening="result tuple becomes Dyn for flat_range_product" if "flat_" in symbol else "none",
        fallibility="contract panic",
        error_type="panic(contract)",
        parameter_alignment="implicit named-parameter alignment",
        rationale=rationale,
    )

multi_id(
    "isl_multi_id_from_range",
    "from_range",
    "pub fn from_range(self) -> MultiId<S>",
    receiver="self",
    tuple_equation="S -> S",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="Convert a parameter-domain/set-shaped value into a zero-dimensional anonymous domain.",
)
multi_id(
    "isl_multi_id_factor_range",
    "factor_range",
    "impl<A, B> MultiId<Pair<A, B>> { pub fn factor_range(self) -> MultiId<B>; }",
    receiver="self",
    tuple_equation="Pair<A, B> -> B",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="The typed pair equation captures extraction from a wrapped set range.",
)
multi_id(
    "isl_multi_id_range_factor_domain",
    "range_factor_domain",
    "impl<A, B> MultiId<Pair<A, B>> { pub fn range_factor_domain(self) -> MultiId<A>; }",
    receiver="self",
    tuple_equation="Pair<A, B> -> A",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="Extract the domain side of a wrapped range.",
)
multi_id(
    "isl_multi_id_range_factor_range",
    "range_factor_range",
    "impl<A, B> MultiId<Pair<A, B>> { pub fn range_factor_range(self) -> MultiId<B>; }",
    receiver="self",
    tuple_equation="Pair<A, B> -> B",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="Extract the range side of a wrapped range.",
)
multi_id(
    "isl_multi_id_flatten_range",
    "flatten_range",
    "pub fn flatten_range(self) -> MultiId<Dyn>",
    receiver="self",
    tuple_equation="S -> Dyn",
    weakening="result tuple descriptor erased to Dyn",
    rationale="Flattening destroys nested tuple structure and any stable semantic role.",
)
multi_id(
    "isl_multi_id_range_splice",
    "range_splice",
    "pub fn range_splice<X>(self, pos: usize, other: MultiId<X>) -> MultiId<S::Weakened>",
    receiver="self",
    tuple_equation="runtime splice of S and X -> S::Weakened",
    weakening="runtime result-tuple surgery weakens S",
    fallibility="contract panic",
    error_type="panic(contract)",
    parameter_alignment="implicit named-parameter alignment",
    rationale="Runtime splice positions prevent retaining exact/known-arity claims.",
)

for symbol, reason in {
    "isl_multi_id_copy": "Clone is the O(1) COW handle operation.",
    "isl_multi_id_free": "Drop replaces manual release.",
    "isl_multi_id_get_id": "Redundant C spelling is folded into MultiId::at.",
    "isl_multi_id_set_id": "Redundant C spelling is folded into MultiId::set_at.",
    "isl_printer_print_multi_id": "The generic Printer/format trait owns explicit printing; per-type entry points are redundant.",
    "isl_space_multi_id": "Constructor alias is folded into MultiId::from_iter with an explicit typed space.",
}.items():
    add(symbol, excluded(reason))


def local_space(
    symbol: str,
    item: str,
    signature: str,
    *,
    receiver: str,
    ownership: str | None = None,
    fallibility: str = "infallible",
    error_type: str = "Never",
    component: str = "space-coefficients",
    phase: str = "1",
    rationale: str,
) -> None:
    add(
        symbol,
        supported(
            "LocalSpace",
            item,
            signature,
            receiver=receiver,
            ownership=ownership,
            tuple_equation="dynamic LocalSpace shape",
            fallibility=fallibility,
            error_type=error_type,
            component=component,
            phase=phase,
            oracle_id="space.local",
            rationale=rationale,
        ),
    )


for symbol, item, signature in (
    ("isl_local_space_add_dims", "add_dims", "pub fn add_dims(self, dim: LocalSpaceDim, n: usize) -> LocalSpace"),
    ("isl_local_space_drop_dims", "drop_dims", "pub fn drop_dims(self, dim: LocalSpaceDim, range: impl RangeBounds<usize>) -> LocalSpace"),
    ("isl_local_space_insert_dims", "insert_dims", "pub fn insert_dims(self, dim: LocalSpaceDim, pos: usize, n: usize) -> LocalSpace"),
    ("isl_local_space_domain", "domain", "pub fn domain(self) -> LocalSpace"),
    ("isl_local_space_flatten_domain", "flatten_domain", "pub fn flatten_domain(self) -> LocalSpace"),
    ("isl_local_space_flatten_range", "flatten_range", "pub fn flatten_range(self) -> LocalSpace"),
    ("isl_local_space_from_domain", "from_domain", "pub fn from_domain(self) -> LocalSpace"),
    ("isl_local_space_range", "range", "pub fn range(self) -> LocalSpace"),
    ("isl_local_space_set_from_params", "set_from_params", "pub fn set_from_params(self) -> LocalSpace"),
    ("isl_local_space_wrap", "wrap", "pub fn wrap(self) -> LocalSpace"),
):
    local_space(
        symbol,
        item,
        signature,
        receiver="self",
        fallibility="contract panic",
        error_type="panic(contract)",
        rationale="Preserve the C space transformation with object-specific dimensions and checked applicability.",
    )

local_space(
    "isl_local_space_from_space",
    "from",
    "pub fn from(space: Space) -> LocalSpace",
    receiver="associated",
    rationale="Construct final local-division storage from a dynamic Space.",
)
local_space(
    "isl_local_space_dim",
    "dim",
    "pub fn dim(&self, dim: LocalSpaceDim) -> usize",
    receiver="&self",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="Object-specific selector rejects dimensions LocalSpace cannot address.",
)
local_space(
    "isl_local_space_find_dim_by_name",
    "find_dim_by_name",
    "pub fn find_dim_by_name(&self, dim: LocalSpaceDim, name: &str) -> Option<usize>",
    receiver="&self",
    rationale="C -1 absence becomes Option; invalid dimension kinds remain a contract panic.",
)
local_space(
    "isl_local_space_get_ctx",
    "ctx",
    "pub fn ctx(&self) -> &Context",
    receiver="&self",
    rationale="Borrow the retained Context.",
)
local_space(
    "isl_local_space_get_dim_id",
    "dim_id",
    "pub fn dim_id(&self, dim: LocalSpaceDim, pos: usize) -> Option<Id>",
    receiver="&self",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="Missing IDs are Option; positions and selector applicability are contracts.",
)
local_space(
    "isl_local_space_get_dim_name",
    "dim_name",
    "pub fn dim_name(&self, dim: LocalSpaceDim, pos: usize) -> Option<&str>",
    receiver="&self",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="Missing names are Option and stable stored names may be borrowed.",
)
local_space(
    "isl_local_space_get_div",
    "div",
    "pub fn div(&self, pos: usize) -> Aff<Dyn>",
    receiver="&self",
    fallibility="contract panic",
    error_type="panic(contract)",
    component="core-representations",
    phase="2",
    rationale="Local divisions are returned as owned affine handles with dynamic tuple information.",
)
local_space(
    "isl_local_space_get_space",
    "space",
    "pub fn space(&self) -> Space",
    receiver="&self",
    rationale="Return an owned dynamic Space because reconstruction must remain representation-neutral.",
)
for symbol, item, signature in (
    ("isl_local_space_has_dim_id", "has_dim_id", "pub fn has_dim_id(&self, dim: LocalSpaceDim, pos: usize) -> bool"),
    ("isl_local_space_has_dim_name", "has_dim_name", "pub fn has_dim_name(&self, dim: LocalSpaceDim, pos: usize) -> bool"),
    ("isl_local_space_is_params", "is_params", "pub fn is_params(&self) -> bool"),
    ("isl_local_space_is_set", "is_set", "pub fn is_set(&self) -> bool"),
):
    local_space(
        symbol,
        item,
        signature,
        receiver="&self",
        fallibility="contract panic" if "has_dim" in symbol else "infallible",
        error_type="panic(contract)" if "has_dim" in symbol else "Never",
        rationale="Preserve runtime reflection without exposing the C universal dimension enum.",
    )
local_space(
    "isl_local_space_intersect",
    "intersect",
    "pub fn intersect(self, other: LocalSpace) -> LocalSpace",
    receiver="self",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="The operation requires matching contexts and spaces and merges local divisions exactly.",
)
local_space(
    "isl_local_space_is_equal",
    "is_equal",
    "pub fn is_equal(&self, other: &LocalSpace) -> bool",
    receiver="&self",
    rationale="Keep a named structural predicate; only dynamic Space itself receives the special Eq contract.",
)
local_space(
    "isl_local_space_lifting",
    "lifting",
    "pub fn lifting(self) -> BasicMap<Dyn, Dyn>",
    receiver="self",
    fallibility="contract panic",
    error_type="panic(contract)",
    component="core-representations",
    phase="2",
    rationale="Return the exact lifting relation using the final BasicMap handle, without a temporary representation.",
)
local_space(
    "isl_local_space_set_dim_id",
    "set_dim_id",
    "pub fn set_dim_id<'a>(self, dim: LocalSpaceDim, pos: usize, id: impl IntoIdArg<'a>) -> LocalSpace",
    receiver="self",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="Names are interned in the receiver context; supplied Ids are context checked.",
)
local_space(
    "isl_local_space_set_dim_name",
    "set_dim_name",
    "pub fn set_dim_name<'a>(self, dim: LocalSpaceDim, pos: usize, name: impl IntoName<'a>) -> LocalSpace",
    receiver="self",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="Use owned/borrowed Rust names and object-specific dimensions.",
)
local_space(
    "isl_local_space_set_tuple_id",
    "set_tuple_id",
    "pub fn set_tuple_id<'a>(self, tuple: SpaceTuple, id: impl IntoIdArg<'a>) -> LocalSpace",
    receiver="self",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="Tuple selection is distinct from positional dimensions and Id conversion is context-aware.",
)
local_space(
    "isl_local_space_dump",
    "dump",
    "pub fn dump(&self)",
    receiver="&self",
    ownership="borrows the local space",
    rationale="Writes the exact isl_local_space_dump representation and trailing newline to standard error.",
)
local_space(
    "isl_printer_print_local_space",
    "Display::fmt",
    "impl Display for LocalSpace",
    receiver="trait impl",
    rationale="This family has no to_str entry point, so its C default printer anchors canonical Display formatting.",
)

for symbol, reason in {
    "isl_local_space_copy": "Clone is the O(1) COW handle operation.",
    "isl_local_space_free": "Drop replaces manual release.",
}.items():
    add(symbol, excluded(reason))


def val(
    symbol: str,
    item: str,
    signature: str,
    *,
    receiver: str,
    ownership: str | None = None,
    fallibility: str = "infallible",
    error_type: str = "Never",
    rationale: str,
    target_type: str = "Val",
) -> None:
    add(
        symbol,
        supported(
            target_type,
            item,
            signature,
            receiver=receiver,
            ownership=ownership,
            fallibility=fallibility,
            error_type=error_type,
            component="runtime-scalars",
            phase="0",
            oracle_id="runtime.val",
            rationale=rationale,
        ),
    )


for symbol, item in (
    ("isl_val_zero", "zero"),
    ("isl_val_one", "one"),
    ("isl_val_negone", "neg_one"),
    ("isl_val_nan", "nan"),
    ("isl_val_infty", "infty"),
    ("isl_val_neginfty", "neg_infty"),
):
    val(
        symbol,
        item,
        f"pub fn {item}(ctx: &Context) -> Val",
        receiver="associated(&Context)",
        rationale="Construct the exact finite/special value in the supplied Context.",
    )
val(
    "isl_val_int_from_si",
    "from_i64; IntoVal",
    "pub trait IntoVal: private::Sealed { fn into_val(self, ctx: &Context) -> Val; } impl IntoVal for Val, &Val, i8, i16, i32, i64, i128, isize, u8, u16, u32, u64, u128, usize; pub fn from_i64(ctx: &Context, value: i64) -> Val",
    receiver="associated(&Context)",
    rationale="Use a fixed-width Rust integer rather than platform-dependent C long.",
)
add(
    "isl_val_int_from_ui",
    excluded("Unsigned construction is folded into the sealed primitive IntoVal implementations owned by isl_val_int_from_si."),
)
val(
    "isl_val_int_from_chunks",
    "from_chunks",
    "pub fn from_chunks(ctx: &Context, chunk_bytes: usize, chunks: &[u8]) -> Val",
    receiver="associated(&Context)",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="Port-owned bytes preserve C's least-significant-chunk-first, native-endian-within-chunk conversion without exposing Rug/GMP; chunk_bytes must be positive and divide the slice length.",
)
val(
    "isl_val_get_abs_num_chunks",
    "abs_num_chunks",
    "pub fn abs_num_chunks(&self, chunk_bytes: usize) -> Option<Vec<u8>>",
    receiver="&self",
    fallibility="contract panic plus semantic Option",
    error_type="panic(contract); None for non-finite values",
    rationale="Return an owned exact-size buffer in C's least-significant-chunk-first, native-endian-within-chunk order; non-finite values are semantic absence and chunk_bytes must be positive.",
)
val(
    "isl_val_get_ctx",
    "ctx",
    "pub fn ctx(&self) -> &Context",
    receiver="&self",
    rationale="Borrow the retained Context.",
)
val(
    "isl_val_get_num_si",
    "num_i64",
    "pub fn num_i64(&self) -> Option<i64>",
    receiver="&self",
    rationale="Option covers non-finite values and exact numerators outside i64.",
)
val(
    "isl_val_get_den_si",
    "den_i64",
    "pub fn den_i64(&self) -> Option<i64>",
    receiver="&self",
    rationale="Option covers non-finite values and exact denominators outside i64.",
)
val(
    "isl_val_get_den_val",
    "denominator",
    "pub fn denominator(&self) -> Option<Val>",
    receiver="&self",
    rationale="Return the finite normalized denominator as an owned Val; special values have no denominator.",
)
val(
    "isl_val_get_d",
    "to_f64",
    "pub fn to_f64(&self) -> f64",
    receiver="&self",
    fallibility="contract panic",
    error_type="panic(contract) for a non-rational value",
    rationale="Use Rust numeric naming while preserving C's rational-only operation domain.",
)

for symbol, item, signature in (
    ("isl_val_abs", "abs", "pub fn abs(self) -> Val"),
    ("isl_val_ceil", "ceil", "pub fn ceil(self) -> Val"),
    ("isl_val_floor", "floor", "pub fn floor(self) -> Val"),
    ("isl_val_inv", "inv", "pub fn inv(self) -> Val"),
    ("isl_val_neg", "Neg::neg", "impl Neg for Val and &Val, Output = Val"),
    ("isl_val_pow2", "pow2", "pub fn pow2(self) -> Val"),
    ("isl_val_trunc", "trunc", "pub fn trunc(self) -> Val"),
):
    val(
        symbol,
        item,
        signature,
        receiver="self" if "impl " not in signature else "trait impl",
        rationale="Preserve exact C value semantics, including NaN/infinity propagation.",
    )

for symbol, item, signature in (
    ("isl_val_add", "Add::add", "impl<R: IntoVal> Add<R> for Val and &Val, Output = Val"),
    ("isl_val_sub", "Sub::sub", "impl<R: IntoVal> Sub<R> for Val and &Val, Output = Val"),
    ("isl_val_mul", "Mul::mul", "impl<R: IntoVal> Mul<R> for Val and &Val, Output = Val"),
    ("isl_val_div", "Div::div", "impl<R: IntoVal> Div<R> for Val and &Val, Output = Val"),
):
    val(
        symbol,
        item,
        signature,
        receiver="trait impl",
        fallibility="contract panic for mixed contexts; NaN is a value",
        error_type="panic(contract)",
        rationale="Rust arithmetic traits preserve exact normalized rational and NaN-propagating C semantics with O(1) clone support for references.",
    )

for symbol, item, signature in (
    ("isl_val_min", "min", "pub fn min(self, other: Val) -> Val"),
    ("isl_val_max", "max", "pub fn max(self, other: Val) -> Val"),
    ("isl_val_mod", "mod_floor", "pub fn mod_floor(self, other: Val) -> Val"),
    ("isl_val_gcd", "gcd", "pub fn gcd(self, other: Val) -> Val"),
):
    val(
        symbol,
        item,
        signature,
        receiver="self",
        fallibility="contract panic for mixed contexts/applicability; NaN is a value",
        error_type="panic(contract)",
        rationale="Keep the named exact operation; mod_floor records floored rather than Rust truncated remainder semantics.",
    )
val(
    "isl_val_gcdext",
    "gcdext",
    "pub fn gcdext(self, other: Val) -> (Val, Val, Val)",
    receiver="self",
    fallibility="contract panic for mixed contexts/applicability",
    error_type="panic(contract)",
    rationale="The C return plus two out-parameters become an owned result tuple.",
)

for symbol, item in (
    ("isl_val_is_zero", "is_zero"),
    ("isl_val_is_one", "is_one"),
    ("isl_val_is_negone", "is_neg_one"),
    ("isl_val_is_nonneg", "is_non_negative"),
    ("isl_val_is_nonpos", "is_non_positive"),
    ("isl_val_is_pos", "is_positive"),
    ("isl_val_is_neg", "is_negative"),
    ("isl_val_is_int", "is_integer"),
    ("isl_val_is_rat", "is_rational"),
    ("isl_val_is_nan", "is_nan"),
    ("isl_val_is_infty", "is_infty"),
    ("isl_val_is_neginfty", "is_neg_infty"),
):
    val(
        symbol,
        item,
        f"pub fn {item}(&self) -> bool",
        receiver="&self",
        rationale="Expose the value-domain predicate directly; NaN/infinity answers are values, not errors.",
    )
val(
    "isl_val_sgn",
    "sign",
    "pub fn sign(&self) -> Option<Ordering>",
    receiver="&self",
    rationale="Ordering expresses negative/equal/positive and None expresses NaN's undefined sign.",
)
val(
    "isl_val_is_divisible_by",
    "is_divisible_by",
    "pub fn is_divisible_by(&self, other: &Val) -> bool",
    receiver="&self",
    fallibility="contract panic for mixed contexts",
    error_type="panic(contract)",
    rationale="Keep the exact divisibility predicate with borrowed operands.",
)
val(
    "isl_val_abs_eq",
    "abs_eq",
    "pub fn abs_eq(&self, other: &Val) -> bool",
    receiver="&self",
    rationale="Keep the named absolute-value comparison distinct from PartialEq.",
)

for symbol, item, signature in (
    ("isl_val_eq", "PartialEq::eq", "impl PartialEq for Val"),
    ("isl_val_ne", "PartialEq::ne", "impl PartialEq for Val"),
    ("isl_val_lt", "PartialOrd::lt", "impl PartialOrd for Val"),
    ("isl_val_le", "PartialOrd::le", "impl PartialOrd for Val"),
    ("isl_val_gt", "PartialOrd::gt", "impl PartialOrd for Val"),
    ("isl_val_ge", "PartialOrd::ge", "impl PartialOrd for Val"),
):
    val(
        symbol,
        item,
        signature,
        receiver="trait impl",
        rationale="Exact numeric comparison works across contexts; NaN yields false/None exactly like f64 and Val deliberately does not implement Eq or Ord.",
    )

val(
    "isl_val_read_from_str",
    "parse_prefix",
    "pub fn parse_prefix(ctx: &Context, text: &str) -> Result<Val, ParseError>",
    receiver="associated(&Context)",
    fallibility="recoverable parsing",
    error_type="ParseError",
    rationale="The C-mapped method parses one value and ignores trailing input; strict Parse::parse and Context::parse remain explicitly Rust-only conveniences.",
)
val(
    "isl_val_to_str",
    "Display::fmt",
    "impl Display for Val",
    receiver="trait impl",
    rationale="Canonical exact ISL text uses Display.",
)
val(
    "isl_val_dump",
    "dump",
    "pub fn dump(&self)",
    receiver="&self",
    ownership="borrows the value",
    rationale="Writes the exact isl_val_dump representation and trailing newline to standard error.",
)

for symbol, reason in {
    "isl_val_2exp": "Compatibility alias is folded into the canonical Val::pow2 spelling.",
    "isl_val_add_ui": "Scalar C overload is folded into arithmetic plus the sealed IntoVal fast path.",
    "isl_val_cmp_si": "Platform-long comparison overload is folded into PartialOrd and IntoVal conversion.",
    "isl_val_copy": "Clone is the O(1) COW handle operation.",
    "isl_val_div_ui": "Scalar C overload is folded into arithmetic plus the sealed IntoVal fast path.",
    "isl_val_eq_si": "Scalar C overload is folded into PartialEq and IntoVal conversion.",
    "isl_val_free": "Drop replaces manual release.",
    "isl_val_get_hash": "Val has NaN-sensitive PartialEq but not Eq/Hash; the C hash helper is internal plumbing.",
    "isl_val_gt_si": "Scalar C overload is folded into PartialOrd and IntoVal conversion.",
    "isl_val_mul_ui": "Scalar C overload is folded into arithmetic plus the sealed IntoVal fast path.",
    "isl_val_n_abs_num_chunks": "Vec length is returned with Val::abs_num_chunks; callers do not preflight raw buffer allocation.",
    "isl_val_set_si": "Val::from_i64 and IntoVal replace mutation-style scalar assignment.",
    "isl_val_sub_ui": "Scalar C overload is folded into arithmetic plus the sealed IntoVal fast path.",
    "isl_printer_print_val": "The generic Printer/format trait owns explicit printing; per-type entry points are redundant.",
}.items():
    add(symbol, excluded(reason))

for symbol in (
    "isl_val_from_gmp",
    "isl_val_get_den_gmp",
    "isl_val_get_num_gmp",
    "isl_val_int_from_gmp",
):
    add(
        symbol,
        excluded("Backend-specific GMP types are forbidden in the public API; port-owned integer/chunk conversions preserve backend replacement freedom."),
    )

VAL_LIST_SYMBOLS = {
    "isl_val_list_add",
    "isl_val_list_alloc",
    "isl_val_list_clear",
    "isl_val_list_concat",
    "isl_val_list_copy",
    "isl_val_list_drop",
    "isl_val_list_dump",
    "isl_val_list_every",
    "isl_val_list_foreach",
    "isl_val_list_foreach_scc",
    "isl_val_list_free",
    "isl_val_list_from_val",
    "isl_val_list_get_at",
    "isl_val_list_get_ctx",
    "isl_val_list_get_val",
    "isl_val_list_insert",
    "isl_val_list_map",
    "isl_val_list_n_val",
    "isl_val_list_read_from_str",
    "isl_val_list_reverse",
    "isl_val_list_set_at",
    "isl_val_list_set_val",
    "isl_val_list_size",
    "isl_val_list_sort",
    "isl_val_list_swap",
    "isl_val_list_to_str",
    "isl_val_to_list",
    "isl_printer_print_val_list",
}
for symbol in VAL_LIST_SYMBOLS:
    add(
        symbol,
        excluded("Public isl list wrappers are replaced by Vec/iterators; generic try_sccs_by already owns SCC callback semantics."),
    )


def multi_val(
    symbol: str,
    item: str,
    signature: str,
    *,
    receiver: str,
    ownership: str | None = None,
    tuple_equation: str,
    weakening: str = "none",
    fallibility: str = "infallible",
    error_type: str = "Never",
    parameter_alignment: str = "not applicable",
    rationale: str,
) -> None:
    add(
        symbol,
        supported(
            "MultiVal<S = Dyn>",
            item,
            signature,
            receiver=receiver,
            ownership=ownership,
            tuple_equation=tuple_equation,
            weakening=weakening,
            fallibility=fallibility,
            error_type=error_type,
            parameter_alignment=parameter_alignment,
            component="space-coefficients",
            phase="1",
            oracle_id="space.multi_val",
            rationale=rationale,
        ),
    )


multi_val(
    "isl_multi_val_from_val_list",
    "from_iter",
    "pub fn from_iter(space: SetSpace<S>, values: impl IntoIterator<Item = Val>) -> MultiVal<S>",
    receiver="associated",
    tuple_equation="SetSpace<S> -> MultiVal<S>",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="An explicit typed space defines empty input and validates value count and contexts.",
)
multi_val(
    "isl_multi_val_zero",
    "zero",
    "pub fn zero(space: SetSpace<S>) -> MultiVal<S>",
    receiver="associated",
    tuple_equation="SetSpace<S> -> MultiVal<S>",
    rationale="Construct a typed zero vector from an explicit space witness.",
)
multi_val(
    "isl_multi_val_align_params",
    "align_params",
    "pub fn align_params(self, model: Space) -> MultiVal<S>",
    receiver="self",
    tuple_equation="S -> S",
    fallibility="contract panic",
    error_type="panic(contract)",
    parameter_alignment="explicit alignment to model parameter order; all parameters must be named",
    rationale="Keep the explicit alignment primitive while binary operations use the same algorithm implicitly.",
)
multi_val(
    "isl_multi_val_get_at",
    "at",
    "pub fn at(&self, pos: usize) -> Val",
    receiver="&self",
    tuple_equation="S -> Val",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="Bounds are a caller contract; the returned Val is an O(1) owned clone.",
)
multi_val(
    "isl_multi_val_get_ctx",
    "ctx",
    "pub fn ctx(&self) -> &Context",
    receiver="&self",
    tuple_equation="S -> Context",
    rationale="Borrow the retained Context.",
)
multi_val(
    "isl_multi_val_get_domain_space",
    "domain_space",
    "pub fn domain_space(&self) -> Space",
    receiver="&self",
    tuple_equation="S -> parameter Space",
    rationale="MultiVal has only a parameter domain, so no second tuple parameter is exposed.",
)
multi_val(
    "isl_multi_val_get_list",
    "iter",
    "pub fn iter(&self) -> impl ExactSizeIterator<Item = Val> + '_",
    receiver="&self",
    tuple_equation="S -> Val elements",
    rationale="A zero-allocation iterator replaces allocation of an isl_val_list wrapper.",
)
multi_val(
    "isl_multi_val_get_space",
    "space",
    "pub fn space(&self) -> Space",
    receiver="&self",
    tuple_equation="S -> dynamic Space with result tuple S",
    rationale="Return the complete owned space: from_range can turn the initial set-shaped space into a map-shaped space while S continues to describe only its result tuple.",
)
multi_val(
    "isl_multi_val_get_range_tuple_id",
    "range_tuple_id",
    "pub fn range_tuple_id(&self) -> Option<Id>",
    receiver="&self",
    tuple_equation="S -> Option<Id>",
    rationale="Semantic absence becomes Option.",
)
multi_val(
    "isl_multi_val_get_tuple_id",
    "tuple_id",
    "pub fn tuple_id(&self, tuple: SpaceTuple) -> Option<Id>",
    receiver="&self",
    tuple_equation="S -> Option<Id>",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="Tuple selection is distinct from dimensions and absence becomes Option.",
)
multi_val(
    "isl_multi_val_get_tuple_name",
    "tuple_name",
    "pub fn tuple_name(&self, tuple: SpaceTuple) -> Option<&str>",
    receiver="&self",
    tuple_equation="S -> Option<&str>",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="Borrow stored names where stable and represent absence explicitly.",
)
multi_val(
    "isl_multi_val_get_dim_id",
    "dim_id",
    "pub fn dim_id(&self, dim: SpaceDim, pos: usize) -> Option<Id>",
    receiver="&self",
    tuple_equation="S -> Option<Id>",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="MultiVal may carry a set or map space, so the dynamic space selector is applicability-checked and unnamed dimensions become Option.",
)

for symbol, item, signature in (
    ("isl_multi_val_find_dim_by_id", "find_dim_by_id", "pub fn find_dim_by_id(&self, dim: SpaceDim, id: &Id) -> Option<usize>"),
    ("isl_multi_val_find_dim_by_name", "find_dim_by_name", "pub fn find_dim_by_name(&self, dim: SpaceDim, name: &str) -> Option<usize>"),
):
    multi_val(
        symbol,
        item,
        signature,
        receiver="&self",
        tuple_equation="S -> Option<usize>",
        fallibility="contract panic",
        error_type="panic(contract)",
        rationale="C -1 absence becomes Option; selector/context errors remain contracts.",
    )
multi_val(
    "isl_multi_val_dim",
    "dim; total_dim",
    "pub fn dim(&self, dim: SpaceDim) -> usize; pub fn total_dim(&self) -> usize",
    receiver="&self",
    tuple_equation="S -> usize",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="SpaceDim preserves the C object's set-or-map shape reflection and isl_dim_all becomes count-only total_dim vocabulary.",
)
multi_val(
    "isl_multi_val_size",
    "len; is_empty",
    "pub fn len(&self) -> usize; pub fn is_empty(&self) -> bool",
    receiver="&self",
    tuple_equation="S -> usize/bool",
    rationale="Rust collection vocabulary replaces C size accessors.",
)

for symbol, item, signature, rationale in (
    ("isl_multi_val_has_range_tuple_id", "has_range_tuple_id", "pub fn has_range_tuple_id(&self) -> bool", "Specialized range presence query remains convenient."),
    ("isl_multi_val_has_tuple_id", "has_tuple_id", "pub fn has_tuple_id(&self, tuple: SpaceTuple) -> bool", "Explicit tuple selection replaces isl_dim_type."),
    ("isl_multi_val_involves_nan", "involves_nan", "pub fn involves_nan(&self) -> bool", "NaN is value-domain state, not an error."),
    ("isl_multi_val_is_zero", "is_zero", "pub fn is_zero(&self) -> bool", "Keep the exact elementwise zero predicate."),
    ("isl_multi_val_range_is_wrapping", "range_is_wrapping", "pub fn range_is_wrapping(&self) -> bool", "Runtime reflection supports dynamic range descriptors."),
):
    multi_val(
        symbol,
        item,
        signature,
        receiver="&self",
        tuple_equation="S -> bool",
        rationale=rationale,
    )
multi_val(
    "isl_multi_val_involves_dims",
    "involves_dims",
    "pub fn involves_dims(&self, dim: SpaceDim, range: impl RangeBounds<usize>) -> bool",
    receiver="&self",
    tuple_equation="S -> bool",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="Object-specific dimension ranges replace C (type, first, n) triples.",
)
for symbol, item in (
    ("isl_multi_val_is_equal", "is_equal"),
    ("isl_multi_val_plain_is_equal", "plain_is_equal"),
):
    multi_val(
        symbol,
        item,
        f"pub fn {item}(&self, other: &MultiVal<S>) -> bool",
        receiver="&self",
        tuple_equation="S x S -> bool",
        fallibility="contract panic for mixed contexts/invalid spaces",
        error_type="panic(contract)",
        rationale="Keep semantic and plain equality visibly distinct; MultiVal deliberately does not implement PartialEq.",
    )

for symbol, item in (
    ("isl_multi_val_add", "add"),
    ("isl_multi_val_sub", "sub"),
    ("isl_multi_val_min", "min"),
    ("isl_multi_val_max", "max"),
    ("isl_multi_val_mod_multi_val", "mod_floor_multi"),
    ("isl_multi_val_scale_multi_val", "scale_multi"),
    ("isl_multi_val_scale_down_multi_val", "scale_down_multi"),
):
    multi_val(
        symbol,
        item,
        f"pub fn {item}(self, other: MultiVal<S>) -> MultiVal<S>",
        receiver="self",
        tuple_equation="S x S -> S",
        fallibility="contract panic for mixed contexts/spaces",
        error_type="panic(contract)",
        parameter_alignment="implicit named-parameter alignment",
        rationale="Pairwise exact arithmetic preserves tuple descriptors and aligns named parameters once.",
    )
for symbol, item in (
    ("isl_multi_val_add_val", "add_constant"),
    ("isl_multi_val_mod_val", "mod_floor"),
    ("isl_multi_val_scale_val", "scale"),
    ("isl_multi_val_scale_down_val", "scale_down"),
):
    multi_val(
        symbol,
        item,
        f"pub fn {item}(self, value: impl IntoVal) -> MultiVal<S>",
        receiver="self",
        tuple_equation="S -> S",
        fallibility="contract panic for mixed contexts/applicability",
        error_type="panic(contract)",
        rationale="The sealed IntoVal fast path collapses scalar C variants without text or public backend types.",
    )
multi_val(
    "isl_multi_val_neg",
    "neg",
    "pub fn neg(self) -> MultiVal<S>",
    receiver="self",
    tuple_equation="S -> S",
    rationale="Elementwise negation preserves shape and exact arithmetic.",
)

for symbol, item, signature, equation, weakening in (
    ("isl_multi_val_product", "product", "pub fn product<X>(self, other: MultiVal<X>) -> MultiVal<Pair<S, X>>", "S x X -> Pair<S, X>", "none"),
    ("isl_multi_val_range_product", "range_product", "pub fn range_product<X>(self, other: MultiVal<X>) -> MultiVal<Pair<S, X>>", "S x X -> Pair<S, X>", "none"),
    ("isl_multi_val_flat_range_product", "flat_range_product", "pub fn flat_range_product<X>(self, other: MultiVal<X>) -> MultiVal<Dyn>", "S x X -> Dyn", "result tuple descriptor erased to Dyn"),
):
    multi_val(
        symbol,
        item,
        signature,
        receiver="self",
        tuple_equation=equation,
        weakening=weakening,
        fallibility="contract panic",
        error_type="panic(contract)",
        parameter_alignment="implicit named-parameter alignment",
        rationale="Preserve the result-tuple product from the C multi templates; flattening explicitly loses nested facts.",
    )

multi_val(
    "isl_multi_val_from_range",
    "from_range",
    "pub fn from_range(self) -> MultiVal<S>",
    receiver="self",
    tuple_equation="S -> S",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="Convert the internal parameter-domain form without changing the only public tuple descriptor.",
)
multi_val(
    "isl_multi_val_project_domain_on_params",
    "project_domain_on_params",
    "pub fn project_domain_on_params(self) -> MultiVal<S>",
    receiver="self",
    tuple_equation="S -> S",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="Applicability requires no dependence on internal domain dimensions; no public result-tuple fact changes.",
)
multi_val(
    "isl_multi_val_factor_range",
    "factor_range",
    "impl<A, B> MultiVal<Pair<A, B>> { pub fn factor_range(self) -> MultiVal<B>; }",
    receiver="self",
    tuple_equation="Pair<A, B> -> B",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="Typed pair extraction captures the wrapped-set case.",
)
multi_val(
    "isl_multi_val_range_factor_domain",
    "range_factor_domain",
    "impl<A, B> MultiVal<Pair<A, B>> { pub fn range_factor_domain(self) -> MultiVal<A>; }",
    receiver="self",
    tuple_equation="Pair<A, B> -> A",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="Extract the domain side of a wrapped result tuple.",
)
multi_val(
    "isl_multi_val_range_factor_range",
    "range_factor_range",
    "impl<A, B> MultiVal<Pair<A, B>> { pub fn range_factor_range(self) -> MultiVal<B>; }",
    receiver="self",
    tuple_equation="Pair<A, B> -> B",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="Extract the range side of a wrapped result tuple.",
)
multi_val(
    "isl_multi_val_flatten_range",
    "flatten_range",
    "pub fn flatten_range(self) -> MultiVal<Dyn>",
    receiver="self",
    tuple_equation="S -> Dyn",
    weakening="result tuple descriptor erased to Dyn",
    rationale="Flattening destroys nested range structure and stable semantic roles.",
)
multi_val(
    "isl_multi_val_range_splice",
    "range_splice",
    "pub fn range_splice<X>(self, pos: usize, other: MultiVal<X>) -> MultiVal<S::Weakened>",
    receiver="self",
    tuple_equation="runtime result splice -> S::Weakened",
    weakening="result tuple descriptor weakened",
    fallibility="contract panic",
    error_type="panic(contract)",
    parameter_alignment="implicit named-parameter alignment",
    rationale="Runtime splice positions cannot retain exact or known-arity claims.",
)
multi_val(
    "isl_multi_val_splice",
    "splice",
    "pub fn splice<X>(self, domain_pos: usize, range_pos: usize, other: MultiVal<X>) -> MultiVal<S::Weakened>",
    receiver="self",
    tuple_equation="runtime internal-domain/result splice -> S::Weakened",
    weakening="result tuple descriptor weakened",
    fallibility="contract panic",
    error_type="panic(contract)",
    parameter_alignment="implicit named-parameter alignment",
    rationale="The public result tuple undergoes runtime shape surgery; the internal parameter domain is not a public tuple parameter.",
)

multi_val(
    "isl_multi_val_add_dims",
    "add_params; add_domain_dims",
    "pub fn add_params(self, n: usize) -> MultiVal<S>; pub fn add_domain_dims(self, n: usize) -> MultiVal<S>",
    receiver="self",
    tuple_equation="S -> S",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="The C algorithm accepts parameter and input dimensions but rejects output insertion; side-specific methods preserve the untracked domain and the result descriptor S.",
)
multi_val(
    "isl_multi_val_insert_dims",
    "insert_params; insert_domain_dims",
    "pub fn insert_params(self, pos: usize, n: usize) -> MultiVal<S>; pub fn insert_domain_dims(self, pos: usize, n: usize) -> MultiVal<S>",
    receiver="self",
    tuple_equation="S -> S",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="Output insertion is rejected by the C algorithm; parameter/domain-specific methods expose every valid selector without a universal dimension enum.",
)
multi_val(
    "isl_multi_val_drop_dims",
    "project_out_params; project_out_domain; project_out_range",
    "pub fn project_out_params(self, range: impl RangeBounds<usize>) -> MultiVal<S>; pub fn project_out_domain(self, range: impl RangeBounds<usize>) -> MultiVal<S>; pub fn project_out_range(self, range: impl RangeBounds<usize>) -> MultiVal<S::Weakened>",
    receiver="self",
    tuple_equation="parameter/domain projection preserves S; result projection maps S -> S::Weakened",
    weakening="S weakened only for result-tuple projection",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="Side-specific methods preserve the result descriptor for parameter/domain projection and weaken it only when result dimensions are removed.",
)

multi_val(
    "isl_multi_val_set_at",
    "set_at",
    "pub fn set_at(self, pos: usize, value: impl IntoVal) -> MultiVal<S>",
    receiver="self",
    tuple_equation="S -> S",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="Element replacement preserves tuple identity and arity; IntoVal collapses scalar representations.",
)
multi_val(
    "isl_multi_val_set_dim_id",
    "set_dim_id",
    "pub fn set_dim_id<'a>(self, dim: SpaceDim, pos: usize, id: impl IntoIdArg<'a>) -> MultiVal<S>",
    receiver="self",
    tuple_equation="S -> S",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="Ordinary dimension IDs are deliberately outside tuple type facts; context and bounds remain checked.",
)
multi_val(
    "isl_multi_val_set_dim_name",
    "set_dim_name",
    "pub fn set_dim_name<'a>(self, dim: SpaceDim, pos: usize, name: impl IntoName<'a>) -> MultiVal<S>",
    receiver="self",
    tuple_equation="S -> S",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="Ordinary dimension names are deliberately outside tuple type facts.",
)
multi_val(
    "isl_multi_val_set_range_tuple_id",
    "set_range_tuple_id",
    "impl MultiVal<Dyn> { pub fn set_range_tuple_id<'a>(self, id: impl IntoIdArg<'a>) -> MultiVal<Dyn>; }",
    receiver="self",
    tuple_equation="Dyn -> Dyn",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="Changing tuple identity is available only after explicit range erasure so no Exact or Fixed claim becomes false.",
)
multi_val(
    "isl_multi_val_set_tuple_id",
    "set_tuple_id",
    "impl MultiVal<Dyn> { pub fn set_tuple_id<'a>(self, tuple: SpaceTuple, id: impl IntoIdArg<'a>) -> MultiVal<Dyn>; }",
    receiver="self",
    tuple_equation="runtime-selected tuple identity change on Dyn -> Dyn",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="A runtime tuple selector is available only after explicit full erasure.",
)
multi_val(
    "isl_multi_val_set_tuple_name",
    "set_tuple_name",
    "impl MultiVal<Dyn> { pub fn set_tuple_name<'a>(self, tuple: SpaceTuple, name: impl IntoName<'a>) -> MultiVal<Dyn>; }",
    receiver="self",
    tuple_equation="runtime-selected tuple identity change on Dyn -> Dyn",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="Tuple names participate in exact schema identity, so the operation requires explicit full erasure.",
)
multi_val(
    "isl_multi_val_reset_range_tuple_id",
    "reset_range_tuple_id",
    "impl MultiVal<Dyn> { pub fn reset_range_tuple_id(self) -> MultiVal<Dyn>; }",
    receiver="self",
    tuple_equation="Dyn -> Dyn",
    rationale="Removing range identity requires explicit range erasure so typed claims remain truthful.",
)
multi_val(
    "isl_multi_val_reset_tuple_id",
    "reset_tuple_id",
    "impl MultiVal<Dyn> { pub fn reset_tuple_id(self, tuple: SpaceTuple) -> MultiVal<Dyn>; }",
    receiver="self",
    tuple_equation="runtime-selected tuple reset on Dyn -> Dyn",
    fallibility="contract panic",
    error_type="panic(contract)",
    rationale="Runtime endpoint selection requires explicit full erasure.",
)
add(
    "isl_multi_val_reset_user",
    excluded("Removing identity tokens would create different IDs and discard owner associations; the C reset_user operation is explicitly excluded."),
)

multi_val(
    "isl_multi_val_read_from_str",
    "parse_prefix",
    "pub fn parse_prefix(ctx: &Context, text: &str) -> Result<MultiVal<Dyn>, ParseError>",
    receiver="associated(&Context)",
    tuple_equation="runtime text -> Dyn",
    fallibility="recoverable parsing",
    error_type="ParseError",
    rationale="The C-mapped method parses one dynamic value tuple and ignores trailing input; strict Parse::parse remains an explicitly Rust-only convenience.",
)
multi_val(
    "isl_multi_val_to_str",
    "Display::fmt",
    "impl<S: TupleSpec> Display for MultiVal<S>",
    receiver="trait impl",
    tuple_equation="preserves S",
    rationale="Canonical ISL text uses Display.",
)
multi_val(
    "isl_multi_val_dump",
    "dump",
    "pub fn dump(&self)",
    receiver="&self",
    ownership="borrows the value tuple",
    tuple_equation="preserves S",
    rationale="Writes the exact isl_multi_val_dump representation and trailing newline to standard error.",
)

for symbol, reason in {
    "isl_multi_val_copy": "Clone is the O(1) COW handle operation.",
    "isl_multi_val_free": "Drop replaces manual release.",
    "isl_multi_val_get_val": "Redundant C spelling is folded into MultiVal::at.",
    "isl_multi_val_set_val": "Redundant C spelling is folded into MultiVal::set_at with IntoVal.",
    "isl_printer_print_multi_val": "The generic Printer/format trait owns explicit printing; per-type entry points are redundant.",
    "isl_space_multi_val": "Constructor alias is folded into MultiVal::from_iter with an explicit typed space.",
    "isl_space_zero_multi_val": "Constructor alias is folded into MultiVal::zero with an explicit typed space.",
}.items():
    add(symbol, excluded(reason))


for symbol in (
    "isl_id_read_from_str",
    "isl_id_to_str",
    "isl_id_dump",
    "isl_val_read_from_str",
    "isl_val_to_str",
    "isl_val_dump",
):
    if DECISIONS[symbol]["status"] == "SUPPORTED":
        DECISIONS[symbol]["component"] = "syntax-format-core"


def load_columns() -> list[str]:
    schema: dict[str, Any] = json.loads(SCHEMA_PATH.read_text(encoding="utf-8"))
    return schema["api"]["columns"]


def read_rows(columns: list[str]) -> list[dict[str, str]]:
    with API_PATH.open(encoding="utf-8", newline="") as source:
        reader = csv.DictReader(source, delimiter="\t")
        if reader.fieldnames != columns:
            raise RuntimeError(f"{API_PATH}: header does not match schema")
        return list(reader)


def generic_arities(text: str, type_name: str) -> list[int]:
    """Return top-level generic argument counts for each Type<...> occurrence."""
    arities: list[int] = []
    needle = f"{type_name}<"
    start = 0
    while True:
        match = text.find(needle, start)
        if match < 0:
            return arities
        depth = 1
        commas = 0
        pos = match + len(needle)
        while pos < len(text) and depth:
            char = text[pos]
            if char == "<":
                depth += 1
            elif char == ">":
                depth -= 1
            elif char == "," and depth == 1:
                commas += 1
            pos += 1
        if depth:
            arities.append(-1)
            return arities
        arities.append(commas + 1)
        start = pos


def validate_policy(rows: list[dict[str, str]]) -> list[str]:
    errors: list[str] = []
    runtime_rows = [row for row in rows if row["review_lane"] == LANE]
    symbols = {row["c_symbol"] for row in runtime_rows}
    if len(runtime_rows) != 431:
        errors.append(f"expected 431 {LANE} rows, found {len(runtime_rows)}")
    missing = sorted(symbols - DECISIONS.keys())
    extra = sorted(DECISIONS.keys() - symbols)
    if missing or extra:
        errors.append(f"runtime decision universe differs: missing={missing!r}, extra={extra!r}")
    if Counter(value["status"] for value in DECISIONS.values()) != {
        "SUPPORTED": 279,
        "EXCLUDED": 152,
    }:
        errors.append("runtime decision status counts changed")

    forbidden_target_tokens = ("isl_", "rug::", "gmp", "*mut ", "*const ", "void *")
    component_phases = {
        "substrate": "0",
        "runtime-scalars": "0",
        "syntax-format-core": "0",
        "space-coefficients": "1",
        "core-representations": "2",
    }
    migration = json.loads(MIGRATION_PATH.read_text(encoding="utf-8"))
    authoritative_components = {
        component["id"]: str(component["phase"])
        for component in migration["components"]
    }
    for component, phase in component_phases.items():
        if authoritative_components.get(component) != phase:
            errors.append(
                f"runtime component policy differs from migration DAG for {component!r}"
            )
    for symbol, decision in DECISIONS.items():
        if decision["status"] != "SUPPORTED":
            continue
        signature = decision["target_signature"].lower()
        for token in forbidden_target_tokens:
            if token in signature:
                errors.append(f"{symbol}: forbidden C/backend token {token!r} in target signature")
        component = decision["component"]
        if component not in component_phases:
            errors.append(f"{symbol}: unknown migration component {component!r}")
        elif decision["phase"] != component_phases[component]:
            errors.append(
                f"{symbol}: phase {decision['phase']!r} does not match component {component!r}"
            )
        for token in ("IsPair", "IsAnonymous", "Self: Into<"):
            if token in decision["target_signature"]:
                errors.append(f"{symbol}: target signature invents helper bound {token!r}")
        for type_name in ("MultiId", "MultiVal"):
            arities = generic_arities(decision["target_signature"], type_name)
            if any(arity != 1 for arity in arities):
                errors.append(
                    f"{symbol}: {type_name} must carry exactly one result tuple parameter; found {arities!r}"
                )

    for prefix, target_type in (
        ("isl_multi_id_", "MultiId<S = Dyn>"),
        ("isl_multi_val_", "MultiVal<S = Dyn>"),
    ):
        for symbol, decision in DECISIONS.items():
            if not symbol.startswith(prefix) or decision["status"] != "SUPPORTED":
                continue
            if decision["target_type"] != target_type:
                errors.append(
                    f"{symbol}: target type must be the one-result-tuple model {target_type!r}"
                )

    target_owners: dict[tuple[str, str], list[str]] = {}
    for symbol, decision in DECISIONS.items():
        if decision["status"] != "SUPPORTED":
            continue
        key = (decision["target_type"], decision["target_item"])
        target_owners.setdefault(key, []).append(symbol)
    duplicates = {
        key: symbols for key, symbols in target_owners.items() if len(symbols) > 1
    }
    if duplicates:
        errors.append(f"runtime target ownership is duplicated: {duplicates!r}")

    for symbol in ("isl_multi_id_get_space", "isl_multi_val_get_space"):
        decision = DECISIONS[symbol]
        if decision["target_signature"] != "pub fn space(&self) -> Space":
            errors.append(f"{symbol}: full space can be set- or map-shaped and must remain dynamic")

    tuple_products = {
        "isl_multi_id_range_product": "S x X -> Pair<S, X>",
        "isl_multi_val_product": "S x X -> Pair<S, X>",
        "isl_multi_val_range_product": "S x X -> Pair<S, X>",
    }
    for symbol, equation in tuple_products.items():
        if DECISIONS[symbol]["tuple_equation"] != equation:
            errors.append(f"{symbol}: one-result-tuple product equation must be {equation!r}")

    multi_val_dims = {
        "isl_multi_val_add_dims": ("add_params", "add_domain_dims"),
        "isl_multi_val_insert_dims": ("insert_params", "insert_domain_dims"),
        "isl_multi_val_drop_dims": (
            "project_out_params",
            "project_out_domain",
            "project_out_range",
        ),
    }
    for symbol, methods in multi_val_dims.items():
        signature = DECISIONS[symbol]["target_signature"]
        for method in methods:
            if method not in signature:
                errors.append(f"{symbol}: missing valid C dimension behavior {method!r}")

    deprecated = {
        symbol
        for row in runtime_rows
        if "deprecated" in row["c_attributes"].split(",")
        for symbol in (row["c_symbol"],)
    }
    wrongly_supported = sorted(
        symbol for symbol in deprecated if DECISIONS[symbol]["status"] != "EXCLUDED"
    )
    if wrongly_supported:
        errors.append(f"deprecated runtime symbols are supported: {wrongly_supported!r}")

    option_stems = {
        "bound",
        "coalesce_bounded_wrapping",
        "coalesce_preserve_locals",
        "gbr_only_first",
        "pip_symmetry",
        "schedule_algorithm",
    }
    for stem in option_stems:
        for direction in ("get", "set"):
            symbol = f"isl_options_{direction}_{stem}"
            if DECISIONS[symbol]["status"] != "SUPPORTED":
                errors.append(f"{symbol}: final typed option accessor must be supported")
    for symbol in ("isl_options_get_on_error", "isl_options_set_on_error"):
        if DECISIONS[symbol]["status"] != "EXCLUDED":
            errors.append(f"{symbol}: mutable C error policy must be excluded")

    space_eq = DECISIONS["isl_space_is_equal"]
    equality_terms = ("no alignment", "context", "dimension ids ignored", "named ids")
    for term in equality_terms:
        if term not in space_eq["rationale"].lower():
            errors.append(f"isl_space_is_equal: rationale must record {term!r}")
    if space_eq["fallibility"] != "infallible" or space_eq["error_type"] != "Never":
        errors.append("isl_space_is_equal: special Eq comparison must never panic on context")

    refinement_text = " ".join(
        DECISIONS[symbol]["target_signature"]
        for symbol in ("isl_space_is_set", "isl_space_is_map")
    )
    for item in (
        "erase",
        "widen_roles",
        "try_fix_arity",
        "try_exact",
        "assume_role",
    ):
        if item not in refinement_text:
            errors.append(f"typed space refinement contract is missing {item}")

    id_native_exclusions = {
        "isl_id_get_hash",
        "isl_id_get_user",
        "isl_id_read_from_str",
        "isl_id_to_str",
        "isl_id_dump",
    }
    if any(DECISIONS[symbol]["status"] != "EXCLUDED" for symbol in id_native_exclusions):
        errors.append("C ID payload/hash/text APIs must remain excluded")
    reset_user_symbols = {
        "isl_space_reset_user",
        "isl_multi_id_reset_user",
        "isl_multi_val_reset_user",
    }
    if any(DECISIONS[symbol]["status"] != "EXCLUDED" for symbol in reset_user_symbols):
        errors.append("runtime reset_user operations must remain excluded, not token stripping")
    id_alloc = DECISIONS["isl_id_alloc"]
    if id_alloc["status"] != "SUPPORTED" or "IdToken" not in id_alloc["target_signature"]:
        errors.append("isl_id_alloc must map to IdToken factories and owner registries")

    for symbol in (
        "isl_multi_id_read_from_str",
        "isl_space_read_from_str",
        "isl_val_read_from_str",
        "isl_multi_val_read_from_str",
    ):
        decision = DECISIONS[symbol]
        if decision["error_type"] != "ParseError" or "Parse" not in decision["target_signature"]:
            errors.append(f"{symbol}: runtime parser must use ParseError")
        if "macro" in decision["target_signature"].lower():
            errors.append(f"{symbol}: v1 target signature must not expose a literal macro")

    excluded_prefixes = ("isl_id_list_", "isl_val_list_", "isl_id_to_id_")
    for symbol, decision in DECISIONS.items():
        if symbol.startswith(excluded_prefixes) and symbol != "isl_id_list_foreach_scc":
            if decision["status"] != "EXCLUDED":
                errors.append(f"{symbol}: public list/hmap wrapper must be excluded")
    for symbol in (
        "isl_val_from_gmp",
        "isl_val_get_den_gmp",
        "isl_val_get_num_gmp",
        "isl_val_int_from_gmp",
    ):
        if DECISIONS[symbol]["status"] != "EXCLUDED":
            errors.append(f"{symbol}: backend-specific API must be excluded")
    return errors


def compare_rows(rows: list[dict[str, str]]) -> list[str]:
    errors: list[str] = []
    for line_number, row in enumerate(rows, start=2):
        if row["review_lane"] != LANE:
            continue
        expected = DECISIONS[row["c_symbol"]]
        for field in DECISION_FIELDS:
            if row[field] != expected[field]:
                errors.append(
                    f"{API_PATH}:{line_number}: {row['c_symbol']} field {field} differs: "
                    f"expected {expected[field]!r}, found {row[field]!r}"
                )
    by_symbol = {row["c_symbol"]: row for row in rows if row["review_lane"] == LANE}
    for symbol, expected in REPLACEMENT_OVERRIDES.items():
        if by_symbol[symbol]["replacement_ids"] != expected:
            errors.append(
                f"{API_PATH}: {symbol} replacement_ids differs: "
                f"expected {expected!r}, found {by_symbol[symbol]['replacement_ids']!r}"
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
        help="write the reviewed API-runtime decisions into api.tsv",
    )
    arguments = parser.parse_args()
    try:
        columns = load_columns()
        rows = read_rows(columns)
        errors = validate_policy(rows)
        if arguments.write and not errors:
            for row in rows:
                if row["review_lane"] == LANE:
                    row.update(DECISIONS[row["c_symbol"]])
                    if row["c_symbol"] in REPLACEMENT_OVERRIDES:
                        row["replacement_ids"] = REPLACEMENT_OVERRIDES[row["c_symbol"]]
            write_rows(columns, rows)
        elif not arguments.write:
            errors.extend(compare_rows(rows))
        if errors:
            for error in errors:
                print(error, file=sys.stderr)
            return 1
        counts = Counter(value["status"] for value in DECISIONS.values())
        action = "wrote" if arguments.write else "verified"
        print(
            f"{action} 431 API-runtime decisions "
            f"(SUPPORTED={counts['SUPPORTED']}, EXCLUDED={counts['EXCLUDED']})"
        )
        return 0
    except (OSError, RuntimeError, KeyError, json.JSONDecodeError) as error:
        print(error, file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
