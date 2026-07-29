#!/usr/bin/env python3
"""Populate and review dependency-ordered Gate-A API-high decisions."""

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
LANE = "API-high"
EXPECTED_LANE_ROWS = 879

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
        raise RuntimeError(f"duplicate high-level decision for {symbol}")
    DECISIONS[symbol] = decision


def flow(
    symbol: str,
    target_type: str,
    item: str,
    signature: str,
    *,
    receiver: str,
    ownership: str,
    tuple_equation: str,
    rationale: str,
    fallibility: str = "infallible",
    error_type: str = "Never",
    parameter_alignment: str = "not applicable",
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
            component="flow",
            phase="7",
            oracle_id="flow.union",
            rationale=rationale,
        ),
    )


flow(
    "isl_union_access_info_from_sink",
    "UnionAccessInfo<S = Dyn, A = Dyn>",
    "from_sink",
    "pub fn from_sink(sink: UnionMap<S, A>) -> UnionAccessInfo<S, A>",
    receiver="associated",
    ownership="consumes the sink relation; returns an owned builder",
    tuple_equation="sink accesses S -> A establish UnionAccessInfo<S, A>",
    rationale="The typed consuming builder starts from the mandatory sink accesses.",
)
for stem, item, label in (
    ("must_source", "set_must_source", "definite source"),
    ("may_source", "set_may_source", "possible source"),
    ("kill", "set_kill", "kill"),
):
    flow(
        f"isl_union_access_info_set_{stem}",
        "UnionAccessInfo<S = Dyn, A = Dyn>",
        item,
        f"pub fn {item}(self, accesses: UnionMap<S, A>) -> Self",
        receiver="self",
        ownership=f"consumes the builder and {label} accesses; returns the updated builder",
        tuple_equation="all access relations preserve the shared S -> A equation",
        fallibility="contract panic",
        error_type="panic(context/tuple contract)",
        rationale=f"The {label} relation is a direct stage in the typed flow builder.",
    )
flow(
    "isl_union_access_info_set_schedule",
    "UnionAccessInfo<S = Dyn, A = Dyn>",
    "set_schedule",
    "pub fn set_schedule(self, schedule: Schedule<S>) -> Self",
    receiver="self",
    ownership="consumes the builder and schedule; returns the updated builder",
    tuple_equation="the schedule domain and access statement tuple share S",
    fallibility="contract panic",
    error_type="panic(context/domain contract)",
    rationale="A typed Schedule<S> is the preferred ordering input for the flow engine.",
)
flow(
    "isl_union_access_info_set_schedule_map",
    "UnionAccessInfo<S = Dyn, A = Dyn>",
    "set_schedule_map",
    "pub fn set_schedule_map<T: TupleSpec>(self, schedule: UnionMap<S, T>) -> Self",
    receiver="self",
    ownership="consumes the builder and schedule map; returns the updated builder",
    tuple_equation="schedule maps the shared statement tuple S to an independent time tuple T",
    fallibility="contract panic",
    error_type="panic(context/domain contract)",
    rationale="The lower-level schedule-map input retains its independent schedule-vector tuple.",
)
flow(
    "isl_union_access_info_compute_flow",
    "UnionAccessInfo<S = Dyn, A = Dyn>",
    "compute_flow",
    "pub fn compute_flow(self) -> UnionFlow<S, A>",
    receiver="self",
    ownership="consumes the complete builder; returns owned dependence results",
    tuple_equation="accesses S -> A produce dependences S -> S and unmatched accesses S -> A",
    fallibility="contract/internal panic; cancellation/work-budget unwind",
    error_type="panic(contract/internal); Cancelled at the active Context scope",
    parameter_alignment="automatically aligns named parameters across accesses and schedule before analysis",
    rationale="The modern engine is a consuming terminal builder operation with no C out-parameters.",
)
flow(
    "isl_union_access_info_get_ctx",
    "UnionAccessInfo<S = Dyn, A = Dyn>",
    "ctx",
    "pub fn ctx(&self) -> &Context",
    receiver="&self",
    ownership="borrows the builder and its retained Context",
    tuple_equation="S -> A -> Context",
    rationale="Borrow the context retained by the builder's access relations.",
)
flow(
    "isl_union_access_info_to_str",
    "UnionAccessInfo<S = Dyn, A = Dyn>",
    "Display::fmt",
    "impl<S: TupleSpec, A: TupleSpec> Display for UnionAccessInfo<S, A>",
    receiver="trait impl",
    ownership="formatting borrows the builder",
    tuple_equation="preserves S -> A",
    rationale="Canonical flow-configuration text uses Display; explicit styles use Printer.",
)

flow(
    "isl_union_flow_get_ctx",
    "UnionFlow<S = Dyn, A = Dyn>",
    "ctx",
    "pub fn ctx(&self) -> &Context",
    receiver="&self",
    ownership="borrows the results and their retained Context",
    tuple_equation="S/A -> Context",
    rationale="Borrow the context shared by the stored dependence relations.",
)
for stem, item, label in (
    ("must", "must_dependence", "definite"),
    ("may", "may_dependence", "possible including definite"),
):
    flow(
        f"isl_union_flow_get_{stem}_dependence",
        "UnionFlow<S = Dyn, A = Dyn>",
        item,
        f"pub fn {item}(&self) -> UnionMap<S, S>",
        receiver="&self",
        ownership="borrows the results; returns an owned relation handle",
        tuple_equation="source statement S -> sink statement S; accessed A is factored out",
        rationale=f"Return the {label} dependences in their ordinary statement-to-statement form.",
    )
    flow(
        f"isl_union_flow_get_full_{stem}_dependence",
        "UnionFlow<S = Dyn, A = Dyn>",
        f"full_{item}",
        f"pub fn full_{item}(&self) -> UnionMap<S, Pair<S, A>>",
        receiver="&self",
        ownership="borrows the results; returns an owned relation handle",
        tuple_equation="source statement S -> Pair<sink statement S, accessed element A>",
        rationale=f"The full {label} dependence retains the accessed element in the wrapped range.",
    )
for stem, item, label in (
    ("must", "must_no_source", "definitely"),
    ("may", "may_no_source", "possibly, including definitely"),
):
    flow(
        f"isl_union_flow_get_{stem}_no_source",
        "UnionFlow<S = Dyn, A = Dyn>",
        item,
        f"pub fn {item}(&self) -> UnionMap<S, A>",
        receiver="&self",
        ownership="borrows the results; returns an owned access relation handle",
        tuple_equation="unmatched sink accesses preserve S -> A",
        rationale=f"Return sink accesses for which {label} no preceding source exists.",
    )
flow(
    "isl_union_flow_to_str",
    "UnionFlow<S = Dyn, A = Dyn>",
    "Display::fmt",
    "impl<S: TupleSpec, A: TupleSpec> Display for UnionFlow<S, A>",
    receiver="trait impl",
    ownership="formatting borrows the results",
    tuple_equation="preserves dependence S and access A descriptors",
    rationale="Canonical flow-format YAML uses Display; explicit styles use Printer.",
)

for symbol, rationale in {
    "isl_union_access_info_copy": "Clone replaces the C copy operation.",
    "isl_union_access_info_free": "Drop replaces manual release.",
    "isl_union_access_info_read_from_file": "Raw FILE input is replaced by parsing from Rust strings/readers.",
    "isl_union_flow_copy": "Clone replaces the C copy operation.",
    "isl_union_flow_free": "Drop replaces manual release.",
    "isl_printer_print_union_access_info": "The generic Printer::print dispatch owns explicit flow-builder printing.",
    "isl_printer_print_union_flow": "The generic Printer::print dispatch owns explicit flow-result printing.",
    "isl_access_info_add_source": "The callback-based access_info/flow API is explicitly superseded by UnionAccessInfo.",
    "isl_access_info_alloc": "The callback-based access_info/flow API is explicitly superseded by UnionAccessInfo.",
    "isl_access_info_compute_flow": "The callback-based access_info/flow API is explicitly superseded by UnionAccessInfo.",
    "isl_access_info_free": "The callback-based access_info/flow API is explicitly superseded by UnionAccessInfo.",
    "isl_access_info_get_ctx": "The callback-based access_info/flow API is explicitly superseded by UnionAccessInfo.",
    "isl_access_info_set_restrict": "The callback restriction hook is explicitly superseded by the modern union flow engine.",
    "isl_flow_foreach": "The legacy callback result traversal is explicitly superseded by UnionFlow relation getters.",
    "isl_flow_free": "The legacy callback result object is explicitly superseded by UnionFlow.",
    "isl_flow_get_ctx": "The legacy callback result object is explicitly superseded by UnionFlow.",
    "isl_flow_get_no_source": "The legacy result getter is explicitly superseded by UnionFlow::must_no_source/may_no_source.",
    "isl_restriction_empty": "Legacy callback-flow restrictions are explicitly not ported.",
    "isl_restriction_free": "Legacy callback-flow restrictions are explicitly not ported.",
    "isl_restriction_get_ctx": "Legacy callback-flow restrictions are explicitly not ported.",
    "isl_restriction_input": "Legacy callback-flow restrictions are explicitly not ported.",
    "isl_restriction_none": "Legacy callback-flow restrictions are explicitly not ported.",
    "isl_restriction_output": "Legacy callback-flow restrictions are explicitly not ported.",
    "isl_union_map_compute_flow": "The eight-argument compatibility function is explicitly superseded by the UnionAccessInfo builder.",
}.items():
    add(symbol, excluded(rationale))


def printer(
    symbol: str,
    item: str,
    signature: str,
    *,
    receiver: str,
    ownership: str,
    fallibility: str = "infallible",
    error_type: str = "Never",
    rationale: str,
) -> None:
    add(
        symbol,
        supported(
            "Printer<W>",
            item,
            signature,
            receiver=receiver,
            ownership=ownership,
            tuple_equation="not applicable",
            fallibility=fallibility,
            error_type=error_type,
            component="printer-stream",
            phase="8",
            oracle_id="io.printer",
            rationale=rationale,
        ),
    )


printer(
    "isl_printer_to_str",
    "to_string",
    "pub fn to_string(ctx: &Context) -> Printer<StringTarget>",
    receiver="associated",
    ownership="borrows Context; returns an owned string-target printer",
    rationale="Construct the design's explicit multi-format string printer.",
)
printer(
    "isl_printer_to_file",
    "to_writer",
    "pub fn to_writer<W: io::Write>(ctx: &Context, writer: W) -> Printer<W>",
    receiver="associated",
    ownership="borrows Context and takes the writer by value; callers retain a target by passing &mut W, while an owned W is consumed",
    rationale="A generic io::Write target replaces raw FILE ownership and error handling.",
)
printer(
    "isl_printer_get_ctx",
    "ctx",
    "pub fn ctx(&self) -> &Context",
    receiver="&self",
    ownership="borrows the printer and its retained Context",
    rationale="Borrow the Context retained by the printer.",
)
printer(
    "isl_printer_set_output_format",
    "format",
    "pub fn format(self, format: Format) -> Self",
    receiver="self",
    ownership="consumes and returns the configured printer",
    rationale="A typed consuming builder replaces integer output-format constants.",
)
printer(
    "isl_printer_get_output_format",
    "output_format",
    "pub fn output_format(&self) -> Format",
    receiver="&self",
    ownership="borrows the printer",
    rationale="Expose the current typed output format for reusable printer pipelines.",
)
printer(
    "isl_printer_set_yaml_style",
    "yaml_style",
    "pub fn yaml_style(self, style: YamlStyle) -> Self",
    receiver="self",
    ownership="consumes and returns the configured printer",
    rationale="A typed consuming builder replaces integer YAML-style constants.",
)
printer(
    "isl_printer_get_yaml_style",
    "current_yaml_style",
    "pub fn current_yaml_style(&self) -> YamlStyle",
    receiver="&self",
    ownership="borrows the printer",
    rationale="Expose the selected schedule/flow YAML layout as a typed value.",
)
printer(
    "isl_printer_flush",
    "flush",
    "pub fn flush(&mut self) -> Result<(), PrintError<Infallible>>",
    receiver="&mut self",
    ownership="mutably borrows the printer and preserves the target",
    fallibility="explicit output error",
    error_type="PrintError<Infallible>",
    rationale="Tool-grade streaming output must surface target flush failures.",
)
printer(
    "isl_printer_get_str",
    "finish",
    "pub fn finish(self) -> Result<String, PrintError<Infallible>>",
    receiver="self (Printer<StringTarget>)",
    ownership="consumes the string printer; returns its completed UTF-8 output",
    fallibility="unsupported-format error",
    error_type="PrintError<Infallible>",
    rationale="Finishing a string target returns the accumulated text and reports unsupported formats.",
)

for symbol, rationale in {
    "isl_printer_free": "Drop replaces manual release; finish is an explicit target-specific terminal operation.",
    "isl_printer_get_file": "Generic io::Write targets deliberately expose no raw FILE pointer.",
    "isl_printer_get_note": "Printer notes are C implementation annotations, not part of the final tool-grade surface.",
    "isl_printer_has_note": "Printer notes are C implementation annotations, not part of the final tool-grade surface.",
    "isl_printer_set_note": "Printer notes are C implementation annotations, not part of the final tool-grade surface.",
    "isl_printer_end_line": "Low-level formatter line control remains private implementation machinery.",
    "isl_printer_start_line": "Low-level formatter line control remains private implementation machinery.",
    "isl_printer_indent": "Low-level formatter indentation remains private implementation machinery.",
    "isl_printer_set_indent": "Low-level formatter indentation remains private implementation machinery.",
    "isl_printer_set_indent_prefix": "Low-level formatter indentation remains private implementation machinery.",
    "isl_printer_set_prefix": "Low-level formatter prefix state remains private implementation machinery.",
    "isl_printer_set_suffix": "Low-level formatter suffix state remains private implementation machinery.",
    "isl_printer_set_isl_int_width": "Backend integer-width formatting is not a public representation-independent option.",
    "isl_printer_print_double": "Raw token emission remains private; Printer::print accepts semantic ISL values.",
    "isl_printer_print_int": "Raw token emission remains private; Printer::print accepts semantic ISL values.",
    "isl_printer_print_str": "Raw token emission remains private; generic io::Write handles arbitrary text.",
    "isl_printer_print_id_to_ast_expr": "Public generated hmap wrappers are replaced by inert HashMap values.",
    "isl_printer_print_id_to_id": "Public generated hmap wrappers are replaced by inert HashMap values.",
    "isl_printer_print_id_to_pw_aff": "Public generated hmap wrappers are replaced by inert HashMap values.",
    "isl_printer_print_map_to_basic_set": "Public generated hmap wrappers are replaced by inert HashMap values.",
    "isl_printer_yaml_end_mapping": "Raw YAML event emission remains private to schedule/flow formatters.",
    "isl_printer_yaml_end_sequence": "Raw YAML event emission remains private to schedule/flow formatters.",
    "isl_printer_yaml_next": "Raw YAML event emission remains private to schedule/flow formatters.",
    "isl_printer_yaml_start_mapping": "Raw YAML event emission remains private to schedule/flow formatters.",
    "isl_printer_yaml_start_sequence": "Raw YAML event emission remains private to schedule/flow formatters.",
}.items():
    add(symbol, excluded(rationale))


add(
    "isl_stream_read_obj",
    supported(
        "stream::Value",
        "parse",
        "#[cfg(feature = \"stream\")] pub fn parse(ctx: &Context, input: &str) -> Result<Value, ParseError>",
        receiver="associated",
        ownership="borrows Context/input; returns an owned dynamic value",
        tuple_equation="dynamic tuple descriptors are checked by the parsed Value variant",
        fallibility="structured parse error",
        error_type="ParseError",
        feature="stream",
        component="printer-stream",
        phase="8",
        oracle_id="io.stream-value",
        rationale="The dynamic isl_obj vtable becomes one exhaustive Value enum parse boundary.",
    ),
)

STREAM_INTERNAL_SYMBOLS = {
    "isl_stream_eat",
    "isl_stream_eat_if_available",
    "isl_stream_error",
    "isl_stream_flush_tokens",
    "isl_stream_free",
    "isl_stream_get_ctx",
    "isl_stream_is_empty",
    "isl_stream_new_file",
    "isl_stream_new_str",
    "isl_stream_next_token",
    "isl_stream_next_token_is",
    "isl_stream_next_token_on_same_line",
    "isl_stream_push_token",
    "isl_stream_read_ident_if_available",
    "isl_stream_register_keyword",
    "isl_stream_skip_line",
    "isl_stream_yaml_next",
    "isl_stream_yaml_read_end_mapping",
    "isl_stream_yaml_read_end_sequence",
    "isl_stream_yaml_read_start_mapping",
    "isl_stream_yaml_read_start_sequence",
    "isl_token_free",
    "isl_token_get_str",
    "isl_token_get_type",
    "isl_token_get_val",
    "isl_token_has_str",
}
for symbol in STREAM_INTERNAL_SYMBOLS:
    add(symbol, excluded("Tokenization and YAML parser events remain private reusable parser infrastructure."))
for symbol in {
    "isl_stream_read_basic_set",
    "isl_stream_read_id",
    "isl_stream_read_map",
    "isl_stream_read_multi_aff",
    "isl_stream_read_multi_val",
    "isl_stream_read_pw_qpolynomial",
    "isl_stream_read_schedule",
    "isl_stream_read_set",
    "isl_stream_read_union_map",
    "isl_stream_read_union_set",
    "isl_stream_read_val",
}:
    add(symbol, excluded("Each concrete type owns parse(ctx, input); the public stream feature is only dynamic Value parsing."))


for symbol in {
    "isl_id_to_ast_expr_alloc",
    "isl_id_to_ast_expr_copy",
    "isl_id_to_ast_expr_drop",
    "isl_id_to_ast_expr_dump",
    "isl_id_to_ast_expr_every",
    "isl_id_to_ast_expr_foreach",
    "isl_id_to_ast_expr_free",
    "isl_id_to_ast_expr_get",
    "isl_id_to_ast_expr_get_ctx",
    "isl_id_to_ast_expr_has",
    "isl_id_to_ast_expr_is_equal",
    "isl_id_to_ast_expr_read_from_str",
    "isl_id_to_ast_expr_set",
    "isl_id_to_ast_expr_to_str",
    "isl_id_to_ast_expr_try_get",
}:
    add(
        symbol,
        excluded(
            "The generated public wrapper is replaced by HashMap<Id, AstExpr>; context is checked only when an ISL operation consumes the inert dictionary."
        ),
    )


def ast_model(
    symbol: str,
    target_type: str,
    item: str,
    signature: str,
    *,
    receiver: str,
    ownership: str,
    rationale: str,
    fallibility: str = "infallible",
    error_type: str = "Never",
    callback_behavior: str = "none",
    user_error_behavior: str = "not applicable",
) -> None:
    add(
        symbol,
        supported(
            target_type,
            item,
            signature,
            receiver=receiver,
            ownership=ownership,
            tuple_equation="not applicable; AST nodes and expressions have no stable tuple descriptor",
            fallibility=fallibility,
            error_type=error_type,
            callback_behavior=callback_behavior,
            user_error_behavior=user_error_behavior,
            component="ast-model",
            phase="6",
            oracle_id="ast.model",
            rationale=rationale,
        ),
    )


for stem, item, label in (
    ("add", "add", "addition"),
    ("sub", "sub", "subtraction"),
    ("mul", "mul", "multiplication"),
    ("div", "div", "truncating division"),
    ("pdiv_q", "positive_div_quotient", "non-negative dividend quotient"),
    ("pdiv_r", "positive_div_remainder", "non-negative dividend remainder"),
    ("and", "and", "eager conjunction"),
    ("and_then", "and_then", "short-circuit conjunction"),
    ("or", "or", "eager disjunction"),
    ("or_else", "or_else", "short-circuit disjunction"),
    ("eq", "equal_to", "equality comparison"),
    ("le", "less_or_equal", "less-than-or-equal comparison"),
    ("lt", "less_than", "less-than comparison"),
    ("ge", "greater_or_equal", "greater-than-or-equal comparison"),
    ("gt", "greater_than", "greater-than comparison"),
):
    ast_model(
        f"isl_ast_expr_{stem}",
        "AstExpr",
        item,
        f"pub fn {item}(self, rhs: AstExpr) -> AstExpr",
        receiver="self",
        ownership="consumes both expressions; returns an owned operation expression",
        fallibility="contract panic",
        error_type="panic(context/operand contract)",
        rationale=f"Keep the C AST {label} constructor as an explicit consuming expression operation.",
    )
for stem, item, label in (
    ("neg", "negate", "arithmetic negation"),
    ("address_of", "address_of", "address-of"),
):
    ast_model(
        f"isl_ast_expr_{stem}",
        "AstExpr",
        item,
        f"pub fn {item}(self) -> AstExpr",
        receiver="self",
        ownership="consumes the operand; returns an owned operation expression",
        rationale=f"Keep the C AST {label} constructor as an explicit consuming expression operation.",
    )
for stem, item, argument, label in (
    ("access", "access", "indices", "array access"),
    ("call", "call", "arguments", "function call"),
):
    ast_model(
        f"isl_ast_expr_{stem}",
        "AstExpr",
        item,
        f"pub fn {item}(self, {argument}: impl IntoIterator<Item = AstExpr>) -> AstExpr",
        receiver="self",
        ownership=f"consumes the base expression and all {argument}; returns an owned operation expression",
        fallibility="contract panic",
        error_type="panic(context contract)",
        rationale=f"An IntoIterator replaces the generated expression-list wrapper for {label} construction.",
    )
for stem, item, value_type in (
    ("val", "from_val", "Val"),
    ("id", "from_id", "Id"),
):
    ast_model(
        f"isl_ast_expr_from_{stem}",
        "AstExpr",
        item,
        f"pub fn {item}(value: {value_type}) -> AstExpr",
        receiver="associated",
        ownership=f"consumes {value_type}; returns an owned leaf expression",
        rationale=f"Construct the corresponding AST leaf directly from an owned {value_type}.",
    )

ast_model(
    "isl_ast_expr_get_ctx",
    "AstExpr",
    "ctx",
    "pub fn ctx(&self) -> &Context",
    receiver="&self",
    ownership="borrows the expression and its retained Context",
    rationale="Borrow the Context retained by the AST expression.",
)
ast_model(
    "isl_ast_expr_get_type",
    "AstExpr",
    "view; into_kind; try_into_op; try_into_id; try_into_int",
    "pub fn view(&self) -> AstExprView<'_>; pub fn into_kind(self) -> AstExprOwned; pub fn try_into_op(self) -> Result<OpExpr, KindDowncastError<AstExpr, AstExprKind>>; pub fn try_into_id(self) -> Result<IdExpr, KindDowncastError<AstExpr, AstExprKind>>; pub fn try_into_int(self) -> Result<IntExpr, KindDowncastError<AstExpr, AstExprKind>>",
    receiver="&self / self",
    ownership="view borrows; owned dispatch/downcasts consume and preserve the original value on mismatch",
    fallibility="explicit owned kind downcast",
    error_type="KindDowncastError<AstExpr, AstExprKind>",
    rationale="One exhaustive borrowed/owned kind surface replaces integer tags and unchecked kind-gated calls.",
)
ast_model(
    "isl_ast_expr_id_get_id",
    "IdExprRef<'a>",
    "id",
    "pub fn id(&self) -> Id",
    receiver="&self",
    ownership="borrows the refined expression; returns an owned O(1) Id handle",
    rationale="Opaque storage cannot promise an interior Id borrow, so the refined getter returns a handle clone.",
)
ast_model(
    "isl_ast_expr_int_get_val",
    "IntExprRef<'a>",
    "value",
    "pub fn value(&self) -> Val",
    receiver="&self",
    ownership="borrows the refined expression; returns an owned O(1) Val handle",
    rationale="Opaque storage cannot promise an interior Val borrow, so the refined getter returns a handle clone.",
)
ast_model(
    "isl_ast_expr_op_get_type",
    "OpExprRef<'a>",
    "op",
    "pub fn op(&self) -> AstOp",
    receiver="&self",
    ownership="borrows the refined operation expression",
    rationale="The exhaustive 26-case AstOp enum replaces the C operation tag.",
)
ast_model(
    "isl_ast_expr_op_get_n_arg",
    "OpExprRef<'a>",
    "n_args",
    "pub fn n_args(&self) -> usize",
    receiver="&self",
    ownership="borrows the refined operation expression",
    rationale="Expose the materialized argument count as usize.",
)
ast_model(
    "isl_ast_expr_op_get_arg",
    "OpExprRef<'a>",
    "arg",
    "pub fn arg(&self, pos: usize) -> AstExpr",
    receiver="&self",
    ownership="borrows the refined operation expression; returns an owned expression handle",
    fallibility="contract panic",
    error_type="panic(bounds contract)",
    rationale="The refined view makes operation-kind applicability explicit; the position remains a caller contract.",
)
ast_model(
    "isl_ast_expr_set_op_arg",
    "OpExpr",
    "set_arg",
    "pub fn set_arg(self, pos: usize, argument: AstExpr) -> OpExpr",
    receiver="self",
    ownership="consumes the owned refinement and replacement argument; returns the refined result",
    fallibility="contract panic",
    error_type="panic(context/bounds contract)",
    rationale="Kind refinement makes the consuming argument rewrite statically applicable.",
)
ast_model(
    "isl_ast_expr_is_equal",
    "AstExpr",
    "PartialEq::eq; Eq",
    "impl PartialEq for AstExpr; impl Eq for AstExpr",
    receiver="trait impl",
    ownership="comparison borrows both expressions",
    rationale="Structural AST equality is the ordinary Rust equality relation.",
)
ast_model(
    "isl_ast_expr_substitute_ids",
    "AstExpr",
    "substitute_ids",
    "pub fn substitute_ids(self, substitutions: &HashMap<Id, AstExpr>) -> AstExpr",
    receiver="self",
    ownership="consumes the expression and borrows the inert substitution dictionary",
    fallibility="contract panic",
    error_type="panic(context contract)",
    rationale="HashMap replaces the generated id_to_ast_expr wrapper; context is validated at this ISL boundary.",
)
ast_model(
    "isl_ast_expr_foreach_ast_expr_op_type",
    "AstExpr",
    "required_macros",
    "pub fn required_macros(&self) -> impl Iterator<Item = AstOp> + '_",
    receiver="&self",
    ownership="borrows the expression for the immediate unique operation scan",
    rationale="An iterator replaces the callback over C-operation kinds requiring helper macros.",
)
ast_model(
    "isl_ast_expr_to_C_str",
    "AstExpr",
    "Display::fmt",
    "impl Display for AstExpr",
    receiver="trait impl",
    ownership="formatting borrows the expression",
    rationale="The frozen AST exception makes Display emit C expression syntax.",
)
ast_model(
    "isl_ast_expr_dump",
    "AstExpr",
    "Debug::fmt",
    "impl Debug for AstExpr",
    receiver="trait impl",
    ownership="formatting borrows the expression",
    rationale="Typed diagnostic formatting replaces the stderr dump function.",
)

def ast_printer(
    symbol: str,
    target_type: str,
    item: str,
    signature: str,
    *,
    receiver: str,
    ownership: str,
    rationale: str,
    fallibility: str = "infallible",
    error_type: str = "Never",
    callback_behavior: str = "none",
    user_error_behavior: str = "not applicable",
) -> None:
    add(
        symbol,
        supported(
            target_type,
            item,
            signature,
            receiver=receiver,
            ownership=ownership,
            tuple_equation="not applicable",
            fallibility=fallibility,
            error_type=error_type,
            callback_behavior=callback_behavior,
            user_error_behavior=user_error_behavior,
            component="printer-stream",
            phase="8",
            oracle_id="io.ast-print",
            rationale=rationale,
        ),
    )


ast_printer(
    "isl_ast_expr_op_type_set_print_name",
    "Printer<W>",
    "ast_op_name",
    "pub fn ast_op_name(self, op: AstOp, name: impl Into<String>) -> Self",
    receiver="self",
    ownership="consumes and returns the configured printer; owns the custom spelling",
    rationale="Typed AstOp customization replaces the integer-tag printer note API.",
)
ast_printer(
    "isl_ast_expr_op_type_print_macro",
    "Printer<W>",
    "print_ast_macro",
    "pub fn print_ast_macro(&mut self, op: AstOp) -> Result<&mut Self, PrintError<Infallible>>",
    receiver="&mut self",
    ownership="mutably borrows the printer and preserves its output target",
    fallibility="explicit output/unsupported-format error",
    error_type="PrintError<Infallible>",
    rationale="Emit the helper definition for a typed AST operation through the tool-grade printer.",
)

for symbol, rationale in {
    "isl_ast_expr_copy": "Clone replaces the C copy operation.",
    "isl_ast_expr_free": "Drop replaces manual release.",
    "isl_ast_expr_get_id": "IdExprRef::id owns the checked kind-specific getter; this is the unchecked compatibility spelling.",
    "isl_ast_expr_get_val": "IntExprRef::value owns the checked kind-specific getter; this is the unchecked compatibility spelling.",
    "isl_ast_expr_get_op_type": "OpExprRef::op owns the checked kind-specific getter; this is the unchecked compatibility spelling.",
    "isl_ast_expr_get_op_n_arg": "OpExprRef::n_args owns the checked kind-specific getter; this is the unchecked compatibility spelling.",
    "isl_ast_expr_get_op_arg": "OpExprRef::arg owns the checked kind-specific getter; this is the unchecked compatibility spelling.",
    "isl_ast_expr_foreach_ast_op_type": "required_macros is the iterator replacement; this is an exact C alias.",
    "isl_ast_op_type_set_print_name": "Printer::ast_op_name owns the typed operation-name customization; this is an exact C alias.",
    "isl_ast_op_type_print_macro": "Printer::print_ast_macro owns typed macro emission; this is an exact C alias.",
    "isl_ast_expr_print_macros": "required_macros plus Printer::print_ast_macro provides the composable iterator form.",
    "isl_ast_expr_to_list": "A singleton Vec<AstExpr> replaces the generated list conversion.",
    "isl_ast_expr_to_str": "Printer with Format::Isl owns the YAML interchange representation; Display is deliberately C expression syntax.",
}.items():
    add(symbol, excluded(rationale))

for symbol in {
    "isl_ast_expr_list_add",
    "isl_ast_expr_list_alloc",
    "isl_ast_expr_list_clear",
    "isl_ast_expr_list_concat",
    "isl_ast_expr_list_copy",
    "isl_ast_expr_list_drop",
    "isl_ast_expr_list_dump",
    "isl_ast_expr_list_every",
    "isl_ast_expr_list_foreach",
    "isl_ast_expr_list_foreach_scc",
    "isl_ast_expr_list_free",
    "isl_ast_expr_list_from_ast_expr",
    "isl_ast_expr_list_get_ast_expr",
    "isl_ast_expr_list_get_at",
    "isl_ast_expr_list_get_ctx",
    "isl_ast_expr_list_insert",
    "isl_ast_expr_list_map",
    "isl_ast_expr_list_n_ast_expr",
    "isl_ast_expr_list_reverse",
    "isl_ast_expr_list_set_ast_expr",
    "isl_ast_expr_list_set_at",
    "isl_ast_expr_list_size",
    "isl_ast_expr_list_sort",
    "isl_ast_expr_list_swap",
    "isl_ast_expr_list_to_str",
}:
    add(symbol, excluded("Vec<AstExpr>, slices, iterators, and standard collection algorithms replace the generated public list wrapper."))


ast_model(
    "isl_ast_node_user_from_expr",
    "AstNode",
    "user",
    "pub fn user(expression: AstExpr) -> AstNode",
    receiver="associated",
    ownership="consumes the expression; returns an owned user node",
    rationale="Construct the public user-node variant from its expression payload.",
)
ast_model(
    "isl_ast_node_block_from_children",
    "AstNode",
    "block",
    "pub fn block(children: impl IntoIterator<Item = AstNode>) -> AstNode",
    receiver="associated",
    ownership="consumes all children; returns an owned block node",
    fallibility="contract panic",
    error_type="panic(context contract)",
    rationale="An IntoIterator replaces the generated node-list wrapper for block construction.",
)
ast_model(
    "isl_ast_node_get_ctx",
    "AstNode",
    "ctx",
    "pub fn ctx(&self) -> &Context",
    receiver="&self",
    ownership="borrows the node and its retained Context",
    rationale="Borrow the Context retained by the AST node.",
)
ast_model(
    "isl_ast_node_get_type",
    "AstNode",
    "view; into_kind; try_into_for; try_into_if; try_into_block; try_into_mark; try_into_user",
    "pub fn view(&self) -> AstNodeView<'_>; pub fn into_kind(self) -> AstNodeOwned; pub fn try_into_for(self) -> Result<ForNode, KindDowncastError<AstNode, AstNodeKind>>; pub fn try_into_if(self) -> Result<IfNode, KindDowncastError<AstNode, AstNodeKind>>; pub fn try_into_block(self) -> Result<BlockNode, KindDowncastError<AstNode, AstNodeKind>>; pub fn try_into_mark(self) -> Result<MarkNode, KindDowncastError<AstNode, AstNodeKind>>; pub fn try_into_user(self) -> Result<UserNode, KindDowncastError<AstNode, AstNodeKind>>",
    receiver="&self / self",
    ownership="view borrows; owned dispatch/downcasts consume and preserve the original value on mismatch",
    fallibility="explicit owned kind downcast",
    error_type="KindDowncastError<AstNode, AstNodeKind>",
    rationale="One exhaustive borrowed/owned kind surface replaces integer tags and unchecked kind-gated calls.",
)
for suffix, item, result, label in (
    ("iterator", "iterator", "AstExpr", "loop iterator"),
    ("init", "initial_value", "AstExpr", "initial value"),
    ("cond", "condition", "AstExpr", "loop condition"),
    ("inc", "increment", "AstExpr", "loop increment"),
    ("body", "body", "AstNode", "loop body"),
):
    ast_model(
        f"isl_ast_node_for_get_{suffix}",
        "ForNodeRef<'a>",
        item,
        f"pub fn {item}(&self) -> {result}",
        receiver="&self",
        ownership=f"borrows the refined for node; returns an owned {label} handle",
        rationale=f"Kind refinement makes the {label} getter statically applicable.",
    )
ast_model(
    "isl_ast_node_for_is_degenerate",
    "ForNodeRef<'a>",
    "is_degenerate",
    "pub fn is_degenerate(&self) -> bool",
    receiver="&self",
    ownership="borrows the refined for node",
    rationale="Expose whether the loop represents a single iterator value.",
)
ast_model(
    "isl_ast_node_if_get_cond",
    "IfNodeRef<'a>",
    "condition",
    "pub fn condition(&self) -> AstExpr",
    receiver="&self",
    ownership="borrows the refined if node; returns an owned expression handle",
    rationale="Kind refinement makes the guard getter statically applicable.",
)
ast_model(
    "isl_ast_node_if_get_then_node",
    "IfNodeRef<'a>",
    "then_node",
    "pub fn then_node(&self) -> AstNode",
    receiver="&self",
    ownership="borrows the refined if node; returns an owned node handle",
    rationale="Kind refinement makes the then-branch getter statically applicable.",
)
ast_model(
    "isl_ast_node_if_get_else_node",
    "IfNodeRef<'a>",
    "else_node",
    "pub fn else_node(&self) -> Option<AstNode>",
    receiver="&self",
    ownership="borrows the refined if node; returns an optional owned node handle",
    rationale="Option combines the separate C presence query and nullable getter.",
)
ast_model(
    "isl_ast_node_block_get_children",
    "BlockNodeRef<'a>",
    "children",
    "pub fn children(&self) -> impl ExactSizeIterator<Item = AstNode> + '_",
    receiver="&self",
    ownership="borrows the refined block and yields owned child handles",
    rationale="An iterator replaces the generated node-list wrapper without promising opaque interior borrows.",
)
for suffix, item, result, label in (
    ("id", "id", "Id", "mark identifier"),
    ("node", "node", "AstNode", "marked child"),
):
    ast_model(
        f"isl_ast_node_mark_get_{suffix}",
        "MarkNodeRef<'a>",
        item,
        f"pub fn {item}(&self) -> {result}",
        receiver="&self",
        ownership=f"borrows the refined mark node; returns an owned {label} handle",
        rationale=f"Kind refinement makes the {label} getter statically applicable.",
    )
ast_model(
    "isl_ast_node_user_get_expr",
    "UserNodeRef<'a>",
    "expression",
    "pub fn expression(&self) -> AstExpr",
    receiver="&self",
    ownership="borrows the refined user node; returns an owned expression handle",
    rationale="Kind refinement makes the user expression getter statically applicable.",
)
ast_model(
    "isl_ast_node_get_annotation",
    "AstNode",
    "annotation",
    "pub fn annotation(&self) -> Option<Id>",
    receiver="&self",
    ownership="borrows the node; returns an optional owned Id handle",
    rationale="An absent C annotation is represented explicitly by Option.",
)
ast_model(
    "isl_ast_node_set_annotation",
    "AstNode",
    "with_annotation",
    "pub fn with_annotation(self, annotation: Id) -> AstNode",
    receiver="self",
    ownership="consumes the node and annotation; returns the annotated node",
    fallibility="contract panic",
    error_type="panic(context contract)",
    rationale="Use a consuming name because annotations are persistent AST metadata.",
)
ast_model(
    "isl_ast_node_foreach_descendant_top_down",
    "AstNode",
    "foreach_descendant; try_foreach_descendant",
    "pub fn foreach_descendant(&self, f: impl FnMut(AstNodeView<'_>) -> Descend); pub fn try_foreach_descendant<E>(&self, f: impl FnMut(AstNodeView<'_>) -> Result<Descend, E>) -> Result<(), E>",
    receiver="&self",
    ownership="borrows the tree and each immediate callback view",
    fallibility="optional typed user callback error",
    error_type="E",
    callback_behavior="immediate top-down traversal; Descend controls child visitation; callback is not stored",
    user_error_behavior="try variant stops immediately and returns E unchanged; panics unwind",
    rationale="Typed borrowed views plus Descend replace the C bool callback protocol.",
)
ast_model(
    "isl_ast_node_map_descendant_bottom_up",
    "AstNode",
    "map_descendant_bottom_up; try_map_descendant_bottom_up",
    "pub fn map_descendant_bottom_up(self, f: impl FnMut(AstNode) -> AstNode) -> AstNode; pub fn try_map_descendant_bottom_up<E>(self, f: impl FnMut(AstNode) -> Result<AstNode, E>) -> Result<AstNode, E>",
    receiver="self",
    ownership="consumes the tree; each callback consumes and returns an owned subtree",
    fallibility="optional typed user callback error",
    error_type="E",
    callback_behavior="immediate bottom-up rewrite; callback is not stored",
    user_error_behavior="try variant stops immediately and returns E unchanged; panics unwind",
    rationale="The native consuming rewrite preserves unique-owner COW opportunities and typed callback errors.",
)
ast_model(
    "isl_ast_node_foreach_ast_expr_op_type",
    "AstNode",
    "required_macros",
    "pub fn required_macros(&self) -> impl Iterator<Item = AstOp> + '_",
    receiver="&self",
    ownership="borrows the tree for the immediate unique operation scan",
    rationale="An iterator replaces the callback over C-operation kinds requiring helper macros.",
)
ast_model(
    "isl_ast_node_to_str",
    "AstNode",
    "Display::fmt",
    "impl Display for AstNode",
    receiver="trait impl",
    ownership="formatting borrows the node",
    rationale="Display retains the canonical ISL/YAML interchange form for AST nodes.",
)
ast_model(
    "isl_ast_node_to_C_str",
    "AstNode",
    "to_c_string",
    "pub fn to_c_string(&self) -> String",
    receiver="&self",
    ownership="borrows the node; returns an owned C-source string",
    rationale="The explicit method distinguishes generated C syntax from the node's ISL Display form.",
)
ast_model(
    "isl_ast_node_dump",
    "AstNode",
    "Debug::fmt",
    "impl Debug for AstNode",
    receiver="trait impl",
    ownership="formatting borrows the node",
    rationale="Typed diagnostic formatting replaces the stderr dump function.",
)

ast_printer(
    "isl_ast_node_print",
    "Printer<W>",
    "print_ast_with",
    "pub fn print_ast_with<E>(&mut self, node: &AstNode, options: &AstPrintOptions, callbacks: &mut AstPrintCallbacks<'_, E>) -> Result<&mut Self, PrintError<E>>",
    receiver="&mut self",
    ownership="mutably borrows the printer and callback sidecar; borrows the node/options",
    fallibility="output/unsupported-format or typed callback error",
    error_type="PrintError<E>",
    callback_behavior="callbacks are borrowed only for this print computation and are never stored in node/options/printer",
    user_error_behavior="callback E is preserved by PrintError::Callback; panics unwind",
    rationale="The terminal print call makes callback lifetime and failure visible at the computation boundary.",
)

for symbol, rationale in {
    "isl_ast_node_alloc_user": "AstNode::user owns the constructor; this is a duplicate C spelling.",
    "isl_ast_node_copy": "Clone replaces the C copy operation.",
    "isl_ast_node_free": "Drop replaces manual release.",
    "isl_ast_node_if_get_then": "IfNodeRef::then_node owns the getter; this is a compatibility alias.",
    "isl_ast_node_if_get_else": "IfNodeRef::else_node owns the optional getter; this is a compatibility alias.",
    "isl_ast_node_if_has_else": "Option returned by IfNodeRef::else_node replaces the separate presence query.",
    "isl_ast_node_if_has_else_node": "Option returned by IfNodeRef::else_node replaces the separate presence query.",
    "isl_ast_node_foreach_ast_op_type": "required_macros is the iterator replacement; this is an exact C alias.",
    "isl_ast_node_for_print": "Returning None from an AstPrintCallbacks for-node hook delegates to the default printer.",
    "isl_ast_node_if_print": "If nodes have no stored print hook; generic Printer::print/print_ast_with owns their formatting.",
    "isl_ast_node_print_macros": "required_macros plus Printer::print_ast_macro provides the composable iterator form.",
    "isl_ast_node_to_list": "A singleton Vec<AstNode> replaces the generated list conversion.",
}.items():
    add(symbol, excluded(rationale))

for symbol in {
    "isl_ast_node_list_add",
    "isl_ast_node_list_alloc",
    "isl_ast_node_list_clear",
    "isl_ast_node_list_concat",
    "isl_ast_node_list_copy",
    "isl_ast_node_list_drop",
    "isl_ast_node_list_dump",
    "isl_ast_node_list_every",
    "isl_ast_node_list_foreach",
    "isl_ast_node_list_foreach_scc",
    "isl_ast_node_list_free",
    "isl_ast_node_list_from_ast_node",
    "isl_ast_node_list_get_ast_node",
    "isl_ast_node_list_get_at",
    "isl_ast_node_list_get_ctx",
    "isl_ast_node_list_insert",
    "isl_ast_node_list_map",
    "isl_ast_node_list_n_ast_node",
    "isl_ast_node_list_reverse",
    "isl_ast_node_list_set_ast_node",
    "isl_ast_node_list_set_at",
    "isl_ast_node_list_size",
    "isl_ast_node_list_sort",
    "isl_ast_node_list_swap",
    "isl_ast_node_list_to_str",
}:
    add(symbol, excluded("Vec<AstNode>, slices, iterators, and standard collection algorithms replace the generated public list wrapper."))


ast_printer(
    "isl_ast_print_options_alloc",
    "AstPrintOptions",
    "new",
    "pub fn new(ctx: &Context) -> AstPrintOptions",
    receiver="associated",
    ownership="borrows Context; returns owned per-computation print options",
    rationale="Keep explicit AST print options while callback state lives in a separate sidecar.",
)
ast_printer(
    "isl_ast_print_options_get_ctx",
    "AstPrintOptions",
    "ctx",
    "pub fn ctx(&self) -> &Context",
    receiver="&self",
    ownership="borrows the options and retained Context",
    rationale="Borrow the Context retained by the print options.",
)
for stem, item, view, label in (
    ("for", "print_for; try_print_for", "ForNodeRef<'a>", "for-loop"),
    ("user", "print_user; try_print_user", "UserNodeRef<'a>", "user-node"),
):
    ast_printer(
        f"isl_ast_print_options_set_print_{stem}",
        "AstPrintCallbacks<'cb, E = Infallible>",
        item,
        f"pub fn print_{stem}(self, f: impl for<'a> FnMut({view}, &AstPrintOptions) -> Option<String> + 'cb) -> Self; pub fn try_print_{stem}(self, f: impl for<'a> FnMut({view}, &AstPrintOptions) -> Result<Option<String>, E> + 'cb) -> Self",
        receiver="self",
        ownership="consumes and returns the sidecar; owns the boxed callback for the sidecar lifetime only",
        fallibility="optional typed user callback error at print invocation",
        error_type="E through PrintError<E>",
        callback_behavior="stored only in the explicit lifetime-bearing sidecar; None delegates to default printing and Some replaces the node text",
        user_error_behavior="try hook returns E unchanged through PrintError::Callback; panics unwind",
        rationale=f"Move the deferred {label} hook out of AstPrintOptions so borrowed captures and errors are explicit.",
    )
for symbol, rationale in {
    "isl_ast_print_options_copy": "Clone replaces the C copy operation; callback state is not embedded in AstPrintOptions.",
    "isl_ast_print_options_free": "Drop replaces manual release; callback state is owned separately by AstPrintCallbacks.",
}.items():
    add(symbol, excluded(rationale))


for stem, item, value_type, label in (
    ("ast_iterator_type", "ast_iterator_type", "String", "iterator C type spelling"),
    ("ast_always_print_block", "ast_always_print_block", "bool", "always-wrap-block policy"),
    ("ast_print_macro_once", "ast_print_macro_once", "bool", "macro-once policy"),
    ("ast_print_outermost_block", "ast_print_outermost_block", "bool", "outermost-block policy"),
):
    getter_signature = f"pub fn {item}(&self) -> {value_type}"
    setter_arg = "value: impl Into<String>" if value_type == "String" else "value: bool"
    ast_printer(
        f"isl_options_get_{stem}",
        "Context",
        item,
        getter_signature,
        receiver="&self",
        ownership="borrows Context; owned String prevents invalidation by later option changes" if value_type == "String" else "borrows Context",
        rationale=f"Expose the {label} through a typed Context accessor.",
    )
    ast_printer(
        f"isl_options_set_{stem}",
        "Context",
        f"set_{item}",
        f"pub fn set_{item}(&self, {setter_arg})",
        receiver="&self",
        ownership="borrows Context and copies the configured value into context-local options",
        rationale=f"Expose the {label} through a typed Context setter.",
    )

for symbol in {
    "isl_printer_print_ast_expr",
    "isl_printer_print_ast_expr_list",
    "isl_printer_print_ast_node",
    "isl_printer_print_ast_node_list",
}:
    add(symbol, excluded("The generic Printer::print dispatch owns semantic AST printing; generated list wrappers are absent."))


def schedule_model(
    symbol: str,
    target_type: str,
    item: str,
    signature: str,
    *,
    receiver: str,
    ownership: str,
    tuple_equation: str,
    rationale: str,
    weakening: str = "none",
    fallibility: str = "infallible",
    error_type: str = "Never",
    parameter_alignment: str = "not applicable",
    callback_behavior: str = "none",
    user_error_behavior: str = "not applicable",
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
            component="schedule-model",
            phase="6",
            oracle_id="schedule.model",
            rationale=rationale,
        ),
    )


schedule_model(
    "isl_schedule_constraints_on_domain",
    "ScheduleConstraints<S = Dyn>",
    "on_domain",
    "pub fn on_domain(domain: UnionSet<S>) -> ScheduleConstraints<S>",
    receiver="associated",
    ownership="consumes the scheduling domain; returns an owned builder",
    tuple_equation="UnionSet<S> -> ScheduleConstraints<S>",
    rationale="The typed consuming scheduler builder starts from its mandatory domain.",
)
schedule_model(
    "isl_schedule_constraints_set_context",
    "ScheduleConstraints<S = Dyn>",
    "set_context",
    "pub fn set_context(self, context: Set<Anonymous>) -> Self",
    receiver="self",
    ownership="consumes the builder and parameter context; returns the updated builder",
    tuple_equation="parameter-only Set<Anonymous> constrains ScheduleConstraints<S>",
    fallibility="contract panic",
    error_type="panic(context/parameter contract)",
    rationale="A parameter-only set makes the scheduler context role explicit.",
)
for stem, item, label in (
    ("validity", "set_validity", "hard validity"),
    ("coincidence", "set_coincidence", "coincidence"),
    ("proximity", "set_proximity", "soft proximity"),
):
    schedule_model(
        f"isl_schedule_constraints_set_{stem}",
        "ScheduleConstraints<S = Dyn>",
        item,
        f"pub fn {item}(self, constraints: UnionMap<S, S>) -> Self",
        receiver="self",
        ownership=f"consumes the builder and {label} relation; returns the updated builder",
        tuple_equation="dependence constraints map scheduled instances S -> S",
        fallibility="contract panic; cancellation/work-budget unwind during equality detection",
        error_type="panic(context/tuple contract); Cancelled at the active Context scope",
        parameter_alignment="automatically aligns named parameters with the builder domain",
        rationale=f"The {label} relation preserves the scheduler's statement descriptor S.",
    )
schedule_model(
    "isl_schedule_constraints_set_conditional_validity",
    "ScheduleConstraints<S = Dyn>",
    "set_conditional_validity",
    "pub fn set_conditional_validity(self, condition: UnionMap<Dyn, Dyn>, validity: UnionMap<Dyn, Dyn>) -> Self",
    receiver="self",
    ownership="consumes the builder and both tagged-or-untagged relations; returns the updated builder",
    tuple_equation="runtime accepts S -> S or Pair<S, Tag> -> Pair<S, Tag>; tag schemas are intentionally dynamic",
    weakening="conditional tagged endpoints use Dyn because one input form may wrap S in independently shaped tags",
    fallibility="contract panic; cancellation/work-budget unwind during equality detection",
    error_type="panic(context/factored-domain contract); Cancelled at the active Context scope",
    parameter_alignment="automatically aligns named parameters and validates the untagged instance factors against S",
    rationale="The C contract admits both tagged and untagged dependences, which cannot share one honest static endpoint type.",
)

schedule_model(
    "isl_schedule_constraints_get_ctx",
    "ScheduleConstraints<S = Dyn>",
    "ctx",
    "pub fn ctx(&self) -> &Context",
    receiver="&self",
    ownership="borrows the builder and retained Context",
    tuple_equation="S -> Context",
    rationale="Borrow the Context retained by the scheduling domain.",
)
schedule_model(
    "isl_schedule_constraints_get_domain",
    "ScheduleConstraints<S = Dyn>",
    "domain",
    "pub fn domain(&self) -> UnionSet<S>",
    receiver="&self",
    ownership="borrows the builder; returns an owned domain handle",
    tuple_equation="ScheduleConstraints<S> -> UnionSet<S>",
    rationale="Preserve the scheduling-domain descriptor on extraction.",
)
schedule_model(
    "isl_schedule_constraints_get_context",
    "ScheduleConstraints<S = Dyn>",
    "context",
    "pub fn context(&self) -> Set<Anonymous>",
    receiver="&self",
    ownership="borrows the builder; returns an owned parameter-set handle",
    tuple_equation="ScheduleConstraints<S> -> Set<Anonymous>",
    rationale="The scheduler context is parameter-only regardless of S.",
)
for stem, item, label in (
    ("validity", "validity", "hard validity"),
    ("coincidence", "coincidence", "coincidence"),
    ("proximity", "proximity", "soft proximity"),
):
    schedule_model(
        f"isl_schedule_constraints_get_{stem}",
        "ScheduleConstraints<S = Dyn>",
        item,
        f"pub fn {item}(&self) -> UnionMap<S, S>",
        receiver="&self",
        ownership=f"borrows the builder; returns an owned {label} relation handle",
        tuple_equation="dependence constraints map scheduled instances S -> S",
        rationale=f"Preserve the scheduler's statement descriptor on {label} extraction.",
    )
for stem, item, label in (
    ("conditional_validity", "conditional_validity", "conditional validity"),
    ("conditional_validity_condition", "conditional_validity_condition", "conditional-validity condition"),
):
    schedule_model(
        f"isl_schedule_constraints_get_{stem}",
        "ScheduleConstraints<S = Dyn>",
        item,
        f"pub fn {item}(&self) -> UnionMap<Dyn, Dyn>",
        receiver="&self",
        ownership=f"borrows the builder; returns an owned {label} relation handle",
        tuple_equation="endpoints may be S or Pair<S, Tag> and are therefore dynamically reflected",
        weakening="tagged-or-untagged endpoint layout is represented by Dyn",
        rationale=f"Retain the C tagged relation forms without claiming one false static tuple equation for {label}.",
    )
schedule_model(
    "isl_schedule_constraints_apply",
    "ScheduleConstraints<S = Dyn>",
    "apply",
    "pub fn apply<T: TupleSpec>(self, transform: UnionMap<S, T>) -> ScheduleConstraints<T>",
    receiver="self",
    ownership="consumes the builder and transform; returns transformed owned constraints",
    tuple_equation="UnionMap<S, T> maps both dependence endpoints and domain from S to T",
    fallibility="contract panic; cancellation/work-budget unwind",
    error_type="panic(context/domain contract); Cancelled at the active Context scope",
    parameter_alignment="binary semantic operation aligns named parameters before applying the transform",
    rationale="The domain transformation changes the stable scheduled-instance descriptor from S to T.",
)
schedule_model(
    "isl_schedule_constraints_read_from_str",
    "ScheduleConstraints<S = Dyn>",
    "Parse::parse",
    "impl<S: TupleSpec> Parse for ScheduleConstraints<S> { fn parse(ctx: &Context, input: &str) -> Result<Self, ParseError>; }",
    receiver="trait impl",
    ownership="borrows Context/input; returns an owned validated builder",
    tuple_equation="parsed scheduling domain must satisfy S",
    fallibility="structured parse/schema error",
    error_type="ParseError",
    rationale="The YAML/flow interchange parser validates the requested tuple descriptor.",
)
schedule_model(
    "isl_schedule_constraints_to_str",
    "ScheduleConstraints<S = Dyn>",
    "Display::fmt",
    "impl<S: TupleSpec> Display for ScheduleConstraints<S>",
    receiver="trait impl",
    ownership="formatting borrows the builder",
    tuple_equation="preserves S",
    rationale="Canonical flow-style YAML is the default textual interchange form.",
)
schedule_model(
    "isl_schedule_constraints_dump",
    "ScheduleConstraints<S = Dyn>",
    "Debug::fmt",
    "impl<S: TupleSpec> Debug for ScheduleConstraints<S>",
    receiver="trait impl",
    ownership="formatting borrows the builder",
    tuple_equation="preserves S",
    rationale="Typed diagnostic formatting replaces the stderr dump function.",
)

add(
    "isl_schedule_constraints_compute_schedule",
    supported(
        "ScheduleConstraints<S = Dyn>",
        "compute_schedule",
        "pub fn compute_schedule(self) -> Result<Schedule<S>, ScheduleError>",
        receiver="self",
        ownership="consumes the builder; returns an owned schedule on success",
        tuple_equation="ScheduleConstraints<S> -> Schedule<S>",
        fallibility="recoverable scheduler failure; cancellation/work-budget unwind",
        error_type="ScheduleError; Cancelled at the active Context scope",
        parameter_alignment="scheduler normalizes and aligns all named parameters before solving",
        component="scheduler",
        phase="7",
        oracle_id="schedule.compute",
        rationale="The C unable-to-carry-dependences path is a genuine data-dependent ScheduleError.",
    ),
)

for symbol, rationale in {
    "isl_schedule_constraints_copy": "Clone replaces the C copy operation.",
    "isl_schedule_constraints_free": "Drop replaces manual release.",
    "isl_schedule_constraints_read_from_file": "Raw FILE input is replaced by Parse over Rust-provided text/readers.",
    "isl_union_set_compute_schedule": "ScheduleConstraints::on_domain(...).set_validity(...).set_proximity(...).compute_schedule() owns this builder-bypassing convenience.",
}.items():
    add(symbol, excluded(rationale))


schedule_model(
    "isl_schedule_empty",
    "Schedule<S = Dyn>",
    "empty",
    "pub fn empty(params: Space) -> Schedule<Dyn>",
    receiver="associated",
    ownership="consumes a parameter-space witness; returns an owned empty schedule",
    tuple_equation="parameter Space -> empty Schedule<Dyn>; no domain tuple exists to refine",
    weakening="empty domain has no concrete member from which to infer S",
    fallibility="contract panic",
    error_type="panic(parameter-space contract)",
    rationale="An explicit parameter-space witness preserves empty-schedule context and parameter order.",
)
schedule_model(
    "isl_schedule_from_domain",
    "Schedule<S = Dyn>",
    "from_domain",
    "pub fn from_domain(domain: UnionSet<S>) -> Schedule<S>",
    receiver="associated",
    ownership="consumes the domain; returns an owned single-domain-node schedule",
    tuple_equation="UnionSet<S> -> Schedule<S>",
    rationale="The schedule's stable tuple descriptor is its root domain.",
)
schedule_model(
    "isl_schedule_get_ctx",
    "Schedule<S = Dyn>",
    "ctx",
    "pub fn ctx(&self) -> &Context",
    receiver="&self",
    ownership="borrows the schedule and retained Context",
    tuple_equation="S -> Context",
    rationale="Borrow the Context retained by the schedule tree.",
)
schedule_model(
    "isl_schedule_get_domain",
    "Schedule<S = Dyn>",
    "domain",
    "pub fn domain(&self) -> UnionSet<S>",
    receiver="&self",
    ownership="borrows the schedule; returns an owned domain handle",
    tuple_equation="Schedule<S> -> UnionSet<S>",
    rationale="Preserve the root-domain tuple descriptor on extraction.",
)
schedule_model(
    "isl_schedule_get_map",
    "Schedule<S = Dyn>",
    "map",
    "pub fn map(&self) -> UnionMap<S, Dyn>",
    receiver="&self",
    ownership="borrows the schedule; returns an owned ordering relation",
    tuple_equation="scheduled instances S -> dynamically dimensioned schedule vectors",
    weakening="band depth and expansion-dependent schedule-vector layout are runtime properties",
    fallibility="contract/internal panic; cancellation/work-budget unwind",
    error_type="panic(unsupported extension/invariant); Cancelled at the active Context scope",
    rationale="The range schedule vector is generated by the tree and cannot carry one caller-declared tuple descriptor.",
)
schedule_model(
    "isl_schedule_get_root",
    "Schedule<S = Dyn>",
    "root",
    "pub fn root(&self) -> ScheduleNode<S>",
    receiver="&self",
    ownership="borrows the schedule; returns an owned cursor sharing the persistent tree",
    tuple_equation="Schedule<S> -> ScheduleNode<S>",
    rationale="A cursor retains the schedule's stable root-domain descriptor.",
)
schedule_model(
    "isl_schedule_plain_is_equal",
    "Schedule<S = Dyn>",
    "plain_is_equal",
    "pub fn plain_is_equal<T: TupleSpec>(&self, other: &Schedule<T>) -> bool",
    receiver="&self",
    ownership="borrows both schedules",
    tuple_equation="runtime structural comparison; distinct static descriptors may still denote equal dynamic tuples",
    parameter_alignment="no alignment; compares the stored tree representation directly",
    rationale="Keep the explicit 'plain' name because this is obvious structural equality, not a complete semantic Eq contract.",
)
schedule_model(
    "isl_schedule_align_params",
    "Schedule<S = Dyn>",
    "align_params",
    "pub fn align_params(self, model: Space) -> Schedule<S>",
    receiver="self",
    ownership="consumes the schedule and parameter-order model; returns the aligned schedule",
    tuple_equation="S -> S",
    fallibility="contract panic for mixed contexts or unnamed parameters",
    error_type="panic(contract)",
    parameter_alignment="explicitly aligns every tree node to the model parameter order",
    rationale="Keep caller-controlled parameter ordering while semantic binary operations align automatically.",
)
add(
    "isl_schedule_reset_user",
    excluded("Removing identity tokens creates different IDs and discards owner associations; schedule reset_user is explicitly excluded, not token stripping."),
)
schedule_model(
    "isl_schedule_intersect_domain",
    "Schedule<S = Dyn>",
    "intersect_domain",
    "pub fn intersect_domain(self, domain: UnionSet<S>) -> Schedule<S>",
    receiver="self",
    ownership="consumes schedule/domain; returns the restricted owned schedule",
    tuple_equation="Schedule<S> x UnionSet<S> -> Schedule<S>",
    fallibility="contract panic; cancellation/work-budget unwind",
    error_type="panic(root/context contract); Cancelled at the active Context scope",
    parameter_alignment="automatically aligns named parameters before intersection",
    rationale="Restrict and simplify a root-domain schedule without changing its tuple descriptor.",
)
schedule_model(
    "isl_schedule_gist_domain_params",
    "Schedule<S = Dyn>",
    "gist_domain_params",
    "pub fn gist_domain_params(self, context: Set<Anonymous>) -> Schedule<S>",
    receiver="self",
    ownership="consumes schedule/context; returns the simplified owned schedule",
    tuple_equation="parameter Set<Anonymous> simplifies Schedule<S> while preserving S",
    fallibility="contract panic; cancellation/work-budget unwind",
    error_type="panic(context/parameter contract); Cancelled at the active Context scope",
    parameter_alignment="automatically aligns named parameters with the schedule",
    rationale="Parameter-only gist preserves the scheduled domain while simplifying constraints.",
)
for stem, item, argument, equation, label in (
    ("context", "insert_context", "context: Set<Anonymous>", "Schedule<S> x Set<Anonymous> -> Schedule<S>", "top-level context"),
    ("guard", "insert_guard", "guard: Set<Anonymous>", "Schedule<S> x Set<Anonymous> -> Schedule<S>", "top-level guard"),
    ("partial_schedule", "insert_partial_schedule", "partial: MultiUnionPwAff<S, Dyn>", "Schedule<S> x MultiUnionPwAff<S, Dyn> -> Schedule<S>", "top-level band"),
):
    schedule_model(
        f"isl_schedule_insert_{stem}",
        "Schedule<S = Dyn>",
        item,
        f"pub fn {item}(self, {argument}) -> Schedule<S>",
        receiver="self",
        ownership=f"consumes schedule and {label} payload; returns the updated schedule",
        tuple_equation=equation,
        fallibility="contract panic; cancellation/work-budget unwind",
        error_type="panic(context/shape/anchoring contract); Cancelled at the active Context scope",
        parameter_alignment="automatically aligns named parameters before insertion",
        rationale=f"Keep the direct consuming {label} insertion while preserving root domain S.",
    )
for stem, item, label in (
    ("sequence", "sequence", "ordered sequence"),
    ("set", "set", "unordered set"),
):
    schedule_model(
        f"isl_schedule_{stem}",
        "Schedule<S = Dyn>",
        item,
        f"pub fn {item}(self, other: Schedule<S>) -> Schedule<S>",
        receiver="self",
        ownership="consumes both schedules; returns their combined persistent tree",
        tuple_equation="Schedule<S> x Schedule<S> -> Schedule<S>",
        fallibility="contract panic; cancellation/work-budget unwind",
        error_type="panic(context/disjoint-domain contract); Cancelled at the active Context scope",
        parameter_alignment="automatically aligns named parameters before combining disjoint domains",
        rationale=f"Combine disjoint scheduled domains beneath an {label} node.",
    )
schedule_model(
    "isl_schedule_pullback_union_pw_multi_aff",
    "Schedule<S = Dyn>",
    "pullback",
    "pub fn pullback<T: TupleSpec>(self, transform: UnionPwMultiAff<T, S>) -> Schedule<T>",
    receiver="self",
    ownership="consumes schedule/transform; returns the substituted schedule",
    tuple_equation="UnionPwMultiAff<T, S> substitutes T instances into Schedule<S>, producing Schedule<T>",
    fallibility="contract panic; cancellation/work-budget unwind",
    error_type="panic(context/domain/no-expansion contract); Cancelled at the active Context scope",
    parameter_alignment="automatically aligns named parameters before substitution",
    rationale="Plugging a new iteration domain into the tree changes the stable root descriptor to T.",
)
schedule_model(
    "isl_schedule_expand",
    "Schedule<S = Dyn>",
    "expand",
    "pub fn expand<T: TupleSpec>(self, contraction: UnionPwMultiAff<T, S>, expansion: Schedule<T>) -> Schedule<S>",
    receiver="self",
    ownership="consumes both schedules and contraction; returns the expanded persistent tree",
    tuple_equation="expanded T instances contract to original leaf instances S; the root domain remains S",
    fallibility="contract panic; cancellation/work-budget unwind",
    error_type="panic(context/domain/contraction contract); Cancelled at the active Context scope",
    parameter_alignment="automatically aligns named parameters across both schedules and contraction",
    rationale="Expansion inserts T-domain subtrees below leaves while retaining the original root-domain contract S.",
)
schedule_model(
    "isl_schedule_foreach_schedule_node_top_down",
    "Schedule<S = Dyn>",
    "foreach_node; try_foreach_node",
    "pub fn foreach_node(&self, f: impl FnMut(&ScheduleNode<S>) -> Descend); pub fn try_foreach_node<E>(&self, f: impl FnMut(&ScheduleNode<S>) -> Result<Descend, E>) -> Result<(), E>",
    receiver="&self",
    ownership="borrows the schedule and each callback cursor",
    tuple_equation="all cursors retain root-domain descriptor S",
    fallibility="optional typed user callback error",
    error_type="E",
    callback_behavior="immediate depth-first pre-order traversal; Descend controls child visitation",
    user_error_behavior="try variant stops immediately and returns E unchanged; panics unwind",
    rationale="A one-shot closure preserves pruning and error propagation without C user pointers.",
)
schedule_model(
    "isl_schedule_map_schedule_node_bottom_up",
    "Schedule<S = Dyn>",
    "map_nodes_bottom_up; try_map_nodes_bottom_up",
    "pub fn map_nodes_bottom_up(self, f: impl FnMut(ScheduleNode<S>) -> ScheduleNode<S>) -> Schedule<S>; pub fn try_map_nodes_bottom_up<E>(self, f: impl FnMut(ScheduleNode<S>) -> Result<ScheduleNode<S>, E>) -> Result<Schedule<S>, E>",
    receiver="self",
    ownership="consumes the schedule; callbacks consume and return owned cursors in the rewritten tree",
    tuple_equation="Schedule<S> -> Schedule<S>",
    fallibility="optional typed user callback error",
    error_type="E",
    callback_behavior="immediate depth-first post-order rewrite; callback is not stored",
    user_error_behavior="try variant stops immediately and returns E unchanged; panics unwind",
    rationale="The consuming rewrite preserves COW uniqueness and makes callback failure typed.",
)
schedule_model(
    "isl_schedule_read_from_str",
    "Schedule<S = Dyn>",
    "Parse::parse",
    "impl<S: TupleSpec> Parse for Schedule<S> { fn parse(ctx: &Context, input: &str) -> Result<Self, ParseError>; }",
    receiver="trait impl",
    ownership="borrows Context/input; returns an owned validated schedule",
    tuple_equation="parsed root domain must satisfy S",
    fallibility="structured parse/schema error",
    error_type="ParseError",
    rationale="The YAML/flow interchange parser validates the requested root-domain descriptor.",
)
schedule_model(
    "isl_schedule_to_str",
    "Schedule<S = Dyn>",
    "Display::fmt",
    "impl<S: TupleSpec> Display for Schedule<S>",
    receiver="trait impl",
    ownership="formatting borrows the schedule",
    tuple_equation="preserves S",
    rationale="Canonical flow-style schedule YAML is the default textual interchange form.",
)
schedule_model(
    "isl_schedule_dump",
    "Schedule<S = Dyn>",
    "Debug::fmt",
    "impl<S: TupleSpec> Debug for Schedule<S>",
    receiver="trait impl",
    ownership="formatting borrows the schedule",
    tuple_equation="preserves S",
    rationale="Typed diagnostic formatting replaces the stderr dump function.",
)
for symbol, rationale in {
    "isl_schedule_copy": "Clone is the O(1) persistent schedule-handle operation.",
    "isl_schedule_free": "Drop replaces manual release.",
    "isl_schedule_read_from_file": "Raw FILE input is replaced by Parse over Rust-provided text/readers.",
    "isl_printer_print_schedule": "The generic Printer::print dispatch owns explicit schedule printing.",
    "isl_printer_print_schedule_constraints": "The generic Printer::print dispatch owns explicit schedule-constraint printing.",
}.items():
    add(symbol, excluded(rationale))


def scheduler_option(stem: str, value_type: str, label: str) -> None:
    getter = stem
    add(
        f"isl_options_get_{stem}",
        supported(
            "Context",
            getter,
            f"pub fn {getter}(&self) -> {value_type}",
            receiver="&self",
            ownership="borrows Context",
            tuple_equation="not applicable",
            component="scheduler",
            phase="7",
            oracle_id="schedule.options",
            rationale=f"Expose the {label} through a typed Context accessor.",
        ),
    )
    add(
        f"isl_options_set_{stem}",
        supported(
            "Context",
            f"set_{stem}",
            f"pub fn set_{stem}(&self, value: {value_type})",
            receiver="&self",
            ownership="borrows Context and stores the context-local scheduler option",
            tuple_equation="not applicable",
            component="scheduler",
            phase="7",
            oracle_id="schedule.options",
            rationale=f"Expose the {label} through a typed Context setter.",
        ),
    )


for stem, value_type, label in (
    ("schedule_max_coefficient", "i32", "signed maximum schedule coefficient (-1 retains the unlimited sentinel)"),
    ("schedule_max_constant_term", "i32", "signed maximum schedule constant (-1 retains the unlimited sentinel)"),
    ("schedule_maximize_band_depth", "bool", "maximize-band-depth policy"),
    ("schedule_maximize_coincidence", "bool", "maximize-coincidence policy"),
    ("schedule_outer_coincidence", "bool", "outer-coincidence policy"),
    ("schedule_split_scaled", "bool", "scaled-band splitting policy"),
    ("schedule_treat_coalescing", "bool", "coalescing-dependence policy"),
    ("schedule_separate_components", "bool", "component-separation policy"),
    ("schedule_serialize_sccs", "bool", "SCC serialization policy"),
    ("schedule_whole_component", "bool", "whole-component scheduling policy"),
    ("schedule_carry_self_first", "bool", "self-dependence-first policy"),
):
    scheduler_option(stem, value_type, label)


schedule_model(
    "isl_schedule_node_from_domain",
    "DomainNode<S = Dyn>",
    "from_domain",
    "pub fn from_domain(domain: UnionSet<S>) -> DomainNode<S>",
    receiver="associated",
    ownership="consumes the domain; returns an owned cursor refined to the root domain node",
    tuple_equation="UnionSet<S> -> DomainNode<S>",
    rationale="The constructor's root kind and stable schedule-domain descriptor are statically known.",
)
schedule_model(
    "isl_schedule_node_from_extension",
    "ExtensionNode<S = Dyn>",
    "from_extension",
    "pub fn from_extension<T: TupleSpec>(extension: UnionMap<T, S>) -> ExtensionNode<S>",
    receiver="associated",
    ownership="consumes the extension relation; returns an owned cursor refined to the root extension node",
    tuple_equation="outer schedule coordinates T -> added scheduled instances S",
    rationale="For a root extension tree, the extension range is the scheduled-domain descriptor retained by the cursor.",
)
schedule_model(
    "isl_schedule_node_get_ctx",
    "ScheduleNode<S = Dyn>",
    "ctx",
    "pub fn ctx(&self) -> &Context",
    receiver="&self",
    ownership="borrows the cursor and retained Context",
    tuple_equation="S -> Context",
    rationale="Borrow the Context retained by the persistent schedule tree.",
)
schedule_model(
    "isl_schedule_node_get_type",
    "ScheduleNode<S = Dyn>",
    "kind; view; into_kind; as_*; try_into_*",
    "pub fn kind(&self) -> ScheduleNodeKind; pub fn view(&self) -> ScheduleNodeView<'_, S>; pub fn into_kind(self) -> ScheduleNodeOwned<S>; pub fn as_band(&self) -> Option<BandNodeRef<'_, S>>; pub fn as_context(&self) -> Option<ContextNodeRef<'_, S>>; pub fn as_domain(&self) -> Option<DomainNodeRef<'_, S>>; pub fn as_expansion(&self) -> Option<ExpansionNodeRef<'_, S>>; pub fn as_extension(&self) -> Option<ExtensionNodeRef<'_, S>>; pub fn as_filter(&self) -> Option<FilterNodeRef<'_, S>>; pub fn as_guard(&self) -> Option<GuardNodeRef<'_, S>>; pub fn as_leaf(&self) -> Option<LeafNodeRef<'_, S>>; pub fn as_mark(&self) -> Option<MarkNodeRef<'_, S>>; pub fn as_sequence(&self) -> Option<SequenceNodeRef<'_, S>>; pub fn as_set(&self) -> Option<SetNodeRef<'_, S>>; pub fn try_into_band(self) -> Result<BandNode<S>, KindDowncastError<ScheduleNode<S>, ScheduleNodeKind>>; pub fn try_into_context(self) -> Result<ContextNode<S>, KindDowncastError<ScheduleNode<S>, ScheduleNodeKind>>; pub fn try_into_domain(self) -> Result<DomainNode<S>, KindDowncastError<ScheduleNode<S>, ScheduleNodeKind>>; pub fn try_into_expansion(self) -> Result<ExpansionNode<S>, KindDowncastError<ScheduleNode<S>, ScheduleNodeKind>>; pub fn try_into_extension(self) -> Result<ExtensionNode<S>, KindDowncastError<ScheduleNode<S>, ScheduleNodeKind>>; pub fn try_into_filter(self) -> Result<FilterNode<S>, KindDowncastError<ScheduleNode<S>, ScheduleNodeKind>>; pub fn try_into_guard(self) -> Result<GuardNode<S>, KindDowncastError<ScheduleNode<S>, ScheduleNodeKind>>; pub fn try_into_leaf(self) -> Result<LeafNode<S>, KindDowncastError<ScheduleNode<S>, ScheduleNodeKind>>; pub fn try_into_mark(self) -> Result<MarkNode<S>, KindDowncastError<ScheduleNode<S>, ScheduleNodeKind>>; pub fn try_into_sequence(self) -> Result<SequenceNode<S>, KindDowncastError<ScheduleNode<S>, ScheduleNodeKind>>; pub fn try_into_set(self) -> Result<SetNode<S>, KindDowncastError<ScheduleNode<S>, ScheduleNodeKind>>",
    receiver="&self / self",
    ownership="kind/view borrow; owned dispatch/downcasts consume and preserve the original cursor on mismatch",
    tuple_equation="all 11 borrowed/owned refinements retain root-domain descriptor S",
    fallibility="explicit owned kind downcast",
    error_type="KindDowncastError<ScheduleNode<S>, ScheduleNodeKind>",
    rationale="The exhaustive refinement surface replaces integer tags and unchecked kind-gated calls.",
)
schedule_model(
    "isl_schedule_node_get_parent_type",
    "ScheduleNode<S = Dyn>",
    "parent_kind",
    "pub fn parent_kind(&self) -> ScheduleNodeKind",
    receiver="&self",
    ownership="borrows the cursor",
    tuple_equation="preserves S",
    fallibility="contract panic",
    error_type="panic(root has no parent)",
    rationale="Keep the direct parent-kind query; has_parent makes its applicability explicit.",
)
schedule_model(
    "isl_schedule_node_get_schedule",
    "ScheduleNode<S = Dyn>",
    "schedule",
    "pub fn schedule(&self) -> Schedule<S>",
    receiver="&self",
    ownership="borrows the cursor; returns an owned persistent schedule handle",
    tuple_equation="ScheduleNode<S> -> Schedule<S>",
    rationale="Recover the complete persistent tree without losing its root-domain descriptor.",
)
schedule_model(
    "isl_schedule_node_is_equal",
    "ScheduleNode<S = Dyn>",
    "same_position",
    "pub fn same_position<T: TupleSpec>(&self, other: &ScheduleNode<T>) -> bool",
    receiver="&self",
    ownership="borrows both cursors",
    tuple_equation="runtime cursor identity comparison across schedule/path; no tuple algebra",
    parameter_alignment="no alignment; unequal schedules or paths return false",
    rationale="An explicit name avoids confusing cursor position identity with semantic schedule equality.",
)

for stem, item, signature, label in (
    ("has_parent", "has_parent", "pub fn has_parent(&self) -> bool", "parent existence"),
    ("has_children", "has_children", "pub fn has_children(&self) -> bool", "child existence"),
    ("has_previous_sibling", "has_previous_sibling", "pub fn has_previous_sibling(&self) -> bool", "previous-sibling existence"),
    ("has_next_sibling", "has_next_sibling", "pub fn has_next_sibling(&self) -> bool", "next-sibling existence"),
    ("n_children", "n_children", "pub fn n_children(&self) -> usize", "child count"),
    ("get_tree_depth", "tree_depth", "pub fn tree_depth(&self) -> usize", "ancestor count"),
    ("get_child_position", "child_position", "pub fn child_position(&self) -> usize", "position in parent"),
):
    schedule_model(
        f"isl_schedule_node_{stem}",
        "ScheduleNode<S = Dyn>",
        item,
        signature,
        receiver="&self",
        ownership="borrows the cursor",
        tuple_equation="preserves S",
        fallibility="contract panic" if stem == "get_child_position" else "infallible",
        error_type="panic(root has no parent)" if stem == "get_child_position" else "Never",
        rationale=f"Expose the cursor's {label} without changing its persistent position.",
    )

for stem, item, args, label in (
    ("root", "root", "", "root"),
    ("parent", "parent", "", "parent"),
    ("grandparent", "grandparent", "", "grandparent"),
    ("ancestor", "ancestor", "generation: usize", "requested ancestor"),
    ("child", "child", "pos: usize", "requested child"),
    ("grandchild", "grandchild", "first: usize, second: usize", "requested grandchild"),
    ("first_child", "first_child", "", "first child"),
    ("previous_sibling", "previous_sibling", "", "previous sibling"),
    ("next_sibling", "next_sibling", "", "next sibling"),
):
    comma_args = f", {args}" if args else ""
    schedule_model(
        f"isl_schedule_node_{stem}",
        "ScheduleNode<S = Dyn>",
        item,
        f"pub fn {item}(self{comma_args}) -> ScheduleNode<S>",
        receiver="self",
        ownership=f"consumes the cursor; returns it repositioned at the {label}",
        tuple_equation="cursor movement preserves root-domain descriptor S",
        fallibility="contract panic",
        error_type="panic(position/bounds contract)",
        rationale=f"Keep the C cursor's consuming move to the {label}.",
    )
schedule_model(
    "isl_schedule_node_get_child",
    "ScheduleNode<S = Dyn>",
    "child_at",
    "pub fn child_at(&self, pos: usize) -> ScheduleNode<S>",
    receiver="&self",
    ownership="borrows the cursor; returns an owned cursor at the selected child",
    tuple_equation="preserves S",
    fallibility="contract panic",
    error_type="panic(bounds contract)",
    rationale="Retain the non-moving child lookup separately from the consuming child cursor move.",
)
schedule_model(
    "isl_schedule_node_get_ancestor_child_position",
    "ScheduleNode<S = Dyn>",
    "ancestor_child_position",
    "pub fn ancestor_child_position(&self, ancestor: &ScheduleNode<S>) -> usize",
    receiver="&self",
    ownership="borrows both cursors",
    tuple_equation="both cursors belong to the same Schedule<S>",
    fallibility="contract panic",
    error_type="panic(same-schedule/ancestor contract)",
    rationale="Return the branch below a declared ancestor while preserving cursor identity checks.",
)
schedule_model(
    "isl_schedule_node_get_shared_ancestor",
    "ScheduleNode<S = Dyn>",
    "shared_ancestor",
    "pub fn shared_ancestor(&self, other: &ScheduleNode<S>) -> ScheduleNode<S>",
    receiver="&self",
    ownership="borrows both cursors; returns an owned cursor at their closest common ancestor",
    tuple_equation="both cursors belong to the same Schedule<S>",
    fallibility="contract panic",
    error_type="panic(same-schedule contract)",
    rationale="The returned cursor preserves the common schedule and root-domain descriptor.",
)

schedule_model(
    "isl_schedule_node_foreach_descendant_top_down",
    "ScheduleNode<S = Dyn>",
    "foreach_descendant; try_foreach_descendant",
    "pub fn foreach_descendant(&self, f: impl FnMut(&ScheduleNode<S>) -> Descend); pub fn try_foreach_descendant<E>(&self, f: impl FnMut(&ScheduleNode<S>) -> Result<Descend, E>) -> Result<(), E>",
    receiver="&self",
    ownership="borrows the cursor and each callback cursor",
    tuple_equation="all visited cursors retain S",
    fallibility="optional typed user callback error",
    error_type="E",
    callback_behavior="immediate depth-first pre-order traversal including self; Descend controls child visitation",
    user_error_behavior="try variant stops immediately and returns E unchanged; panics unwind",
    rationale="A one-shot closure preserves subtree pruning and typed errors without user pointers.",
)
schedule_model(
    "isl_schedule_node_every_descendant",
    "ScheduleNode<S = Dyn>",
    "all_descendants",
    "pub fn all_descendants(&self, predicate: impl FnMut(&ScheduleNode<S>) -> bool) -> bool",
    receiver="&self",
    ownership="borrows the cursor and each callback cursor",
    tuple_equation="all visited cursors retain S",
    callback_behavior="immediate depth-first traversal including self; stops on first false",
    user_error_behavior="panics unwind",
    rationale="An all-style one-shot helper replaces the C every callback protocol.",
)
schedule_model(
    "isl_schedule_node_foreach_ancestor_top_down",
    "ScheduleNode<S = Dyn>",
    "foreach_ancestor; try_foreach_ancestor",
    "pub fn foreach_ancestor(&self, f: impl FnMut(&ScheduleNode<S>)); pub fn try_foreach_ancestor<E>(&self, f: impl FnMut(&ScheduleNode<S>) -> Result<(), E>) -> Result<(), E>",
    receiver="&self",
    ownership="borrows the cursor and each callback cursor",
    tuple_equation="all ancestors retain S",
    fallibility="optional typed user callback error",
    error_type="E",
    callback_behavior="immediate root-to-parent traversal; callback is not stored",
    user_error_behavior="try variant stops immediately and returns E unchanged; panics unwind",
    rationale="A one-shot closure preserves the root-down ancestor order and typed errors.",
)
schedule_model(
    "isl_schedule_node_map_descendant_bottom_up",
    "ScheduleNode<S = Dyn>",
    "map_descendant_bottom_up; try_map_descendant_bottom_up",
    "pub fn map_descendant_bottom_up(self, f: impl FnMut(ScheduleNode<S>) -> ScheduleNode<S>) -> ScheduleNode<S>; pub fn try_map_descendant_bottom_up<E>(self, f: impl FnMut(ScheduleNode<S>) -> Result<ScheduleNode<S>, E>) -> Result<ScheduleNode<S>, E>",
    receiver="self",
    ownership="consumes the cursor; callbacks consume and return owned cursors in the rewritten tree",
    tuple_equation="ScheduleNode<S> -> ScheduleNode<S>",
    fallibility="optional typed user callback error",
    error_type="E",
    callback_behavior="immediate depth-first post-order rewrite; callback is not stored",
    user_error_behavior="try variant stops immediately and returns E unchanged; panics unwind",
    rationale="The consuming rewrite retains COW uniqueness and typed callback errors.",
)

for stem, item, result, equation, label in (
    ("get_schedule_depth", "schedule_depth", "usize", "S -> schedule depth", "outer band-member count"),
    ("get_domain", "domain", "UnionSet<Dyn>", "reaching runtime domains; expansion/extension may differ from root S", "reaching domain"),
    ("get_universe_domain", "universe_domain", "UnionSet<Dyn>", "universes of reaching runtime domain spaces", "universe reaching domain"),
    ("get_prefix_schedule_multi_union_pw_aff", "prefix_schedule", "MultiUnionPwAff<Dyn, Dyn>", "runtime reaching domains -> runtime prefix schedule tuple", "prefix schedule"),
    ("get_prefix_schedule_union_pw_multi_aff", "prefix_schedule_pw_multi_aff", "UnionPwMultiAff<Dyn, Dyn>", "runtime reaching domains -> runtime prefix schedule tuple", "piecewise-multi-affine prefix schedule"),
    ("get_prefix_schedule_union_map", "prefix_schedule_map", "UnionMap<Dyn, Dyn>", "runtime reaching domains -> runtime prefix schedule tuple", "map-form prefix schedule"),
    ("get_prefix_schedule_relation", "prefix_schedule_relation", "UnionMap<Dyn, Dyn>", "constrained runtime reaching domains -> runtime prefix schedule tuple", "domain-constrained prefix relation"),
    ("get_subtree_schedule_union_map", "subtree_schedule_map", "UnionMap<Dyn, Dyn>", "possibly expanded runtime domains -> runtime subtree schedule tuple", "subtree schedule"),
    ("get_subtree_expansion", "subtree_expansion", "UnionMap<Dyn, Dyn>", "runtime outer domains -> expanded subtree domains", "composed subtree expansion"),
    ("get_subtree_contraction", "subtree_contraction", "UnionPwMultiAff<Dyn, Dyn>", "expanded subtree domains -> runtime outer domains", "composed subtree contraction"),
):
    schedule_model(
        f"isl_schedule_node_{stem}",
        "ScheduleNode<S = Dyn>",
        item,
        f"pub fn {item}(&self) -> {result}",
        receiver="&self",
        ownership="borrows the cursor; returns an owned result" if result != "usize" else "borrows the cursor",
        tuple_equation=equation,
        weakening="Dyn reflects expansion/extension and runtime band-depth layouts" if "Dyn" in result else "none",
        fallibility="contract/internal panic; cancellation/work-budget unwind" if result != "usize" else "infallible",
        error_type="panic(extension/anchoring/invariant contract); Cancelled at the active Context scope" if result != "usize" else "Never",
        rationale=f"Expose the {label} while honestly reflecting tree-dependent endpoint layouts.",
    )
schedule_model(
    "isl_schedule_node_is_subtree_anchored",
    "ScheduleNode<S = Dyn>",
    "is_subtree_anchored",
    "pub fn is_subtree_anchored(&self) -> bool",
    receiver="&self",
    ownership="borrows the cursor",
    tuple_equation="preserves S",
    rationale="Expose whether outer schedule dimensions constrain legal tree movement.",
)

for stem, item, argument, result_type, label in (
    ("insert_context", "insert_context", "context: Set<Dyn>", "ContextNode<S>", "context"),
    ("insert_partial_schedule", "insert_partial_schedule", "partial: MultiUnionPwAff<Dyn, Dyn>", "BandNode<S>", "band"),
    ("insert_filter", "insert_filter", "filter: UnionSet<Dyn>", "FilterNode<S>", "filter"),
    ("insert_guard", "insert_guard", "guard: Set<Dyn>", "GuardNode<S>", "guard"),
    ("insert_mark", "insert_mark", "mark: Id", "MarkNode<S>", "mark"),
    ("insert_sequence", "insert_sequence", "filters: impl IntoIterator<Item = UnionSet<Dyn>>", "SequenceNode<S>", "sequence"),
    ("insert_set", "insert_set", "filters: impl IntoIterator<Item = UnionSet<Dyn>>", "SetNode<S>", "set"),
):
    schedule_model(
        f"isl_schedule_node_{stem}",
        "ScheduleNode<S = Dyn>",
        item,
        f"pub fn {item}(self, {argument}) -> {result_type}",
        receiver="self",
        ownership=f"consumes the cursor and {label} payload; returns a cursor refined to the inserted {label} node",
        tuple_equation="tree root-domain descriptor S is preserved; local payload layouts are runtime-checked",
        fallibility="contract panic; cancellation/work-budget unwind",
        error_type="panic(context/shape/position contract); Cancelled at the active Context scope",
        parameter_alignment="automatically aligns named parameters before insertion",
        rationale=f"The result is statically known to point at the inserted {label} node.",
    )

schedule_model(
    "isl_schedule_node_cut",
    "ScheduleNode<S = Dyn>",
    "cut",
    "pub fn cut(self) -> LeafNode<S>",
    receiver="self",
    ownership="consumes the cursor/subtree; returns a cursor refined to the replacement leaf",
    tuple_equation="preserves root-domain descriptor S",
    fallibility="contract panic",
    error_type="panic(root/sequence-child position contract)",
    rationale="The documented replacement kind is always a leaf and should remain refined.",
)
schedule_model(
    "isl_schedule_node_delete",
    "ScheduleNode<S = Dyn>",
    "delete",
    "pub fn delete(self) -> ScheduleNode<S>",
    receiver="self",
    ownership="consumes the cursor; returns the replacement child or leaf cursor",
    tuple_equation="preserves root-domain descriptor S",
    fallibility="contract panic",
    error_type="panic(root/kind/anchoring position contract)",
    rationale="The replacement may have any kind, so deletion returns the generic owned cursor.",
)
for stem, item, label in (
    ("order_before", "order_before", "before"),
    ("order_after", "order_after", "after"),
):
    schedule_model(
        f"isl_schedule_node_{stem}",
        "ScheduleNode<S = Dyn>",
        item,
        f"pub fn {item}(self, filter: UnionSet<Dyn>) -> ScheduleNode<S>",
        receiver="self",
        ownership="consumes cursor/filter; returns the cursor in the rewritten persistent tree",
        tuple_equation="preserves S; filter selects runtime reaching domains",
        fallibility="contract panic; cancellation/work-budget unwind",
        error_type="panic(context/domain/position contract); Cancelled at the active Context scope",
        parameter_alignment="automatically aligns named parameters before ordering",
        rationale=f"Order selected reaching instances {label} the current subtree.",
    )
for stem, item, label in (
    ("graft_before", "graft_before", "before"),
    ("graft_after", "graft_after", "after"),
):
    schedule_model(
        f"isl_schedule_node_{stem}",
        "ScheduleNode<S = Dyn>",
        item,
        f"pub fn {item}<T: TupleSpec>(self, graft: ScheduleNode<T>) -> ScheduleNode<S>",
        receiver="self",
        ownership="consumes both cursors; returns the original cursor position in the rewritten tree",
        tuple_equation="main tree retains S; extension-root graft has independently checked runtime domain T",
        fallibility="contract panic; cancellation/work-budget unwind",
        error_type="panic(context/graft-root/position contract); Cancelled at the active Context scope",
        parameter_alignment="automatically aligns named parameters before grafting",
        rationale=f"Insert a compatible extension tree {label} the current cursor without conflating its root descriptor with S.",
    )
schedule_model(
    "isl_schedule_node_group",
    "ScheduleNode<S = Dyn>",
    "group",
    "pub fn group(self, group: Id) -> ScheduleNode<S>",
    receiver="self",
    ownership="consumes the cursor/id; returns the same logical cursor below the inserted expansion",
    tuple_equation="root domain S is preserved; group instances use a derived runtime tuple",
    fallibility="contract panic; cancellation/work-budget unwind",
    error_type="panic(context/prefix-schedule contract); Cancelled at the active Context scope",
    rationale="Grouping rewrites ancestors but preserves the cursor's complete schedule-domain contract.",
)
add(
    "isl_schedule_node_reset_user",
    excluded("Removing identity tokens creates different IDs and discards owner associations; schedule-node reset_user is explicitly excluded, not token stripping."),
)
schedule_model(
    "isl_schedule_node_align_params",
    "ScheduleNode<S = Dyn>",
    "align_params",
    "pub fn align_params(self, model: Space) -> ScheduleNode<S>",
    receiver="self",
    ownership="consumes cursor/model; returns the aligned cursor",
    tuple_equation="preserves S",
    fallibility="contract panic for mixed contexts or unnamed parameters",
    error_type="panic(contract)",
    parameter_alignment="explicitly aligns every referenced tree object to the model parameter order",
    rationale="Retain caller-controlled parameter ordering for cursor-level transformations.",
)

schedule_model(
    "isl_schedule_node_band_get_space",
    "BandNodeRef<'a, S = Dyn>",
    "space",
    "pub fn space(&self) -> Space",
    receiver="&self",
    ownership="borrows the band; returns its owned dynamic partial-schedule space",
    tuple_equation="runtime reaching domains -> runtime band tuple",
    weakening="local band/reaching-domain layout is not the root-domain descriptor S",
    rationale="The full partial-schedule space remains the dynamic reflection type.",
)
schedule_model(
    "isl_schedule_node_band_get_partial_schedule",
    "BandNodeRef<'a, S = Dyn>",
    "partial_schedule",
    "pub fn partial_schedule(&self) -> MultiUnionPwAff<Dyn, Dyn>",
    receiver="&self",
    ownership="borrows the band; returns an owned partial schedule",
    tuple_equation="runtime reaching domains -> runtime band tuple",
    weakening="local layouts are tree-dependent",
    rationale="A band may occur below expansion nodes, so its local endpoints cannot honestly reuse S.",
)
schedule_model(
    "isl_schedule_node_band_get_partial_schedule_union_map",
    "BandNodeRef<'a, S = Dyn>",
    "partial_schedule_map",
    "pub fn partial_schedule_map(&self) -> UnionMap<Dyn, Dyn>",
    receiver="&self",
    ownership="borrows the band; returns an owned map-form partial schedule",
    tuple_equation="runtime reaching domains -> runtime band tuple",
    weakening="local layouts are tree-dependent",
    rationale="Retain the exact map-form representation for callers needing relation operations.",
)
for suffix, item, result, label in (
    ("n_member", "n_members", "usize", "member count"),
    ("get_permutable", "is_permutable", "bool", "permutable flag"),
):
    schedule_model(
        f"isl_schedule_node_band_{suffix}",
        "BandNodeRef<'a, S = Dyn>",
        item,
        f"pub fn {item}(&self) -> {result}",
        receiver="&self",
        ownership="borrows the refined band",
        tuple_equation="preserves S",
        rationale=f"Expose the band {label} through a checked kind-specific view.",
    )
for suffix, item, result, label in (
    ("get_coincident", "member_coincident", "bool", "coincidence flag"),
    ("get_ast_loop_type", "member_ast_loop_type", "AstLoopType", "AST loop type"),
    ("get_isolate_ast_loop_type", "member_isolate_ast_loop_type", "AstLoopType", "isolated AST loop type"),
):
    schedule_model(
        f"isl_schedule_node_band_member_{suffix}",
        "BandNodeRef<'a, S = Dyn>",
        item,
        f"pub fn {item}(&self, pos: usize) -> {result}",
        receiver="&self",
        ownership="borrows the refined band",
        tuple_equation="preserves S",
        fallibility="contract panic",
        error_type="panic(member bounds contract)",
        rationale=f"Expose the per-member {label} with a typed value and bounds contract.",
    )
for suffix, item, argument, label in (
    ("set_coincident", "set_member_coincident", "coincident: bool", "coincidence flag"),
    ("set_ast_loop_type", "set_member_ast_loop_type", "loop_type: AstLoopType", "AST loop type"),
    ("set_isolate_ast_loop_type", "set_member_isolate_ast_loop_type", "loop_type: AstLoopType", "isolated AST loop type"),
):
    schedule_model(
        f"isl_schedule_node_band_member_{suffix}",
        "BandNode<S = Dyn>",
        item,
        f"pub fn {item}(self, pos: usize, {argument}) -> BandNode<S>",
        receiver="self",
        ownership="consumes and returns the owned band refinement",
        tuple_equation="preserves S",
        fallibility="contract panic",
        error_type="panic(member bounds contract)",
        rationale=f"Owned kind refinement unlocks the consuming per-member {label} update.",
    )
for suffix, item, argument, label in (
    ("set_permutable", "set_permutable", "permutable: bool", "permutable flag"),
    ("set_ast_build_options", "set_ast_build_options", "options: UnionSet<Dyn>", "AST build options"),
):
    schedule_model(
        f"isl_schedule_node_band_{suffix}",
        "BandNode<S = Dyn>",
        item,
        f"pub fn {item}(self, {argument}) -> BandNode<S>",
        receiver="self",
        ownership="consumes the band/payload; returns the owned band refinement",
        tuple_equation="preserves root S; local option layout is runtime-checked",
        fallibility="contract panic",
        error_type="panic(context/shape contract)",
        rationale=f"Owned kind refinement unlocks the consuming {label} update.",
    )
for suffix, item, result, label in (
    ("get_ast_build_options", "ast_build_options", "UnionSet<Dyn>", "AST build options"),
    ("get_ast_isolate_option", "ast_isolate_option", "Set<Dyn>", "isolate option"),
):
    schedule_model(
        f"isl_schedule_node_band_{suffix}",
        "BandNodeRef<'a, S = Dyn>",
        item,
        f"pub fn {item}(&self) -> {result}",
        receiver="&self",
        ownership="borrows the band; returns an owned option-set handle",
        tuple_equation="option domains encode runtime schedule bands and are intentionally Dyn",
        weakening="AST option schemas are generated from local schedule depth",
        rationale=f"Expose the band {label} without inventing a root-domain tuple equation.",
    )
for suffix, item, argument, label in (
    ("scale", "scale", "factors: MultiVal<Dyn>", "scale"),
    ("scale_down", "scale_down", "factors: MultiVal<Dyn>", "scale-down"),
    ("mod", "modulo", "moduli: MultiVal<Dyn>", "modulo"),
    ("shift", "shift", "offsets: MultiUnionPwAff<Dyn, Dyn>", "shift"),
    ("tile", "tile", "sizes: MultiVal<Dyn>", "tiling"),
):
    schedule_model(
        f"isl_schedule_node_band_{suffix}",
        "BandNode<S = Dyn>",
        item,
        f"pub fn {item}(self, {argument}) -> BandNode<S>",
        receiver="self",
        ownership="consumes the band/payload; returns an owned band refinement",
        tuple_equation="root-domain S is preserved; payload must match the runtime band tuple",
        fallibility="contract panic; cancellation/work-budget unwind",
        error_type="panic(context/band-space contract); Cancelled at the active Context scope",
        rationale=f"Owned band refinement statically gates the consuming partial-schedule {label} transform.",
    )
schedule_model(
    "isl_schedule_node_band_sink",
    "BandNode<S = Dyn>",
    "sink",
    "pub fn sink(self) -> BandNode<S>",
    receiver="self",
    ownership="consumes the band cursor; returns it at its deepest legal position",
    tuple_equation="preserves S",
    fallibility="contract panic",
    error_type="panic(anchored-subtree contract)",
    rationale="The moved node remains a band, so the owned refinement is preserved.",
)
schedule_model(
    "isl_schedule_node_band_split",
    "BandNode<S = Dyn>",
    "split",
    "pub fn split(self, pos: usize) -> BandNode<S>",
    receiver="self",
    ownership="consumes the band; returns the outer split band refinement",
    tuple_equation="preserves S",
    fallibility="contract panic",
    error_type="panic(member split-position contract)",
    rationale="Splitting creates nested bands and returns the statically known outer band.",
)

for symbol, target_type, item, result, equation, label in (
    ("isl_schedule_node_context_get_context", "ContextNodeRef<'a, S = Dyn>", "context", "Set<Dyn>", "runtime outer schedule tuple context", "context constraints"),
    ("isl_schedule_node_domain_get_domain", "DomainNodeRef<'a, S = Dyn>", "domain", "UnionSet<S>", "root scheduled domain S", "domain"),
    ("isl_schedule_node_expansion_get_expansion", "ExpansionNodeRef<'a, S = Dyn>", "expansion", "UnionMap<Dyn, Dyn>", "runtime reaching domains -> expanded domains", "expansion relation"),
    ("isl_schedule_node_expansion_get_contraction", "ExpansionNodeRef<'a, S = Dyn>", "contraction", "UnionPwMultiAff<Dyn, Dyn>", "expanded domains -> runtime reaching domains", "contraction function"),
    ("isl_schedule_node_extension_get_extension", "ExtensionNodeRef<'a, S = Dyn>", "extension", "UnionMap<Dyn, Dyn>", "runtime outer schedule tuple -> added domains", "extension relation"),
    ("isl_schedule_node_filter_get_filter", "FilterNodeRef<'a, S = Dyn>", "filter", "UnionSet<Dyn>", "runtime reaching domains", "filter"),
    ("isl_schedule_node_guard_get_guard", "GuardNodeRef<'a, S = Dyn>", "guard", "Set<Dyn>", "runtime outer schedule tuple", "guard constraints"),
    ("isl_schedule_node_mark_get_id", "MarkNodeRef<'a, S = Dyn>", "id", "Id", "preserves S", "mark identifier"),
):
    schedule_model(
        symbol,
        target_type,
        item,
        f"pub fn {item}(&self) -> {result}",
        receiver="&self",
        ownership=f"borrows the refined node; returns an owned {label} handle",
        tuple_equation=equation,
        weakening="local schedule-tree layout is runtime-dependent" if "Dyn" in result else "none",
        rationale=f"Kind refinement makes the {label} getter statically applicable.",
    )

for symbol, item, args, label in (
    ("isl_schedule_node_sequence_splice_child", "splice_child", "pos: usize", "selected nested sequence"),
    ("isl_schedule_node_sequence_splice_children", "splice_children", "", "all nested sequences"),
):
    comma_args = f", {args}" if args else ""
    schedule_model(
        symbol,
        "SequenceNode<S = Dyn>",
        item,
        f"pub fn {item}(self{comma_args}) -> SequenceNode<S>",
        receiver="self",
        ownership="consumes and returns the owned sequence refinement",
        tuple_equation="preserves S",
        fallibility="contract panic",
        error_type="panic(child-position/kind contract)",
        rationale=f"Flatten {label} while retaining the statically known sequence kind.",
    )

for stem, label in (
    ("tile_scale_tile_loops", "tile-loop scaling policy"),
    ("tile_shift_point_loops", "point-loop shifting policy"),
):
    schedule_model(
        f"isl_options_get_{stem}",
        "Context",
        stem,
        f"pub fn {stem}(&self) -> bool",
        receiver="&self",
        ownership="borrows Context",
        tuple_equation="not applicable",
        rationale=f"Expose the {label} through a typed Context accessor.",
    )
    schedule_model(
        f"isl_options_set_{stem}",
        "Context",
        f"set_{stem}",
        f"pub fn set_{stem}(&self, value: bool)",
        receiver="&self",
        ownership="borrows Context and stores the context-local tiling option",
        tuple_equation="not applicable",
        rationale=f"Expose the {label} through a typed Context setter.",
    )

schedule_model(
    "isl_schedule_node_to_str",
    "ScheduleNode<S = Dyn>",
    "Display::fmt",
    "impl<S: TupleSpec> Display for ScheduleNode<S>",
    receiver="trait impl",
    ownership="formatting borrows the cursor subtree",
    tuple_equation="preserves S",
    rationale="Canonical schedule-tree YAML is the cursor's default textual form.",
)
schedule_model(
    "isl_schedule_node_dump",
    "ScheduleNode<S = Dyn>",
    "Debug::fmt",
    "impl<S: TupleSpec> Debug for ScheduleNode<S>",
    receiver="trait impl",
    ownership="formatting borrows the cursor subtree",
    tuple_equation="preserves S",
    rationale="Typed diagnostic formatting replaces the stderr dump function.",
)
for symbol, rationale in {
    "isl_schedule_node_copy": "Clone replaces the C cursor copy operation.",
    "isl_schedule_node_free": "Drop replaces manual release.",
    "isl_printer_print_schedule_node": "The generic Printer::print dispatch owns explicit schedule-node printing.",
}.items():
    add(symbol, excluded(rationale))


def ast_codegen(
    symbol: str,
    target_type: str,
    item: str,
    signature: str,
    *,
    receiver: str,
    ownership: str,
    rationale: str,
    fallibility: str = "infallible",
    error_type: str = "Never",
    callback_behavior: str = "none",
    user_error_behavior: str = "not applicable",
) -> None:
    add(
        symbol,
        supported(
            target_type,
            item,
            signature,
            receiver=receiver,
            ownership=ownership,
            tuple_equation="inputs are runtime AST-generation domains; AstBuild/AstNode have no stable tuple descriptor",
            fallibility=fallibility,
            error_type=error_type,
            callback_behavior=callback_behavior,
            user_error_behavior=user_error_behavior,
            component="ast-codegen",
            phase="7",
            oracle_id="ast.codegen",
            rationale=rationale,
        ),
    )


ast_codegen(
    "isl_ast_build_alloc",
    "AstBuild",
    "new",
    "pub fn new(ctx: &Context) -> AstBuild",
    receiver="associated",
    ownership="borrows Context; returns an owned builder with default generation state",
    rationale="Construct the non-generic AST builder; deferred hooks live in an explicit sidecar.",
)
ast_codegen(
    "isl_ast_build_from_context",
    "AstBuild",
    "from_context",
    "pub fn from_context(context: Set<Dyn>) -> AstBuild",
    receiver="associated",
    ownership="consumes the build context; returns an owned builder",
    rationale="The context may include parameters and outer schedule dimensions, so its local tuple remains dynamic.",
)
ast_codegen(
    "isl_ast_build_get_ctx",
    "AstBuild",
    "ctx",
    "pub fn ctx(&self) -> &Context",
    receiver="&self",
    ownership="borrows the builder and retained Context",
    rationale="Borrow the Context retained by AST-generation state.",
)
ast_codegen(
    "isl_ast_build_get_schedule_space",
    "AstBuild",
    "schedule_space",
    "pub fn schedule_space(&self) -> Space",
    receiver="&self",
    ownership="borrows the builder; returns an owned dynamic schedule space",
    rationale="The schedule depth evolves during generation and is therefore reflected by dynamic Space.",
)
ast_codegen(
    "isl_ast_build_get_schedule",
    "AstBuild",
    "schedule",
    "pub fn schedule(&self) -> UnionMap<Dyn, Dyn>",
    receiver="&self",
    ownership="borrows the builder; returns an owned partial schedule relation",
    rationale="Both active domain and partial schedule-vector layouts are computation-local.",
)
ast_codegen(
    "isl_ast_build_restrict",
    "AstBuild",
    "restrict",
    "pub fn restrict(self, context: Set<Dyn>) -> AstBuild",
    receiver="self",
    ownership="consumes builder/context; returns the restricted builder",
    fallibility="contract panic; cancellation/work-budget unwind",
    error_type="panic(context/schedule-space contract); Cancelled at the active Context scope",
    rationale="Intersect the active generation context, permitting the C contract's additional parameters.",
)
ast_codegen(
    "isl_ast_build_set_options",
    "AstBuild",
    "set_options",
    "pub fn set_options(self, options: UnionMap<Dyn, Dyn>) -> AstBuild",
    receiver="self",
    ownership="consumes builder/options; returns the configured builder",
    fallibility="contract panic",
    error_type="panic(context/options-schema contract)",
    rationale="Keep schedule-tree AST generation options as their semantic union relation.",
)
ast_codegen(
    "isl_ast_build_set_iterators",
    "AstBuild",
    "set_iterators",
    "pub fn set_iterators(self, iterators: impl IntoIterator<Item = Id>) -> AstBuild",
    receiver="self",
    ownership="consumes the builder and iterator identifiers; returns the configured builder",
    fallibility="contract panic",
    error_type="panic(context contract)",
    rationale="An IntoIterator replaces the generated Id list wrapper.",
)

for stem, item, input_type, label in (
    ("expr_from_set", "expr_from_set", "Set<S>", "set predicate"),
    ("expr_from_pw_aff", "expr_from_pw_aff", "PwAff<S>", "piecewise affine expression"),
    ("access_from_pw_multi_aff", "access_from_pw_multi_aff", "PwMultiAff<D, R>", "piecewise multi-affine access"),
    ("access_from_multi_pw_aff", "access_from_multi_pw_aff", "MultiPwAff<D, R>", "multi-piecewise-affine access"),
    ("call_from_pw_multi_aff", "call_from_pw_multi_aff", "PwMultiAff<D, R>", "piecewise multi-affine call"),
    ("call_from_multi_pw_aff", "call_from_multi_pw_aff", "MultiPwAff<D, R>", "multi-piecewise-affine call"),
):
    generics = "<S: TupleSpec>" if input_type.endswith("<S>") else "<D: TupleSpec, R: TupleSpec>"
    ast_codegen(
        f"isl_ast_build_{stem}",
        "AstBuild",
        item,
        f"pub fn {item}{generics}(&self, input: {input_type}) -> AstExpr",
        receiver="&self",
        ownership=f"borrows the builder; consumes the {label}; returns an owned AST expression",
        fallibility="contract/internal panic; cancellation/work-budget unwind",
        error_type="panic(context/applicability/invariant); Cancelled at the active Context scope",
        rationale=f"Generate an AST expression for the {label} using the current build domain and iterator mapping.",
    )

def ast_node_terminal(symbol: str, item: str, schedule_type: str, label: str) -> None:
    generics = "<S: TupleSpec>" if schedule_type == "Schedule<S>" else "<S: TupleSpec, T: TupleSpec>"
    ast_codegen(
        symbol,
        "AstBuild",
        f"{item}; {item}_with; try_{item}_with",
        f"pub fn {item}{generics}(&self, schedule: {schedule_type}) -> AstNode; pub fn {item}_with{generics}(&self, schedule: {schedule_type}, callbacks: &mut AstBuildCallbacks<'_, Infallible>) -> AstNode; pub fn try_{item}_with{generics[:-1] + ', E>'}(&self, schedule: {schedule_type}, callbacks: &mut AstBuildCallbacks<'_, E>) -> Result<AstNode, CallbackError<E>>",
        receiver="&self",
        ownership=f"borrows the builder; consumes the {label}; callback sidecar is mutably borrowed for this run",
        fallibility="typed callback/unsupported error in try variant; contract/internal panic; cancellation/work-budget unwind",
        error_type="CallbackError<E>; panic(contract/internal); Cancelled at the active Context scope",
        callback_behavior="sidecar hooks are invoked only during this generation call and never stored in AstBuild",
        user_error_behavior="try variant returns callback E unchanged through CallbackError::Callback; panics unwind",
        rationale=f"Provide default, infallible-hook, and fallible-hook terminals for the {label}.",
    )


ast_node_terminal(
    "isl_ast_build_node_from_schedule",
    "node_from_schedule",
    "Schedule<S>",
    "schedule tree",
)
ast_node_terminal(
    "isl_ast_build_node_from_schedule_map",
    "node_from_schedule_map",
    "UnionMap<S, T>",
    "flat schedule map",
)

for stem, item, input_signature, output_signature, label in (
    ("at_each_domain", "at_each_domain", "AstNode, &AstBuild", "AstNode", "domain-node rewrite"),
    ("after_each_for", "after_each_for", "AstNode, &AstBuild", "AstNode", "post-loop rewrite"),
    ("after_each_mark", "after_each_mark", "AstNode, &AstBuild", "AstNode", "post-mark rewrite"),
    ("before_each_for", "before_each_for", "&AstBuild", "Option<Id>", "pre-loop iterator override"),
    ("before_each_mark", "before_each_mark", "&Id, &AstBuild", "()", "pre-mark observation"),
    ("create_leaf", "create_leaf", "AstBuild", "AstNode", "leaf construction"),
):
    ast_codegen(
        f"isl_ast_build_set_{stem}",
        "AstBuildCallbacks<'cb, E = Infallible>",
        f"{item}; try_{item}",
        f"pub fn {item}(self, f: impl FnMut({input_signature}) -> {output_signature} + 'cb) -> Self; pub fn try_{item}(self, f: impl FnMut({input_signature}) -> Result<{output_signature}, E> + 'cb) -> Self",
        receiver="self",
        ownership="consumes and returns the sidecar; owns the boxed callback for the sidecar lifetime only",
        fallibility="optional typed user callback error at AST generation",
        error_type="E through CallbackError<E>",
        callback_behavior="stored only in the explicit lifetime-bearing sidecar; invoked during one or more explicit generation calls",
        user_error_behavior="try hook returns E unchanged through CallbackError::Callback; panics unwind",
        rationale=f"Move the deferred {label} hook out of AstBuild so capture lifetime and failure remain explicit.",
    )

for symbol, rationale in {
    "isl_ast_build_copy": "Clone replaces the C copy operation; callback state is not embedded in AstBuild.",
    "isl_ast_build_free": "Drop replaces manual release; callback state is owned separately by AstBuildCallbacks.",
    "isl_ast_build_ast_from_schedule": "This documented old name is replaced by AstBuild::node_from_schedule_map.",
}.items():
    add(symbol, excluded(rationale))


for stem, value_type, label in (
    ("ast_build_atomic_upper_bound", "bool", "atomic-upper-bound generation policy"),
    ("ast_build_prefer_pdiv", "bool", "positive-division preference"),
    ("ast_build_detect_min_max", "bool", "min/max detection policy"),
    ("ast_build_exploit_nested_bounds", "bool", "nested-bound exploitation policy"),
    ("ast_build_group_coscheduled", "bool", "co-scheduled-domain grouping policy"),
    ("ast_build_separation_bounds", "SeparationBounds", "explicit/implicit separation-bounds policy"),
    ("ast_build_scale_strides", "bool", "stride scaling policy"),
    ("ast_build_allow_else", "bool", "else-generation policy"),
    ("ast_build_allow_or", "bool", "disjunction-generation policy"),
):
    ast_codegen(
        f"isl_options_get_{stem}",
        "Context",
        stem,
        f"pub fn {stem}(&self) -> {value_type}",
        receiver="&self",
        ownership="borrows Context",
        rationale=f"Expose the {label} through a typed Context accessor.",
    )
    ast_codegen(
        f"isl_options_set_{stem}",
        "Context",
        f"set_{stem}",
        f"pub fn set_{stem}(&self, value: {value_type})",
        receiver="&self",
        ownership="borrows Context and stores the context-local AST generation option",
        rationale=f"Expose the {label} through a typed Context setter.",
    )


def polynomial(
    symbol: str,
    target_type: str,
    item: str,
    signature: str,
    *,
    receiver: str,
    ownership: str,
    tuple_equation: str,
    rationale: str,
    weakening: str = "none",
    fallibility: str = "infallible",
    error_type: str = "Never",
    parameter_alignment: str = "not applicable",
    callback_behavior: str = "none",
    user_error_behavior: str = "not applicable",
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
            feature="polynomial",
            component="polynomial",
            phase="6",
            oracle_id="polynomial.algebra",
            rationale=rationale,
        ),
    )


for stem in ("qpolynomial", "pw_qpolynomial", "pw_qpolynomial_fold"):
    element = {
        "qpolynomial": "QPolynomial",
        "pw_qpolynomial": "PwQPolynomial",
        "pw_qpolynomial_fold": "PwQPolynomialFold",
    }[stem]
    for suffix in (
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
        f"from_{stem}",
        "get_at",
        "get_ctx",
        f"get_{stem}",
        "insert",
        "map",
        f"n_{stem}",
        "reverse",
        "set_at",
        f"set_{stem}",
        "size",
        "sort",
        "swap",
        "to_str",
    ):
        add(
            f"isl_{stem}_list_{suffix}",
            excluded(
                f"Vec<{element}<Dyn>>, slices, iterators, and standard collection algorithms replace the generated public list wrapper."
            ),
        )

for symbol in {
    "isl_printer_print_qpolynomial",
    "isl_printer_print_qpolynomial_list",
    "isl_printer_print_qpolynomial_fold",
    "isl_printer_print_pw_qpolynomial",
    "isl_printer_print_pw_qpolynomial_list",
    "isl_printer_print_pw_qpolynomial_fold",
    "isl_printer_print_pw_qpolynomial_fold_list",
    "isl_printer_print_union_pw_qpolynomial",
    "isl_printer_print_union_pw_qpolynomial_fold",
}:
    add(symbol, excluded("The generic Printer::print dispatch owns explicit polynomial printing; generated list wrappers are absent."))


polynomial(
    "isl_qpolynomial_get_ctx",
    "QPolynomial<S = Dyn>",
    "ctx",
    "pub fn ctx(&self) -> &Context",
    receiver="&self",
    ownership="borrows the polynomial and retained Context",
    tuple_equation="S -> Context",
    rationale="Borrow the Context retained by the polynomial domain.",
)
polynomial(
    "isl_qpolynomial_get_domain_space",
    "QPolynomial<S = Dyn>",
    "domain_space",
    "pub fn domain_space(&self) -> SetSpace<S>",
    receiver="&self",
    ownership="borrows the polynomial; returns an owned checked domain space",
    tuple_equation="QPolynomial<S> -> SetSpace<S>",
    rationale="Expose the internal set domain without the synthetic scalar result dimension.",
)
polynomial(
    "isl_qpolynomial_get_space",
    "QPolynomial<S = Dyn>",
    "space",
    "pub fn space(&self) -> MapSpace<S, Anonymous>",
    receiver="&self",
    ownership="borrows the polynomial; returns an owned checked scalar-function space",
    tuple_equation="QPolynomial<S> -> MapSpace<S, Anonymous>",
    rationale="The external quasi-polynomial space is a scalar function over S.",
)
polynomial(
    "isl_qpolynomial_dim",
    "QPolynomial<S = Dyn>",
    "dim; total_dim",
    "pub fn dim(&self, dim: QPolynomialDim) -> usize; pub fn total_dim(&self) -> usize",
    receiver="&self",
    ownership="borrows the polynomial",
    tuple_equation="S plus local divisions and one anonymous scalar result -> usize",
    rationale="QPolynomialDim exposes Param/In/Out/Div without the invalid raw C selector space.",
)
polynomial(
    "isl_qpolynomial_involves_dims",
    "QPolynomial<S = Dyn>",
    "involves_dims",
    "pub fn involves_dims(&self, dim: QPolynomialDim, range: impl RangeBounds<usize>) -> bool",
    receiver="&self",
    ownership="borrows the polynomial",
    tuple_equation="queries S/local-div variables",
    fallibility="contract panic",
    error_type="panic(selector/range contract)",
    rationale="A typed selector and Rust range replace raw dimension kind plus first/count.",
)
polynomial(
    "isl_qpolynomial_get_constant_val",
    "QPolynomial<S = Dyn>",
    "constant",
    "pub fn constant(&self) -> Val",
    receiver="&self",
    ownership="borrows the polynomial; returns an owned exact value",
    tuple_equation="S -> Val",
    rationale="Return the exact constant term, including the value-domain NaN/infinity cases.",
)
polynomial(
    "isl_qpolynomial_set_dim_name",
    "QPolynomial<S = Dyn>",
    "set_dim_name",
    "pub fn set_dim_name<'a>(self, dim: QPolynomialDim, pos: usize, name: impl IntoName<'a>) -> QPolynomial<S>",
    receiver="self",
    ownership="consumes the polynomial/name; returns the relabeled polynomial",
    tuple_equation="S -> S; ordinary dimension names are outside tuple type facts",
    fallibility="contract panic",
    error_type="panic(selector/position/name contract)",
    rationale="Use the polynomial-specific dimension selector while preserving semantic tuple facts.",
)

for stem, item, label in (
    ("zero", "zero", "zero"),
    ("one", "one", "one"),
    ("infty", "infinity", "positive infinity"),
    ("neginfty", "negative_infinity", "negative infinity"),
    ("nan", "nan", "NaN"),
):
    polynomial(
        f"isl_qpolynomial_{stem}_on_domain",
        "QPolynomial<S = Dyn>",
        item,
        f"pub fn {item}(domain: SetSpace<S>) -> QPolynomial<S>",
        receiver="associated",
        ownership="consumes the checked domain; returns an owned constant polynomial",
        tuple_equation="SetSpace<S> -> QPolynomial<S>",
        rationale=f"Construct the exact {label} value over a checked set domain.",
    )
polynomial(
    "isl_qpolynomial_val_on_domain",
    "QPolynomial<S = Dyn>",
    "from_val",
    "pub fn from_val(domain: SetSpace<S>, value: impl IntoVal) -> QPolynomial<S>",
    receiver="associated",
    ownership="consumes the checked domain and converted exact value",
    tuple_equation="SetSpace<S> x Val -> QPolynomial<S>",
    fallibility="contract panic",
    error_type="panic(context contract)",
    rationale="One IntoVal constructor covers exact scalar representation choices.",
)
polynomial(
    "isl_qpolynomial_var_on_domain",
    "QPolynomial<S = Dyn>",
    "variable",
    "pub fn variable(domain: SetSpace<S>, dim: SetDim, pos: usize) -> QPolynomial<S>",
    receiver="associated",
    ownership="consumes the checked domain; returns an owned coordinate polynomial",
    tuple_equation="SetSpace<S> coordinate -> QPolynomial<S>",
    fallibility="contract panic",
    error_type="panic(selector/position contract)",
    rationale="SetDim admits exactly the parameter/set coordinates valid for a domain variable.",
)

for stem, item, label in (
    ("is_zero", "is_zero", "zero"),
    ("is_nan", "is_nan", "NaN"),
    ("is_infty", "is_infinite", "positive infinity"),
    ("is_neginfty", "is_negative_infinite", "negative infinity"),
    ("isa_aff", "is_affine", "affine representability"),
):
    polynomial(
        f"isl_qpolynomial_{stem}",
        "QPolynomial<S = Dyn>",
        item,
        f"pub fn {item}(&self) -> bool",
        receiver="&self",
        ownership="borrows the polynomial",
        tuple_equation="preserves S",
        rationale=f"Expose the structural {label} predicate as bool.",
    )
polynomial(
    "isl_qpolynomial_sgn",
    "QPolynomial<S = Dyn>",
    "signum",
    "pub fn signum(&self) -> i32",
    receiver="&self",
    ownership="borrows the polynomial",
    tuple_equation="S -> {-1, 0, 1}",
    rationale="Retain the exact C sign classification for constant/infinite polynomial values.",
)
polynomial(
    "isl_qpolynomial_plain_is_equal",
    "QPolynomial<S = Dyn>",
    "plain_is_equal",
    "pub fn plain_is_equal<T: TupleSpec>(&self, other: &QPolynomial<T>) -> bool",
    receiver="&self",
    ownership="borrows both polynomials",
    tuple_equation="runtime representation comparison",
    parameter_alignment="no alignment; compares stored spaces/divisions/polynomial representation",
    rationale="Keep the explicit plain name because this is structural rather than canonical semantic equality.",
)

for stem, item, label in (
    ("add", "add", "addition"),
    ("sub", "sub", "subtraction"),
    ("mul", "mul", "multiplication"),
):
    polynomial(
        f"isl_qpolynomial_{stem}",
        "QPolynomial<S = Dyn>",
        item,
        f"pub fn {item}(self, other: QPolynomial<S>) -> QPolynomial<S>",
        receiver="self",
        ownership="consumes both polynomials; returns an owned result",
        tuple_equation="QPolynomial<S> x QPolynomial<S> -> QPolynomial<S>",
        fallibility="contract panic; cancellation/work-budget unwind",
        error_type="panic(context/domain contract); Cancelled at the active Context scope",
        parameter_alignment="automatically aligns named parameters before arithmetic",
        rationale=f"Preserve the common set-domain descriptor through exact polynomial {label}.",
    )
polynomial(
    "isl_qpolynomial_neg",
    "QPolynomial<S = Dyn>",
    "negate",
    "pub fn negate(self) -> QPolynomial<S>",
    receiver="self",
    ownership="consumes and returns the owned polynomial",
    tuple_equation="S -> S",
    rationale="Exact negation preserves the polynomial domain.",
)
polynomial(
    "isl_qpolynomial_pow",
    "QPolynomial<S = Dyn>",
    "pow",
    "pub fn pow(self, exponent: u32) -> QPolynomial<S>",
    receiver="self",
    ownership="consumes and returns the owned polynomial",
    tuple_equation="S -> S",
    fallibility="cancellation/work-budget unwind",
    error_type="Cancelled at the active Context scope",
    rationale="A non-negative exponent preserves the polynomial domain.",
)
for stem, item, label in (
    ("scale_val", "scale", "scaling"),
    ("scale_down_val", "scale_down", "inverse scaling"),
):
    polynomial(
        f"isl_qpolynomial_{stem}",
        "QPolynomial<S = Dyn>",
        item,
        f"pub fn {item}(self, factor: impl IntoVal) -> QPolynomial<S>",
        receiver="self",
        ownership="consumes the polynomial and converted exact factor",
        tuple_equation="S -> S",
        fallibility="contract panic; cancellation/work-budget unwind",
        error_type="panic(context/nonzero-divisor contract); Cancelled at the active Context scope",
        rationale=f"IntoVal unifies exact scalar representations for polynomial {label}.",
    )

for stem, item, args, label in (
    ("insert_dims", "insert_dims", "dim: QPolynomialDim, pos: usize, n: usize", "insertion"),
    ("add_dims", "add_dims", "dim: QPolynomialDim, n: usize", "append"),
    ("drop_dims", "drop_dims", "dim: QPolynomialDim, range: impl RangeBounds<usize>", "projection"),
    ("move_dims", "move_dims", "dst: (QPolynomialDim, usize), src: (QPolynomialDim, usize), n: usize", "movement"),
):
    polynomial(
        f"isl_qpolynomial_{stem}",
        "QPolynomial<S = Dyn>",
        item,
        f"pub fn {item}(self, {args}) -> QPolynomial<Dyn>",
        receiver="self",
        ownership="consumes the polynomial; returns the runtime-reshaped polynomial",
        tuple_equation="S -> Dyn after runtime coordinate-layout change",
        weakening="runtime-dependent dimension edit invalidates fixed/exact tuple layout",
        fallibility="contract panic",
        error_type="panic(selector/range/layout contract)",
        rationale=f"Dimension {label} may change a caller-declared domain schema and therefore returns Dyn.",
    )
polynomial(
    "isl_qpolynomial_project_domain_on_params",
    "QPolynomial<S = Dyn>",
    "project_domain_on_params",
    "pub fn project_domain_on_params(self) -> QPolynomial<Anonymous>",
    receiver="self",
    ownership="consumes and returns the projected polynomial",
    tuple_equation="S -> Anonymous parameter-only domain",
    weakening="domain coordinates are removed exactly",
    rationale="Projecting every set coordinate yields the statically anonymous domain.",
)
polynomial(
    "isl_qpolynomial_domain_reverse",
    "QPolynomial<Pair<D, R>>",
    "domain_reverse",
    "pub fn domain_reverse(self) -> QPolynomial<Pair<R, D>>",
    receiver="self",
    ownership="consumes and returns the reversed-domain polynomial",
    tuple_equation="Pair<D, R> -> Pair<R, D>",
    fallibility="contract panic",
    error_type="panic(wrapped-domain contract)",
    rationale="The Pair descriptor preserves the exact wrapped-domain reversal.",
)
polynomial(
    "isl_qpolynomial_substitute",
    "QPolynomial<S = Dyn>",
    "substitute",
    "pub fn substitute(self, dim: QPolynomialDim, range: impl RangeBounds<usize>, replacements: impl IntoIterator<Item = QPolynomial<S>>) -> QPolynomial<S>",
    receiver="self",
    ownership="consumes the polynomial and replacement collection",
    tuple_equation="S -> S",
    fallibility="contract panic; cancellation/work-budget unwind",
    error_type="panic(selector/range/count/domain contract); Cancelled at the active Context scope",
    rationale="IntoIterator replaces the raw polynomial pointer array while retaining exact simultaneous substitution.",
)
polynomial(
    "isl_qpolynomial_homogenize",
    "QPolynomial<S = Dyn>",
    "homogenize",
    "pub fn homogenize(self) -> QPolynomial<Dyn>",
    receiver="self",
    ownership="consumes and returns the homogenized polynomial",
    tuple_equation="S -> Dyn after introducing a homogenizing coordinate",
    weakening="runtime-grown domain layout",
    rationale="Homogenization changes coordinate layout and cannot preserve a fixed/exact S claim.",
)
polynomial(
    "isl_qpolynomial_align_params",
    "QPolynomial<S = Dyn>",
    "align_params",
    "pub fn align_params(self, model: Space) -> QPolynomial<S>",
    receiver="self",
    ownership="consumes polynomial/model; returns the aligned polynomial",
    tuple_equation="S -> S",
    fallibility="contract panic for mixed contexts or unnamed parameters",
    error_type="panic(contract)",
    parameter_alignment="explicitly aligns to the model parameter order",
    rationale="Retain caller-controlled parameter ordering while binary operations align automatically.",
)
for stem, item, argument, equation, label in (
    ("gist", "gist", "context: Set<S>", "QPolynomial<S> x Set<S> -> QPolynomial<S>", "domain gist"),
    ("gist_params", "gist_params", "context: Set<Anonymous>", "QPolynomial<S> x Set<Anonymous> -> QPolynomial<S>", "parameter gist"),
):
    polynomial(
        f"isl_qpolynomial_{stem}",
        "QPolynomial<S = Dyn>",
        item,
        f"pub fn {item}(self, {argument}) -> QPolynomial<S>",
        receiver="self",
        ownership="consumes polynomial/context; returns the simplified polynomial",
        tuple_equation=equation,
        fallibility="contract panic; cancellation/work-budget unwind",
        error_type="panic(context/domain contract); Cancelled at the active Context scope",
        parameter_alignment="automatically aligns named parameters before simplification",
        rationale=f"Exact {label} preserves the polynomial domain descriptor.",
    )

polynomial(
    "isl_qpolynomial_eval",
    "QPolynomial<S = Dyn>",
    "eval",
    "pub fn eval(&self, point: &Point<S>) -> Val",
    receiver="&self",
    ownership="borrows polynomial/point; returns an owned exact value",
    tuple_equation="QPolynomial<S> x Point<S> -> Val",
    fallibility="contract panic; cancellation/work-budget unwind",
    error_type="panic(context/domain contract); Cancelled at the active Context scope",
    rationale="Evaluation need not consume either persistent input in native Rust.",
)
polynomial(
    "isl_qpolynomial_foreach_term",
    "QPolynomial<S = Dyn>",
    "terms",
    "pub fn terms(&self) -> impl Iterator<Item = Term<S>> + '_",
    receiver="&self",
    ownership="borrows the polynomial and yields owned term handles",
    tuple_equation="every Term<S> uses the polynomial domain S",
    rationale="An iterator replaces the immediate term callback.",
)
polynomial(
    "isl_qpolynomial_as_polynomial_on_domain",
    "QPolynomial<S = Dyn>",
    "for_each_polynomial_on_domain; try_for_each_polynomial_on_domain",
    "pub fn for_each_polynomial_on_domain(&self, domain: BasicSet<S>, f: impl FnMut(BasicSet<S>, QPolynomial<S>)); pub fn try_for_each_polynomial_on_domain<E>(&self, domain: BasicSet<S>, f: impl FnMut(BasicSet<S>, QPolynomial<S>) -> Result<(), E>) -> Result<(), E>",
    receiver="&self",
    ownership="borrows the source; consumes the domain and transfers owned pieces to the immediate callback",
    tuple_equation="all emitted domains/polynomials preserve S",
    fallibility="optional typed user callback error; cancellation/work-budget unwind",
    error_type="E; Cancelled at the active Context scope",
    callback_behavior="immediate quasi-to-polynomial domain decomposition; callback is not stored",
    user_error_behavior="try variant stops and returns E unchanged; panics unwind",
    rationale="A one-shot closure preserves the decomposition protocol without a raw callback/user pointer.",
)
polynomial(
    "isl_qpolynomial_from_aff",
    "QPolynomial<S = Dyn>",
    "from_aff",
    "pub fn from_aff(affine: Aff<S>) -> QPolynomial<S>",
    receiver="associated",
    ownership="consumes the affine expression; returns an owned polynomial",
    tuple_equation="Aff<S> -> QPolynomial<S>",
    rationale="Affine functions embed exactly into quasi-polynomials on the same domain.",
)
polynomial(
    "isl_qpolynomial_from_term",
    "QPolynomial<S = Dyn>",
    "from_term",
    "pub fn from_term(term: Term<S>) -> QPolynomial<S>",
    receiver="associated",
    ownership="consumes the term; returns an owned polynomial",
    tuple_equation="Term<S> -> QPolynomial<S>",
    rationale="A materialized term embeds exactly into its source domain polynomial.",
)
polynomial(
    "isl_qpolynomial_from_constraint",
    "QPolynomial<S = Dyn>",
    "from_constraint",
    "pub fn from_constraint(constraint: low_level::Constraint, dim: SpaceDim, pos: usize) -> QPolynomial<Dyn>",
    receiver="associated",
    ownership="consumes the dynamic low-level constraint; returns an owned polynomial",
    tuple_equation="dynamic constraint coefficient space -> QPolynomial<Dyn>",
    weakening="low-level Constraint has a dynamically set- or map-shaped space",
    fallibility="contract panic",
    error_type="panic(selector/position contract)",
    rationale="The advanced low-level bridge retains dynamic space reflection instead of inventing a false homogeneous descriptor.",
)
polynomial(
    "isl_qpolynomial_as_aff",
    "QPolynomial<S = Dyn>",
    "try_into_aff",
    "pub fn try_into_aff(self) -> Result<Aff<S>, QPolynomial<S>>",
    receiver="self",
    ownership="consumes the polynomial and returns it unchanged on non-affine input",
    tuple_equation="QPolynomial<S> -> Aff<S> or original QPolynomial<S>",
    fallibility="ordinary representability downcast",
    error_type="QPolynomial<S>",
    rationale="The companion is_affine predicate makes non-affine input ordinary control flow, not a panic.",
)
polynomial(
    "isl_basic_map_from_qpolynomial",
    "QPolynomial<S = Dyn>",
    "try_into_basic_map",
    "pub fn try_into_basic_map(self) -> Result<BasicMap<S, Anonymous>, QPolynomial<S>>",
    receiver="self",
    ownership="consumes the polynomial and returns it unchanged if it is not affine",
    tuple_equation="affine QPolynomial<S> -> BasicMap<S, Anonymous>",
    fallibility="ordinary representability downcast",
    error_type="QPolynomial<S>",
    rationale="This bridge is exactly affine conversion followed by the scalar affine graph construction.",
)
polynomial(
    "isl_qpolynomial_dump",
    "QPolynomial<S = Dyn>",
    "Debug::fmt",
    "impl<S: TupleSpec> Debug for QPolynomial<S>",
    receiver="trait impl",
    ownership="formatting borrows the polynomial",
    tuple_equation="preserves S",
    rationale="Typed diagnostic formatting replaces the stderr dump function.",
)

for symbol, rationale in {
    "isl_qpolynomial_copy": "Clone is the persistent polynomial-handle operation.",
    "isl_qpolynomial_free": "Drop replaces manual release.",
    "isl_qpolynomial_print": "Generic write_to/Printer output replaces raw FILE plus integer format selection.",
    "isl_qpolynomial_to_list": "A singleton Vec<QPolynomial<S>> replaces the generated list conversion.",
}.items():
    add(symbol, excluded(rationale))


polynomial(
    "isl_term_get_ctx",
    "Term<S = Dyn>",
    "ctx",
    "pub fn ctx(&self) -> &Context",
    receiver="&self",
    ownership="borrows the term and retained Context",
    tuple_equation="S -> Context",
    rationale="Borrow the Context inherited from the source polynomial.",
)
polynomial(
    "isl_term_dim",
    "Term<S = Dyn>",
    "dim; total_dim",
    "pub fn dim(&self, dim: QPolynomialDim) -> usize; pub fn total_dim(&self) -> usize",
    receiver="&self",
    ownership="borrows the term",
    tuple_equation="S plus local divisions -> usize",
    rationale="Use the same polynomial-specific selector as the source quasi-polynomial.",
)
polynomial(
    "isl_term_get_coefficient_val",
    "Term<S = Dyn>",
    "coefficient",
    "pub fn coefficient(&self) -> Val",
    receiver="&self",
    ownership="borrows the term; returns an owned exact coefficient",
    tuple_equation="Term<S> -> Val",
    rationale="Expose the exact rational coefficient as Val.",
)
polynomial(
    "isl_term_get_exp",
    "Term<S = Dyn>",
    "exponent",
    "pub fn exponent(&self, dim: QPolynomialDim, pos: usize) -> usize",
    receiver="&self",
    ownership="borrows the term",
    tuple_equation="queries a variable in S/local divisions",
    fallibility="contract panic",
    error_type="panic(selector/position contract)",
    rationale="Return the non-negative exponent of a checked polynomial variable.",
)
polynomial(
    "isl_term_get_div",
    "Term<S = Dyn>",
    "division",
    "pub fn division(&self, pos: usize) -> Aff<S>",
    receiver="&self",
    ownership="borrows the term; returns an owned affine division expression",
    tuple_equation="Term<S> -> Aff<S>",
    fallibility="contract panic",
    error_type="panic(div bounds contract)",
    rationale="Local integer divisions are affine expressions over the same set domain S.",
)
for symbol, rationale in {
    "isl_term_copy": "Clone replaces the C term copy operation.",
    "isl_term_free": "Drop replaces manual release.",
}.items():
    add(symbol, excluded(rationale))


polynomial(
    "isl_qpolynomial_fold_get_ctx",
    "QPolynomialFold<S = Dyn>",
    "ctx",
    "pub fn ctx(&self) -> &Context",
    receiver="&self",
    ownership="borrows the fold and retained Context",
    tuple_equation="S -> Context",
    rationale="Borrow the Context retained by the fold's polynomial domain.",
)
polynomial(
    "isl_qpolynomial_fold_get_type",
    "QPolynomialFold<S = Dyn>",
    "kind",
    "pub fn kind(&self) -> FoldKind",
    receiver="&self",
    ownership="borrows the fold",
    tuple_equation="preserves S",
    rationale="FoldKind exposes exactly the public Min/Max reduction choices without the internal list sentinel.",
)
for suffix, item, result, label in (
    ("get_domain_space", "domain_space", "SetSpace<S>", "checked set-domain space"),
    ("get_space", "space", "MapSpace<S, Anonymous>", "external scalar-function space"),
):
    polynomial(
        f"isl_qpolynomial_fold_{suffix}",
        "QPolynomialFold<S = Dyn>",
        item,
        f"pub fn {item}(&self) -> {result}",
        receiver="&self",
        ownership=f"borrows the fold; returns an owned {label}",
        tuple_equation=f"QPolynomialFold<S> -> {result}",
        rationale=f"Preserve S in the fold's {label}.",
    )
polynomial(
    "isl_qpolynomial_fold_empty",
    "QPolynomialFold<S = Dyn>",
    "empty",
    "pub fn empty(kind: FoldKind, domain: SetSpace<S>) -> QPolynomialFold<S>",
    receiver="associated",
    ownership="consumes the domain; returns an owned empty reduction",
    tuple_equation="FoldKind x SetSpace<S> -> QPolynomialFold<S>",
    rationale="Construct an identity/empty Min or Max reduction over a checked domain.",
)
polynomial(
    "isl_qpolynomial_fold_alloc",
    "QPolynomialFold<S = Dyn>",
    "from_polynomial",
    "pub fn from_polynomial(kind: FoldKind, polynomial: QPolynomial<S>) -> QPolynomialFold<S>",
    receiver="associated",
    ownership="consumes the polynomial; returns an owned singleton reduction",
    tuple_equation="FoldKind x QPolynomial<S> -> QPolynomialFold<S>",
    rationale="Lift one quasi-polynomial into a typed Min/Max reduction.",
)
for suffix, item, label in (
    ("is_empty", "is_empty", "empty reduction"),
    ("is_nan", "is_nan", "NaN involvement"),
):
    polynomial(
        f"isl_qpolynomial_fold_{suffix}",
        "QPolynomialFold<S = Dyn>",
        item,
        f"pub fn {item}(&self) -> bool",
        receiver="&self",
        ownership="borrows the fold",
        tuple_equation="preserves S",
        rationale=f"Expose the fold's {label} predicate as bool.",
    )
polynomial(
    "isl_qpolynomial_fold_plain_is_equal",
    "QPolynomialFold<S = Dyn>",
    "plain_is_equal",
    "pub fn plain_is_equal<T: TupleSpec>(&self, other: &QPolynomialFold<T>) -> bool",
    receiver="&self",
    ownership="borrows both folds",
    tuple_equation="runtime representation comparison",
    parameter_alignment="no alignment",
    rationale="Keep plain structural equality distinct from semantic equality.",
)
polynomial(
    "isl_qpolynomial_fold_fold",
    "QPolynomialFold<S = Dyn>",
    "fold",
    "pub fn fold(self, other: QPolynomialFold<S>) -> QPolynomialFold<S>",
    receiver="self",
    ownership="consumes both reductions; returns the combined fold",
    tuple_equation="QPolynomialFold<S> x QPolynomialFold<S> -> QPolynomialFold<S>",
    fallibility="contract panic; cancellation/work-budget unwind",
    error_type="panic(context/domain/fold-kind contract); Cancelled at the active Context scope",
    parameter_alignment="automatically aligns named parameters",
    rationale="Combine reductions of the same kind and domain.",
)
for suffix, item in (("scale_val", "scale"), ("scale_down_val", "scale_down")):
    polynomial(
        f"isl_qpolynomial_fold_{suffix}",
        "QPolynomialFold<S = Dyn>",
        item,
        f"pub fn {item}(self, factor: impl IntoVal) -> QPolynomialFold<S>",
        receiver="self",
        ownership="consumes the fold/factor; returns the exact scaled reduction",
        tuple_equation="S -> S; negative scaling swaps Min/Max internally",
        fallibility="contract panic; cancellation/work-budget unwind",
        error_type="panic(context/nonzero-divisor contract); Cancelled at the active Context scope",
        rationale="IntoVal unifies exact scalar representations while preserving the domain.",
    )
polynomial(
    "isl_qpolynomial_fold_move_dims",
    "QPolynomialFold<S = Dyn>",
    "move_dims",
    "pub fn move_dims(self, dst: (QPolynomialDim, usize), src: (QPolynomialDim, usize), n: usize) -> QPolynomialFold<Dyn>",
    receiver="self",
    ownership="consumes the fold; returns the runtime-reshaped fold",
    tuple_equation="S -> Dyn after runtime coordinate movement",
    weakening="dimension movement may invalidate fixed/exact tuple layout",
    fallibility="contract panic",
    error_type="panic(selector/range/layout contract)",
    rationale="A runtime coordinate-layout edit cannot retain an arbitrary static S schema.",
)
polynomial(
    "isl_qpolynomial_fold_substitute",
    "QPolynomialFold<S = Dyn>",
    "substitute",
    "pub fn substitute(self, dim: QPolynomialDim, range: impl RangeBounds<usize>, replacements: impl IntoIterator<Item = QPolynomial<S>>) -> QPolynomialFold<S>",
    receiver="self",
    ownership="consumes the fold and replacement collection",
    tuple_equation="S -> S",
    fallibility="contract panic; cancellation/work-budget unwind",
    error_type="panic(selector/range/count/domain contract); Cancelled at the active Context scope",
    rationale="IntoIterator replaces the raw replacement array for exact simultaneous substitution.",
)
polynomial(
    "isl_qpolynomial_fold_eval",
    "QPolynomialFold<S = Dyn>",
    "eval",
    "pub fn eval(&self, point: &Point<S>) -> Val",
    receiver="&self",
    ownership="borrows fold/point; returns an owned exact value",
    tuple_equation="QPolynomialFold<S> x Point<S> -> Val",
    fallibility="contract panic; cancellation/work-budget unwind",
    error_type="panic(context/domain contract); Cancelled at the active Context scope",
    rationale="Evaluation need not consume either persistent input.",
)
for suffix, item, argument, equation in (
    ("gist", "gist", "context: Set<S>", "QPolynomialFold<S> x Set<S> -> QPolynomialFold<S>"),
    ("gist_params", "gist_params", "context: Set<Anonymous>", "QPolynomialFold<S> x Set<Anonymous> -> QPolynomialFold<S>"),
):
    polynomial(
        f"isl_qpolynomial_fold_{suffix}",
        "QPolynomialFold<S = Dyn>",
        item,
        f"pub fn {item}(self, {argument}) -> QPolynomialFold<S>",
        receiver="self",
        ownership="consumes fold/context; returns the simplified fold",
        tuple_equation=equation,
        fallibility="contract panic; cancellation/work-budget unwind",
        error_type="panic(context/domain contract); Cancelled at the active Context scope",
        parameter_alignment="automatically aligns named parameters",
        rationale="Gist simplification preserves the fold domain and kind.",
    )
polynomial(
    "isl_qpolynomial_fold_foreach_qpolynomial",
    "QPolynomialFold<S = Dyn>",
    "polynomials",
    "pub fn polynomials(&self) -> impl Iterator<Item = QPolynomial<S>> + '_",
    receiver="&self",
    ownership="borrows the fold and yields owned polynomial handles",
    tuple_equation="all members preserve S",
    rationale="An iterator replaces the immediate member callback.",
)
polynomial(
    "isl_qpolynomial_fold_dump",
    "QPolynomialFold<S = Dyn>",
    "Debug::fmt",
    "impl<S: TupleSpec> Debug for QPolynomialFold<S>",
    receiver="trait impl",
    ownership="formatting borrows the fold",
    tuple_equation="preserves S",
    rationale="Typed diagnostic formatting replaces the stderr dump function.",
)
for symbol, rationale in {
    "isl_qpolynomial_fold_copy": "Clone replaces the C fold copy operation.",
    "isl_qpolynomial_fold_free": "Drop replaces manual release.",
    "isl_qpolynomial_fold_print": "Generic write_to/Printer output replaces raw FILE plus integer format selection.",
}.items():
    add(symbol, excluded(rationale))


polynomial(
    "isl_pw_qpolynomial_get_ctx",
    "PwQPolynomial<S = Dyn>",
    "ctx",
    "pub fn ctx(&self) -> &Context",
    receiver="&self",
    ownership="borrows the piecewise polynomial and retained Context",
    tuple_equation="S -> Context",
    rationale="Borrow the Context retained by the homogeneous piecewise domain.",
)
for suffix, item, result in (
    ("get_domain_space", "domain_space", "SetSpace<S>"),
    ("get_space", "space", "MapSpace<S, Anonymous>"),
):
    polynomial(
        f"isl_pw_qpolynomial_{suffix}",
        "PwQPolynomial<S = Dyn>",
        item,
        f"pub fn {item}(&self) -> {result}",
        receiver="&self",
        ownership="borrows the piecewise polynomial; returns an owned checked space",
        tuple_equation=f"PwQPolynomial<S> -> {result}",
        rationale="Preserve S in the homogeneous piecewise polynomial space.",
    )
polynomial(
    "isl_pw_qpolynomial_dim",
    "PwQPolynomial<S = Dyn>",
    "dim; total_dim",
    "pub fn dim(&self, dim: QPolynomialDim) -> usize; pub fn total_dim(&self) -> usize",
    receiver="&self",
    ownership="borrows the piecewise polynomial",
    tuple_equation="S plus local divisions and scalar result -> usize",
    rationale="Use the polynomial-specific selector across every piece.",
)
polynomial(
    "isl_pw_qpolynomial_zero",
    "PwQPolynomial<S = Dyn>",
    "zero",
    "pub fn zero(space: MapSpace<S, Anonymous>) -> PwQPolynomial<S>",
    receiver="associated",
    ownership="consumes the checked scalar-function space; returns an owned zero function",
    tuple_equation="MapSpace<S, Anonymous> -> PwQPolynomial<S>",
    rationale="The explicit space preserves domain/parameter shape for an empty piece decomposition.",
)
polynomial(
    "isl_pw_qpolynomial_alloc",
    "PwQPolynomial<S = Dyn>",
    "from_piece",
    "pub fn from_piece(domain: Set<S>, polynomial: QPolynomial<S>) -> PwQPolynomial<S>",
    receiver="associated",
    ownership="consumes the domain/polynomial; returns an owned one-piece function",
    tuple_equation="Set<S> x QPolynomial<S> -> PwQPolynomial<S>",
    fallibility="contract panic",
    error_type="panic(context/domain contract)",
    rationale="Construct one exact piece with a statically shared domain descriptor.",
)
for suffix, item, input_type, label in (
    ("from_qpolynomial", "from_polynomial", "QPolynomial<S>", "quasi-polynomial"),
    ("from_pw_aff", "from_pw_aff", "PwAff<S>", "piecewise affine function"),
):
    polynomial(
        f"isl_pw_qpolynomial_{suffix}",
        "PwQPolynomial<S = Dyn>",
        item,
        f"pub fn {item}(value: {input_type}) -> PwQPolynomial<S>",
        receiver="associated",
        ownership=f"consumes the {label}; returns an owned piecewise polynomial",
        tuple_equation=f"{input_type} -> PwQPolynomial<S>",
        rationale=f"Embed the {label} exactly into the piecewise polynomial family.",
    )
polynomial(
    "isl_pw_qpolynomial_reset_domain_space",
    "PwQPolynomial<S = Dyn>",
    "reset_domain_space",
    "pub fn reset_domain_space<T: TupleSpec>(self, space: SetSpace<T>) -> PwQPolynomial<T>",
    receiver="self",
    ownership="consumes polynomial/space; returns the relabeled homogeneous function",
    tuple_equation="S -> T with equal runtime dimensions",
    fallibility="contract panic",
    error_type="panic(context/dimension contract)",
    rationale="An explicit checked space makes the descriptor change visible in the return type.",
)
for suffix, item, label in (
    ("involves_nan", "involves_nan", "NaN involvement"),
    ("is_zero", "is_zero", "zero"),
    ("isa_qpolynomial", "is_polynomial", "single-polynomial representability"),
):
    polynomial(
        f"isl_pw_qpolynomial_{suffix}",
        "PwQPolynomial<S = Dyn>",
        item,
        f"pub fn {item}(&self) -> bool",
        receiver="&self",
        ownership="borrows the piecewise polynomial",
        tuple_equation="preserves S",
        rationale=f"Expose the structural {label} predicate as bool.",
    )
polynomial(
    "isl_pw_qpolynomial_plain_is_equal",
    "PwQPolynomial<S = Dyn>",
    "plain_is_equal",
    "pub fn plain_is_equal<T: TupleSpec>(&self, other: &PwQPolynomial<T>) -> bool",
    receiver="&self",
    ownership="borrows both piecewise polynomials",
    tuple_equation="runtime representation comparison",
    parameter_alignment="no alignment",
    rationale="Keep plain structural equality distinct from semantic equality.",
)
polynomial(
    "isl_pw_qpolynomial_has_equal_space",
    "PwQPolynomial<S = Dyn>",
    "has_equal_space",
    "pub fn has_equal_space<T: TupleSpec>(&self, other: &PwQPolynomial<T>) -> bool",
    receiver="&self",
    ownership="borrows both piecewise polynomials",
    tuple_equation="runtime scalar-function space comparison",
    parameter_alignment="no alignment",
    rationale="Compare stored spaces even when static descriptors differ.",
)
polynomial(
    "isl_pw_qpolynomial_involves_param_id",
    "PwQPolynomial<S = Dyn>",
    "involves_param",
    "pub fn involves_param(&self, id: &Id) -> bool",
    receiver="&self",
    ownership="borrows the function and Id",
    tuple_equation="preserves S",
    fallibility="contract panic",
    error_type="panic(context contract)",
    rationale="Parameter Id identity is explicit and context-checked.",
)
polynomial(
    "isl_pw_qpolynomial_involves_dims",
    "PwQPolynomial<S = Dyn>",
    "involves_dims",
    "pub fn involves_dims(&self, dim: QPolynomialDim, range: impl RangeBounds<usize>) -> bool",
    receiver="&self",
    ownership="borrows the function",
    tuple_equation="queries S/local-div variables",
    fallibility="contract panic",
    error_type="panic(selector/range contract)",
    rationale="A typed selector and Rust range replace raw first/count arguments.",
)
polynomial(
    "isl_pw_qpolynomial_find_dim_by_name",
    "PwQPolynomial<S = Dyn>",
    "find_dim_by_name",
    "pub fn find_dim_by_name(&self, dim: QPolynomialDim, name: &str) -> Option<usize>",
    receiver="&self",
    ownership="borrows the function/name",
    tuple_equation="S -> optional coordinate",
    fallibility="contract panic",
    error_type="panic(selector contract)",
    rationale="C -1 absence becomes Option.",
)
polynomial(
    "isl_pw_qpolynomial_set_dim_name",
    "PwQPolynomial<S = Dyn>",
    "set_dim_name",
    "pub fn set_dim_name<'a>(self, dim: QPolynomialDim, pos: usize, name: impl IntoName<'a>) -> PwQPolynomial<S>",
    receiver="self",
    ownership="consumes function/name; returns the relabeled function",
    tuple_equation="S -> S; ordinary names are outside tuple type facts",
    fallibility="contract panic",
    error_type="panic(selector/position/name contract)",
    rationale="Apply dimension naming consistently across all homogeneous pieces.",
)

for suffix, item, label in (
    ("add", "add", "addition"),
    ("sub", "sub", "subtraction"),
    ("mul", "mul", "multiplication"),
):
    polynomial(
        f"isl_pw_qpolynomial_{suffix}",
        "PwQPolynomial<S = Dyn>",
        item,
        f"pub fn {item}(self, other: PwQPolynomial<S>) -> PwQPolynomial<S>",
        receiver="self",
        ownership="consumes both functions; returns the owned result",
        tuple_equation="PwQPolynomial<S> x PwQPolynomial<S> -> PwQPolynomial<S>",
        fallibility="contract panic; cancellation/work-budget unwind",
        error_type="panic(context/domain contract); Cancelled at the active Context scope",
        parameter_alignment="automatically aligns named parameters",
        rationale=f"Exact piecewise polynomial {label} preserves S.",
    )
polynomial(
    "isl_pw_qpolynomial_add_disjoint",
    "PwQPolynomial<S = Dyn>",
    "add_disjoint",
    "pub fn add_disjoint(self, other: PwQPolynomial<S>) -> PwQPolynomial<S>",
    receiver="self",
    ownership="consumes both functions; returns the joined piece decomposition",
    tuple_equation="S x S -> S",
    fallibility="contract panic",
    error_type="panic(context/domain/disjointness contract)",
    parameter_alignment="automatically aligns named parameters",
    rationale="Retain the representation-aware fast path with its explicit disjoint-domain contract.",
)
polynomial(
    "isl_pw_qpolynomial_neg",
    "PwQPolynomial<S = Dyn>",
    "negate",
    "pub fn negate(self) -> PwQPolynomial<S>",
    receiver="self",
    ownership="consumes and returns the function",
    tuple_equation="S -> S",
    rationale="Exact negation preserves the piecewise domain.",
)
polynomial(
    "isl_pw_qpolynomial_pow",
    "PwQPolynomial<S = Dyn>",
    "pow",
    "pub fn pow(self, exponent: u32) -> PwQPolynomial<S>",
    receiver="self",
    ownership="consumes and returns the function",
    tuple_equation="S -> S",
    fallibility="cancellation/work-budget unwind",
    error_type="Cancelled at the active Context scope",
    rationale="Non-negative powers preserve the homogeneous domain.",
)
for suffix, item in (("scale_val", "scale"), ("scale_down_val", "scale_down")):
    polynomial(
        f"isl_pw_qpolynomial_{suffix}",
        "PwQPolynomial<S = Dyn>",
        item,
        f"pub fn {item}(self, factor: impl IntoVal) -> PwQPolynomial<S>",
        receiver="self",
        ownership="consumes function/factor; returns the scaled function",
        tuple_equation="S -> S",
        fallibility="contract panic; cancellation/work-budget unwind",
        error_type="panic(context/nonzero-divisor contract); Cancelled at the active Context scope",
        rationale="IntoVal unifies exact scalar representations.",
    )

for suffix, item, args, label in (
    ("insert_dims", "insert_dims", "dim: QPolynomialDim, pos: usize, n: usize", "insertion"),
    ("add_dims", "add_dims", "dim: QPolynomialDim, n: usize", "append"),
    ("drop_dims", "drop_dims", "dim: QPolynomialDim, range: impl RangeBounds<usize>", "projection"),
    ("move_dims", "move_dims", "dst: (QPolynomialDim, usize), src: (QPolynomialDim, usize), n: usize", "movement"),
    ("split_dims", "split_dims", "dim: QPolynomialDim, range: impl RangeBounds<usize>", "periodic split"),
):
    polynomial(
        f"isl_pw_qpolynomial_{suffix}",
        "PwQPolynomial<S = Dyn>",
        item,
        f"pub fn {item}(self, {args}) -> PwQPolynomial<Dyn>",
        receiver="self",
        ownership="consumes the function; returns the runtime-reshaped function",
        tuple_equation="S -> Dyn after runtime coordinate-layout change",
        weakening="runtime-dependent dimension edit invalidates fixed/exact tuple layout",
        fallibility="contract panic; cancellation/work-budget unwind",
        error_type="panic(selector/range/layout contract); Cancelled at the active Context scope",
        rationale=f"Dimension {label} cannot retain an arbitrary static domain schema.",
    )
polynomial(
    "isl_pw_qpolynomial_project_domain_on_params",
    "PwQPolynomial<S = Dyn>",
    "project_domain_on_params",
    "pub fn project_domain_on_params(self) -> PwQPolynomial<Anonymous>",
    receiver="self",
    ownership="consumes and returns the projected function",
    tuple_equation="S -> Anonymous",
    weakening="all domain coordinates are removed exactly",
    rationale="Parameter projection produces a statically anonymous domain.",
)
polynomial(
    "isl_pw_qpolynomial_domain_reverse",
    "PwQPolynomial<Pair<D, R>>",
    "domain_reverse",
    "pub fn domain_reverse(self) -> PwQPolynomial<Pair<R, D>>",
    receiver="self",
    ownership="consumes and returns the reversed-domain function",
    tuple_equation="Pair<D, R> -> Pair<R, D>",
    rationale="The Pair descriptor preserves exact wrapped-domain reversal.",
)
polynomial(
    "isl_pw_qpolynomial_from_range",
    "PwQPolynomial<Pair<D, R>>",
    "from_range",
    "pub fn from_range(self) -> PwQPolynomial<R>",
    receiver="self",
    ownership="consumes and returns the range-domain function",
    tuple_equation="Pair<D, R> -> R",
    rationale="Extract the wrapped range as the new polynomial domain.",
)
polynomial(
    "isl_pw_qpolynomial_fix_val",
    "PwQPolynomial<S = Dyn>",
    "fix",
    "pub fn fix(self, dim: SetDim, pos: usize, value: impl IntoVal) -> PwQPolynomial<S>",
    receiver="self",
    ownership="consumes function/value; returns the restricted function",
    tuple_equation="S -> S",
    fallibility="contract panic; cancellation/work-budget unwind",
    error_type="panic(context/selector/position contract); Cancelled at the active Context scope",
    rationale="Fixing a coordinate restricts values without changing tuple shape.",
)
polynomial(
    "isl_pw_qpolynomial_drop_unused_params",
    "PwQPolynomial<S = Dyn>",
    "drop_unused_params",
    "pub fn drop_unused_params(self) -> PwQPolynomial<S>",
    receiver="self",
    ownership="consumes and returns the simplified function",
    tuple_equation="preserves S; tuple facts ignore parameter list",
    rationale="Remove unused parameters without altering the set tuple descriptor.",
)
add(
    "isl_pw_qpolynomial_reset_user",
    excluded("Removing identity tokens creates different IDs and discards owner associations; polynomial reset_user is explicitly excluded, not token stripping."),
)
polynomial(
    "isl_pw_qpolynomial_domain",
    "PwQPolynomial<S = Dyn>",
    "domain",
    "pub fn domain(&self) -> Set<S>",
    receiver="&self",
    ownership="borrows the function; returns an owned union of piece domains",
    tuple_equation="PwQPolynomial<S> -> Set<S>",
    rationale="Domain extraction preserves the homogeneous set tuple descriptor.",
)
for suffix, item, arg, equation, label in (
    ("intersect_domain", "intersect_domain", "domain: Set<S>", "S x S -> S", "domain intersection"),
    ("subtract_domain", "subtract_domain", "domain: Set<S>", "S x S -> S", "domain subtraction"),
    ("intersect_params", "intersect_params", "params: Set<Anonymous>", "S x Anonymous -> S", "parameter intersection"),
):
    polynomial(
        f"isl_pw_qpolynomial_{suffix}",
        "PwQPolynomial<S = Dyn>",
        item,
        f"pub fn {item}(self, {arg}) -> PwQPolynomial<S>",
        receiver="self",
        ownership="consumes function/set; returns the restricted function",
        tuple_equation=equation,
        fallibility="contract panic; cancellation/work-budget unwind",
        error_type="panic(context/domain contract); Cancelled at the active Context scope",
        parameter_alignment="automatically aligns named parameters",
        rationale=f"Exact {label} preserves S.",
    )
for suffix, item, factor, equation in (
    ("intersect_domain_wrapped_domain", "intersect_wrapped_domain", "domain: Set<D>", "Pair<D, R> x D -> Pair<D, R>"),
    ("intersect_domain_wrapped_range", "intersect_wrapped_range", "range: Set<R>", "Pair<D, R> x R -> Pair<D, R>"),
):
    polynomial(
        f"isl_pw_qpolynomial_{suffix}",
        "PwQPolynomial<Pair<D, R>>",
        item,
        f"pub fn {item}(self, {factor}) -> PwQPolynomial<Pair<D, R>>",
        receiver="self",
        ownership="consumes function/set; returns the restricted function",
        tuple_equation=equation,
        fallibility="contract panic; cancellation/work-budget unwind",
        error_type="panic(context/wrapped-factor contract); Cancelled at the active Context scope",
        parameter_alignment="automatically aligns named parameters",
        rationale="Pair makes wrapped-factor restriction statically explicit.",
    )
for suffix, item, arg, equation in (
    ("gist", "gist", "context: Set<S>", "S x S -> S"),
    ("gist_params", "gist_params", "context: Set<Anonymous>", "S x Anonymous -> S"),
):
    polynomial(
        f"isl_pw_qpolynomial_{suffix}",
        "PwQPolynomial<S = Dyn>",
        item,
        f"pub fn {item}(self, {arg}) -> PwQPolynomial<S>",
        receiver="self",
        ownership="consumes function/context; returns the simplified function",
        tuple_equation=equation,
        fallibility="contract panic; cancellation/work-budget unwind",
        error_type="panic(context/domain contract); Cancelled at the active Context scope",
        parameter_alignment="automatically aligns named parameters",
        rationale="Gist simplification preserves S.",
    )
polynomial(
    "isl_pw_qpolynomial_coalesce",
    "PwQPolynomial<S = Dyn>",
    "coalesce",
    "pub fn coalesce(self) -> PwQPolynomial<S>",
    receiver="self",
    ownership="consumes and returns the normalized piece decomposition",
    tuple_equation="S -> S",
    fallibility="cancellation/work-budget unwind",
    error_type="Cancelled at the active Context scope",
    rationale="Coalescing changes representation but not the function's domain schema.",
)
polynomial(
    "isl_pw_qpolynomial_eval",
    "PwQPolynomial<S = Dyn>",
    "eval",
    "pub fn eval(&self, point: &Point<S>) -> Val",
    receiver="&self",
    ownership="borrows function/point; returns an owned exact value",
    tuple_equation="PwQPolynomial<S> x Point<S> -> Val",
    fallibility="contract panic; cancellation/work-budget unwind",
    error_type="panic(context/domain contract); Cancelled at the active Context scope",
    rationale="Evaluation need not consume either persistent input.",
)
for suffix, item, label in (("max", "max_value", "maximum"), ("min", "min_value", "minimum")):
    polynomial(
        f"isl_pw_qpolynomial_{suffix}",
        "PwQPolynomial<S = Dyn>",
        item,
        f"pub fn {item}(&self) -> Val",
        receiver="&self",
        ownership="borrows the function; returns an owned exact value",
        tuple_equation="S -> Val",
        fallibility="cancellation/work-budget unwind",
        error_type="NaN/infinity/empty answers remain Val; Cancelled at active Context scope",
        rationale=f"The global {label} is an exact value-domain answer, not a Result error.",
    )
polynomial(
    "isl_pw_qpolynomial_n_piece",
    "PwQPolynomial<S = Dyn>",
    "n_pieces",
    "pub fn n_pieces(&self) -> usize",
    receiver="&self",
    ownership="borrows the function",
    tuple_equation="preserves S",
    rationale="Expose the materialized piece count.",
)
polynomial(
    "isl_pw_qpolynomial_foreach_piece",
    "PwQPolynomial<S = Dyn>",
    "pieces",
    "pub fn pieces(&self) -> impl Iterator<Item = (Set<S>, QPolynomial<S>)> + '_",
    receiver="&self",
    ownership="borrows the function and yields owned handles",
    tuple_equation="each piece is Set<S> x QPolynomial<S>",
    rationale="An iterator replaces the immediate piece callback.",
)
polynomial(
    "isl_pw_qpolynomial_every_piece",
    "PwQPolynomial<S = Dyn>",
    "all_pieces",
    "pub fn all_pieces(&self, predicate: impl FnMut(&Set<S>, &QPolynomial<S>) -> bool) -> bool",
    receiver="&self",
    ownership="borrows the function and callback values",
    tuple_equation="each piece preserves S",
    callback_behavior="immediate traversal; stops on first false",
    user_error_behavior="panics unwind",
    rationale="An all-style helper preserves early termination without raw callbacks.",
)
polynomial(
    "isl_pw_qpolynomial_foreach_lifted_piece",
    "PwQPolynomial<S = Dyn>",
    "lifted_pieces",
    "pub fn lifted_pieces(&self) -> impl Iterator<Item = (Set<Dyn>, QPolynomial<Dyn>)> + '_",
    receiver="&self",
    ownership="borrows the function and yields owned lifted handles",
    tuple_equation="S -> Dyn after exposing local division coordinates",
    weakening="number/layout of lifted divisions is runtime-dependent",
    rationale="Lifted pieces expose local divisions as coordinates and therefore cannot retain arbitrary S.",
)
polynomial(
    "isl_pw_qpolynomial_as_qpolynomial",
    "PwQPolynomial<S = Dyn>",
    "try_into_polynomial",
    "pub fn try_into_polynomial(self) -> Result<QPolynomial<S>, PwQPolynomial<S>>",
    receiver="self",
    ownership="consumes the piecewise function and returns it unchanged on non-global input",
    tuple_equation="PwQPolynomial<S> -> QPolynomial<S> or original",
    fallibility="ordinary representability downcast",
    error_type="PwQPolynomial<S>",
    rationale="The companion is_polynomial predicate makes non-global input ordinary control flow.",
)
polynomial(
    "isl_pw_qpolynomial_bound",
    "PwQPolynomial<S = Dyn>",
    "bound",
    "pub fn bound(self, kind: FoldKind) -> (PwQPolynomialFold<Dyn>, bool)",
    receiver="self",
    ownership="consumes the function; returns an owned bound and tightness flag",
    tuple_equation="unwrapped S reduces to parameters; wrapped Pair<D,R> reduces over R to D; result is Dyn",
    weakening="conditional bound-domain equation depends on whether runtime S is wrapped",
    fallibility="contract/internal panic; cancellation/work-budget unwind",
    error_type="panic(fold-kind/invariant); Cancelled at the active Context scope",
    rationale="The bool out-parameter becomes a tuple and Dyn honestly covers both documented bound-domain cases.",
)
polynomial(
    "isl_pw_qpolynomial_split_periods",
    "PwQPolynomial<S = Dyn>",
    "split_periods",
    "pub fn split_periods(self, max_periods: usize) -> PwQPolynomial<S>",
    receiver="self",
    ownership="consumes and returns the refined piece decomposition",
    tuple_equation="S -> S",
    fallibility="cancellation/work-budget unwind",
    error_type="Cancelled at the active Context scope",
    rationale="Period splitting refines domains without changing their tuple schema.",
)
polynomial(
    "isl_pw_qpolynomial_to_polynomial",
    "PwQPolynomial<S = Dyn>",
    "approximate_polynomial",
    "pub fn approximate_polynomial(self, direction: PolynomialApproximation) -> PwQPolynomial<S>",
    receiver="self",
    ownership="consumes and returns the polynomial approximation",
    tuple_equation="S -> S",
    fallibility="cancellation/work-budget unwind",
    error_type="Cancelled at the active Context scope",
    rationale="A three-case enum replaces the integer sign protocol for lower/neutral/upper approximation.",
)
polynomial(
    "isl_pw_qpolynomial_read_from_str",
    "PwQPolynomial<S = Dyn>",
    "Parse::parse",
    "impl<S: TupleSpec> Parse for PwQPolynomial<S> { fn parse(ctx: &Context, input: &str) -> Result<Self, ParseError>; }",
    receiver="trait impl",
    ownership="borrows Context/input; returns an owned validated function",
    tuple_equation="parsed domain must satisfy S",
    fallibility="structured parse/schema error",
    error_type="ParseError",
    rationale="The optional polynomial parser validates the requested tuple descriptor.",
)
polynomial(
    "isl_pw_qpolynomial_to_str",
    "PwQPolynomial<S = Dyn>",
    "Display::fmt",
    "impl<S: TupleSpec> Display for PwQPolynomial<S>",
    receiver="trait impl",
    ownership="formatting borrows the function",
    tuple_equation="preserves S",
    rationale="Canonical ISL polynomial text is the default Display form.",
)
polynomial(
    "isl_pw_qpolynomial_dump",
    "PwQPolynomial<S = Dyn>",
    "Debug::fmt",
    "impl<S: TupleSpec> Debug for PwQPolynomial<S>",
    receiver="trait impl",
    ownership="formatting borrows the function",
    tuple_equation="preserves S",
    rationale="Typed diagnostic formatting replaces stderr dumping.",
)
for symbol, rationale in {
    "isl_pw_qpolynomial_copy": "Clone is the persistent piecewise-polynomial handle operation.",
    "isl_pw_qpolynomial_free": "Drop replaces manual release.",
    "isl_pw_qpolynomial_print": "Generic write_to/Printer output replaces raw FILE plus integer format selection.",
    "isl_pw_qpolynomial_read_from_file": "Raw FILE input is replaced by Parse over Rust-provided text/readers.",
    "isl_pw_qpolynomial_to_list": "A singleton Vec<PwQPolynomial<S>> replaces the generated list conversion.",
    "isl_pw_qpolynomial_to_union_pw_qpolynomial": "UnionPwQPolynomial::from_piecewise owns this exact conversion.",
}.items():
    add(symbol, excluded(rationale))


polynomial(
    "isl_basic_set_multiplicative_call",
    "BasicSet<S = Dyn>",
    "multiplicative_call; try_multiplicative_call",
    "pub fn multiplicative_call(self, f: impl FnMut(BasicSet<Dyn>) -> PwQPolynomial<Dyn>) -> PwQPolynomial<S>; pub fn try_multiplicative_call<E>(self, f: impl FnMut(BasicSet<Dyn>) -> Result<PwQPolynomial<Dyn>, E>) -> Result<PwQPolynomial<S>, E>",
    receiver="self",
    ownership="consumes the set; transfers owned compressed factors to the immediate callback",
    tuple_equation="compression factors are Dyn; inverse morph restores result domain S",
    fallibility="optional typed user callback error; cancellation/work-budget unwind",
    error_type="E; Cancelled at the active Context scope",
    callback_behavior="immediate calls on bounded positive-dimensional factors; callback is not stored",
    user_error_behavior="try variant stops and returns E unchanged; panics unwind",
    rationale="Retain the advanced multiplicative factorization driver with an honest compressed-factor descriptor.",
)


polynomial(
    "isl_pw_qpolynomial_fold_get_ctx",
    "PwQPolynomialFold<S = Dyn>",
    "ctx",
    "pub fn ctx(&self) -> &Context",
    receiver="&self",
    ownership="borrows the piecewise fold and retained Context",
    tuple_equation="S -> Context",
    rationale="Borrow the Context retained by the homogeneous piecewise domain.",
)
polynomial(
    "isl_pw_qpolynomial_fold_get_type",
    "PwQPolynomialFold<S = Dyn>",
    "kind",
    "pub fn kind(&self) -> FoldKind",
    receiver="&self",
    ownership="borrows the fold",
    tuple_equation="preserves S",
    rationale="Expose the public Min/Max reduction kind as a typed enum.",
)
for suffix, item, result in (
    ("get_domain_space", "domain_space", "SetSpace<S>"),
    ("get_space", "space", "MapSpace<S, Anonymous>"),
):
    polynomial(
        f"isl_pw_qpolynomial_fold_{suffix}",
        "PwQPolynomialFold<S = Dyn>",
        item,
        f"pub fn {item}(&self) -> {result}",
        receiver="&self",
        ownership="borrows the fold; returns an owned checked space",
        tuple_equation=f"PwQPolynomialFold<S> -> {result}",
        rationale="Preserve S in the homogeneous piecewise fold space.",
    )
polynomial(
    "isl_pw_qpolynomial_fold_dim",
    "PwQPolynomialFold<S = Dyn>",
    "dim; total_dim",
    "pub fn dim(&self, dim: QPolynomialDim) -> usize; pub fn total_dim(&self) -> usize",
    receiver="&self",
    ownership="borrows the fold",
    tuple_equation="S plus local divisions and scalar result -> usize",
    rationale="Use the polynomial-specific dimension selector consistently across pieces.",
)
polynomial(
    "isl_pw_qpolynomial_fold_zero",
    "PwQPolynomialFold<S = Dyn>",
    "zero",
    "pub fn zero(space: MapSpace<S, Anonymous>, kind: FoldKind) -> PwQPolynomialFold<S>",
    receiver="associated",
    ownership="consumes the checked scalar-function space; returns an owned zero fold",
    tuple_equation="MapSpace<S, Anonymous> x FoldKind -> PwQPolynomialFold<S>",
    rationale="An explicit space preserves empty-decomposition shape and parameter order.",
)
polynomial(
    "isl_pw_qpolynomial_fold_alloc",
    "PwQPolynomialFold<S = Dyn>",
    "from_piece",
    "pub fn from_piece(kind: FoldKind, domain: Set<S>, fold: QPolynomialFold<S>) -> PwQPolynomialFold<S>",
    receiver="associated",
    ownership="consumes the domain/fold; returns an owned one-piece reduction",
    tuple_equation="FoldKind x Set<S> x QPolynomialFold<S> -> PwQPolynomialFold<S>",
    fallibility="contract panic",
    error_type="panic(context/domain/fold-kind contract)",
    rationale="Construct one exact piece with a shared domain and reduction kind.",
)
polynomial(
    "isl_pw_qpolynomial_fold_from_pw_qpolynomial",
    "PwQPolynomialFold<S = Dyn>",
    "from_piecewise_polynomial",
    "pub fn from_piecewise_polynomial(kind: FoldKind, polynomial: PwQPolynomial<S>) -> PwQPolynomialFold<S>",
    receiver="associated",
    ownership="consumes the function; returns an owned singleton-per-piece reduction",
    tuple_equation="FoldKind x PwQPolynomial<S> -> PwQPolynomialFold<S>",
    rationale="Lift every piece into the selected Min/Max fold kind.",
)
polynomial(
    "isl_pw_qpolynomial_fold_from_qpolynomial_fold",
    "PwQPolynomialFold<S = Dyn>",
    "from_fold",
    "pub fn from_fold(fold: QPolynomialFold<S>) -> PwQPolynomialFold<S>",
    receiver="associated",
    ownership="consumes the fold; returns an owned globally-defined piecewise fold",
    tuple_equation="QPolynomialFold<S> -> PwQPolynomialFold<S>",
    rationale="Embed a global reduction into the piecewise family.",
)
polynomial(
    "isl_pw_qpolynomial_fold_reset_space",
    "PwQPolynomialFold<S = Dyn>",
    "reset_space",
    "pub fn reset_space<T: TupleSpec>(self, space: MapSpace<T, Anonymous>) -> PwQPolynomialFold<T>",
    receiver="self",
    ownership="consumes fold/space; returns the relabeled homogeneous fold",
    tuple_equation="S -> T with equal runtime dimensions",
    fallibility="contract panic",
    error_type="panic(context/dimension contract)",
    rationale="The checked replacement space makes descriptor change explicit.",
)
for suffix, item, label in (
    ("involves_nan", "involves_nan", "NaN involvement"),
    ("is_zero", "is_zero", "zero"),
    ("isa_qpolynomial_fold", "is_fold", "global-fold representability"),
):
    polynomial(
        f"isl_pw_qpolynomial_fold_{suffix}",
        "PwQPolynomialFold<S = Dyn>",
        item,
        f"pub fn {item}(&self) -> bool",
        receiver="&self",
        ownership="borrows the fold",
        tuple_equation="preserves S",
        rationale=f"Expose the structural {label} predicate as bool.",
    )
for suffix, item in (("plain_is_equal", "plain_is_equal"), ("has_equal_space", "has_equal_space")):
    polynomial(
        f"isl_pw_qpolynomial_fold_{suffix}",
        "PwQPolynomialFold<S = Dyn>",
        item,
        f"pub fn {item}<T: TupleSpec>(&self, other: &PwQPolynomialFold<T>) -> bool",
        receiver="&self",
        ownership="borrows both folds",
        tuple_equation="runtime representation/space comparison",
        parameter_alignment="no alignment",
        rationale="Retain explicit structural comparison without claiming semantic Eq.",
    )
polynomial(
    "isl_pw_qpolynomial_fold_involves_param_id",
    "PwQPolynomialFold<S = Dyn>",
    "involves_param",
    "pub fn involves_param(&self, id: &Id) -> bool",
    receiver="&self",
    ownership="borrows the fold and Id",
    tuple_equation="preserves S",
    fallibility="contract panic",
    error_type="panic(context contract)",
    rationale="Parameter identity is explicit and context-checked.",
)
polynomial(
    "isl_pw_qpolynomial_fold_find_dim_by_name",
    "PwQPolynomialFold<S = Dyn>",
    "find_dim_by_name",
    "pub fn find_dim_by_name(&self, dim: QPolynomialDim, name: &str) -> Option<usize>",
    receiver="&self",
    ownership="borrows fold/name",
    tuple_equation="S -> optional coordinate",
    fallibility="contract panic",
    error_type="panic(selector contract)",
    rationale="C -1 absence becomes Option.",
)
polynomial(
    "isl_pw_qpolynomial_fold_set_dim_name",
    "PwQPolynomialFold<S = Dyn>",
    "set_dim_name",
    "pub fn set_dim_name<'a>(self, dim: QPolynomialDim, pos: usize, name: impl IntoName<'a>) -> PwQPolynomialFold<S>",
    receiver="self",
    ownership="consumes fold/name; returns the relabeled fold",
    tuple_equation="S -> S; ordinary names are outside tuple type facts",
    fallibility="contract panic",
    error_type="panic(selector/position/name contract)",
    rationale="Apply dimension naming consistently across all pieces.",
)
for suffix, item, label in (
    ("add", "add", "pointwise addition"),
    ("fold", "fold", "same-kind reduction combination"),
):
    polynomial(
        f"isl_pw_qpolynomial_fold_{suffix}",
        "PwQPolynomialFold<S = Dyn>",
        item,
        f"pub fn {item}(self, other: PwQPolynomialFold<S>) -> PwQPolynomialFold<S>",
        receiver="self",
        ownership="consumes both folds; returns the owned result",
        tuple_equation="S x S -> S",
        fallibility="contract panic; cancellation/work-budget unwind",
        error_type="panic(context/domain/fold-kind contract); Cancelled at the active Context scope",
        parameter_alignment="automatically aligns named parameters",
        rationale=f"Exact {label} preserves the homogeneous domain.",
    )
polynomial(
    "isl_pw_qpolynomial_fold_add_disjoint",
    "PwQPolynomialFold<S = Dyn>",
    "add_disjoint",
    "pub fn add_disjoint(self, other: PwQPolynomialFold<S>) -> PwQPolynomialFold<S>",
    receiver="self",
    ownership="consumes both folds; returns the joined piece decomposition",
    tuple_equation="S x S -> S",
    fallibility="contract panic",
    error_type="panic(context/domain/disjointness/fold-kind contract)",
    parameter_alignment="automatically aligns named parameters",
    rationale="Retain the representation-aware fast path for disjoint domains.",
)
for suffix, item in (("scale_val", "scale"), ("scale_down_val", "scale_down")):
    polynomial(
        f"isl_pw_qpolynomial_fold_{suffix}",
        "PwQPolynomialFold<S = Dyn>",
        item,
        f"pub fn {item}(self, factor: impl IntoVal) -> PwQPolynomialFold<S>",
        receiver="self",
        ownership="consumes fold/factor; returns the scaled fold",
        tuple_equation="S -> S; negative scaling swaps Min/Max internally",
        fallibility="contract panic; cancellation/work-budget unwind",
        error_type="panic(context/nonzero-divisor contract); Cancelled at the active Context scope",
        rationale="IntoVal unifies exact scalar representations.",
    )
polynomial(
    "isl_pw_qpolynomial_fold_fix_val",
    "PwQPolynomialFold<S = Dyn>",
    "fix",
    "pub fn fix(self, dim: SetDim, pos: usize, value: impl IntoVal) -> PwQPolynomialFold<S>",
    receiver="self",
    ownership="consumes fold/value; returns the restricted fold",
    tuple_equation="S -> S",
    fallibility="contract panic; cancellation/work-budget unwind",
    error_type="panic(context/selector/position contract); Cancelled at the active Context scope",
    rationale="Fixing a coordinate restricts values without changing tuple shape.",
)
for suffix, item, args, label in (
    ("drop_dims", "drop_dims", "dim: QPolynomialDim, range: impl RangeBounds<usize>", "projection"),
    ("move_dims", "move_dims", "dst: (QPolynomialDim, usize), src: (QPolynomialDim, usize), n: usize", "movement"),
):
    polynomial(
        f"isl_pw_qpolynomial_fold_{suffix}",
        "PwQPolynomialFold<S = Dyn>",
        item,
        f"pub fn {item}(self, {args}) -> PwQPolynomialFold<Dyn>",
        receiver="self",
        ownership="consumes the fold; returns the runtime-reshaped fold",
        tuple_equation="S -> Dyn",
        weakening="runtime dimension edit invalidates fixed/exact tuple layout",
        fallibility="contract panic; cancellation/work-budget unwind",
        error_type="panic(selector/range/layout contract); Cancelled at the active Context scope",
        rationale=f"Dimension {label} cannot preserve an arbitrary static schema.",
    )
polynomial(
    "isl_pw_qpolynomial_fold_project_domain_on_params",
    "PwQPolynomialFold<S = Dyn>",
    "project_domain_on_params",
    "pub fn project_domain_on_params(self) -> PwQPolynomialFold<Anonymous>",
    receiver="self",
    ownership="consumes and returns the projected fold",
    tuple_equation="S -> Anonymous",
    weakening="all domain coordinates are removed exactly",
    rationale="Parameter projection produces a statically anonymous domain.",
)
polynomial(
    "isl_pw_qpolynomial_fold_from_range",
    "PwQPolynomialFold<Pair<D, R>>",
    "from_range",
    "pub fn from_range(self) -> PwQPolynomialFold<R>",
    receiver="self",
    ownership="consumes and returns the range-domain fold",
    tuple_equation="Pair<D, R> -> R",
    rationale="Extract the wrapped range as the new fold domain.",
)
for suffix in ("drop_unused_params", "coalesce"):
    polynomial(
        f"isl_pw_qpolynomial_fold_{suffix}",
        "PwQPolynomialFold<S = Dyn>",
        suffix,
        f"pub fn {suffix}(self) -> PwQPolynomialFold<S>",
        receiver="self",
        ownership="consumes and returns the normalized fold",
        tuple_equation="preserves S",
        fallibility="cancellation/work-budget unwind" if suffix == "coalesce" else "infallible",
        error_type="Cancelled at the active Context scope" if suffix == "coalesce" else "Never",
        rationale="This normalization changes representation/metadata without changing tuple shape.",
    )
add(
    "isl_pw_qpolynomial_fold_reset_user",
    excluded("Removing identity tokens creates different IDs and discards owner associations; polynomial-fold reset_user is explicitly excluded, not token stripping."),
)
polynomial(
    "isl_pw_qpolynomial_fold_domain",
    "PwQPolynomialFold<S = Dyn>",
    "domain",
    "pub fn domain(&self) -> Set<S>",
    receiver="&self",
    ownership="borrows the fold; returns an owned union of piece domains",
    tuple_equation="PwQPolynomialFold<S> -> Set<S>",
    rationale="Domain extraction preserves S.",
)
for suffix, item, arg, equation in (
    ("intersect_domain", "intersect_domain", "domain: Set<S>", "S x S -> S"),
    ("subtract_domain", "subtract_domain", "domain: Set<S>", "S x S -> S"),
    ("intersect_params", "intersect_params", "params: Set<Anonymous>", "S x Anonymous -> S"),
    ("gist", "gist", "context: Set<S>", "S x S -> S"),
    ("gist_params", "gist_params", "context: Set<Anonymous>", "S x Anonymous -> S"),
):
    polynomial(
        f"isl_pw_qpolynomial_fold_{suffix}",
        "PwQPolynomialFold<S = Dyn>",
        item,
        f"pub fn {item}(self, {arg}) -> PwQPolynomialFold<S>",
        receiver="self",
        ownership="consumes fold/set; returns the restricted or simplified fold",
        tuple_equation=equation,
        fallibility="contract panic; cancellation/work-budget unwind",
        error_type="panic(context/domain contract); Cancelled at the active Context scope",
        parameter_alignment="automatically aligns named parameters",
        rationale="The semantic set operation preserves S and fold kind.",
    )
for suffix, item, arg, equation in (
    ("intersect_domain_wrapped_domain", "intersect_wrapped_domain", "domain: Set<D>", "Pair<D, R> x D -> Pair<D, R>"),
    ("intersect_domain_wrapped_range", "intersect_wrapped_range", "range: Set<R>", "Pair<D, R> x R -> Pair<D, R>"),
):
    polynomial(
        f"isl_pw_qpolynomial_fold_{suffix}",
        "PwQPolynomialFold<Pair<D, R>>",
        item,
        f"pub fn {item}(self, {arg}) -> PwQPolynomialFold<Pair<D, R>>",
        receiver="self",
        ownership="consumes fold/set; returns the restricted fold",
        tuple_equation=equation,
        fallibility="contract panic; cancellation/work-budget unwind",
        error_type="panic(context/wrapped-factor contract); Cancelled at the active Context scope",
        parameter_alignment="automatically aligns named parameters",
        rationale="Pair makes wrapped-factor restriction statically explicit.",
    )
polynomial(
    "isl_pw_qpolynomial_fold_eval",
    "PwQPolynomialFold<S = Dyn>",
    "eval",
    "pub fn eval(&self, point: &Point<S>) -> Val",
    receiver="&self",
    ownership="borrows fold/point; returns an owned exact value",
    tuple_equation="PwQPolynomialFold<S> x Point<S> -> Val",
    fallibility="contract panic; cancellation/work-budget unwind",
    error_type="panic(context/domain contract); Cancelled at the active Context scope",
    rationale="Evaluation need not consume persistent inputs.",
)
for suffix, item, label in (("max", "max_value", "maximum"), ("min", "min_value", "minimum")):
    polynomial(
        f"isl_pw_qpolynomial_fold_{suffix}",
        "PwQPolynomialFold<S = Dyn>",
        item,
        f"pub fn {item}(&self) -> Val",
        receiver="&self",
        ownership="borrows the fold; returns an owned exact value",
        tuple_equation="S -> Val",
        fallibility="cancellation/work-budget unwind",
        error_type="NaN/infinity/empty answers remain Val; Cancelled at active Context scope",
        rationale=f"The global {label} is a value-domain answer rather than a Result error.",
    )
polynomial(
    "isl_pw_qpolynomial_fold_n_piece",
    "PwQPolynomialFold<S = Dyn>",
    "n_pieces",
    "pub fn n_pieces(&self) -> usize",
    receiver="&self",
    ownership="borrows the fold",
    tuple_equation="preserves S",
    rationale="Expose the materialized piece count.",
)
polynomial(
    "isl_pw_qpolynomial_fold_foreach_piece",
    "PwQPolynomialFold<S = Dyn>",
    "pieces",
    "pub fn pieces(&self) -> impl Iterator<Item = (Set<S>, QPolynomialFold<S>)> + '_",
    receiver="&self",
    ownership="borrows the fold and yields owned handles",
    tuple_equation="each piece is Set<S> x QPolynomialFold<S>",
    rationale="An iterator replaces the immediate piece callback.",
)
polynomial(
    "isl_pw_qpolynomial_fold_every_piece",
    "PwQPolynomialFold<S = Dyn>",
    "all_pieces",
    "pub fn all_pieces(&self, predicate: impl FnMut(&Set<S>, &QPolynomialFold<S>) -> bool) -> bool",
    receiver="&self",
    ownership="borrows fold/callback values",
    tuple_equation="each piece preserves S",
    callback_behavior="immediate traversal; stops on first false",
    user_error_behavior="panics unwind",
    rationale="An all-style helper preserves early termination.",
)
polynomial(
    "isl_pw_qpolynomial_fold_foreach_lifted_piece",
    "PwQPolynomialFold<S = Dyn>",
    "lifted_pieces",
    "pub fn lifted_pieces(&self) -> impl Iterator<Item = (Set<Dyn>, QPolynomialFold<Dyn>)> + '_",
    receiver="&self",
    ownership="borrows the fold and yields owned lifted handles",
    tuple_equation="S -> Dyn after exposing local division coordinates",
    weakening="lifted division layout is runtime-dependent",
    rationale="Lifted pieces cannot retain an arbitrary static S schema.",
)
polynomial(
    "isl_pw_qpolynomial_fold_as_qpolynomial_fold",
    "PwQPolynomialFold<S = Dyn>",
    "try_into_fold",
    "pub fn try_into_fold(self) -> Result<QPolynomialFold<S>, PwQPolynomialFold<S>>",
    receiver="self",
    ownership="consumes the piecewise fold and returns it unchanged on non-global input",
    tuple_equation="PwQPolynomialFold<S> -> QPolynomialFold<S> or original",
    fallibility="ordinary representability downcast",
    error_type="PwQPolynomialFold<S>",
    rationale="The companion is_fold predicate makes failure ordinary control flow.",
)
polynomial(
    "isl_pw_qpolynomial_fold_bound",
    "PwQPolynomialFold<S = Dyn>",
    "bound",
    "pub fn bound(self) -> (PwQPolynomialFold<Dyn>, bool)",
    receiver="self",
    ownership="consumes the fold; returns an owned bound and tightness flag",
    tuple_equation="unwrapped S reduces to parameters; wrapped Pair<D,R> reduces over R to D; result is Dyn",
    weakening="conditional bound-domain equation depends on runtime wrappedness",
    fallibility="contract/internal panic; cancellation/work-budget unwind",
    error_type="panic(invariant); Cancelled at the active Context scope",
    rationale="The out-parameter becomes a tuple and Dyn covers both documented domain equations.",
)
polynomial(
    "isl_pw_qpolynomial_fold_size",
    "PwQPolynomialFold<S = Dyn>",
    "estimated_size_bytes",
    "pub fn estimated_size_bytes(&self) -> usize",
    receiver="&self",
    ownership="borrows the fold",
    tuple_equation="preserves S",
    rationale="Expose the implementation's recursive memory-size estimate with units in the name.",
)
polynomial(
    "isl_pw_qpolynomial_fold_read_from_str",
    "PwQPolynomialFold<S = Dyn>",
    "Parse::parse",
    "impl<S: TupleSpec> Parse for PwQPolynomialFold<S> { fn parse(ctx: &Context, input: &str) -> Result<Self, ParseError>; }",
    receiver="trait impl",
    ownership="borrows Context/input; returns an owned validated fold",
    tuple_equation="parsed domain must satisfy S",
    fallibility="structured parse/schema error",
    error_type="ParseError",
    rationale="The optional polynomial parser validates the requested tuple descriptor.",
)
polynomial(
    "isl_pw_qpolynomial_fold_dump",
    "PwQPolynomialFold<S = Dyn>",
    "Debug::fmt",
    "impl<S: TupleSpec> Debug for PwQPolynomialFold<S>",
    receiver="trait impl",
    ownership="formatting borrows the fold",
    tuple_equation="preserves S",
    rationale="Typed diagnostic formatting replaces stderr dumping.",
)
for symbol, rationale in {
    "isl_pw_qpolynomial_fold_copy": "Clone is the persistent piecewise-fold handle operation.",
    "isl_pw_qpolynomial_fold_free": "Drop replaces manual release.",
    "isl_pw_qpolynomial_fold_print": "Generic write_to/Printer output replaces raw FILE plus integer format selection.",
    "isl_pw_qpolynomial_fold_to_list": "A singleton Vec<PwQPolynomialFold<S>> replaces the generated list conversion.",
    "isl_pw_qpolynomial_fold_to_union_pw_qpolynomial_fold": "UnionPwQPolynomialFold::from_piecewise owns this exact conversion.",
}.items():
    add(symbol, excluded(rationale))


polynomial(
    "isl_union_pw_qpolynomial_get_ctx",
    "UnionPwQPolynomial<S = Dyn>",
    "ctx",
    "pub fn ctx(&self) -> &Context",
    receiver="&self",
    ownership="borrows the union polynomial and retained Context",
    tuple_equation="S -> Context",
    rationale="Borrow the context shared by all heterogeneous members.",
)
polynomial(
    "isl_union_pw_qpolynomial_get_space",
    "UnionPwQPolynomial<S = Dyn>",
    "params_space",
    "pub fn params_space(&self) -> Space",
    receiver="&self",
    ownership="borrows the union; returns an owned parameter space",
    tuple_equation="heterogeneous member domains -> shared parameter Space",
    rationale="A union expression has only a shared parameter space, not one concrete SetSpace<S>.",
)
polynomial(
    "isl_union_pw_qpolynomial_dim",
    "UnionPwQPolynomial<S = Dyn>",
    "n_params",
    "pub fn n_params(&self) -> usize",
    receiver="&self",
    ownership="borrows the union",
    tuple_equation="shared parameter space -> usize",
    rationale="Only parameter dimensions are meaningful for a heterogeneous union expression.",
)
polynomial(
    "isl_union_pw_qpolynomial_zero_ctx",
    "UnionPwQPolynomial<Dyn>",
    "zero_in",
    "pub fn zero_in(ctx: &Context) -> UnionPwQPolynomial<Dyn>",
    receiver="associated",
    ownership="borrows Context; returns an owned empty zero union",
    tuple_equation="Context -> UnionPwQPolynomial<Dyn>",
    weakening="no member exists from which to recover a narrower role",
    rationale="Context-only construction honestly yields a role-erased empty heterogeneous union.",
)
polynomial(
    "isl_union_pw_qpolynomial_zero_space",
    "UnionPwQPolynomial<Dyn>",
    "zero",
    "pub fn zero(params: Space) -> UnionPwQPolynomial<Dyn>",
    receiver="associated",
    ownership="consumes the parameter space; returns an owned empty zero union",
    tuple_equation="parameter Space -> UnionPwQPolynomial<Dyn>",
    weakening="a parameter space contains no member-domain role",
    fallibility="contract panic",
    error_type="panic(non-parameter-space contract)",
    rationale="The descriptive constructor owns the checked shared-parameter-space form.",
)
polynomial(
    "isl_union_pw_qpolynomial_from_pw_qpolynomial",
    "UnionPwQPolynomial<S = Dyn>",
    "from_piecewise",
    "pub fn from_piecewise(polynomial: PwQPolynomial<S>) -> UnionPwQPolynomial<S>",
    receiver="associated",
    ownership="consumes the piecewise polynomial; returns an owned one-member union",
    tuple_equation="PwQPolynomial<S> -> UnionPwQPolynomial<S>",
    rationale="Lift one homogeneous function while retaining its declared domain role.",
)
polynomial(
    "isl_union_pw_qpolynomial_add_pw_qpolynomial",
    "UnionPwQPolynomial<S = Dyn>",
    "add_piecewise",
    "pub fn add_piecewise(self, polynomial: PwQPolynomial<S>) -> UnionPwQPolynomial<S>",
    receiver="self",
    ownership="consumes the union/member; returns the combined union",
    tuple_equation="UnionPwQPolynomial<S> x PwQPolynomial<S> -> UnionPwQPolynomial<S>",
    fallibility="contract panic; cancellation/work-budget unwind",
    error_type="panic(context/role contract); Cancelled at the active Context scope",
    parameter_alignment="automatically aligns named parameters",
    rationale="Member insertion accepts the union's declared broad domain descriptor.",
)
for suffix, item, label in (
    ("add", "add", "pointwise addition"),
    ("sub", "sub", "pointwise subtraction"),
    ("mul", "mul", "pointwise multiplication"),
):
    polynomial(
        f"isl_union_pw_qpolynomial_{suffix}",
        "UnionPwQPolynomial<S = Dyn>",
        item,
        f"pub fn {item}(self, other: UnionPwQPolynomial<S>) -> UnionPwQPolynomial<S>",
        receiver="self",
        ownership="consumes both unions; returns the owned result",
        tuple_equation="S x S -> S across corresponding member spaces",
        fallibility="contract panic; cancellation/work-budget unwind",
        error_type="panic(context/role contract); Cancelled at the active Context scope",
        parameter_alignment="automatically aligns named parameters",
        rationale=f"Exact {label} retains the heterogeneous domain role.",
    )
polynomial(
    "isl_union_pw_qpolynomial_neg",
    "UnionPwQPolynomial<S = Dyn>",
    "Neg::neg",
    "impl<S: TupleSpec> Neg for UnionPwQPolynomial<S> { type Output = Self; fn neg(self) -> Self; }",
    receiver="self",
    ownership="consumes and returns the negated union",
    tuple_equation="S -> S",
    rationale="Polynomial additive inversion has standard operator semantics.",
)
for suffix, item in (("scale_val", "scale"), ("scale_down_val", "scale_down")):
    polynomial(
        f"isl_union_pw_qpolynomial_{suffix}",
        "UnionPwQPolynomial<S = Dyn>",
        item,
        f"pub fn {item}(self, factor: impl IntoVal) -> UnionPwQPolynomial<S>",
        receiver="self",
        ownership="consumes union/factor; returns the scaled union",
        tuple_equation="S -> S",
        fallibility="contract panic; cancellation/work-budget unwind",
        error_type="panic(context/nonzero-divisor contract); Cancelled at the active Context scope",
        rationale="IntoVal unifies exact scalar inputs without changing member domains.",
    )
for suffix, item, label in (
    ("involves_nan", "involves_nan", "NaN involvement"),
    ("plain_is_equal", "plain_is_equal", "structural equality"),
):
    polynomial(
        f"isl_union_pw_qpolynomial_{suffix}",
        "UnionPwQPolynomial<S = Dyn>",
        item,
        f"pub fn {item}(&self, other: &UnionPwQPolynomial<S>) -> bool" if suffix == "plain_is_equal" else f"pub fn {item}(&self) -> bool",
        receiver="&self",
        ownership="borrows the union" + ("s" if suffix == "plain_is_equal" else ""),
        tuple_equation="preserves S",
        parameter_alignment="no alignment" if suffix == "plain_is_equal" else "not applicable",
        rationale=f"Expose {label} without claiming semantic Eq.",
    )
polynomial(
    "isl_union_pw_qpolynomial_find_dim_by_name",
    "UnionPwQPolynomial<S = Dyn>",
    "find_param_by_name",
    "pub fn find_param_by_name(&self, name: &str) -> Option<usize>",
    receiver="&self",
    ownership="borrows union/name",
    tuple_equation="shared parameters -> optional coordinate",
    rationale="Union dimension lookup is restricted to the only meaningful dimension kind.",
)
polynomial(
    "isl_union_pw_qpolynomial_set_dim_name",
    "UnionPwQPolynomial<S = Dyn>",
    "set_param_name",
    "pub fn set_param_name<'a>(self, pos: usize, name: impl IntoName<'a>) -> UnionPwQPolynomial<S>",
    receiver="self",
    ownership="consumes union/name; returns the relabeled union",
    tuple_equation="S -> S; parameter names are outside tuple facts",
    fallibility="contract panic",
    error_type="panic(position/name contract)",
    rationale="A dedicated parameter method removes the invalid arbitrary dimension selector.",
)
polynomial(
    "isl_union_pw_qpolynomial_align_params",
    "UnionPwQPolynomial<S = Dyn>",
    "align_params",
    "pub fn align_params(self, model: Space) -> UnionPwQPolynomial<S>",
    receiver="self",
    ownership="consumes union/model; returns the aligned union",
    tuple_equation="preserves heterogeneous member role S",
    fallibility="contract panic; cancellation/work-budget unwind",
    error_type="panic(context/parameter-model contract); Cancelled at the active Context scope",
    parameter_alignment="explicitly adopts the model's named parameter order",
    rationale="Keep the explicit alignment primitive for batching later operations.",
)
polynomial(
    "isl_union_pw_qpolynomial_drop_dims",
    "UnionPwQPolynomial<S = Dyn>",
    "drop_params",
    "pub fn drop_params(self, range: impl RangeBounds<usize>) -> UnionPwQPolynomial<S>",
    receiver="self",
    ownership="consumes and returns the parameter-projected union",
    tuple_equation="member domains retain S; shared parameter list shrinks",
    fallibility="contract panic; cancellation/work-budget unwind",
    error_type="panic(range contract); Cancelled at the active Context scope",
    rationale="The C union primitive accepts parameter dimensions only, so the Rust name states that constraint.",
)
for suffix, item in (("drop_unused_params", "drop_unused_params"), ("coalesce", "coalesce")):
    polynomial(
        f"isl_union_pw_qpolynomial_{suffix}",
        "UnionPwQPolynomial<S = Dyn>",
        item,
        f"pub fn {item}(self) -> UnionPwQPolynomial<S>",
        receiver="self",
        ownership="consumes and returns the normalized union",
        tuple_equation="preserves S",
        fallibility="cancellation/work-budget unwind" if suffix == "coalesce" else "infallible",
        error_type="Cancelled at the active Context scope" if suffix == "coalesce" else "Never",
        rationale="Normalization or metadata cleanup does not change member-domain roles.",
    )
add(
    "isl_union_pw_qpolynomial_reset_user",
    excluded("Removing identity tokens creates different IDs and discards owner associations; union polynomial reset_user is explicitly excluded, not token stripping."),
)
polynomial(
    "isl_union_pw_qpolynomial_domain_reverse",
    "UnionPwQPolynomial<Pair<D, R>>",
    "domain_reverse",
    "pub fn domain_reverse(self) -> UnionPwQPolynomial<Pair<R, D>>",
    receiver="self",
    ownership="consumes and returns the union with every wrapped domain reversed",
    tuple_equation="Pair<D, R> -> Pair<R, D>",
    rationale="Pair exposes the exact wrapped-domain reversal equation.",
)
polynomial(
    "isl_union_pw_qpolynomial_domain",
    "UnionPwQPolynomial<S = Dyn>",
    "domain",
    "pub fn domain(&self) -> UnionSet<S>",
    receiver="&self",
    ownership="borrows the union; returns owned member domains",
    tuple_equation="UnionPwQPolynomial<S> -> UnionSet<S>",
    rationale="Domain extraction preserves the declared heterogeneous role.",
)
polynomial(
    "isl_union_pw_qpolynomial_extract_pw_qpolynomial",
    "UnionPwQPolynomial<S = Dyn>",
    "extract",
    "pub fn extract<T: TupleSpec>(&self, space: SetSpace<T>) -> PwQPolynomial<T>",
    receiver="&self",
    ownership="borrows the union; consumes an independent checked witness; returns an owned exact-space member or zero",
    tuple_equation="UnionPwQPolynomial<S> x SetSpace<T> -> PwQPolynomial<T>",
    fallibility="contract panic",
    error_type="panic(context/role contract)",
    rationale="Exact extraction derives T from the witness rather than falsely collapsing it to broad S.",
)
polynomial(
    "isl_union_pw_qpolynomial_n_pw_qpolynomial",
    "UnionPwQPolynomial<S = Dyn>",
    "n_piecewise_polynomials",
    "pub fn n_piecewise_polynomials(&self) -> usize",
    receiver="&self",
    ownership="borrows the union",
    tuple_equation="preserves S",
    rationale="Expose the number of heterogeneous member functions.",
)
polynomial(
    "isl_union_pw_qpolynomial_foreach_pw_qpolynomial",
    "UnionPwQPolynomial<S = Dyn>",
    "piecewise_polynomials",
    "pub fn piecewise_polynomials(&self) -> impl Iterator<Item = PwQPolynomial<S>> + '_",
    receiver="&self",
    ownership="borrows the union and yields owned persistent member handles",
    tuple_equation="each member retains broad role S while its concrete space remains runtime-checked",
    rationale="An iterator replaces the immediate C callback.",
)
polynomial(
    "isl_union_pw_qpolynomial_every_pw_qpolynomial",
    "UnionPwQPolynomial<S = Dyn>",
    "all_piecewise_polynomials",
    "pub fn all_piecewise_polynomials(&self, predicate: impl FnMut(&PwQPolynomial<S>) -> bool) -> bool",
    receiver="&self",
    ownership="borrows union/member values during immediate traversal",
    tuple_equation="each member retains broad role S",
    callback_behavior="immediate traversal; stops on first false",
    user_error_behavior="panics unwind",
    rationale="The all-style operation preserves early termination without a C callback ABI.",
)
polynomial(
    "isl_union_pw_qpolynomial_eval",
    "UnionPwQPolynomial<S = Dyn>",
    "eval",
    "pub fn eval(&self, point: &Point<S>) -> Val",
    receiver="&self",
    ownership="borrows union/point; returns an owned exact value",
    tuple_equation="UnionPwQPolynomial<S> x Point<S> -> Val",
    fallibility="contract panic; cancellation/work-budget unwind",
    error_type="panic(context/role contract); Cancelled at the active Context scope",
    rationale="The point selects the matching member space at runtime.",
)
for suffix, item, arg, equation in (
    ("intersect_domain_union_set", "intersect_domain", "domain: UnionSet<S>", "S x S -> S"),
    ("subtract_domain_union_set", "subtract_domain", "domain: UnionSet<S>", "S x S -> S"),
    ("intersect_params", "intersect_params", "params: Set<Anonymous>", "S x Anonymous -> S"),
    ("gist", "gist", "context: UnionSet<S>", "S x S -> S"),
    ("gist_params", "gist_params", "context: Set<Anonymous>", "S x Anonymous -> S"),
):
    polynomial(
        f"isl_union_pw_qpolynomial_{suffix}",
        "UnionPwQPolynomial<S = Dyn>",
        item,
        f"pub fn {item}(self, {arg}) -> UnionPwQPolynomial<S>",
        receiver="self",
        ownership="consumes union/set; returns the restricted or simplified union",
        tuple_equation=equation,
        fallibility="contract panic; cancellation/work-budget unwind",
        error_type="panic(context/domain contract); Cancelled at the active Context scope",
        parameter_alignment="automatically aligns named parameters",
        rationale="The semantic domain operation preserves the heterogeneous role.",
    )
polynomial(
    "isl_union_pw_qpolynomial_intersect_domain_space",
    "UnionPwQPolynomial<S = Dyn>",
    "retain_space",
    "pub fn retain_space<T: TupleSpec>(self, space: SetSpace<T>) -> UnionPwQPolynomial<S>",
    receiver="self",
    ownership="consumes union/witness; returns a union filtered to one concrete member space",
    tuple_equation="S plus independent SetSpace<T> -> S",
    fallibility="contract panic",
    error_type="panic(context/role contract)",
    rationale="Filtering does not claim that the heterogeneous container's broad descriptor becomes T.",
)
polynomial(
    "isl_union_pw_qpolynomial_subtract_domain_space",
    "UnionPwQPolynomial<S = Dyn>",
    "remove_space",
    "pub fn remove_space<T: TupleSpec>(self, space: SetSpace<T>) -> UnionPwQPolynomial<S>",
    receiver="self",
    ownership="consumes union/witness; removes the matching member space",
    tuple_equation="S plus independent SetSpace<T> -> S",
    fallibility="contract panic",
    error_type="panic(context/role contract)",
    rationale="Space removal preserves the broad role of the remaining heterogeneous members.",
)
for suffix, item, arg, equation in (
    ("intersect_domain_wrapped_domain", "intersect_wrapped_domain", "domain: UnionSet<D>", "Pair<D, R> x D -> Pair<D, R>"),
    ("intersect_domain_wrapped_range", "intersect_wrapped_range", "range: UnionSet<R>", "Pair<D, R> x R -> Pair<D, R>"),
):
    polynomial(
        f"isl_union_pw_qpolynomial_{suffix}",
        "UnionPwQPolynomial<Pair<D, R>>",
        item,
        f"pub fn {item}(self, {arg}) -> UnionPwQPolynomial<Pair<D, R>>",
        receiver="self",
        ownership="consumes union/set; returns the restricted union",
        tuple_equation=equation,
        fallibility="contract panic; cancellation/work-budget unwind",
        error_type="panic(context/wrapped-role contract); Cancelled at the active Context scope",
        parameter_alignment="automatically aligns named parameters",
        rationale="Pair makes the wrapped-factor restriction statically visible.",
    )
polynomial(
    "isl_union_pw_qpolynomial_bound",
    "UnionPwQPolynomial<S = Dyn>",
    "bound",
    "pub fn bound(self, kind: FoldKind) -> (UnionPwQPolynomialFold<Dyn>, bool)",
    receiver="self",
    ownership="consumes the union; returns owned bounds and a tightness flag",
    tuple_equation="each unwrapped domain reduces to parameters; each Pair<D,R> reduces over R to D; union result is Dyn",
    weakening="heterogeneous members may follow different documented bound-domain equations",
    fallibility="contract/internal panic; cancellation/work-budget unwind",
    error_type="panic(fold-kind/invariant); Cancelled at the active Context scope",
    rationale="The out-parameter becomes a tuple and Dyn honestly joins conditional member result roles.",
)
polynomial(
    "isl_union_pw_qpolynomial_to_polynomial",
    "UnionPwQPolynomial<S = Dyn>",
    "approximate_polynomial",
    "pub fn approximate_polynomial(self, direction: PolynomialApproximation) -> UnionPwQPolynomial<S>",
    receiver="self",
    ownership="consumes and returns the polynomial approximation",
    tuple_equation="S -> S",
    fallibility="cancellation/work-budget unwind",
    error_type="Cancelled at the active Context scope",
    rationale="A typed three-case direction replaces the integer sign protocol.",
)
polynomial(
    "isl_union_pw_qpolynomial_read_from_str",
    "UnionPwQPolynomial<S = Dyn>",
    "Parse::parse",
    "impl<S: TupleSpec> Parse for UnionPwQPolynomial<S> { fn parse(ctx: &Context, input: &str) -> Result<Self, ParseError>; }",
    receiver="trait impl",
    ownership="borrows Context/input; returns an owned validated union",
    tuple_equation="all parsed member domains must satisfy broad role S",
    fallibility="structured parse/schema error",
    error_type="ParseError",
    rationale="The optional parser validates every member against the requested descriptor.",
)
polynomial(
    "isl_union_pw_qpolynomial_to_str",
    "UnionPwQPolynomial<S = Dyn>",
    "Display::fmt",
    "impl<S: TupleSpec> Display for UnionPwQPolynomial<S>",
    receiver="trait impl",
    ownership="formatting borrows the union",
    tuple_equation="preserves S",
    rationale="Canonical ISL polynomial text is the default Display form.",
)
for symbol, rationale in {
    "isl_union_pw_qpolynomial_copy": "Clone is the persistent union-polynomial handle operation.",
    "isl_union_pw_qpolynomial_free": "Drop replaces manual release.",
    "isl_union_pw_qpolynomial_get_pw_qpolynomial_list": "piecewise_polynomials().collect::<Vec<_>>() replaces the generated list wrapper.",
    "isl_union_pw_qpolynomial_zero": "zero_space is the documented exact alias; UnionPwQPolynomial::zero owns it.",
    "isl_union_pw_qpolynomial_intersect_domain": "intersect_domain_union_set is the documented exact alias and owns intersect_domain.",
    "isl_union_pw_qpolynomial_subtract_domain": "subtract_domain_union_set is the documented exact alias and owns subtract_domain.",
}.items():
    add(symbol, excluded(rationale))


polynomial(
    "isl_union_pw_qpolynomial_fold_get_ctx",
    "UnionPwQPolynomialFold<S = Dyn>",
    "ctx",
    "pub fn ctx(&self) -> &Context",
    receiver="&self",
    ownership="borrows the union fold and retained Context",
    tuple_equation="S -> Context",
    rationale="Borrow the context shared by all heterogeneous members.",
)
polynomial(
    "isl_union_pw_qpolynomial_fold_get_type",
    "UnionPwQPolynomialFold<S = Dyn>",
    "kind",
    "pub fn kind(&self) -> FoldKind",
    receiver="&self",
    ownership="borrows the union fold",
    tuple_equation="preserves S",
    rationale="Expose the shared Min/Max reduction kind as an enum.",
)
polynomial(
    "isl_union_pw_qpolynomial_fold_get_space",
    "UnionPwQPolynomialFold<S = Dyn>",
    "params_space",
    "pub fn params_space(&self) -> Space",
    receiver="&self",
    ownership="borrows the union fold; returns an owned parameter space",
    tuple_equation="heterogeneous member domains -> shared parameter Space",
    rationale="A heterogeneous union fold exposes only its shared parameters.",
)
polynomial(
    "isl_union_pw_qpolynomial_fold_dim",
    "UnionPwQPolynomialFold<S = Dyn>",
    "n_params",
    "pub fn n_params(&self) -> usize",
    receiver="&self",
    ownership="borrows the union fold",
    tuple_equation="shared parameter space -> usize",
    rationale="Only parameter dimensions are meaningful across heterogeneous members.",
)
polynomial(
    "isl_union_pw_qpolynomial_fold_zero_ctx",
    "UnionPwQPolynomialFold<Dyn>",
    "zero_in",
    "pub fn zero_in(ctx: &Context, kind: FoldKind) -> UnionPwQPolynomialFold<Dyn>",
    receiver="associated",
    ownership="borrows Context; returns an owned empty zero union fold",
    tuple_equation="Context x FoldKind -> UnionPwQPolynomialFold<Dyn>",
    weakening="no member exists from which to recover a narrower role",
    rationale="Context-only construction honestly yields a role-erased empty union fold.",
)
polynomial(
    "isl_union_pw_qpolynomial_fold_zero_space",
    "UnionPwQPolynomialFold<Dyn>",
    "zero",
    "pub fn zero(params: Space, kind: FoldKind) -> UnionPwQPolynomialFold<Dyn>",
    receiver="associated",
    ownership="consumes the parameter space; returns an owned empty zero union fold",
    tuple_equation="parameter Space x FoldKind -> UnionPwQPolynomialFold<Dyn>",
    weakening="a parameter space contains no member-domain role",
    fallibility="contract panic",
    error_type="panic(non-parameter-space/fold-kind contract)",
    rationale="The descriptive constructor owns the shared-parameter-space form.",
)
polynomial(
    "isl_union_pw_qpolynomial_fold_from_pw_qpolynomial_fold",
    "UnionPwQPolynomialFold<S = Dyn>",
    "from_piecewise",
    "pub fn from_piecewise(fold: PwQPolynomialFold<S>) -> UnionPwQPolynomialFold<S>",
    receiver="associated",
    ownership="consumes the piecewise fold; returns an owned one-member union fold",
    tuple_equation="PwQPolynomialFold<S> -> UnionPwQPolynomialFold<S>",
    rationale="Lift one homogeneous fold while retaining its declared domain role.",
)
for suffix, item, arg, label in (
    ("fold", "fold", "other: UnionPwQPolynomialFold<S>", "same-kind reduction combination"),
    ("fold_pw_qpolynomial_fold", "fold_piecewise", "fold: PwQPolynomialFold<S>", "member insertion and combination"),
    ("add_union_pw_qpolynomial", "add_polynomial", "polynomial: UnionPwQPolynomial<S>", "pointwise polynomial addition"),
):
    polynomial(
        f"isl_union_pw_qpolynomial_fold_{suffix}",
        "UnionPwQPolynomialFold<S = Dyn>",
        item,
        f"pub fn {item}(self, {arg}) -> UnionPwQPolynomialFold<S>",
        receiver="self",
        ownership="consumes both inputs; returns the owned union fold",
        tuple_equation="S x S -> S across corresponding member spaces",
        fallibility="contract panic; cancellation/work-budget unwind",
        error_type="panic(context/role/fold-kind contract); Cancelled at the active Context scope",
        parameter_alignment="automatically aligns named parameters",
        rationale=f"Exact {label} preserves the heterogeneous domain role.",
    )
for suffix, item in (("scale_val", "scale"), ("scale_down_val", "scale_down")):
    polynomial(
        f"isl_union_pw_qpolynomial_fold_{suffix}",
        "UnionPwQPolynomialFold<S = Dyn>",
        item,
        f"pub fn {item}(self, factor: impl IntoVal) -> UnionPwQPolynomialFold<S>",
        receiver="self",
        ownership="consumes fold/factor; returns the scaled union fold",
        tuple_equation="S -> S; negative scaling swaps Min/Max internally",
        fallibility="contract panic; cancellation/work-budget unwind",
        error_type="panic(context/nonzero-divisor contract); Cancelled at the active Context scope",
        rationale="IntoVal unifies exact scalar inputs without changing member domains.",
    )
for suffix, item, args, label in (
    ("involves_nan", "involves_nan", "", "NaN involvement"),
    ("plain_is_equal", "plain_is_equal", "other: &UnionPwQPolynomialFold<S>", "structural equality"),
):
    polynomial(
        f"isl_union_pw_qpolynomial_fold_{suffix}",
        "UnionPwQPolynomialFold<S = Dyn>",
        item,
        f"pub fn {item}(&self{', ' if args else ''}{args}) -> bool",
        receiver="&self",
        ownership="borrows the union fold" + ("s" if args else ""),
        tuple_equation="preserves S",
        parameter_alignment="no alignment" if args else "not applicable",
        rationale=f"Expose {label} without claiming semantic Eq.",
    )
polynomial(
    "isl_union_pw_qpolynomial_fold_find_dim_by_name",
    "UnionPwQPolynomialFold<S = Dyn>",
    "find_param_by_name",
    "pub fn find_param_by_name(&self, name: &str) -> Option<usize>",
    receiver="&self",
    ownership="borrows fold/name",
    tuple_equation="shared parameters -> optional coordinate",
    rationale="Union dimension lookup is restricted to parameters.",
)
polynomial(
    "isl_union_pw_qpolynomial_fold_set_dim_name",
    "UnionPwQPolynomialFold<S = Dyn>",
    "set_param_name",
    "pub fn set_param_name<'a>(self, pos: usize, name: impl IntoName<'a>) -> UnionPwQPolynomialFold<S>",
    receiver="self",
    ownership="consumes fold/name; returns the relabeled union fold",
    tuple_equation="S -> S; parameter names are outside tuple facts",
    fallibility="contract panic",
    error_type="panic(position/name contract)",
    rationale="A dedicated parameter method removes the invalid arbitrary dimension selector.",
)
polynomial(
    "isl_union_pw_qpolynomial_fold_align_params",
    "UnionPwQPolynomialFold<S = Dyn>",
    "align_params",
    "pub fn align_params(self, model: Space) -> UnionPwQPolynomialFold<S>",
    receiver="self",
    ownership="consumes fold/model; returns the aligned union fold",
    tuple_equation="preserves heterogeneous member role S",
    fallibility="contract panic; cancellation/work-budget unwind",
    error_type="panic(context/parameter-model contract); Cancelled at the active Context scope",
    parameter_alignment="explicitly adopts the model's named parameter order",
    rationale="Keep the explicit alignment primitive for batching later operations.",
)
polynomial(
    "isl_union_pw_qpolynomial_fold_drop_dims",
    "UnionPwQPolynomialFold<S = Dyn>",
    "drop_params",
    "pub fn drop_params(self, range: impl RangeBounds<usize>) -> UnionPwQPolynomialFold<S>",
    receiver="self",
    ownership="consumes and returns the parameter-projected union fold",
    tuple_equation="member domains retain S; shared parameter list shrinks",
    fallibility="contract panic; cancellation/work-budget unwind",
    error_type="panic(range contract); Cancelled at the active Context scope",
    rationale="The C union primitive accepts parameter dimensions only.",
)
for suffix, item in (("drop_unused_params", "drop_unused_params"), ("coalesce", "coalesce")):
    polynomial(
        f"isl_union_pw_qpolynomial_fold_{suffix}",
        "UnionPwQPolynomialFold<S = Dyn>",
        item,
        f"pub fn {item}(self) -> UnionPwQPolynomialFold<S>",
        receiver="self",
        ownership="consumes and returns the normalized union fold",
        tuple_equation="preserves S",
        fallibility="cancellation/work-budget unwind" if suffix == "coalesce" else "infallible",
        error_type="Cancelled at the active Context scope" if suffix == "coalesce" else "Never",
        rationale="Normalization or metadata cleanup does not change member-domain roles.",
    )
add(
    "isl_union_pw_qpolynomial_fold_reset_user",
    excluded("Removing identity tokens creates different IDs and discards owner associations; union polynomial-fold reset_user is explicitly excluded, not token stripping."),
)
polynomial(
    "isl_union_pw_qpolynomial_fold_domain",
    "UnionPwQPolynomialFold<S = Dyn>",
    "domain",
    "pub fn domain(&self) -> UnionSet<S>",
    receiver="&self",
    ownership="borrows the union fold; returns owned member domains",
    tuple_equation="UnionPwQPolynomialFold<S> -> UnionSet<S>",
    rationale="Domain extraction preserves the declared heterogeneous role.",
)
polynomial(
    "isl_union_pw_qpolynomial_fold_extract_pw_qpolynomial_fold",
    "UnionPwQPolynomialFold<S = Dyn>",
    "extract",
    "pub fn extract<T: TupleSpec>(&self, space: SetSpace<T>) -> PwQPolynomialFold<T>",
    receiver="&self",
    ownership="borrows the union; consumes an independent checked witness; returns an owned exact-space member or zero",
    tuple_equation="UnionPwQPolynomialFold<S> x SetSpace<T> -> PwQPolynomialFold<T>",
    fallibility="contract panic",
    error_type="panic(context/role/fold-kind contract)",
    rationale="Exact extraction derives T from the witness rather than broad S.",
)
polynomial(
    "isl_union_pw_qpolynomial_fold_n_pw_qpolynomial_fold",
    "UnionPwQPolynomialFold<S = Dyn>",
    "n_piecewise_folds",
    "pub fn n_piecewise_folds(&self) -> usize",
    receiver="&self",
    ownership="borrows the union fold",
    tuple_equation="preserves S",
    rationale="Expose the number of heterogeneous member folds.",
)
polynomial(
    "isl_union_pw_qpolynomial_fold_foreach_pw_qpolynomial_fold",
    "UnionPwQPolynomialFold<S = Dyn>",
    "piecewise_folds",
    "pub fn piecewise_folds(&self) -> impl Iterator<Item = PwQPolynomialFold<S>> + '_",
    receiver="&self",
    ownership="borrows the union and yields owned persistent member handles",
    tuple_equation="each member retains broad role S while concrete space remains runtime-checked",
    rationale="An iterator replaces the immediate C callback.",
)
polynomial(
    "isl_union_pw_qpolynomial_fold_every_pw_qpolynomial_fold",
    "UnionPwQPolynomialFold<S = Dyn>",
    "all_piecewise_folds",
    "pub fn all_piecewise_folds(&self, predicate: impl FnMut(&PwQPolynomialFold<S>) -> bool) -> bool",
    receiver="&self",
    ownership="borrows union/member values during immediate traversal",
    tuple_equation="each member retains broad role S",
    callback_behavior="immediate traversal; stops on first false",
    user_error_behavior="panics unwind",
    rationale="The all-style operation preserves early termination without a C callback ABI.",
)
polynomial(
    "isl_union_pw_qpolynomial_fold_eval",
    "UnionPwQPolynomialFold<S = Dyn>",
    "eval",
    "pub fn eval(&self, point: &Point<S>) -> Val",
    receiver="&self",
    ownership="borrows union fold/point; returns an owned exact value",
    tuple_equation="UnionPwQPolynomialFold<S> x Point<S> -> Val",
    fallibility="contract panic; cancellation/work-budget unwind",
    error_type="panic(context/role contract); Cancelled at the active Context scope",
    rationale="The point selects the matching member fold at runtime.",
)
for suffix, item, arg, equation in (
    ("intersect_domain_union_set", "intersect_domain", "domain: UnionSet<S>", "S x S -> S"),
    ("subtract_domain_union_set", "subtract_domain", "domain: UnionSet<S>", "S x S -> S"),
    ("intersect_params", "intersect_params", "params: Set<Anonymous>", "S x Anonymous -> S"),
    ("gist", "gist", "context: UnionSet<S>", "S x S -> S"),
    ("gist_params", "gist_params", "context: Set<Anonymous>", "S x Anonymous -> S"),
):
    polynomial(
        f"isl_union_pw_qpolynomial_fold_{suffix}",
        "UnionPwQPolynomialFold<S = Dyn>",
        item,
        f"pub fn {item}(self, {arg}) -> UnionPwQPolynomialFold<S>",
        receiver="self",
        ownership="consumes union fold/set; returns the restricted or simplified fold",
        tuple_equation=equation,
        fallibility="contract panic; cancellation/work-budget unwind",
        error_type="panic(context/domain/fold-kind contract); Cancelled at the active Context scope",
        parameter_alignment="automatically aligns named parameters",
        rationale="The semantic domain operation preserves heterogeneous role and fold kind.",
    )
polynomial(
    "isl_union_pw_qpolynomial_fold_intersect_domain_space",
    "UnionPwQPolynomialFold<S = Dyn>",
    "retain_space",
    "pub fn retain_space<T: TupleSpec>(self, space: SetSpace<T>) -> UnionPwQPolynomialFold<S>",
    receiver="self",
    ownership="consumes union/witness; returns a fold filtered to one concrete member space",
    tuple_equation="S plus independent SetSpace<T> -> S",
    fallibility="contract panic",
    error_type="panic(context/role contract)",
    rationale="Filtering does not collapse the heterogeneous container's broad descriptor to T.",
)
polynomial(
    "isl_union_pw_qpolynomial_fold_subtract_domain_space",
    "UnionPwQPolynomialFold<S = Dyn>",
    "remove_space",
    "pub fn remove_space<T: TupleSpec>(self, space: SetSpace<T>) -> UnionPwQPolynomialFold<S>",
    receiver="self",
    ownership="consumes union/witness; removes the matching member space",
    tuple_equation="S plus independent SetSpace<T> -> S",
    fallibility="contract panic",
    error_type="panic(context/role contract)",
    rationale="Space removal preserves the broad role of remaining members.",
)
for suffix, item, arg, equation in (
    ("intersect_domain_wrapped_domain", "intersect_wrapped_domain", "domain: UnionSet<D>", "Pair<D, R> x D -> Pair<D, R>"),
    ("intersect_domain_wrapped_range", "intersect_wrapped_range", "range: UnionSet<R>", "Pair<D, R> x R -> Pair<D, R>"),
):
    polynomial(
        f"isl_union_pw_qpolynomial_fold_{suffix}",
        "UnionPwQPolynomialFold<Pair<D, R>>",
        item,
        f"pub fn {item}(self, {arg}) -> UnionPwQPolynomialFold<Pair<D, R>>",
        receiver="self",
        ownership="consumes union fold/set; returns the restricted fold",
        tuple_equation=equation,
        fallibility="contract panic; cancellation/work-budget unwind",
        error_type="panic(context/wrapped-role/fold-kind contract); Cancelled at the active Context scope",
        parameter_alignment="automatically aligns named parameters",
        rationale="Pair makes the wrapped-factor restriction statically visible.",
    )
for symbol, rationale in {
    "isl_union_pw_qpolynomial_fold_copy": "Clone is the persistent union-fold handle operation.",
    "isl_union_pw_qpolynomial_fold_free": "Drop replaces manual release.",
    "isl_union_pw_qpolynomial_fold_get_pw_qpolynomial_fold_list": "piecewise_folds().collect::<Vec<_>>() replaces the generated list wrapper.",
    "isl_union_pw_qpolynomial_fold_zero": "zero_space is the documented exact alias; UnionPwQPolynomialFold::zero owns it.",
    "isl_union_pw_qpolynomial_fold_intersect_domain": "intersect_domain_union_set is the documented exact alias and owns intersect_domain.",
    "isl_union_pw_qpolynomial_fold_subtract_domain": "subtract_domain_union_set is the documented exact alias and owns subtract_domain.",
}.items():
    add(symbol, excluded(rationale))


polynomial(
    "isl_set_apply_pw_qpolynomial_fold",
    "Set<S = Dyn>",
    "apply_fold",
    "pub fn apply_fold(self, fold: PwQPolynomialFold<S>) -> (PwQPolynomialFold<Anonymous>, bool)",
    receiver="self",
    ownership="consumes set/fold; returns the parameter-domain reduction and tightness flag",
    tuple_equation="Set<S> joins PwQPolynomialFold<S> and reduces S -> Anonymous",
    fallibility="contract/internal panic; cancellation/work-budget unwind",
    error_type="panic(context/domain invariant); Cancelled at the active Context scope",
    parameter_alignment="automatically aligns named parameters",
    rationale="Set is the anonymous-domain map case; the bool out-parameter becomes a tuple.",
)
polynomial(
    "isl_map_apply_pw_qpolynomial_fold",
    "Map<D = Dyn, R = Dyn>",
    "apply_fold",
    "pub fn apply_fold(self, fold: PwQPolynomialFold<R>) -> (PwQPolynomialFold<D>, bool)",
    receiver="self",
    ownership="consumes map/fold; returns the domain reduction and tightness flag",
    tuple_equation="Map<D, R> joins fold domain R and reduces range R, producing D",
    fallibility="contract/internal panic; cancellation/work-budget unwind",
    error_type="panic(context/join invariant); Cancelled at the active Context scope",
    parameter_alignment="automatically aligns named parameters",
    rationale="The typed join exposes the exact range-to-domain reduction equation.",
)
polynomial(
    "isl_union_set_apply_union_pw_qpolynomial_fold",
    "UnionSet<S = Dyn>",
    "apply_fold",
    "pub fn apply_fold(self, fold: UnionPwQPolynomialFold<S>) -> (UnionPwQPolynomialFold<Anonymous>, bool)",
    receiver="self",
    ownership="consumes union set/fold; returns parameter-domain reductions and tightness flag",
    tuple_equation="UnionSet<S> joins matching fold members and reduces S -> Anonymous",
    fallibility="contract/internal panic; cancellation/work-budget unwind",
    error_type="panic(context/domain invariant); Cancelled at the active Context scope",
    parameter_alignment="automatically aligns named parameters",
    rationale="UnionSet is the anonymous-domain union-map case; the bool out-parameter becomes a tuple.",
)
polynomial(
    "isl_union_map_apply_union_pw_qpolynomial_fold",
    "UnionMap<D = Dyn, R = Dyn>",
    "apply_fold",
    "pub fn apply_fold(self, fold: UnionPwQPolynomialFold<R>) -> (UnionPwQPolynomialFold<D>, bool)",
    receiver="self",
    ownership="consumes union map/fold; returns domain reductions and tightness flag",
    tuple_equation="UnionMap<D, R> joins fold members on R and reduces R, producing D",
    fallibility="contract/internal panic; cancellation/work-budget unwind",
    error_type="panic(context/join invariant); Cancelled at the active Context scope",
    parameter_alignment="automatically aligns named parameters",
    rationale="The typed heterogeneous join exposes the exact range-to-domain reduction equation.",
)


REVIEWED_FAMILIES = {
    "flow": (41, Counter({"SUPPORTED": 17, "EXCLUDED": 24})),
    "printer": (34, Counter({"SUPPORTED": 9, "EXCLUDED": 25})),
    "stream": (38, Counter({"SUPPORTED": 1, "EXCLUDED": 37})),
    "id_to_ast_expr": (15, Counter({"EXCLUDED": 15})),
    "ast": (155, Counter({"SUPPORTED": 74, "EXCLUDED": 81})),
    "schedule": (73, Counter({"SUPPORTED": 63, "EXCLUDED": 10})),
    "schedule_node": (98, Counter({"SUPPORTED": 94, "EXCLUDED": 4})),
    "ast_build": (43, Counter({"SUPPORTED": 40, "EXCLUDED": 3})),
    "polynomial": (382, Counter({"SUPPORTED": 262, "EXCLUDED": 120})),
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
    high_rows = [row for row in rows if row["review_lane"] == LANE]
    if len(high_rows) != EXPECTED_LANE_ROWS:
        errors.append(f"expected {EXPECTED_LANE_ROWS} {LANE} rows, found {len(high_rows)}")

    reviewed_rows = [row for row in high_rows if row["c_family"] in REVIEWED_FAMILIES]
    reviewed_symbols = {row["c_symbol"] for row in reviewed_rows}
    missing = sorted(reviewed_symbols - DECISIONS.keys())
    extra = sorted(DECISIONS.keys() - reviewed_symbols)
    if missing or extra:
        errors.append(f"reviewed decision universe differs: missing={missing!r}, extra={extra!r}")
    for family, (expected_count, expected_statuses) in REVIEWED_FAMILIES.items():
        family_rows = [row for row in reviewed_rows if row["c_family"] == family]
        if len(family_rows) != expected_count:
            errors.append(f"{family}: expected {expected_count} rows, found {len(family_rows)}")
            continue
        statuses = Counter(DECISIONS[row["c_symbol"]]["status"] for row in family_rows)
        if statuses != expected_statuses:
            errors.append(f"{family}: expected statuses {expected_statuses!r}, found {statuses!r}")

    reset_user_symbols = {
        "isl_schedule_reset_user",
        "isl_schedule_node_reset_user",
        "isl_pw_qpolynomial_reset_user",
        "isl_pw_qpolynomial_fold_reset_user",
        "isl_union_pw_qpolynomial_reset_user",
        "isl_union_pw_qpolynomial_fold_reset_user",
    }
    if any(DECISIONS[symbol]["status"] != "EXCLUDED" for symbol in reset_user_symbols):
        errors.append("all high reset_user operations must remain excluded, not token stripping")

    migration = json.loads(MIGRATION_PATH.read_text(encoding="utf-8"))
    component_phases = {
        component["id"]: str(component["phase"])
        for component in migration["components"]
    }
    target_owners: dict[tuple[str, str], list[str]] = {}
    for symbol, decision in DECISIONS.items():
        if decision["status"] != "SUPPORTED":
            continue
        component = decision["component"]
        if component_phases.get(component) != decision["phase"]:
            errors.append(f"{symbol}: component/phase differs from migration DAG")
        signature = decision["target_signature"].lower()
        for token in ("isl_", "*mut ", "*const ", "void *", "rug::", "gmp", "file *"):
            if token in signature:
                errors.append(f"{symbol}: forbidden C/backend token {token!r}")
        key = (decision["target_type"], decision["target_item"])
        target_owners.setdefault(key, []).append(symbol)
    duplicates = {key: value for key, value in target_owners.items() if len(value) > 1}
    if duplicates:
        errors.append(f"reviewed target ownership is duplicated: {duplicates!r}")

    modern_flow = {
        symbol for symbol in DECISIONS if symbol.startswith(("isl_union_access_info_", "isl_union_flow_"))
    }
    for symbol in modern_flow:
        decision = DECISIONS[symbol]
        if decision["status"] == "SUPPORTED" and (decision["component"], decision["phase"]) != ("flow", "7"):
            errors.append(f"{symbol}: modern flow operation must be owned by phase-7 flow")
    for symbol in DECISIONS:
        if symbol.startswith(("isl_access_info_", "isl_flow_", "isl_restriction_")) or symbol == "isl_union_map_compute_flow":
            if DECISIONS[symbol]["status"] != "EXCLUDED":
                errors.append(f"{symbol}: superseded flow API must remain excluded")
    expected_flow_signatures = {
        "isl_union_flow_get_must_dependence": "-> UnionMap<S, S>",
        "isl_union_flow_get_may_dependence": "-> UnionMap<S, S>",
        "isl_union_flow_get_full_must_dependence": "-> UnionMap<S, Pair<S, A>>",
        "isl_union_flow_get_full_may_dependence": "-> UnionMap<S, Pair<S, A>>",
        "isl_union_flow_get_must_no_source": "-> UnionMap<S, A>",
        "isl_union_flow_get_may_no_source": "-> UnionMap<S, A>",
    }
    for symbol, fragment in expected_flow_signatures.items():
        if fragment not in DECISIONS[symbol]["target_signature"]:
            errors.append(f"{symbol}: flow tuple equation must contain {fragment!r}")
    if "Schedule<S>" not in DECISIONS["isl_union_access_info_set_schedule"]["target_signature"]:
        errors.append("isl_union_access_info_set_schedule: schedule must share statement tuple S")
    schedule_map = DECISIONS["isl_union_access_info_set_schedule_map"]["target_signature"]
    if "UnionMap<S, T>" not in schedule_map:
        errors.append("isl_union_access_info_set_schedule_map: schedule-map range must remain independent T")

    value_parse = DECISIONS["isl_stream_read_obj"]
    if value_parse["feature"] != "stream" or "Result<Value, ParseError>" not in value_parse["target_signature"]:
        errors.append("isl_stream_read_obj: dynamic stream replacement must be feature-gated Value::parse")
    for symbol, decision in DECISIONS.items():
        if symbol.startswith(("isl_stream_", "isl_token_")) and symbol != "isl_stream_read_obj":
            if decision["status"] != "EXCLUDED":
                errors.append(f"{symbol}: raw tokenizer/typed stream surface must remain private")
        if symbol.startswith("isl_id_to_ast_expr_") and decision["status"] != "EXCLUDED":
            errors.append(f"{symbol}: generated hmap wrapper must remain excluded")

    for symbol in (
        "isl_printer_to_str",
        "isl_printer_to_file",
        "isl_printer_get_str",
        "isl_printer_flush",
    ):
        decision = DECISIONS[symbol]
        if decision["component"] != "printer-stream" or decision["phase"] != "8":
            errors.append(f"{symbol}: target-aware printer boundary must remain in phase 8")
    if "io::Write" not in DECISIONS["isl_printer_to_file"]["target_signature"]:
        errors.append("isl_printer_to_file: raw FILE must be replaced by generic io::Write")
    if DECISIONS["isl_printer_get_str"]["error_type"] != "PrintError<Infallible>":
        errors.append("isl_printer_get_str: string finish must retain unsupported-format errors")

    ast_list_symbols = {
        symbol
        for symbol in DECISIONS
        if symbol.startswith(("isl_ast_expr_list_", "isl_ast_node_list_"))
    }
    for symbol in ast_list_symbols:
        if DECISIONS[symbol]["status"] != "EXCLUDED":
            errors.append(f"{symbol}: Vec and slice operations must replace generated AST lists")
    ast_expr_refinement = DECISIONS["isl_ast_expr_get_type"]["target_signature"]
    for fragment in ("AstExprView<'_>", "Result<OpExpr", "Result<IdExpr", "Result<IntExpr"):
        if fragment not in ast_expr_refinement:
            errors.append(f"isl_ast_expr_get_type: missing non-lossy refinement {fragment!r}")
    ast_node_refinement = DECISIONS["isl_ast_node_get_type"]["target_signature"]
    for fragment in ("AstNodeView<'_>", "Result<ForNode", "Result<IfNode", "Result<BlockNode"):
        if fragment not in ast_node_refinement:
            errors.append(f"isl_ast_node_get_type: missing non-lossy refinement {fragment!r}")
    for prefix, sidecar in (
        ("isl_ast_print_options_set_print_", "AstPrintCallbacks"),
        ("isl_ast_build_set_", "AstBuildCallbacks"),
    ):
        for symbol, decision in DECISIONS.items():
            if (
                symbol.startswith(prefix)
                and decision["status"] == "SUPPORTED"
                and decision["callback_behavior"] != "none"
            ):
                if sidecar not in decision["target_type"] or "stored only" not in decision["callback_behavior"]:
                    errors.append(f"{symbol}: deferred callback must live only in {sidecar}")

    compute_schedule = DECISIONS["isl_schedule_constraints_compute_schedule"]
    if (
        (compute_schedule["component"], compute_schedule["phase"])
        != ("scheduler", "7")
        or "Result<Schedule<S>, ScheduleError>" not in compute_schedule["target_signature"]
    ):
        errors.append("isl_schedule_constraints_compute_schedule: scheduler must remain a phase-7 Result boundary")
    node_refinement = DECISIONS["isl_schedule_node_get_type"]["target_signature"]
    for kind in (
        "band", "context", "domain", "expansion", "extension", "filter",
        "guard", "leaf", "mark", "sequence", "set",
    ):
        if f"as_{kind}" not in node_refinement or f"try_into_{kind}" not in node_refinement:
            errors.append(f"isl_schedule_node_get_type: missing borrowed/owned {kind} refinement")
    for symbol, decision in DECISIONS.items():
        if symbol.startswith("isl_schedule_node_") and decision["status"] == "SUPPORTED":
            if "ScheduleNode" in decision["target_type"] and "S" not in decision["target_type"]:
                errors.append(f"{symbol}: schedule cursor must preserve root-domain descriptor S")

    polynomial_symbols = {
        row["c_symbol"] for row in reviewed_rows if row["c_family"] == "polynomial"
    }
    for symbol in polynomial_symbols:
        decision = DECISIONS[symbol]
        if decision["status"] == "SUPPORTED":
            if (decision["feature"], decision["component"], decision["phase"]) != (
                "polynomial", "polynomial", "6"
            ):
                errors.append(f"{symbol}: supported polynomial API must be feature-gated phase-6 polynomial")
        if (
            "_list_" in symbol
            or symbol.endswith("_to_list")
            or "_get_pw_qpolynomial_list" in symbol
            or "_get_pw_qpolynomial_fold_list" in symbol
        ) and decision["status"] != "EXCLUDED":
            errors.append(f"{symbol}: Vec and iterator APIs must replace generated polynomial lists")
        if symbol.endswith("_print") and decision["status"] != "EXCLUDED":
            errors.append(f"{symbol}: raw FILE polynomial printing must remain excluded")
    for symbol in (
        "isl_pw_qpolynomial_bound",
        "isl_pw_qpolynomial_fold_bound",
        "isl_union_pw_qpolynomial_bound",
        "isl_set_apply_pw_qpolynomial_fold",
        "isl_map_apply_pw_qpolynomial_fold",
        "isl_union_set_apply_union_pw_qpolynomial_fold",
        "isl_union_map_apply_union_pw_qpolynomial_fold",
    ):
        if ", bool)" not in DECISIONS[symbol]["target_signature"]:
            errors.append(f"{symbol}: C tight out-parameter must become a tuple bool")
    for symbol in (
        "isl_union_pw_qpolynomial_dim",
        "isl_union_pw_qpolynomial_fold_dim",
    ):
        if DECISIONS[symbol]["target_item"] != "n_params":
            errors.append(f"{symbol}: heterogeneous union dimensions must be parameter-only")
    for symbol in (
        "isl_union_pw_qpolynomial_extract_pw_qpolynomial",
        "isl_union_pw_qpolynomial_fold_extract_pw_qpolynomial_fold",
    ):
        signature = DECISIONS[symbol]["target_type"] + " " + DECISIONS[symbol]["target_signature"]
        if "<T: TupleSpec>" not in signature or "SetSpace<T>" not in signature or "<T>" not in signature:
            errors.append(f"{symbol}: exact extraction must derive independent T from SetSpace<T>")
    for symbol in (
        "isl_union_pw_qpolynomial_domain_reverse",
        "isl_qpolynomial_domain_reverse",
    ):
        signature = DECISIONS[symbol]["target_type"] + " " + DECISIONS[symbol]["target_signature"]
        if "Pair<D, R>" not in signature or "Pair<R, D>" not in signature:
            errors.append(f"{symbol}: wrapped domain reversal must exchange Pair endpoints")
    for symbol in (
        "isl_union_pw_qpolynomial_zero",
        "isl_union_pw_qpolynomial_intersect_domain",
        "isl_union_pw_qpolynomial_subtract_domain",
        "isl_union_pw_qpolynomial_fold_zero",
        "isl_union_pw_qpolynomial_fold_intersect_domain",
        "isl_union_pw_qpolynomial_fold_subtract_domain",
    ):
        if DECISIONS[symbol]["status"] != "EXCLUDED":
            errors.append(f"{symbol}: documented exact alias must not duplicate target ownership")

    for row in high_rows:
        if row["c_symbol"] in DECISIONS:
            continue
        if row["status"] != "UNCLASSIFIED":
            errors.append(f"{row['c_symbol']}: classified outside review_high_api.py's reviewed families")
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
    parser.add_argument("--write", action="store_true", help="write reviewed API-high decisions")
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
    remaining = EXPECTED_LANE_ROWS - len(DECISIONS)
    verb = "wrote" if args.write else "verified"
    print(
        f"{verb} {len(DECISIONS)} API-high decisions "
        f"(SUPPORTED={counts['SUPPORTED']}, EXCLUDED={counts['EXCLUDED']}, remaining={remaining})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
