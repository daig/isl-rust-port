#!/usr/bin/env python3
"""Expand frozen oracle templates and compare structured semantic results."""

from __future__ import annotations

import argparse
import csv
import json
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any, Callable

ROOT = Path(__file__).resolve().parent
API_PATH = ROOT / "api.tsv"
RUST_API_PATH = ROOT / "rust_api.tsv"
MANIFEST_PATH = ROOT / "oracle_cases.json"

STRATEGY_OPERATIONS = {
    "eval-compare": "differential-matrix-v1",
    "cli": "cli-matrix-v1",
    "hybrid": "hybrid-matrix-v1",
    "rust-property": "rust-property-matrix-v1",
}

GENERATOR_AXES = {
    "ast-structural-cases-v1": (
        "each-node-and-expression-kind",
        "each-operator-arity",
        "annotation-present-absent",
        "callback-success-error-panic",
        "malformed-input",
    ),
    "context-state-cases-v1": (
        "default-and-mutated-options",
        "nested-operation-success-error-unwind",
        "already-cancelled",
        "quota-during-operation",
        "post-scope-restoration",
    ),
    "dependence-semantic-cases-v1": (
        "regular-and-full-must-may",
        "with-without-source",
        "schedule-map-and-tree",
        "empty-nonempty-accesses",
        "killed-source-and-no-source",
    ),
    "exact-value-cases-v1": (
        "zero-one-negative",
        "normalized-rational",
        "large-numerator-denominator",
        "positive-negative-infinity",
        "nan",
        "arithmetic-and-order-boundaries",
    ),
    "formatted-round-trip-cases-v1": (
        "string-target",
        "partial-writer",
        "writer-error",
        "each-explicit-format",
        "default-semantic-round-trip",
    ),
    "generated-code-cases-v1": (
        "each-ast-node-kind",
        "callback-generated-text",
        "line-ending-normalization",
        "trailing-whitespace-normalization",
        "fixture-compilation",
    ),
    "graph-partition-cases-v1": (
        "empty-singleton-disconnected",
        "self-loop-cycle-dag",
        "deterministic-member-order",
        "early-callback-error",
        "infallible-fallible-equivalence",
    ),
    "identity-only-cases-v1": (
        "same-name-same-context",
        "same-name-cross-context",
        "anonymous-and-named",
        "same-token-same-name",
        "same-token-different-name",
        "plain-tokenized-separation",
        "owner-registry-lookup-and-drop",
    ),
    "parse-contract-cases-v1": (
        "each-public-parse-family",
        "whitespace-and-nesting",
        "large-numeric-lexeme",
        "malformed-token-and-delimiter",
        "exact-span-and-category",
        "cross-context-lowering",
    ),
    "polynomial-semantic-cases-v1": (
        "constant-affine-quadratic",
        "parameter-domain-divisions",
        "piecewise-and-union-permutation",
        "min-max-fold",
        "tight-and-inexact-bound",
        "term-and-point-evaluation",
        "empty-domain",
    ),
    "schedule-structural-cases-v1": (
        "each-node-kind-and-field",
        "set-child-permutation-equal",
        "sequence-child-permutation-unequal",
        "band-options-and-coincidence",
        "anchored-unanchored",
        "owned-borrowed-refinement",
    ),
    "schedule-validity-cases-v1": (
        "validity-proximity-coincidence",
        "empty-and-multi-statement-domain",
        "option-specific-constraints",
        "valid-and-unsatisfiable-input",
        "cancellation-and-quota",
    ),
    "standard-contract-cases-v1": (
        "empty-single-multiple-collection",
        "owned-borrowed-consumed",
        "clone-drop-exactly-once",
        "iterator-early-exit",
        "option-result-branches",
        "format-writer-error",
        "positive-negative-compilation",
    ),
    "stream-variant-round-trip-cases-v1": (
        "each-enabled-value-variant",
        "variant-specific-semantic-round-trip",
        "eof",
        "unsupported-object",
        "malformed-input",
        "stream-only-and-combined-features",
    ),
    "type-directed-semantic-cases-v1": (
        "empty-universe-singleton",
        "bounded-unbounded",
        "equal-and-mismatched-spaces",
        "named-parameter-alignment",
        "unordered-union-members",
        "success-empty-error-boundaries",
    ),
    "typed-structural-cases-v1": (
        "set-map-wrapped-unwrapped",
        "zero-one-multiple-dimensions",
        "named-anonymous-tuples",
        "coefficient-and-division-order",
        "exact-fixed-role-dyn",
        "positive-negative-tuple-compilation",
    ),
    "vertex-geometry-cases-v1": (
        "zero-one-multiple-vertices",
        "chamber-incidence-permutation",
        "active-inactive-domains",
        "parameter-boundaries",
        "expression-point-evaluation",
        "parent-lifetime",
    ),
}

COMPARATORS = {
    "ast-structural",
    "context-state",
    "dependence-semantic",
    "exact-value",
    "formatted-round-trip",
    "generated-code",
    "graph-partition",
    "identity-only",
    "parse-contract",
    "polynomial-semantic",
    "schedule-structural",
    "schedule-validity",
    "standard-contract",
    "stream-variant-round-trip",
    "type-directed-semantic",
    "typed-structural",
    "vertex-geometry",
}

def _common_driver_step(invocation: dict[str, Any]) -> dict[str, Any]:
    return {
        "executor": "rust-public-surface",
        "operation": invocation["target"],
        "signature": invocation["signature"],
        "feature_set": invocation["feature_set"],
    }


def _comparison_step(invocation: dict[str, Any]) -> dict[str, Any]:
    return {
        "executor": "semantic-comparator",
        "operation": invocation["semantic_comparator"],
        "expected_contract": invocation["expected_contract"],
    }


def differential_matrix(invocation: dict[str, Any]) -> list[dict[str, Any]]:
    return [
        _common_driver_step(invocation),
        {
            "executor": "external-c-reference",
            "operation": invocation["source_id"],
            "oracle_id": invocation["oracle_id"],
            "transport": "separate-process-files",
        },
        _comparison_step(invocation),
    ]


def cli_matrix(invocation: dict[str, Any]) -> list[dict[str, Any]]:
    return [
        {
            "executor": "rust-cli",
            "operation": invocation["target"],
            "signature": invocation["signature"],
            "fixture_paths": invocation["fixture_paths"],
        },
        {
            "executor": "external-c-cli",
            "operation": invocation["oracle_id"],
            "transport": "separate-process-files",
            "fixture_paths": invocation["fixture_paths"],
        },
        _comparison_step(invocation),
    ]


def hybrid_matrix(invocation: dict[str, Any]) -> list[dict[str, Any]]:
    return [
        _common_driver_step(invocation),
        {
            "executor": "external-c-reference",
            "operation": invocation["source_id"],
            "oracle_id": invocation["oracle_id"],
            "transport": "separate-process-files",
        },
        {
            "executor": "rust-sidecar",
            "operation": "profiles",
            "profiles": invocation["sidecar_profiles"],
        },
        _comparison_step(invocation),
    ]


def rust_property_matrix(invocation: dict[str, Any]) -> list[dict[str, Any]]:
    return [
        _common_driver_step(invocation),
        {
            "executor": "rust-sidecar",
            "operation": "profiles",
            "profiles": invocation["sidecar_profiles"],
        },
        _comparison_step(invocation),
    ]


DRIVER_OPERATIONS: dict[str, Callable[[dict[str, Any]], list[dict[str, Any]]]] = {
    "differential-matrix-v1": differential_matrix,
    "cli-matrix-v1": cli_matrix,
    "hybrid-matrix-v1": hybrid_matrix,
    "rust-property-matrix-v1": rust_property_matrix,
}


def axis_cases(
    invocation: dict[str, Any], axes: tuple[str, ...]
) -> list[dict[str, Any]]:
    return [
        {
            "case_id": f"{invocation['source_id']}::{axis}",
            "axis": axis,
            "bindings": {
                "receiver": {
                    "recipe": "valid-value-for-receiver",
                    "target_signature": invocation["signature"],
                },
                "arguments": {
                    "recipe": "axis-boundary-values",
                    "axis": axis,
                    "target_signature": invocation["signature"],
                },
            },
            "fixture_paths": invocation["fixture_paths"],
            "expected_contract": invocation["expected_contract"],
        }
        for axis in axes
    ]


def axis_builder(
    axes: tuple[str, ...],
) -> Callable[[dict[str, Any]], list[dict[str, Any]]]:
    def build(invocation: dict[str, Any]) -> list[dict[str, Any]]:
        return axis_cases(invocation, axes)

    return build


GENERATOR_OPERATIONS = {
    generator_id: axis_builder(axes)
    for generator_id, axes in GENERATOR_AXES.items()
}


def read_tsv(path: Path, key: str) -> dict[str, dict[str, str]]:
    with path.open(encoding="utf-8", newline="") as source:
        return {row[key]: row for row in csv.DictReader(source, delimiter="\t")}


def exact(left: Any, right: Any) -> bool:
    return left == right


def unordered_equal(
    left: list[Any], right: list[Any], compare: Callable[[Any, Any], bool]
) -> bool:
    if len(left) != len(right):
        return False
    matched = [False] * len(right)
    for left_item in left:
        for index, right_item in enumerate(right):
            if not matched[index] and compare(left_item, right_item):
                matched[index] = True
                break
        else:
            return False
    return True


def structured_equal(left: Any, right: Any) -> bool:
    if isinstance(left, dict) and isinstance(right, dict):
        if set(left) != set(right):
            return False
        for key in left:
            if key == "unordered_members":
                if not isinstance(left[key], list) or not isinstance(right[key], list):
                    return False
                if not unordered_equal(left[key], right[key], structured_equal):
                    return False
            elif not structured_equal(left[key], right[key]):
                return False
        return True
    if isinstance(left, list) and isinstance(right, list):
        return len(left) == len(right) and all(
            structured_equal(a, b) for a, b in zip(left, right)
        )
    return left == right


def schedule_equal(left: Any, right: Any) -> bool:
    if not isinstance(left, dict) or not isinstance(right, dict):
        return False
    if set(left) != {"kind", "fields", "children"}:
        return False
    if set(right) != {"kind", "fields", "children"}:
        return False
    if left.get("kind") != right.get("kind"):
        return False
    if not structured_equal(left.get("fields", {}), right.get("fields", {})):
        return False
    left_children = left.get("children", [])
    right_children = right.get("children", [])
    if not isinstance(left_children, list) or not isinstance(right_children, list):
        return False
    if left["kind"] == "Set":
        return unordered_equal(left_children, right_children, schedule_equal)
    return len(left_children) == len(right_children) and all(
        schedule_equal(a, b) for a, b in zip(left_children, right_children)
    )


def polynomial_equal(left: Any, right: Any) -> bool:
    if isinstance(left, dict) and isinstance(right, dict):
        if set(left) != set(right):
            return False
        for key in left:
            if key in {"pieces", "members"}:
                if not isinstance(left[key], list) or not isinstance(right[key], list):
                    return False
                if not unordered_equal(left[key], right[key], polynomial_equal):
                    return False
            elif not polynomial_equal(left[key], right[key]):
                return False
        return True
    if isinstance(left, list) and isinstance(right, list):
        return len(left) == len(right) and all(
            polynomial_equal(a, b) for a, b in zip(left, right)
        )
    return left == right


def normalized_value(value: Any) -> tuple[str, Any]:
    if isinstance(value, str) and value in {"NaN", "+infinity", "-infinity"}:
        return "special", value
    if not isinstance(value, (int, str, float)):
        raise ValueError("exact value must be a number or normalized numeric string")
    return "finite", Fraction(str(value))


def generated_code_equal(left: Any, right: Any) -> bool:
    if not isinstance(left, str) or not isinstance(right, str):
        return False

    def normalize(text: str) -> str:
        return "\n".join(line.rstrip() for line in text.replace("\r\n", "\n").split("\n"))

    return normalize(left) == normalize(right)


def formatted_equal(left: Any, right: Any) -> bool:
    if not isinstance(left, dict) or not isinstance(right, dict):
        return False
    if "explicit_format" not in left or "explicit_format" not in right:
        return False
    if not isinstance(left["explicit_format"], bool):
        return False
    if left["explicit_format"] != right["explicit_format"]:
        return False
    if left["explicit_format"]:
        return (
            isinstance(left.get("bytes"), str)
            and isinstance(right.get("bytes"), str)
            and left["bytes"] == right["bytes"]
        )
    if "value" not in left or "value" not in right:
        return False
    return structured_equal(left["value"], right["value"])

def ast_result_equal(left: Any, right: Any) -> bool:
    required = {"kind", "operator", "operands", "annotations", "callback_effects"}
    return (
        isinstance(left, dict)
        and isinstance(right, dict)
        and set(left) == required
        and set(right) == required
        and structured_equal(left, right)
    )


def polynomial_result_equal(left: Any, right: Any) -> bool:
    required_by_kind = {
        "polynomial": {"terms"},
        "piecewise": {"pieces"},
        "union": {"members"},
        "fold": {"fold_kind", "members"},
        "term": {"coefficient", "exponents"},
        "bound": {"value", "tight"},
        "evaluation": {"point", "value"},
    }
    if not isinstance(left, dict) or not isinstance(right, dict):
        return False
    kind = left.get("kind")
    if kind != right.get("kind") or kind not in required_by_kind:
        return False
    required = {"kind"} | required_by_kind[kind]
    return required <= set(left) and required <= set(right) and polynomial_equal(
        left, right
    )


def stream_result_equal(left: Any, right: Any) -> bool:
    if not isinstance(left, dict) or not isinstance(right, dict):
        return False
    if set(left) == {"error"} and set(right) == {"error"}:
        left_error = left["error"]
        right_error = right["error"]
        return (
            isinstance(left_error, dict)
            and isinstance(right_error, dict)
            and left_error.get("kind") in {"eof", "unsupported", "malformed"}
            and right_error.get("kind") in {"eof", "unsupported", "malformed"}
            and structured_equal(left_error, right_error)
        )
    variants = {
        "Val",
        "Set",
        "UnionSet",
        "Map",
        "UnionMap",
        "Schedule",
        "PwQPolynomial",
        "UnionPwQPolynomial",
        "PwQPolynomialFold",
        "UnionPwQPolynomialFold",
    }
    return (
        set(left) == {"variant", "value"}
        and set(right) == {"variant", "value"}
        and left["variant"] in variants
        and left["variant"] == right["variant"]
        and structured_equal(left["value"], right["value"])
    )


def compare_profile(profile: str, left: Any, right: Any) -> bool:
    if profile not in COMPARATORS:
        raise ValueError(f"unknown semantic comparator {profile}")
    if profile == "schedule-structural":
        return schedule_equal(left, right)
    if profile == "ast-structural":
        return ast_result_equal(left, right)
    if profile == "polynomial-semantic":
        return polynomial_result_equal(left, right)
    if profile == "exact-value":
        return normalized_value(left) == normalized_value(right)
    if profile == "generated-code":
        return generated_code_equal(left, right)
    if profile == "formatted-round-trip":
        return formatted_equal(left, right)
    if profile == "dependence-semantic":
        if not isinstance(left, dict) or not isinstance(right, dict):
            return False
        required = {
            "must_dependence",
            "may_dependence",
            "full_must_dependence",
            "full_may_dependence",
            "must_no_source",
            "may_no_source",
        }
        return set(left) == required and set(right) == required and all(
            structured_equal(left[field], right[field]) for field in required
        )
    if profile == "stream-variant-round-trip":
        return stream_result_equal(left, right)
    if profile == "vertex-geometry":
        if not isinstance(left, dict) or not isinstance(right, dict):
            return False
        required = {"parameters", "chambers", "vertices", "evaluations"}
        return (
            set(left) == required
            and set(right) == required
            and structured_equal(left["parameters"], right["parameters"])
            and unordered_equal(
                left["chambers"], right["chambers"], structured_equal
            )
            and unordered_equal(
                left["vertices"], right["vertices"], structured_equal
            )
            and unordered_equal(
                left["evaluations"], right["evaluations"], structured_equal
            )
        )
    return structured_equal(left, right)


def self_test() -> int:
    schedule_set_a = {
        "kind": "Set",
        "fields": {},
        "children": [
            {"kind": "Filter", "fields": {"set": "A"}, "children": []},
            {"kind": "Filter", "fields": {"set": "B"}, "children": []},
        ],
    }
    schedule_set_b = {
        **schedule_set_a,
        "children": list(reversed(schedule_set_a["children"])),
    }
    schedule_sequence = {**schedule_set_a, "kind": "Sequence"}
    flow_fields = (
        "must_dependence",
        "may_dependence",
        "full_must_dependence",
        "full_may_dependence",
        "must_no_source",
        "may_no_source",
    )
    examples: dict[str, tuple[Any, Any, Any]] = {
        "ast-structural": (
            {
                "kind": "Node",
                "operator": "For",
                "operands": [{"kind": "Id", "name": "i"}],
                "annotations": {"iterator": "i"},
                "callback_effects": ["before", "after"],
            },
            {
                "kind": "Node",
                "operator": "For",
                "operands": [{"kind": "Id", "name": "i"}],
                "annotations": {"iterator": "i"},
                "callback_effects": ["before", "after"],
            },
            {
                "kind": "Node",
                "operator": "If",
                "operands": [{"kind": "Id", "name": "i"}],
                "annotations": {"iterator": "i"},
                "callback_effects": ["before", "after"],
            },
        ),
        "context-state": ({"quota": 2}, {"quota": 2}, {"quota": 1}),
        "dependence-semantic": (
            {
                field: {"unordered_members": ["A", "B"]}
                for field in flow_fields
            },
            {
                field: {"unordered_members": ["B", "A"]}
                for field in flow_fields
            },
            {
                field: {"unordered_members": ["A"]}
                for field in flow_fields
            },
        ),
        "exact-value": ("1/2", "0.5", "2/3"),
        "formatted-round-trip": (
            {
                "explicit_format": False,
                "bytes": "order-a",
                "value": {"unordered_members": ["A", "B"]},
            },
            {
                "explicit_format": False,
                "bytes": "order-b",
                "value": {"unordered_members": ["B", "A"]},
            },
            {
                "explicit_format": False,
                "bytes": "order-a",
                "value": {"unordered_members": ["A"]},
            },
        ),
        "generated-code": ("x;\r\n", "x;\n", "y;\n"),
        "graph-partition": (
            {"unordered_members": [["a", "b"], ["c"]]},
            {"unordered_members": [["c"], ["a", "b"]]},
            {"unordered_members": [["a"], ["b", "c"]]},
        ),
        "identity-only": (
            {
                "same_context_same_name": True,
                "cross_context_same_name": False,
                "plain_tokenized_equal": False,
            },
            {
                "same_context_same_name": True,
                "cross_context_same_name": False,
                "plain_tokenized_equal": False,
            },
            {
                "same_context_same_name": False,
                "cross_context_same_name": False,
                "plain_tokenized_equal": False,
            },
        ),
        "parse-contract": (
            {"kind": "Set", "span": [0, 3]},
            {"kind": "Set", "span": [0, 3]},
            {"kind": "Map", "span": [0, 3]},
        ),
        "polynomial-semantic": (
            {
                "kind": "union",
                "members": [
                    {"domain": "A", "value": "x"},
                    {"domain": "B", "value": "y"},
                ],
            },
            {
                "kind": "union",
                "members": [
                    {"domain": "B", "value": "y"},
                    {"domain": "A", "value": "x"},
                ],
            },
            {
                "kind": "union",
                "members": [{"domain": "A", "value": "x"}],
            },
        ),
        "schedule-structural": (schedule_set_a, schedule_set_b, schedule_sequence),
        "schedule-validity": (
            {"valid": True, "domain": "A"},
            {"valid": True, "domain": "A"},
            {"valid": False, "domain": "A"},
        ),
        "standard-contract": (
            {"result": "Some"},
            {"result": "Some"},
            {"result": "None"},
        ),
        "stream-variant-round-trip": (
            {"variant": "Set", "value": {"unordered_members": ["A", "B"]}},
            {"variant": "Set", "value": {"unordered_members": ["B", "A"]}},
            {"variant": "Map", "value": {"unordered_members": ["A", "B"]}},
        ),
        "type-directed-semantic": (
            {"unordered_members": ["A", "B"]},
            {"unordered_members": ["B", "A"]},
            {"unordered_members": ["A"]},
        ),
        "typed-structural": (
            {"dims": ["p", "i"]},
            {"dims": ["p", "i"]},
            {"dims": ["i", "p"]},
        ),
        "vertex-geometry": (
            {
                "parameters": "P",
                "chambers": [{"domain": "A"}, {"domain": "B"}],
                "vertices": [{"id": 1}, {"id": 2}],
                "evaluations": [
                    {"point": "p=0", "vertex": 1, "value": "[0]"},
                    {"point": "p=1", "vertex": 2, "value": "[1]"},
                ],
            },
            {
                "parameters": "P",
                "chambers": [{"domain": "B"}, {"domain": "A"}],
                "vertices": [{"id": 2}, {"id": 1}],
                "evaluations": [
                    {"point": "p=1", "vertex": 2, "value": "[1]"},
                    {"point": "p=0", "vertex": 1, "value": "[0]"},
                ],
            },
            {
                "parameters": "Q",
                "chambers": [{"domain": "B"}, {"domain": "A"}],
                "vertices": [{"id": 2}, {"id": 1}],
                "evaluations": [
                    {"point": "p=1", "vertex": 2, "value": "[1]"},
                    {"point": "p=0", "vertex": 1, "value": "[0]"},
                ],
            },
        ),
    }
    failures = []
    sample_invocation = {
        "source_id": "isl_set_is_empty",
        "oracle_id": "core.set.query",
        "target": "Set::is_empty",
        "signature": "pub fn is_empty(&self) -> bool",
        "feature_set": ["default"],
        "semantic_comparator": "type-directed-semantic",
        "expected_contract": "success-and-focused-error-boundaries",
        "fixture_paths": ["port-completion/cases.json"],
        "sidecar_profiles": ["representation-profile-v1"],
    }
    for operation, builder in DRIVER_OPERATIONS.items():
        steps = builder(sample_invocation)
        if not steps or any(
            set(step) < {"executor", "operation"} for step in steps
        ):
            failures.append(f"{operation} did not build executable driver steps")
    for generator_id, builder in GENERATOR_OPERATIONS.items():
        cases = builder(sample_invocation)
        expected_axes = set(GENERATOR_AXES[generator_id])
        if {case.get("axis") for case in cases} != expected_axes:
            failures.append(f"{generator_id} did not emit its frozen axis matrix")
        if any(not case.get("bindings") for case in cases):
            failures.append(f"{generator_id} emitted an unbound case")
    for profile in sorted(COMPARATORS):
        left, equal, different = examples[profile]
        if not compare_profile(profile, left, equal):
            failures.append(f"{profile} rejected semantic equality")
        if compare_profile(profile, left, different):
            failures.append(f"{profile} accepted a semantic difference")
    for profile in (
        "ast-structural",
        "dependence-semantic",
        "formatted-round-trip",
        "polynomial-semantic",
        "schedule-structural",
        "stream-variant-round-trip",
        "vertex-geometry",
    ):
        if compare_profile(profile, {}, {}):
            failures.append(f"{profile} accepted an incomplete result schema")
    if schedule_equal(schedule_sequence, {**schedule_sequence, "children": list(reversed(schedule_sequence["children"]))}):
        failures.append("schedule Sequence child order was ignored")
    flow_left = examples["dependence-semantic"][0]
    for field in flow_left:
        changed = {key: value for key, value in flow_left.items()}
        changed[field] = {"unordered_members": ["A"]}
        if compare_profile("dependence-semantic", flow_left, changed):
            failures.append(f"dependence comparator ignored {field}")
    implicit_left = {
        "explicit_format": False,
        "bytes": "printer-order-A",
        "value": {"unordered_members": ["A", "B"]},
    }
    implicit_right = {
        "explicit_format": False,
        "bytes": "printer-order-B",
        "value": {"unordered_members": ["B", "A"]},
    }
    if not formatted_equal(implicit_left, implicit_right):
        failures.append("implicit format compared bytes instead of semantics")
    polynomial_left = examples["polynomial-semantic"][0]
    polynomial_changed = {
        "kind": "union",
        "members": [
            {"domain": "B", "value": "z"},
            {"domain": "A", "value": "x"},
        ],
    }
    if polynomial_equal(polynomial_left, polynomial_changed):
        failures.append("polynomial comparator ignored a changed member value")
    vertex_left = examples["vertex-geometry"][0]
    vertex_changed = {
        **vertex_left,
        "chambers": [{"domain": "A"}, {"domain": "C"}],
    }
    if compare_profile("vertex-geometry", vertex_left, vertex_changed):
        failures.append("vertex comparator ignored chamber incidence")
    vertex_evaluation_changed = {
        **vertex_left,
        "evaluations": [
            {"point": "p=0", "vertex": 1, "value": "[9]"},
            {"point": "p=1", "vertex": 2, "value": "[1]"},
        ],
    }
    if compare_profile(
        "vertex-geometry", vertex_left, vertex_evaluation_changed
    ):
        failures.append("vertex comparator ignored expression evaluation")
    if failures:
        for failure in failures:
            print(failure, file=sys.stderr)
        return 1
    print(
        f"oracle generator self-test passed ({len(GENERATOR_AXES)} generators, "
        f"{len(STRATEGY_OPERATIONS)} strategy operations, {len(COMPARATORS)} comparators)"
    )
    return 0


def expand_case(
    document: dict[str, Any],
    case_id: str,
    api_rows: dict[str, dict[str, str]] | None = None,
    rust_rows: dict[str, dict[str, str]] | None = None,
) -> dict[str, Any]:
    template = next(
        (item for item in document["templates"] if item.get("case_id") == case_id),
        None,
    )
    if template is None:
        raise ValueError(f"unknown oracle case {case_id}")
    generator_id = template["generator_id"]
    operation = template["driver_operation"]
    if generator_id not in GENERATOR_AXES:
        raise ValueError(f"unknown generator {generator_id}")
    if operation not in DRIVER_OPERATIONS:
        raise ValueError(f"unknown driver operation {operation}")
    api = api_rows if api_rows is not None else read_tsv(API_PATH, "candidate_id")
    rust = rust_rows if rust_rows is not None else read_tsv(RUST_API_PATH, "rust_item_id")
    expanded = []
    for source_kind, identifiers, rows in (
        ("c-api", template["covered_api_ids"], api),
        ("rust-api", template["covered_rust_ids"], rust),
    ):
        for identifier in identifiers:
            row = rows[identifier]
            invocation = {
                "source_kind": source_kind,
                "source_id": identifier,
                "oracle_id": template["oracle_id"],
                "target": row.get("target_item") or row.get("item_name"),
                "signature": row.get("target_signature") or row.get("signature"),
                "driver_operation": operation,
                "transport_strategy": template["transport_strategy"],
                "semantic_comparator": template["semantic_comparator"],
                "generator_axes": list(GENERATOR_AXES[generator_id]),
                "fixture_paths": template["fixture_paths"],
                "expected_contract": template["expected_contract"],
                "feature_set": template["feature_set"],
                "sidecar_profiles": template["profiles"],
            }
            invocation["driver_steps"] = DRIVER_OPERATIONS[operation](invocation)
            invocation["generated_cases"] = GENERATOR_OPERATIONS[generator_id](invocation)
            expanded.append(invocation)
    return {"case_id": case_id, "invocations": expanded}


def emit_case(path: Path, case_id: str) -> int:
    document = load_manifest(path)
    print(json.dumps(expand_case(document, case_id), indent=2, sort_keys=True))
    return 0


def load_manifest(path: Path) -> dict[str, Any]:
    document = json.loads(path.read_text(encoding="utf-8"))
    if document.get("schema_version") != 1 or not isinstance(document.get("templates"), list):
        raise ValueError(f"unsupported oracle manifest {path}")
    return document




def list_capabilities() -> int:
    print(
        json.dumps(
            {
                "schema_version": 1,
                "comparators": sorted(COMPARATORS),
                "generators": sorted(GENERATOR_AXES),
                "operations": sorted(DRIVER_OPERATIONS),
            },
            sort_keys=True,
        )
    )
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    subparsers = parser.add_subparsers(dest="command", required=True)
    subparsers.add_parser("list")
    subparsers.add_parser("self-test")
    emit = subparsers.add_parser("emit")
    emit.add_argument("case_id")
    emit.add_argument("--manifest", type=Path, default=MANIFEST_PATH)
    compare = subparsers.add_parser("compare")
    compare.add_argument("profile")
    compare.add_argument("left", type=Path)
    compare.add_argument("right", type=Path)
    arguments = parser.parse_args()
    try:
        if arguments.command == "list":
            return list_capabilities()
        if arguments.command == "self-test":
            return self_test()
        if arguments.command == "emit":
            return emit_case(arguments.manifest, arguments.case_id)
        left = json.loads(arguments.left.read_text(encoding="utf-8"))
        right = json.loads(arguments.right.read_text(encoding="utf-8"))
        return 0 if compare_profile(arguments.profile, left, right) else 1
    except (KeyError, OSError, ValueError, json.JSONDecodeError) as error:
        print(error, file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
