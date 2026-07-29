#!/usr/bin/env python3
"""Review and write the frozen G10 final Rust module ownership graph."""

from __future__ import annotations

import argparse
import copy
import csv
import json
import sys
from pathlib import Path
from typing import Any, Callable

ROOT = Path(__file__).resolve().parents[1]
LEDGER = ROOT / "rust-port-ledgers" / "modules.json"
SCHEMA = ROOT / "rust-port-ledgers" / "schema.json"
PHASES = ROOT / "rust-port-migration-phases.json"
API = ROOT / "rust-port-ledgers" / "api.tsv"

PHASE_DOCUMENT = json.loads(PHASES.read_text(encoding="utf-8"))
COMPONENTS = {item["id"]: item for item in PHASE_DOCUMENT["components"]}
COMPONENT_ORDER = [item["id"] for item in PHASE_DOCUMENT["components"]]


def dependency_closure(component: str) -> list[str]:
    found: set[str] = set()

    def visit(current: str) -> None:
        for dependency in COMPONENTS[current]["depends_on"]:
            if dependency in found:
                continue
            found.add(dependency)
            visit(dependency)

    visit(component)
    return [item for item in COMPONENT_ORDER if item in found]


def module(
    name: str,
    path: str,
    component: str,
    kind: str,
    purpose: str,
    *,
    exports: tuple[Any, ...] = (),
    feature: str = "default",
) -> dict[str, Any]:
    return {
        "module": name,
        "path": path,
        "component": component,
        "phase": COMPONENTS[component]["phase"],
        "kind": kind,
        "allowed_dependencies": dependency_closure(component),
        "public_exports": list(exports),
        "feature": feature,
        "status": "FROZEN",
        "rationale": purpose,
    }


MODULES = [
    module(
        "crate", "src/lib.rs", "cli-validation", "crate-facade",
        "Final documented crate facade and non-conflicting core-handle root re-exports; colliding AST/schedule refinements remain module-qualified and the facade contains no semantic implementation.",
    ),
    module(
        "private", "src/private.rs", "cli-validation", "private-facade",
        "Final private namespace assembler; child declarations are added only when their owning component is real.",
    ),
    module(
        "error", "src/error.rs", "syntax-format-core", "public-structural",
        "Shared structured source-span, parse, and unsupported-operation errors used by family lowering.",
        exports=("SourceSpan", "ParseError", "UnsupportedError"),
    ),
    module(
        "ctx", "src/ctx.rs", "runtime-scalars", "public-structural",
        "Context identity, operation nesting, checkpoints, and final context-owned state.",
        exports=("Context",),
    ),
    module(
        "ctx::cancel", "src/ctx/cancel.rs", "runtime-scalars", "public-structural",
        "Atomic cancellation token and invariant lexical cancellation scopes; work budgeting lands with Phase 4.",
        exports=("CancelToken", "CancelScope", "Cancelled"),
    ),
    module(
        "ctx::options", "src/ctx/options.rs", "runtime-scalars", "public-structural",
        "Final typed option slots; later components add accessors without moving storage.",
    ),
    module(
        "id", "src/id.rs", "runtime-scalars", "public-structural",
        "Interned identity-only identifiers, opaque tokens, and context-aware identifier/name conversion.",
        exports=("Id", "IdToken", "IdArg", "IntoIdArg", "IntoName"),
    ),
    module(
        "val", "src/val.rs", "runtime-scalars", "public-structural",
        "Exact rational, infinity, and NaN value handle plus sealed scalar conversion.",
        exports=("Val", "IntoVal"),
    ),
    module(
        "tuple", "src/tuple.rs", "space-coefficients", "public-structural",
        "Final sealed tuple proof vocabulary and checked schema matching.",
        exports=("Dyn", "Role", "Fixed", "Exact", "Pair", "Anonymous", "TupleSpec", "TupleSchema"),
    ),
    module(
        "space", "src/space.rs", "space-coefficients", "public-structural",
        "Dynamic and checked spaces, tuple metadata, and object-specific dimension selectors.",
        exports=(
            "Space", "SetSpace", "MapSpace", "SetDim", "MapDim", "SpaceDim", "SpaceTuple",
            "AffCoeffDim", "BasicSetDim", "BasicMapDim", "ConstraintDim", "LocalSpaceDim",
        ),
    ),
    module(
        "space::reorder", "src/space/reorder.rs", "space-coefficients", "private-structural",
        "Validated parameter alignment and coefficient reordering plans shared by later storage.",
    ),
    module(
        "space::local", "src/space/local.rs", "space-coefficients", "public-structural",
        "Final LocalSpace and ordered local-division environment.",
        exports=("LocalSpace",),
    ),
    module(
        "low_level", "src/low_level.rs", "polynomial", "public-facade",
        "Cross-phase low-level namespace facade; completed in phase 6 after the default vertices child.",
    ),
    module(
        "low_level::vec", "src/low_level/vec.rs", "space-coefficients", "public-structural",
        "Initialized exact integer vector storage and intrinsic operations.",
        exports=("IntVec",),
    ),
    module(
        "low_level::mat", "src/low_level/mat.rs", "space-coefficients", "public-structural",
        "Initialized exact integer matrices, validated external block orders, and focused matrix errors.",
        exports=("IntMat", "MatrixError", "SetMatrixOrder", "MapMatrixOrder"),
    ),
    module(
        "low_level::constraint", "src/low_level/constraint.rs", "core-representations", "public-structural",
        "Dynamic LocalSpace-backed equality and inequality constraints.",
        exports=("Constraint",),
    ),
    module(
        "low_level::vertices", "src/low_level/vertices.rs", "polynomial", "public-structural",
        "Parametric vertex/chamber handles and parent-backed iteration.",
        exports=("Vertices", "Vertex", "Cell"), feature="default",
    ),
    module(
        "aff", "src/aff.rs", "presburger-completion", "public-facade",
        "Final affine namespace facade over permanent structural, composite, normalization, and algorithm children.",
    ),
    module(
        "aff::value_tuple", "src/aff/value_tuple.rs", "space-coefficients", "public-structural",
        "Tuple-valued constants and identifiers anchored by checked result spaces.",
        exports=("MultiVal", "MultiId"),
    ),
    module(
        "aff::model", "src/aff/model.rs", "core-representations", "public-structural",
        "Final scalar and tuple affine payloads, construction, inspection, parse, and default format.",
        exports=("Aff", "MultiAff"),
    ),
    module(
        "aff::structural", "src/aff/structural.rs", "core-representations", "public-structural",
        "Solver-free affine transformations and exact tuple equations on the final payload.",
    ),
    module(
        "aff::composite", "src/aff/composite.rs", "composite-lattice", "public-structural",
        "Concrete multi/piecewise/union affine families with no public generic expression lattice.",
        exports=(
            "PwAff", "PwMultiAff", "MultiPwAff", "UnionPwAff", "UnionPwMultiAff",
            "MultiUnionPwAff",
        ),
    ),
    module(
        "aff::normalize", "src/aff/normalize.rs", "feasibility-normalization", "public-algorithm",
        "Affine-facing methods backed by the atomic feasibility and normalization kernel.",
    ),
    module(
        "aff::algorithms", "src/aff/algorithms.rs", "presburger-completion", "public-algorithm",
        "Completed solver-backed affine, piecewise, union, and cross-type operations.",
    ),
    module(
        "set", "src/set.rs", "presburger-completion", "public-facade",
        "Final set namespace facade with structural and algorithm impls permanently separated.",
    ),
    module(
        "set::model", "src/set/model.rs", "core-representations", "public-structural",
        "Final basic/general set payload wrappers, flags, caches, parse, and default format.",
        exports=("BasicSet", "Set", "FixedBox", "StrideInfo"),
    ),
    module(
        "set::point", "src/set/point.rs", "core-representations", "public-structural",
        "Exact shared-denominator points over checked set spaces.",
        exports=("Point",),
    ),
    module(
        "set::structural", "src/set/structural.rs", "core-representations", "public-structural",
        "Solver-free set construction, dimensions, constraints, views, and tuple transforms.",
    ),
    module(
        "set::normalize", "src/set/normalize.rs", "feasibility-normalization", "public-algorithm",
        "Set feasibility, sampling, hull, coalescing, and normalization kernel entry points.",
    ),
    module(
        "set::algorithms", "src/set/algorithms.rs", "presburger-completion", "public-algorithm",
        "PIP/ILP, extrema, scans, closure support, fixed-box/stride, and remaining exact set methods.",
    ),
    module(
        "map", "src/map.rs", "presburger-completion", "public-facade",
        "Final map namespace facade with structural and solver-backed impls in stable children.",
    ),
    module(
        "map::model", "src/map/model.rs", "core-representations", "public-structural",
        "Final basic/general relation wrappers, state flags, hull caches, parse, and default format.",
        exports=("BasicMap", "Map"),
    ),
    module(
        "map::structural", "src/map/structural.rs", "core-representations", "public-structural",
        "Solver-free relation construction, constraints, wrapping, views, and tuple transforms.",
    ),
    module(
        "map::normalize", "src/map/normalize.rs", "feasibility-normalization", "public-algorithm",
        "Map feasibility, exact simplification, hull, coalescing, and subtraction entry points.",
    ),
    module(
        "map::algorithms", "src/map/algorithms.rs", "presburger-completion", "public-algorithm",
        "PIP, lexicographic optimization, closure/power, predicates, and remaining exact relation methods.",
    ),
    module(
        "union_map", "src/union_map.rs", "presburger-completion", "public-facade",
        "Final heterogeneous union namespace facade over structural and algorithm children.",
    ),
    module(
        "union_map::model", "src/union_map/model.rs", "composite-lattice", "public-structural",
        "Final semantic COW UnionSet and UnionMap tables with parameter witnesses.",
        exports=("UnionSet", "UnionMap"),
    ),
    module(
        "union_map::structural", "src/union_map/structural.rs", "composite-lattice", "public-structural",
        "Structural union insertion, extraction, iteration, conversion, parse, and default format.",
    ),
    module(
        "union_map::normalize", "src/union_map/normalize.rs", "feasibility-normalization", "public-algorithm",
        "Union operations whose members require the atomic normalization kernel.",
    ),
    module(
        "union_map::algorithms", "src/union_map/algorithms.rs", "presburger-completion", "public-algorithm",
        "Completed solver-backed heterogeneous union operations and analyses.",
    ),
    module(
        "polynomial", "src/polynomial.rs", "polynomial", "public-facade",
        "Optional polynomial namespace facade; all children use the final concrete type lattice.",
        feature="polynomial",
    ),
    module(
        "polynomial::poly", "src/polynomial/poly.rs", "polynomial", "private-structural",
        "Recursive coefficient-vector PolyNode storage and intrinsic arithmetic.",
        feature="polynomial",
    ),
    module(
        "polynomial::qpolynomial", "src/polynomial/qpolynomial.rs", "polynomial", "public-structural",
        "QPolynomial and Term storage, local divisions, exact transformations, and typed selectors.",
        exports=("QPolynomial", "Term", "QPolynomialDim", "PolynomialApproximation"),
        feature="polynomial",
    ),
    module(
        "polynomial::piecewise", "src/polynomial/piecewise.rs", "polynomial", "public-structural",
        "Concrete pairwise-disjoint PwQPolynomial storage and operations.",
        exports=("PwQPolynomial",), feature="polynomial",
    ),
    module(
        "polynomial::fold", "src/polynomial/fold.rs", "polynomial", "public-structural",
        "Min/Max QPolynomialFold and PwQPolynomialFold families.",
        exports=("FoldKind", "QPolynomialFold", "PwQPolynomialFold"), feature="polynomial",
    ),
    module(
        "polynomial::union", "src/polynomial/union.rs", "polynomial", "public-structural",
        "Parameter-witnessed heterogeneous polynomial and fold unions.",
        exports=("UnionPwQPolynomial", "UnionPwQPolynomialFold"), feature="polynomial",
    ),
    module(
        "polynomial::algorithms", "src/polynomial/algorithms.rs", "polynomial", "public-algorithm",
        "Bernstein, bound, range, and vertex algorithms over final polynomial/core storage.",
        feature="polynomial",
    ),
    module(
        "ast", "src/ast.rs", "printer-stream", "public-facade",
        "Final AST namespace facade spanning model, codegen, and print-sidecar children without owning behavior.",
    ),
    module(
        "ast::kind", "src/ast/kind.rs", "ast-model", "public-structural",
        "Shared AST operation/loop tags, traversal control, and non-lossy kind-downcast error.",
        exports=("AstOp", "AstLoopType", "Descend", "KindDowncastError"),
    ),
    module(
        "ast::expr", "src/ast/expr.rs", "ast-model", "public-structural",
        "AstExpr payload and exhaustive borrowed/owned Op/Id/Int refinements.",
        exports=(
            "AstExpr", "AstExprKind", "AstExprView", "AstExprOwned", "OpExprRef", "IdExprRef",
            "IntExprRef", "OpExpr", "IdExpr", "IntExpr",
        ),
    ),
    module(
        "ast::node", "src/ast/node.rs", "ast-model", "public-structural",
        "AstNode payload and exhaustive borrowed/owned For/If/Block/Mark/User refinements.",
        exports=(
            "AstNode", "AstNodeKind", "AstNodeView", "AstNodeOwned", "ForNodeRef", "IfNodeRef",
            "BlockNodeRef", "MarkNodeRef", "UserNodeRef", "ForNode", "IfNode", "BlockNode",
            "MarkNode", "UserNode",
        ),
    ),
    module(
        "ast::build", "src/ast/build.rs", "ast-codegen", "public-algorithm",
        "Callback-free AstBuild semantic state and schedule-to-AST generation terminals.",
        exports=("AstBuild", "CallbackError", "SeparationBounds"),
    ),
    module(
        "ast::build_callbacks", "src/ast/build_callbacks.rs", "ast-codegen", "public-algorithm",
        "Six explicit lifetime-bearing typed AST generation callback hooks.",
        exports=("AstBuildCallbacks",),
    ),
    module(
        "ast::print", "src/ast/print.rs", "printer-stream", "public-algorithm",
        "Callback-free AstPrintOptions and lifetime-bearing For/User print override sidecar.",
        exports=("AstPrintOptions", "AstPrintCallbacks"),
    ),
    module(
        "schedule", "src/schedule.rs", "scheduler", "public-facade",
        "Final schedule namespace facade over model/tree/cursor and compute children.",
    ),
    module(
        "schedule::model", "src/schedule/model.rs", "schedule-model", "public-structural",
        "Complete Schedule root/synthetic-leaf handle and structural traversal.",
        exports=("Schedule",),
    ),
    module(
        "schedule::tree", "src/schedule/tree.rs", "schedule-model", "private-structural",
        "Persistent 11-kind tree, implicit leaves, child shapes, and anchoredness propagation.",
    ),
    module(
        "schedule::band", "src/schedule/band.rs", "schedule-model", "private-structural",
        "Band partial schedule, member metadata, loop types, options, and tiling transforms.",
    ),
    module(
        "schedule::node", "src/schedule/node.rs", "schedule-model", "public-structural",
        "Occurrence-preserving cursor and exhaustive borrowed/owned 11-kind refinements.",
        exports=(
            "ScheduleNode", "ScheduleNodeKind", "ScheduleNodeView", "ScheduleNodeOwned",
            "BandNodeRef", "ContextNodeRef", "DomainNodeRef", "ExpansionNodeRef", "ExtensionNodeRef",
            "FilterNodeRef", "LeafNodeRef", "GuardNodeRef", "MarkNodeRef", "SequenceNodeRef",
            "SetNodeRef", "BandNode", "ContextNode", "DomainNode", "ExpansionNode", "ExtensionNode",
            "FilterNode", "LeafNode", "GuardNode", "MarkNode", "SequenceNode", "SetNode",
        ),
    ),
    module(
        "schedule::constraints", "src/schedule/constraints.rs", "schedule-model", "public-structural",
        "Typed schedule domain/context and all five scheduler edge classes.",
        exports=("ScheduleConstraints",),
    ),
    module(
        "schedule::compute", "src/schedule/compute.rs", "scheduler", "public-algorithm",
        "Affine scheduling terminal and focused unable-to-carry-dependences error.",
        exports=("ScheduleError",),
    ),
    module(
        "flow", "src/flow.rs", "flow", "public-structural",
        "Modern typed UnionAccessInfo/UnionFlow builder and immutable result handles.",
        exports=("UnionAccessInfo", "UnionFlow"),
    ),
    module(
        "flow::analysis", "src/flow/analysis.rs", "flow", "public-algorithm",
        "Dependence computation and full/projected result construction without legacy callbacks.",
    ),
    module(
        "printer", "src/printer.rs", "printer-stream", "public-structural",
        "Generic io::Write printer, owned string target, formats, YAML style, and composed errors.",
        exports=("Printer", "StringTarget", "Format", "YamlStyle", "PrintError"),
    ),
    module(
        "printer::state", "src/printer/state.rs", "printer-stream", "private-structural",
        "Formatter indentation, YAML stack, AST operation names, and target state transitions.",
    ),
    module(
        "printer::core", "src/printer/core.rs", "printer-stream", "public-algorithm",
        "Generic Printer format adapters for completed space, affine, set, map, and union families.",
    ),
    module(
        "printer::polynomial", "src/printer/polynomial.rs", "printer-stream", "public-algorithm",
        "Feature-gated generic Printer adapters for the concrete polynomial and fold families.",
        feature="polynomial",
    ),
    module(
        "printer::ast", "src/printer/ast.rs", "printer-stream", "public-algorithm",
        "AST multi-format/C emission and explicit print-sidecar dispatch.",
    ),
    module(
        "printer::schedule", "src/printer/schedule.rs", "printer-stream", "public-algorithm",
        "Schedule tree/YAML printing and parsing composition over the final schedule model.",
    ),
    module(
        "stream", "src/stream.rs", "printer-stream", "public-structural",
        "Feature-aware successful-only dynamic Value parser over family parse owners.",
        exports=("Value",), feature="stream",
    ),
    module(
        "private::int", "src/private/int.rs", "substrate", "private-structural",
        "Sole Rug-backed exact Integer adapter and low-level arithmetic vocabulary.",
    ),
    module(
        "private::shared", "src/private/shared.rs", "substrate", "private-structural",
        "Sole Rc-based CowHandle and explicit clone_for_write policy seam.",
    ),
    module(
        "private::graph", "src/private/graph.rs", "substrate", "private-algorithm",
        "Generic statically dispatched SCC and deterministic graph helpers.",
    ),
    module(
        "private::sort", "src/private/sort.rs", "substrate", "private-algorithm",
        "Generic deterministic sorting helpers with immediate typed callbacks.",
    ),
    module(
        "private::syntax", "src/private/syntax.rs", "syntax-format-core", "private-structural",
        "Reusable token/parser state and family-lowering contract; no global future-family semantic enum.",
    ),
    module(
        "private::syntax::lexer", "src/private/syntax/lexer.rs", "syntax-format-core", "private-structural",
        "Context-free lexical mechanics, numeric lexemes, comments, and source spans.",
    ),
    module(
        "private::syntax::parser", "src/private/syntax/parser.rs", "syntax-format-core", "private-structural",
        "Reusable delimiter/lookahead/error machinery consumed by family-specific lowering.",
    ),
    module(
        "private::format", "src/private/format.rs", "syntax-format-core", "private-structural",
        "Default ISL fmt::Write sink contract kept separate from the late Printer.",
    ),
    module(
        "private::typed_handle", "src/private/typed_handle.rs", "space-coefficients", "private-structural",
        "Checked-space plus descriptor-erased payload transaction used by concrete typed handles.",
    ),
    module(
        "private::coeff", "src/private/coeff.rs", "space-coefficients", "private-structural",
        "Single row-major DenseMatrix and canonical CoefficientLayout representation.",
    ),
    module(
        "private::relation", "src/private/relation.rs", "core-representations", "private-structural",
        "Shared basic/general relation payloads, flags, samples, hull caches, and write transitions.",
    ),
    module(
        "private::composite", "src/private/composite.rs", "core-representations", "private-structural",
        "Private namespace for phase-2 multi storage and phase-3 piecewise and union extensions.",
    ),
    module(
        "private::composite::multi", "src/private/composite/multi.rs", "core-representations", "private-structural",
        "Phase-2 component vectors and explicit zero-result domain variants shared with later composite families.",
    ),
    module(
        "private::composite::piecewise", "src/private/composite/piecewise.rs", "composite-lattice", "private-structural",
        "Pairwise-disjoint piece storage and family-specific default elision.",
    ),
    module(
        "private::composite::union", "src/private/composite/union.rs", "composite-lattice", "private-structural",
        "Parameter-ignoring TupleKey and one/two-level semantic union tables.",
    ),
    module(
        "private::tableau", "src/private/tableau.rs", "feasibility-normalization", "private-algorithm",
        "Production tableau state, pivots, feasibility, and final relation-storage seam.",
    ),
    module(
        "private::tableau::lp", "src/private/tableau/lp.rs", "feasibility-normalization", "private-algorithm",
        "Exact rational LP and basis reduction over the production tableau.",
    ),
    module(
        "private::normalize", "src/private/normalize.rs", "feasibility-normalization", "private-algorithm",
        "Atomic normalization-kernel namespace with no alternate relation representation.",
    ),
    module(
        "private::normalize::equalities", "src/private/normalize/equalities.rs", "feasibility-normalization", "private-algorithm",
        "Equality detection, simplification, and finalization state transitions.",
    ),
    module(
        "private::normalize::hull", "src/private/normalize/hull.rs", "feasibility-normalization", "private-algorithm",
        "Affine/convex/simple hull, coalescing, and subtraction kernel work.",
    ),
    module(
        "private::normalize::sample", "src/private/normalize/sample.rs", "feasibility-normalization", "private-algorithm",
        "Exact sampling, lattice transforms, factorization, and morphisms.",
    ),
    module(
        "private::presburger", "src/private/presburger.rs", "presburger-completion", "private-algorithm",
        "Private namespace for phase-5 exact completion algorithms over final core storage.",
    ),
    module(
        "private::presburger::pip", "src/private/presburger/pip.rs", "presburger-completion", "private-algorithm",
        "Atomic map/PIP SCC and lexicographic optimization.",
    ),
    module(
        "private::presburger::ilp", "src/private/presburger/ilp.rs", "presburger-completion", "private-algorithm",
        "Exact integer optimization and value extrema.",
    ),
    module(
        "private::presburger::scan", "src/private/presburger/scan.rs", "presburger-completion", "private-algorithm",
        "CancelScope-bound lazy point and solution enumeration.",
    ),
    module(
        "private::presburger::closure", "src/private/presburger/closure.rs", "presburger-completion", "private-algorithm",
        "Atomic transitive-closure/power SCC with exactness reporting.",
    ),
    module(
        "private::presburger::farkas", "src/private/presburger/farkas.rs", "presburger-completion", "private-algorithm",
        "Farkas, fixed-box, stride, and related exact analysis primitives.",
    ),
    module(
        "private::scheduler", "src/private/scheduler.rs", "scheduler", "private-algorithm",
        "Affine scheduler engine and scheduling-state namespace.",
    ),
    module(
        "private::scheduler::scc", "src/private/scheduler/scc.rs", "scheduler", "private-algorithm",
        "Scheduler-specific SCC ordering over the generic substrate graph helper.",
    ),
    module(
        "private::scheduler::clustering", "src/private/scheduler/clustering.rs", "scheduler", "private-algorithm",
        "Scheduling-band clustering and proximity scoring.",
    ),
    module(
        "private::ast_codegen", "src/private/ast_codegen.rs", "ast-codegen", "private-algorithm",
        "AST generation working state and schedule traversal driver.",
    ),
    module(
        "private::ast_codegen::expr", "src/private/ast_codegen/expr.rs", "ast-codegen", "private-algorithm",
        "Affine/set/access expression lowering into final AstExpr nodes.",
    ),
    module(
        "private::ast_codegen::graft", "src/private/ast_codegen/graft.rs", "ast-codegen", "private-algorithm",
        "Production AST graft representation and combination algorithms.",
    ),
    module(
        "private::ast_codegen::generate", "src/private/ast_codegen/generate.rs", "ast-codegen", "private-algorithm",
        "Loop/guard/isolation generation with explicit callback sidecar invocation.",
    ),
    module(
        "bin::pip", "src/bin/pip.rs", "cli-validation", "binary",
        "Rust pip tool using only the completed public API.",
    ),
    module(
        "bin::closure", "src/bin/closure.rs", "cli-validation", "binary",
        "Rust closure tool using only the completed public API.",
    ),
    module(
        "bin::bound", "src/bin/bound.rs", "cli-validation", "binary",
        "Rust polynomial bound tool using only the completed public API.",
        feature="polynomial",
    ),
    module(
        "bin::flow", "src/bin/flow.rs", "cli-validation", "binary",
        "Rust dependence-flow tool using only the completed public API.",
    ),
    module(
        "bin::schedule", "src/bin/schedule.rs", "cli-validation", "binary",
        "Rust affine scheduler tool using only the completed public API.",
    ),
    module(
        "bin::codegen", "src/bin/codegen.rs", "cli-validation", "binary",
        "Rust schedule-to-AST code generation tool using only the completed public API.",
    ),
    module(
        "bin::cat", "src/bin/cat.rs", "cli-validation", "binary",
        "Rust dynamic parser/printer tool using feature-gated stream::Value.",
        feature="stream",
    ),
    module(
        "tests::support", "tests/support.rs", "cli-validation", "test",
        "Test-only support namespace; never linked into the production library.",
        feature="test-only",
    ),
    module(
        "tests::support::c_oracle", "tests/support/c_oracle.rs", "cli-validation", "test",
        "External-process C executable adapter with textual context transfer and no FFI linkage.",
        feature="test-only",
    ),
    module(
        "tests::support::semantic", "tests/support/semantic.rs", "cli-validation", "test",
        "Semantic comparators for relations, unordered unions, errors, and feature-aware values.",
        feature="test-only",
    ),
    module(
        "tests::differential", "tests/differential.rs", "cli-validation", "test",
        "C-differential corpus and property tests organized by oracle family.",
        feature="test-only",
    ),
    module(
        "tests::compile", "tests/compile.rs", "cli-validation", "test",
        "Positive/negative tuple equations, auto-traits, callback lifetimes, and feature compilation checks.",
        feature="test-only",
    ),
    module(
        "tests::full", "tests/full.rs", "cli-validation", "test",
        "End-to-end CLI, reference corpus, link-closure, prohibited-stub, and feature-matrix validation.",
        feature="test-only",
    ),
    module(
        "space::local_relation", "src/space/local_relation.rs", "core-representations", "public-structural",
        "Final cross-representation LocalSpace methods returning Aff and BasicMap; the phase-1 LocalSpace storage remains unchanged and no later relocation is required.",
    ),
]

ADDITIONAL_EXPORTS = {
    "error": ("Parse", "ParseErrorKind"),
    "ctx::cancel": ("CancelKind", "ScopeError"),
    "ctx::options": ("ScheduleAlgorithm", "BoundAlgorithm", "InactiveOptionError"),
    "tuple": ("TupleMismatch",),
    "set::algorithms": ("PointIter",),
    "printer::core": ("Printable",),
    "private::graph": ("sccs_by", "try_sccs_by"),
}
EXPORT_FEATURE_OVERRIDES = {
    ("ctx::options", "BoundAlgorithm"): "polynomial",
}
EXPORT_KIND_OVERRIDES = {
    ("private::graph", "sccs_by"): "function",
    ("private::graph", "try_sccs_by"): "function",
}
TRAIT_EXPORTS = {
    "Parse", "IntoIdArg", "IntoName", "IntoVal", "TupleSpec", "TupleSchema", "Printable",
}
for module_entry in MODULES:
    module_entry["public_exports"].extend(ADDITIONAL_EXPORTS.get(module_entry["module"], ()))
    module_entry["public_exports"] = [
        {
            "name": export,
            "kind": EXPORT_KIND_OVERRIDES.get(
                (module_entry["module"], export),
                "trait" if export in TRAIT_EXPORTS else "type",
            ),
            "feature": EXPORT_FEATURE_OVERRIDES.get(
                (module_entry["module"], export),
                module_entry["feature"],
            ),
        }
        for export in module_entry["public_exports"]
    ]


EXPECTED_MODULES = [item["module"] for item in MODULES]
KINDS = {
    "crate-facade", "public-facade", "private-facade", "public-structural",
    "private-structural", "public-algorithm", "private-algorithm", "binary", "test",
}
FEATURES = {"default", "polynomial", "stream", "test-only"}
REQUIRED_FACADES = {
    "crate", "private", "ctx", "val", "id", "space", "tuple", "set", "map", "union_map",
    "aff", "low_level", "polynomial", "ast", "schedule", "flow", "printer", "stream",
}
REQUIRED_EXPORTS = {
    "Context", "CancelToken", "CancelScope", "Cancelled", "CancelKind", "ScopeError",
    "ScheduleAlgorithm", "BoundAlgorithm", "Parse", "ParseError", "ParseErrorKind", "UnsupportedError",
    "Id", "IdToken", "IdArg", "IntoIdArg", "Val", "IntoVal", "Dyn", "Role", "Fixed", "Exact", "Pair",
    "Anonymous", "TupleSpec", "TupleSchema", "TupleMismatch", "Space", "SetSpace", "MapSpace", "LocalSpace",
    "IntVec", "IntMat", "MatrixError", "Constraint", "MultiVal", "MultiId", "Aff", "MultiAff",
    "BasicSet", "Set", "Point", "FixedBox", "StrideInfo", "BasicMap", "Map", "UnionSet",
    "UnionMap", "PwAff", "PwMultiAff", "MultiPwAff", "UnionPwAff", "UnionPwMultiAff",
    "MultiUnionPwAff", "QPolynomial", "Term", "PwQPolynomial", "FoldKind", "QPolynomialFold",
    "PwQPolynomialFold", "UnionPwQPolynomial", "UnionPwQPolynomialFold", "Vertices", "Vertex",
    "Cell", "AstExpr", "AstNode", "AstBuild", "AstBuildCallbacks", "AstPrintOptions",
    "AstPrintCallbacks", "AstOp", "AstLoopType", "Descend", "KindDowncastError", "CallbackError",
    "Schedule", "ScheduleConstraints", "ScheduleNode", "ScheduleNodeKind", "ScheduleError",
    "UnionAccessInfo", "UnionFlow", "Printer", "StringTarget", "Format", "YamlStyle", "PrintError",
    "Printable", "PointIter", "sccs_by", "try_sccs_by", "Value",
}


def by_module(entries: list[dict[str, Any]]) -> dict[str, dict[str, Any]]:
    return {item["module"]: item for item in entries}


def validate(entries: list[dict[str, Any]]) -> list[str]:
    schema: dict[str, Any] = json.loads(SCHEMA.read_text(encoding="utf-8"))["modules"]
    errors: list[str] = []
    names = [item.get("module") for item in entries]
    if names != EXPECTED_MODULES:
        errors.append("module order/universe differs")
    if len(names) != len(set(names)):
        errors.append("module names are not unique")
    paths = [item.get("path") for item in entries]
    if len(paths) != len(set(paths)):
        errors.append("module paths are not unique")

    fields = set(schema["entry_fields"])
    export_owners: dict[tuple[str, str], str] = {}
    export_names: set[str] = set()
    for index, item in enumerate(entries):
        if set(item) != fields:
            errors.append(f"entry {index}: field set differs from schema")
            continue
        name = item["module"]
        if item["status"] != "FROZEN":
            errors.append(f"{name}: status must be FROZEN")
        component = item["component"]
        if component not in COMPONENTS:
            errors.append(f"{name}: unknown component {component!r}")
            continue
        if item["phase"] != COMPONENTS[component]["phase"]:
            errors.append(f"{name}: phase differs from component")
        if item["allowed_dependencies"] != dependency_closure(component):
            errors.append(f"{name}: allowed dependency closure differs from migration DAG")
        if component in item["allowed_dependencies"]:
            errors.append(f"{name}: component cannot depend on itself")
        if item["kind"] not in KINDS:
            errors.append(f"{name}: unknown kind {item['kind']!r}")
        if item["feature"] not in FEATURES:
            errors.append(f"{name}: unknown feature {item['feature']!r}")
        if not isinstance(item["path"], str) or not item["path"].endswith(".rs"):
            errors.append(f"{name}: path must be a final Rust source file")
        if not isinstance(item["rationale"], str) or not item["rationale"]:
            errors.append(f"{name}: rationale must be non-empty")
        if not isinstance(item["public_exports"], list):
            errors.append(f"{name}: public_exports must be an array")
            continue
        if name.startswith("private::") and not item["kind"].startswith("private"):
            errors.append(f"{name}: private namespace child must have a private module kind")
        if item["kind"] in {"crate-facade", "public-facade", "private-facade"} and item["public_exports"]:
            errors.append(f"{name}: facade must re-export rather than own public items")
        namespace = name.split("::", 1)[0]
        for export in item["public_exports"]:
            if not isinstance(export, dict) or set(export) != {"name", "kind", "feature"}:
                errors.append(f"{name}: each public export must have exactly name, kind, and feature")
                continue
            export_name = export["name"]
            export_kind = export["kind"]
            export_feature = export["feature"]
            if not isinstance(export_name, str) or not export_name:
                errors.append(f"{name}: public export name must be non-empty text")
                continue
            if export_kind not in {"type", "trait", "function"}:
                errors.append(f"{name}: export {export_name} has unknown definition kind {export_kind!r}")
            expected_kind = EXPORT_KIND_OVERRIDES.get(
                (name, export_name),
                "trait" if export_name in TRAIT_EXPORTS else "type",
            )
            if export_kind != expected_kind:
                errors.append(f"{name}: export {export_name} must have definition kind {expected_kind}")
            if export_feature not in FEATURES - {"test-only"}:
                errors.append(f"{name}: export {export_name} has unknown feature {export_feature!r}")
            if item["feature"] in {"polynomial", "stream"} and export_feature != item["feature"]:
                errors.append(f"{name}: gated module/export feature mismatch for {export_name}")
            key = (namespace, export_name)
            if key in export_owners:
                errors.append(f"{name}: duplicate public export {namespace}::{export_name} owned by {export_owners[key]}")
            export_owners[key] = name
            export_names.add(export_name)
        lowered = " ".join((name, item["path"], item["rationale"])).lower()
        for forbidden in ("temporary_relation", "native_relation", "compatibility layer", "mock", "placeholder"):
            if forbidden in lowered:
                errors.append(f"{name}: forbidden planned-module concept {forbidden!r}")

    indexed = by_module(entries)
    missing_facades = sorted(REQUIRED_FACADES - set(indexed))
    if missing_facades:
        errors.append("missing final namespace modules: " + ", ".join(missing_facades))
    missing_components = sorted(set(COMPONENTS) - {item["component"] for item in entries})
    if missing_components:
        errors.append("components without module ownership: " + ", ".join(missing_components))
    missing_exports = sorted(REQUIRED_EXPORTS - export_names)
    if missing_exports:
        errors.append("public type/module ownership missing: " + ", ".join(missing_exports))

    if indexed["ast"]["component"] != "printer-stream":
        errors.append("ast facade must be late-owned because it re-exports print sidecars")
    if indexed["low_level"]["component"] != "polynomial":
        errors.append("low_level facade must be late-owned because its vertices child completes in phase 6")
    if indexed["crate"]["component"] != "cli-validation" or indexed["private"]["component"] != "cli-validation":
        errors.append("crate/private final assemblers must be integration-owned")
    if indexed["stream"]["feature"] != "stream":
        errors.append("stream::Value module must be stream-gated")
    if indexed["polynomial"]["feature"] != "polynomial":
        errors.append("polynomial namespace must be polynomial-gated")
    if indexed["low_level::vertices"]["feature"] != "default":
        errors.append("low-level vertices must remain in the default API")
    if "completed in phase 6" not in indexed["low_level"]["rationale"]:
        errors.append("low_level facade must record late default vertices completion")
    if "Feature-aware" not in indexed["stream"]["rationale"]:
        errors.append("stream module must record independent feature-aware dispatch")

    for name in ("aff", "set", "map", "union_map"):
        children = [item for item in entries if item["module"].startswith(name + "::")]
        if not any(item["kind"] == "public-structural" for item in children):
            errors.append(f"{name}: missing permanent structural child")
        if not any(item["kind"] == "public-algorithm" for item in children):
            errors.append(f"{name}: missing permanent algorithm child")
    for name in ("private::tableau", "private::normalize", "private::presburger", "private::scheduler", "private::ast_codegen"):
        if indexed[name]["kind"] != "private-algorithm":
            errors.append(f"{name}: final engine namespace must be an algorithm module")

    with API.open(newline="", encoding="utf-8") as handle:
        supported_components = {
            row["component"] for row in csv.DictReader(handle, delimiter="\t")
            if row["status"] == "SUPPORTED"
        }
    unknown_api_components = sorted(supported_components - set(COMPONENTS))
    if unknown_api_components:
        errors.append("supported API components absent from migration DAG: " + ", ".join(unknown_api_components))
    uncovered_api_components = sorted(supported_components - {item["component"] for item in entries})
    if uncovered_api_components:
        errors.append("supported API components without module owner: " + ", ".join(uncovered_api_components))
    return errors


def self_test() -> list[str]:
    failures: list[str] = []

    def mutate(name: str, transform: Callable[[dict[str, Any]], None]) -> None:
        candidate = copy.deepcopy(MODULES)
        transform(by_module(candidate)[name])
        if not validate(candidate):
            failures.append(f"mutation was accepted: {name}")

    mutate("private::int", lambda item: item.update(component="runtime-scalars"))
    mutate("space", lambda item: item.update(phase=2))
    mutate("map::model", lambda item: item.update(allowed_dependencies=[]))
    mutate("private::relation", lambda item: item.update(kind="public-structural"))
    mutate("ast", lambda item: item.update(component="ast-model", phase=6, allowed_dependencies=dependency_closure("ast-model")))
    mutate("low_level", lambda item: item.update(component="space-coefficients", phase=1, allowed_dependencies=dependency_closure("space-coefficients")))
    mutate("stream", lambda item: item.update(feature="default"))
    mutate("polynomial", lambda item: item.update(feature="default"))
    mutate("low_level::vertices", lambda item: item.update(feature="polynomial"))
    mutate("set::model", lambda item: item.update(public_exports=[export for export in item["public_exports"] if export["name"] != "Set"]))
    mutate("map::structural", lambda item: item["public_exports"].append({"name": "Map", "kind": "type", "feature": "default"}))
    mutate("private::graph", lambda item: item["public_exports"][0].update(kind="type"))
    mutate("private::tableau", lambda item: item.update(kind="private-structural"))
    mutate("aff", lambda item: item.update(path="src/map.rs"))
    mutate("private::syntax", lambda item: item.update(rationale="Temporary_relation parser placeholder."))
    mutate("low_level", lambda item: item.update(rationale="Cross-phase low-level namespace facade."))
    mutate("crate", lambda item: item.update(component="substrate", phase=0, allowed_dependencies=[]))
    return failures


def document(entries: list[dict[str, Any]]) -> dict[str, Any]:
    return {"ledger": "modules", "schema_version": 1, "modules": entries}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()

    errors = validate(MODULES)
    if errors:
        print("\n".join(errors), file=sys.stderr)
        return 1
    if args.self_test:
        failures = self_test()
        if failures:
            print("\n".join(failures), file=sys.stderr)
            return 1

    expected = document(MODULES)
    if args.write:
        LEDGER.write_text(json.dumps(expected, indent=2) + "\n", encoding="utf-8")
    actual = json.loads(LEDGER.read_text(encoding="utf-8"))
    if actual != expected:
        print(f"{LEDGER}: module ledger differs", file=sys.stderr)
        return 1
    mode = "wrote" if args.write else "verified"
    suffix = "; 16 dependency/ownership mutations rejected" if args.self_test else ""
    print(f"{mode} {len(MODULES)} frozen final modules{suffix}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
