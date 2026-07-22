#!/usr/bin/env python3
"""Review and write the frozen G09 high/low-level representation entries."""

from __future__ import annotations

import argparse
import copy
import csv
import json
import re
import sys
from pathlib import Path
from typing import Any, Callable

ROOT = Path(__file__).resolve().parents[1]
LEDGER = ROOT / "rust-port-ledgers" / "representations.json"
SCHEMA = ROOT / "rust-port-ledgers" / "schema.json"
API = ROOT / "rust-port-ledgers" / "api.tsv"


def entry(
    type_name: str,
    module: str,
    public_identity: str,
    private_payload: str,
    *,
    public_generics: str = "none",
    context_ownership: str = "none",
    coefficient_ordering: str = "not applicable",
    div_ordering: str = "not applicable",
    cow_clone_for_write: str = "not a COW handle",
    semantic_flags: str = "none",
    caches: str = "none",
    mutation_validity: str = "immutable after construction",
    send_sync: str = "private type; no public auto-trait commitment",
    variance: str = "not applicable",
    equality: str = "no public equality contract",
    hashing: str = "no public hashing contract",
    iterator_lifetimes: str = "not applicable",
    parse_owner: str = "not parseable",
    format_owner: str = "not directly formatted",
    feature: str = "default",
    rationale: str,
) -> dict[str, str]:
    return {
        "type": type_name,
        "module": module,
        "public_generics": public_generics,
        "public_identity": public_identity,
        "private_payload": private_payload,
        "context_ownership": context_ownership,
        "coefficient_ordering": coefficient_ordering,
        "div_ordering": div_ordering,
        "cow_clone_for_write": cow_clone_for_write,
        "semantic_flags": semantic_flags,
        "caches": caches,
        "mutation_validity": mutation_validity,
        "send_sync": send_sync,
        "variance": variance,
        "equality": equality,
        "hashing": hashing,
        "iterator_lifetimes": iterator_lifetimes,
        "parse_owner": parse_owner,
        "format_owner": format_owner,
        "feature": feature,
        "status": "FROZEN",
        "rationale": rationale,
    }


SEMANTIC_TRAITS = "!Send + !Sync through Context, Rc, and interior cache cells"
NO_HASH = "no public Hash; private structural hashes never claim semantic equality compatibility"
TYPED_COW = (
    "Clone is O(1) through one checked typed handle; consuming mutation reuses unique data or "
    "clone_for_write and commits checked space plus payload atomically"
)
POLY_ORDER = (
    "polynomial variables are [parameters, input, output/set, local divisions]; an unwrapped set "
    "uses the output/set block, while a wrapped set exposes separate input and output blocks"
)
DIV_ORDER = (
    "division rows are [denominator, constant, parameters, input, output/set, all local divisions]; "
    "denominator zero means unknown and a known denominator is positive"
)


ENTRIES = [
    entry(
        "QPolynomialDim / PolynomialApproximation",
        "polynomial::qpolynomial",
        "closed polynomial-only dimension and approximation vocabularies",
        "QPolynomialDim::{Param, In, Out, Div}; PolynomialApproximation::{Lower, Neutral, Upper}",
        mutation_validity="immutable exhaustive Copy enums with no integer or error sentinel variants",
        send_sync="Send + Sync plain value enums",
        equality="structural enum equality",
        hashing="structural enum hashing where internally useful",
        feature="polynomial",
        rationale="Polynomial-only enums remain absent from default and stream-only builds and cannot accept arbitrary C integer tags.",
    ),
    entry(
        "FoldKind",
        "polynomial::fold",
        "closed Min/Max fold identity and invariant",
        "FoldKind::{Min, Max}",
        mutation_validity="immutable exhaustive Copy enum; every fold payload validates the same kind",
        send_sync="Send + Sync plain value enum",
        equality="structural enum equality",
        hashing="structural enum hashing where internally useful",
        feature="polynomial",
        rationale="The optional fold module owns its exact two-value kind rather than a cross-feature enum bucket.",
    ),
    entry(
        "Descend / AstLoopType / AstOp / KindDowncastError<T, K>",
        "ast::kind",
        "closed AST operation, traversal, loop, and checked-kind-downcast vocabulary",
        "Descend::{Into, Skip}; AstLoopType::{Default, Atomic, Unroll, Separate}; AstOp has exactly And, AndThen, Or, OrElse, Max, Min, Minus, Add, Sub, Mul, Div, FloorDivQuotient, PositiveDivQuotient, PositiveDivRemainder, ZeroDivRemainder, Conditional, Select, Eq, Le, Lt, Ge, Gt, Call, Access, Member, AddressOf; KindDowncastError<T, K> stores value, expected, actual",
        public_generics="KindDowncastError<T, K> only",
        mutation_validity="enums are exhaustive; a failed kind downcast returns the original value unchanged",
        send_sync="plain enums are Send + Sync; the error follows T and K",
        equality="fieldless value enums have structural equality; error equality is not promised",
        hashing="fieldless value enums may use structural hashing; the error is not a hash key",
        rationale="AST kind vocabulary has one final owner and preserves the original value on failed consuming refinement.",
    ),
    entry(
        "ScheduleNodeKind",
        "schedule::node",
        "closed public schedule cursor kind vocabulary",
        "ScheduleNodeKind has exactly Band, Context, Domain, Expansion, Extension, Filter, Leaf, Guard, Mark, Sequence, Set",
        mutation_validity="immutable exhaustive Copy enum matching all 11 schedule-node cases",
        send_sync="Send + Sync plain value enum",
        equality="structural enum equality",
        hashing="structural enum hashing where internally useful",
        rationale="The schedule cursor module owns its own 11-way kind instead of sharing an unrelated enum bucket.",
    ),
    entry(
        "AstExprKind",
        "ast::expr",
        "closed public AST expression kind vocabulary",
        "AstExprKind::{Op, Id, Int}",
        mutation_validity="immutable exhaustive Copy enum matching every AstExpr payload case",
        send_sync="Send + Sync plain value enum",
        equality="structural enum equality",
        hashing="structural enum hashing where internally useful",
        rationale="Expression kind identity lives beside the final AstExpr representation and refinements.",
    ),
    entry(
        "AstNodeKind",
        "ast::node",
        "closed public AST node kind vocabulary",
        "AstNodeKind::{For, If, Block, Mark, User}",
        mutation_validity="immutable exhaustive Copy enum matching every AstNode payload case",
        send_sync="Send + Sync plain value enum",
        equality="structural enum equality",
        hashing="structural enum hashing where internally useful",
        rationale="Node kind identity lives beside the final AstNode representation and refinements.",
    ),
    entry(
        "Format / YamlStyle / PrintError<E>",
        "printer",
        "closed printer format/style values and focused owned output failure",
        "Format::{Isl, Polylib, PolylibConstraints, Omega, C, Latex, ExtendedPolylib}; YamlStyle::{Block, Flow}; PrintError<E>::{Io(io::Error), Unsupported(UnsupportedError), Callback(E)}",
        public_generics="PrintError<E> only",
        mutation_validity="format/style enums are exhaustive; PrintError preserves the first target, support, or callback failure without C stderr text",
        send_sync="plain enums are Send + Sync; PrintError follows io::Error and E",
        equality="format/style enums have structural equality; error equality is not promised",
        hashing="format/style enums may use structural hashing; errors are not hash keys",
        rationale="Printer-owned values and errors share one actual final module and remain independent of polynomial and stream feature gates.",
    ),
    entry(
        "SeparationBounds / CallbackError<E>",
        "ast::build",
        "closed AST-generation option and focused callback failure",
        "SeparationBounds::{Explicit, Implicit}; CallbackError<E>::{Callback(E), Unsupported(UnsupportedError)}",
        public_generics="CallbackError<E> only",
        mutation_validity="the option is exhaustive; CallbackError returns E unchanged and never catches arbitrary panics",
        send_sync="SeparationBounds is Send + Sync; CallbackError follows E",
        equality="SeparationBounds has structural equality; error equality is not promised",
        hashing="SeparationBounds may use structural hashing; errors are not hash keys",
        rationale="AST generation owns its option and callback error beside the lifetime-bearing callback sidecar.",
    ),
    entry(
        "ScheduleError",
        "schedule::compute",
        "focused recoverable scheduling failure",
        "ScheduleError::UnableToCarryDependences",
        mutation_validity="immutable owned error with no mutable Context error slot or internal-invariant variant",
        send_sync="Send + Sync; contains no semantic handle",
        equality="no public equality contract",
        hashing="not a hash key",
        rationale="The scheduler reports its genuine data-dependent failure without exposing C stderr or internal bugs as values.",
    ),
    entry(
        "UnsupportedError",
        "error",
        "focused recoverable valid-but-unsupported operation or format failure",
        "owned operation/format classification and stable Rust-authored detail; no C stderr wording",
        mutation_validity="immutable after construction and never used for an internal invariant failure",
        send_sync="Send + Sync; contains no semantic Context or opaque handle",
        equality="no public equality contract",
        hashing="not a hash key",
        rationale="One common focused error supports parser, printer, callback, and algorithm boundaries without a generic last-error channel.",
    ),
    entry(
        "PolyNode",
        "polynomial::poly",
        "private recursive dense univariate-at-each-level polynomial used directly by the C algorithms",
        "CowHandle<PolyNodeData>; PolyNodeData owns Context and PolyNodeKind::{Constant { numerator: Integer, denominator: Integer }, Recursive { variable: usize, coefficients: Vec<PolyNode> }}; coefficient index is its power and trailing zero coefficients are absent",
        context_ownership="every node owns a cloned Context so detached recursive temporaries remain valid",
        coefficient_ordering=POLY_ORDER,
        cow_clone_for_write="node Clone is O(1); unique edits reuse a coefficient Vec, while shared edits clone that Vec and O(1) child handles",
        semantic_flags="constant denominator > 0 is finite; denominator=0 with numerator 0 is NaN, positive is +infinity, and negative is -infinity; Recursive.variable is the highest variable present",
        mutation_validity="finite constants keep positive reduced denominators; recursive coefficients use only lower variables; zero high coefficients are trimmed after every completed operation",
        send_sync="private recursive storage in the !Send + !Sync Context universe",
        equality="private exact recursive comparison only",
        hashing="not hashed",
        feature="polynomial",
        rationale="This preserves isl_poly's recursive coefficient-vector algorithms and special constant encoding instead of replacing them with a sparse expression tree.",
    ),
    entry(
        "QPolynomial<S>",
        "polynomial::qpolynomial",
        "opaque quasi-polynomial over checked set domain S with exact local divisions",
        "TypedSetHandle<S, QPolynomialData>; QPolynomialData stores one DenseMatrix division table and one PolyNode whose variable bounds match the checked SetSpace",
        public_generics="S: TupleSpec = Dyn",
        context_ownership="the checked SetSpace and PolyNode retain one compatible Context",
        coefficient_ordering=POLY_ORDER,
        div_ordering=DIV_ORDER,
        cow_clone_for_write=TYPED_COW + "; clone_for_write O(1)-clones the PolyNode and clones the division table only when written",
        semantic_flags="NaN and infinities remain PolyNode constants; no implicit floor removal or polynomial approximation",
        mutation_validity="dimension edits transform Space, every division row, and PolyNode variable indices in one transaction; substitution and normalization publish only a completed recursively valid node",
        send_sync=SEMANTIC_TRAITS,
        variance="invariant in S",
        equality="named plain/is_equal operations only; no PartialEq",
        hashing=NO_HASH,
        iterator_lifetimes="terms borrows self and yields owned Term<S> handles; immediate domain callbacks receive owned values and cannot retain a borrow of self",
        parse_owner="polynomial::syntax lowers directly into final recursive storage",
        format_owner="polynomial owns canonical ISL Display/Debug",
        feature="polynomial",
        rationale="The checked domain and exact div table anchor C's recursive polynomial without a temporary alternate representation.",
    ),
    entry(
        "Term<S>",
        "polynomial::qpolynomial",
        "opaque immutable monomial with rational coefficient over domain S",
        "TypedSetHandle<S, TermData>; TermData stores numerator Integer, positive denominator Integer, one DenseMatrix division table, and Box<[usize]> exponents in exact polynomial-variable order",
        public_generics="S: TupleSpec = Dyn",
        context_ownership="the checked SetSpace retains the originating Context",
        coefficient_ordering=POLY_ORDER + "; exponent length equals all ordinary coordinates plus local divisions",
        div_ordering=DIV_ORDER,
        cow_clone_for_write="Clone is O(1) through the typed CowHandle; Term has no public mutation path",
        semantic_flags="coefficient is finite, reduced, and has a positive denominator",
        mutation_validity="constructed only from a completed term expansion or validated inverse conversion; exponent/division/domain sizes agree",
        send_sync=SEMANTIC_TRAITS,
        variance="invariant in S",
        equality="no public equality trait",
        hashing=NO_HASH,
        feature="polynomial",
        rationale="A final owned term preserves C's flat exponent array and division environment while preventing malformed allocation.",
    ),
    entry(
        "PwQPolynomial<S>",
        "polynomial::piecewise",
        "opaque pairwise-disjoint piecewise quasi-polynomial over homogeneous domain S",
        "TypedSetHandle<S, PiecewiseData<QPolynomial<Dyn>>>; each piece is Set<Dyn> plus QPolynomial<Dyn>, using the final shared PiecewiseData storage",
        public_generics="S: TupleSpec = Dyn",
        context_ownership="checked space, domains, and values retain one Context",
        coefficient_ordering="delegates to QPolynomial",
        div_ordering="local to each QPolynomial piece",
        cow_clone_for_write=TYPED_COW,
        semantic_flags="piece domains are pairwise disjoint; plainly empty or zero pieces are absent; no implicit coalescing or floor approximation",
        mutation_validity="piece insertion validates identical domain space and disjointness; general combination rebuilds before commit; dimension edits update every domain/value together",
        send_sync=SEMANTIC_TRAITS,
        variance="invariant in S",
        equality="named plain/is_equal only",
        hashing=NO_HASH,
        iterator_lifetimes="pieces and lifted_pieces borrow self and yield owned pairs; all_pieces borrows temporary views only for the callback call",
        parse_owner="polynomial::syntax owns piecewise lowering",
        format_owner="polynomial owns canonical ISL Display/Debug",
        feature="polynomial",
        rationale="Reusing final PiecewiseData matches isl_pw_templ while keeping polynomial-specific zero and division rules in the element type.",
    ),
    entry(
        "UnionPwQPolynomial<S>",
        "polynomial::union",
        "opaque heterogeneous union with at most one piecewise polynomial per domain tuple key",
        "CowHandle<UnionPwQPolynomialData> containing parameter Space and UnionData<PwQPolynomial<Dyn>> keyed by the final parameter-ignoring domain TupleKey; wrapper carries invariant S",
        public_generics="S: TupleSpec = Dyn",
        context_ownership="parameter Space and all members retain one Context",
        coefficient_ordering="delegates to member QPolynomial storage",
        div_ordering="local to members",
        cow_clone_for_write="Clone is O(1); unique updates reuse hash storage and shared updates clone tables plus O(1) member handles",
        semantic_flags="zero members are absent; same-key members merge with polynomial addition; iteration order is unspecified",
        mutation_validity="insertion validates S and aligns named parameters before rekeying; remove/retain operate on exact tuple keys; no implicit coalesce or approximation",
        send_sync=SEMANTIC_TRAITS,
        variance="invariant in S",
        equality="named unordered plain equality only",
        hashing=NO_HASH,
        iterator_lifetimes="piecewise_polynomials borrows self and yields owned PwQPolynomial<S> handles",
        parse_owner="polynomial::syntax owns heterogeneous union lowering",
        format_owner="polynomial owns canonical sorted output without mutating hash order",
        feature="polynomial",
        rationale="The final union table directly matches isl_union_single's parameter witness and domain-space key semantics.",
    ),
    entry(
        "QPolynomialFold<S>",
        "polynomial::fold",
        "nonempty-or-empty Min/Max reduction of quasi-polynomials over one domain S",
        "TypedSetHandle<S, QPolynomialFoldData>; data stores FoldKind and Vec<QPolynomial<Dyn>> in algorithm order; the C-only isl_fold_list sentinel is never representable",
        public_generics="S: TupleSpec = Dyn",
        context_ownership="checked space and every polynomial retain one Context",
        coefficient_ordering="delegates to QPolynomial",
        div_ordering="local to each member",
        cow_clone_for_write=TYPED_COW,
        semantic_flags="all members share FoldKind and domain; empty Vec is the identity for the selected Min/Max kind",
        mutation_validity="fold operations reject kind/domain mismatch and commit a completed member list; simplification may remove dominated members but never changes kind",
        send_sync=SEMANTIC_TRAITS,
        variance="invariant in S",
        equality="named plain equality only",
        hashing=NO_HASH,
        iterator_lifetimes="polynomials borrows self and yields owned QPolynomial<S> handles",
        parse_owner="polynomial::syntax validates a public Min/Max kind",
        format_owner="polynomial owns canonical ISL Display/Debug",
        feature="polynomial",
        rationale="A typed fold kind and dense member vector preserve C reduction order without exposing its internal list construction tag.",
    ),
    entry(
        "PwQPolynomialFold<S>",
        "polynomial::fold",
        "pairwise-disjoint piecewise Min/Max fold over homogeneous domain S",
        "TypedSetHandle<S, PwQPolynomialFoldData>; data stores FoldKind beside PiecewiseData<QPolynomialFold<Dyn>> and every nested fold has that exact kind",
        public_generics="S: TupleSpec = Dyn",
        context_ownership="checked space and all pieces retain one Context",
        coefficient_ordering="delegates to nested folds",
        div_ordering="local to nested polynomials",
        cow_clone_for_write=TYPED_COW,
        semantic_flags="piece domains are pairwise disjoint; plainly empty domains/default empty folds are absent; no implicit coalescing",
        mutation_validity="piece/fold operations validate kind, Context, and domain; dimension edits update domains and every polynomial before commit",
        send_sync=SEMANTIC_TRAITS,
        variance="invariant in S",
        equality="named plain equality only",
        hashing=NO_HASH,
        iterator_lifetimes="pieces and lifted_pieces borrow self and yield owned domain/fold pairs",
        parse_owner="polynomial::syntax owns piecewise-fold lowering",
        format_owner="polynomial owns canonical ISL Display/Debug",
        feature="polynomial",
        rationale="The outer kind duplicates C's fast invariant check and is kept coherent with every piece.",
    ),
    entry(
        "UnionPwQPolynomialFold<S>",
        "polynomial::union",
        "heterogeneous union of one piecewise Min/Max fold per domain tuple key",
        "CowHandle<UnionPwQPolynomialFoldData> containing FoldKind, parameter Space, and UnionData<PwQPolynomialFold<Dyn>>; all members carry the same kind and keys ignore parameters",
        public_generics="S: TupleSpec = Dyn",
        context_ownership="parameter Space and every member retain one Context",
        coefficient_ordering="delegates to members",
        div_ordering="local to members",
        cow_clone_for_write="Clone is O(1); clone_for_write clones the table and member handles while preserving FoldKind",
        semantic_flags="empty/default members are absent; same-key members merge using the selected fold; unordered iteration",
        mutation_validity="every insertion validates S, parameter alignment, tuple key, and identical FoldKind before publication",
        send_sync=SEMANTIC_TRAITS,
        variance="invariant in S",
        equality="named unordered plain equality only",
        hashing=NO_HASH,
        iterator_lifetimes="piecewise_folds borrows self and yields owned PwQPolynomialFold<S> handles",
        parse_owner="polynomial::syntax owns union-fold lowering",
        format_owner="polynomial owns canonical sorted output",
        feature="polynomial",
        rationale="The type and parameter witness mirror HAS_TYPE isl_union_single storage exactly.",
    ),
    entry(
        "ScheduleConstraints<S>",
        "schedule::constraints",
        "opaque consuming scheduler input builder whose domain statements satisfy S",
        "CowHandle<ScheduleConstraintsData>; data stores UnionSet<Dyn> domain, parameter-only Set<Anonymous> context, and exactly five UnionMap<Dyn, Dyn> fields: validity, coincidence, condition, conditional_validity, proximity",
        public_generics="S: TupleSpec = Dyn",
        context_ownership="domain, context, and all five constraint maps retain one Context",
        cow_clone_for_write="Clone is O(1); consuming setters reuse unique data or clone seven O(1) semantic handles",
        semantic_flags="validity/coincidence are hard constraints, proximity is soft, and condition plus conditional_validity form the tagged conditional pair",
        mutation_validity="construction installs typed empty maps for all five fields; setters validate S/context and replace one field; apply transforms domain and every edge relation transactionally",
        send_sync=SEMANTIC_TRAITS,
        variance="invariant in S",
        equality="no public equality",
        hashing=NO_HASH,
        parse_owner="schedule::syntax requires all five named edge classes to lower into final fields",
        format_owner="schedule owns canonical YAML/ISL constraint formatting",
        rationale="Named fields preserve the complete isl_edge_first..last set without admitting the internal local edge sentinel.",
    ),
    entry(
        "ScheduleTree / ScheduleTreeKind / ScheduleChildren",
        "schedule::tree",
        "private persistent schedule subtree with all 11 public node kinds and exact implicit-leaf semantics",
        "CowHandle<ScheduleTreeData>; data stores subtree_anchored, ScheduleTreeKind::{Band(ScheduleBand), Context(Set<Dyn>), Domain(UnionSet<Dyn>), Expansion { contraction: UnionPwMultiAff<Dyn, Dyn>, expansion: UnionMap<Dyn, Dyn> }, Extension(UnionMap<Dyn, Dyn>), Filter(UnionSet<Dyn>), Leaf, Guard(Set<Dyn>), Mark(Id), Sequence, Set}, and ScheduleChildren::{Leaf, Unary(Option<ScheduleTree>), Branch(Vec<ScheduleTree>)}; Unary(None) is C's implicit leaf",
        context_ownership="kind payload or explicit Context field retained by a leaf keeps one Context alive",
        cow_clone_for_write="tree Clone is O(1); unique edits reuse node storage and shared edits clone only the node plus O(1) child/payload handles",
        semantic_flags="subtree_anchored is the OR of root anchoredness and descendants; Context, Extension, and Guard roots are anchored; sequence/set are branch kinds",
        mutation_validity="Leaf pairs only with Children::Leaf; unary kinds use Unary; Sequence/Set use nonempty Branch; child/kind edits recompute subtree_anchored bottom-up before commit",
        send_sync="private persistent storage in the !Send + !Sync Context universe",
        equality="private plain recursive equality supports schedule plain_is_equal",
        hashing="not hashed",
        rationale="A tagged recursive tree retains C's implicit leaf and anchored-position rules without unsafe unions.",
    ),
    entry(
        "ScheduleBand",
        "schedule::band",
        "private persistent payload for a schedule band",
        "CowHandle<ScheduleBandData>; data stores MultiUnionPwAff<Dyn, Dyn> partial_schedule, Vec<BandMember> where BandMember has coincident, AstLoopType loop_type, AstLoopType isolate_loop_type, plus permutable, UnionSet<Dyn> ast_build_options, and anchored",
        context_ownership="partial schedule and AST options retain one Context",
        cow_clone_for_write="Clone is O(1); clone_for_write clones the member Vec and O(1) semantic handles",
        semantic_flags="member count equals partial-schedule output arity; anchored is true exactly when options contain an isolate dependency",
        mutation_validity="tiling/splitting/member edits update schedule arity and member metadata together; option replacement recomputes anchored before tree propagation",
        send_sync="private storage in the !Send + !Sync Context universe",
        equality="private exact band equality",
        hashing="not hashed",
        rationale="One member vector replaces three parallel C arrays while preserving per-member order and exact anchoredness.",
    ),
    entry(
        "Schedule<S>",
        "schedule::model",
        "opaque complete schedule whose root domain statements satisfy S",
        "CowHandle<ScheduleData>; ScheduleData stores root ScheduleTree and a distinct synthetic leaf ScheduleTree used for implicit cursor positions; public wrapper carries invariant S",
        public_generics="S: TupleSpec = Dyn",
        context_ownership="root and synthetic leaf retain one Context",
        cow_clone_for_write="Clone is O(1); clone_for_write retains the root handle and constructs a fresh synthetic leaf exactly as isl_schedule_cow",
        semantic_flags="root kind is Domain or Extension; synthetic leaf never appears as an explicit child",
        mutation_validity="root replacement validates root kind and S; pullback/alignment rebuild complete trees and publish only after anchored flags validate",
        send_sync=SEMANTIC_TRAITS,
        variance="invariant in S",
        equality="named plain recursive equality only",
        hashing=NO_HASH,
        iterator_lifetimes="foreach_node is immediate depth-first pre-order; each callback receives a temporary O(1)-clone cursor and Descend controls recursion",
        parse_owner="schedule::syntax lowers directly to final tree variants",
        format_owner="schedule owns canonical tree/YAML Display and Debug",
        rationale="The stored synthetic leaf preserves C cursor behavior without inserting fake leaf children into the semantic tree.",
    ),
    entry(
        "ScheduleNode<S>",
        "schedule::node",
        "opaque position cursor in a complete Schedule<S>; equal subtrees at different positions remain distinct cursors",
        "CowHandle<ScheduleCursorData>; data stores Schedule<Dyn>, Vec<usize> child path from root, and cached current ScheduleTree; public wrapper carries invariant S",
        public_generics="S: TupleSpec = Dyn",
        context_ownership="the stored Schedule retains one Context",
        cow_clone_for_write="Clone is O(1); navigation reuses unique cursor data or clones only path/current handles; tree mutation path-copies ancestors and updates schedule, path, and current in one commit",
        semantic_flags="path is positional identity; current is the root/path result or the schedule synthetic leaf and is never used as identity",
        mutation_validity="construction and every navigation validate path bounds and cached-current equality; graft/delete/insert rebuild ancestors then atomically replace all three fields, so no stale cursor is published",
        send_sync=SEMANTIC_TRAITS,
        variance="invariant in S",
        equality="named plain_is_equal compares pointed subtrees; cursor positions have no PartialEq",
        hashing=NO_HASH,
        iterator_lifetimes="children/ancestors return owned cursors; descendant callbacks borrow temporary cursors only for the immediate call",
        format_owner="delegates current subtree formatting to schedule",
        rationale="The explicit path preserves occurrence identity while a validated current cache retains O(1) kind and payload inspection.",
    ),
    entry(
        "Schedule borrowed/owned kind refinements",
        "schedule::node",
        "11 borrowed inspection refinements and 11 owned consuming refinements over the same ScheduleNode<S>",
        "ScheduleNodeView<'a, S> has exactly 11 borrowed cases and ScheduleNodeOwned<S> has exactly 11 owned cases; both enums are exhaustive; borrowed BandNodeRef/ContextNodeRef/DomainNodeRef/ExpansionNodeRef/ExtensionNodeRef/FilterNodeRef/LeafNodeRef/GuardNodeRef/MarkNodeRef/SequenceNodeRef/SetNodeRef each store &'a ScheduleNode<S>; owned BandNode/ContextNode/DomainNode/ExpansionNode/ExtensionNode/FilterNode/LeafNode/GuardNode/MarkNode/SequenceNode/SetNode each store ScheduleNode<S> after checked construction",
        public_generics="'a where borrowed; S: TupleSpec = Dyn",
        context_ownership="refinements borrow or own the underlying cursor only",
        cow_clone_for_write="owned wrappers preserve the cursor's O(1) Clone and consuming unique-owner path; borrowed wrappers never mutate",
        mutation_validity="no public unchecked constructors; try_into_* returns KindDowncastError with the original cursor unchanged; no Deref implementations blur ownership",
        send_sync="borrowed/owned wrappers inherit ScheduleNode's !Send + !Sync",
        variance="invariant in S; borrowed wrappers are covariant only in their borrow lifetime",
        iterator_lifetimes="borrowed views cannot outlive ScheduleNode; owned refinements have no borrow lifetime",
        rationale="Distinct borrowed and owned tracks expose exact kind operations without subclass copies or method-collision-prone Deref.",
    ),
    entry(
        "AstExpr / AstExprData",
        "ast::expr",
        "opaque immutable AST expression with exhaustive operation, identifier, and integer cases",
        "CowHandle<AstExprData>; data owns Context and AstExprKindData::{Op { op: AstOp, args: Vec<AstExpr> }, Id(Id), Int(Val)}",
        context_ownership="AstExprData and all child handles retain one Context",
        cow_clone_for_write="Clone is O(1); expression construction creates completed immutable nodes and consuming rewrites clone only the touched path",
        semantic_flags="AstOp is one of exactly 26 public operations; operation-specific arity/applicability is validated at construction",
        mutation_validity="no partially initialized op node exists; all arguments are context-compatible and cyclic ASTs are unrepresentable",
        send_sync=SEMANTIC_TRAITS,
        equality="named structural equality only; no PartialEq",
        hashing=NO_HASH,
        iterator_lifetimes="args borrows self and yields AstExprView values tied to self; descendant traversal is immediate and Descend-prunable",
        parse_owner="ast::syntax owns YAML/ISL AST expression lowering",
        format_owner="Display is C expression syntax; Printer Format::Isl owns interchange output",
        rationale="A safe enum is the direct Rust form of isl_ast_expr's tagged union and retains child sharing.",
    ),
    entry(
        "AST expression borrowed/owned kind refinements",
        "ast::expr",
        "borrowed Op/Id/Int inspection and owned Op/Id/Int transformation over AstExpr",
        "AstExprView<'a>::{Op(OpExprRef<'a>), Id(IdExprRef<'a>), Int(IntExprRef<'a>)} and AstExprOwned::{Op(OpExpr), Id(IdExpr), Int(IntExpr)}; refs store &'a AstExpr and owned wrappers store AstExpr",
        public_generics="'a for borrowed wrappers only",
        context_ownership="delegates to the underlying AstExpr",
        cow_clone_for_write="owned wrappers retain O(1) expression Clone and consuming path; borrowed wrappers do not clone interior Id/Val until a getter requests an owned handle",
        mutation_validity="checked constructors only; failed downcast returns original AstExpr; no Deref",
        send_sync="inherits AstExpr's !Send + !Sync",
        iterator_lifetimes="all refs/views are tied to the borrowed AstExpr",
        rationale="Kind refinement stays orthogonal to storage and makes kind-gated getters safe.",
    ),
    entry(
        "AstNode / AstNodeData",
        "ast::node",
        "opaque immutable AST statement node with all five C cases and optional annotation",
        "CowHandle<AstNodeData>; data owns Context, Option<Id> annotation, and AstNodeKindData::{Block { children: Vec<AstNode> }, If { guard: AstExpr, then_node: AstNode, else_node: Option<AstNode> }, For { degenerate: bool, iterator: AstExpr, init: AstExpr, condition: Option<AstExpr>, increment: Option<AstExpr>, body: AstNode }, User { expr: AstExpr }, Mark { id: Id, node: AstNode }}",
        context_ownership="node, annotation, expressions, and children retain one Context",
        cow_clone_for_write="Clone is O(1); completed immutable nodes share children and consuming annotations/rewrites clone only the touched node/path",
        semantic_flags="degenerate For iff condition and increment are both None; If else is independently optional",
        mutation_validity="constructors validate Context and case invariants before publication; child graphs are acyclic",
        send_sync=SEMANTIC_TRAITS,
        equality="named structural equality only",
        hashing=NO_HASH,
        iterator_lifetimes="children and kind views borrow self; descendant traversal is immediate top-down and Descend-prunable",
        parse_owner="ast::syntax owns AST node lowering",
        format_owner="to_c_string/Printer own C output; canonical interchange uses Format::Isl",
        rationale="The final enum mirrors isl_ast_node's tagged union, including degenerate loops and optional else branches exactly.",
    ),
    entry(
        "AST node borrowed/owned kind refinements",
        "ast::node",
        "borrowed and owned For/If/Block/Mark/User refinements over AstNode",
        "AstNodeView<'a> and AstNodeOwned are exhaustive five-case enums; ForNodeRef/IfNodeRef/BlockNodeRef/MarkNodeRef/UserNodeRef store &'a AstNode; ForNode/IfNode/BlockNode/MarkNode/UserNode store AstNode after checked construction",
        public_generics="'a for borrowed wrappers only",
        context_ownership="delegates to AstNode",
        cow_clone_for_write="owned wrappers preserve AstNode's O(1) Clone and consuming path; borrowed wrappers are inspection-only",
        mutation_validity="checked construction only; failed downcast returns original AstNode; no Deref",
        send_sync="inherits AstNode's !Send + !Sync",
        iterator_lifetimes="borrowed refinements cannot outlive their AstNode",
        rationale="The refinement layer exposes case-specific APIs without manufacturing an inheritance hierarchy.",
    ),
    entry(
        "AstBuild",
        "ast::build",
        "opaque reusable AST-generation context with semantic state but no stored user callbacks",
        "CowHandle<AstBuildData>; data stores outer_pos, depth, Vec<Id> iterators, Set<Dyn> domain/generated/pending, MultiAff<Dyn, Dyn> values, Option<PwAff<Dyn>> current_value, IntVec strides, MultiAff<Dyn, Dyn> offsets, OnceCell<MultiAff<Dyn, Dyn>> schedule_map, Option<MultiAff<Dyn, Dyn>> internal_to_input, UnionMap<Dyn, Dyn> options, Option<UnionMap<Dyn, Dyn>> executed, Option<ScheduleNode<Dyn>> current_node, Vec<AstLoopType> loop_types, and OnceCell<Option<Set<Dyn>>> isolated",
        context_ownership="domain state and every nested handle retain one Context",
        coefficient_ordering="delegates affine state to final Aff/MultiAff/IntVec representations",
        div_ordering="local to nested set/affine objects",
        cow_clone_for_write="Clone is O(1); configuration changes clone_for_write semantic handles and clear schedule_map/isolated caches when their dependencies change; each generation call uses a private working clone",
        semantic_flags="depth and outer_pos track generated schedule dimensions; domain/generated/pending and stride/offset lengths agree; callbacks are absent",
        caches="schedule_map is a success-only OnceCell; isolated is tri-state OnceCell<Option<Set<Dyn>>> distinguishing unchecked from checked-absent; dependency-changing mutation clears both",
        mutation_validity="set_options/iterators/restrict validate Context and shapes; generation mutates only a private working build and never publishes partial state or embeds callbacks",
        send_sync=SEMANTIC_TRAITS,
        equality="no public equality",
        hashing=NO_HASH,
        iterator_lifetimes="callback-visible &AstBuild borrows the per-run working state only for the hook invocation",
        rationale="The semantic C state is preserved while callback lifetime/error state is removed to an explicit computation sidecar.",
    ),
    entry(
        "AstBuildCallbacks<'cb, E>",
        "ast::build_callbacks",
        "non-Clone reusable lifetime-bearing sidecar for six optional AST generation hooks",
        "six Option<Box<dyn FnMut... + 'cb>> fields normalized to fallible Result<_, E>: at_each_domain, before_each_for, after_each_for, before_each_mark, after_each_mark, create_leaf; infallible builders adapt results through Infallible",
        public_generics="'cb, E = Infallible",
        context_ownership="owns callback captures only; no Context or AstBuild is retained implicitly",
        cow_clone_for_write="not Clone and not COW; consuming setters replace one boxed hook and return Self",
        semantic_flags="each hook is optional and invoked only at its documented generation point; user E is never erased",
        mutation_validity="&mut sidecar at the terminal call prevents recursive use of the same callback set; callbacks are never copied into AstBuild or a generated node",
        send_sync="neither Send nor Sync is promised; auto-traits follow arbitrary callback captures",
        variance="'cb is the capture lifetime; E is returned unchanged through CallbackError::Callback",
        iterator_lifetimes="hook argument borrows end before the next invocation; owned node/Id returns cross the callback boundary",
        rationale="Explicit boxed FnMut fields make capture lifetime, reentrancy, and typed failure visible at the computation boundary.",
    ),
    entry(
        "AstPrintOptions",
        "ast::print",
        "immutable context-bearing print policy handle with no callback fields",
        "one private Context field; v1 has no persistent non-callback AST print options, so it does not allocate a vacuous payload",
        context_ownership="owns one cloned Context",
        cow_clone_for_write="Clone is O(1) by cloning Context; immutable after construction",
        semantic_flags="callbacks are absent",
        mutation_validity="construction records Context only; callback configuration is impossible on this type",
        send_sync=SEMANTIC_TRAITS,
        equality="no public equality",
        hashing=NO_HASH,
        rationale="Moving the only C fields to the sidecar leaves an honest small options value rather than hidden callback state.",
    ),
    entry(
        "AstPrintCallbacks<'cb, E>",
        "ast::print",
        "non-Clone lifetime-bearing sidecar for optional For and User print overrides",
        "Option<Box<dyn for<'a> FnMut(ForNodeRef<'a>, &AstPrintOptions) -> Result<Option<String>, E> + 'cb>> and the analogous UserNodeRef hook",
        public_generics="'cb, E = Infallible",
        context_ownership="owns callback captures only",
        cow_clone_for_write="not Clone and not COW; consuming setters replace one hook",
        semantic_flags="None hook result delegates to default printing; Some(String) replaces exactly that node text",
        mutation_validity="&mut terminal borrow prevents same-sidecar recursive printing; callbacks are never stored in options, printer, or nodes",
        send_sync="neither Send nor Sync is promised; follows callback captures",
        variance="'cb is the capture lifetime; E is preserved through PrintError::Callback",
        iterator_lifetimes="HRTB node refs cannot escape an invocation",
        rationale="The sidecar preserves reusable custom printing without infecting AstPrintOptions with lifetimes or error generics.",
    ),
    entry(
        "UnionAccessInfo<S, A>",
        "flow",
        "opaque dependence-analysis input where statement accesses map S to data A",
        "CowHandle<UnionAccessInfoData>; data stores sink, must_source, may_source, kill as four UnionMap<Dyn, Dyn> values and ExecutionOrder::{Schedule(Schedule<Dyn>), ScheduleMap(UnionMap<Dyn, Dyn>)}; wrapper carries invariant S/A",
        public_generics="S: TupleSpec = Dyn, A: TupleSpec = Dyn",
        context_ownership="all accesses and the execution order retain one Context",
        cow_clone_for_write="Clone is O(1); consuming setters reuse unique data or clone five O(1) handles",
        semantic_flags="exactly one execution-order variant exists; missing sources/kill are typed empty maps, never Option; first three ranges share A and all access domains share S",
        mutation_validity="setters validate Context and S/A; setting schedule or schedule-map replaces the other variant; parameter alignment updates all five semantic inputs transactionally",
        send_sync=SEMANTIC_TRAITS,
        variance="invariant in S and A",
        equality="no public equality",
        hashing=NO_HASH,
        parse_owner="flow::syntax owns YAML lowering and requires one execution-order field",
        format_owner="flow owns canonical YAML Display",
        rationale="An enum makes C's exactly-one schedule invariant structural while retaining all four access classes.",
    ),
    entry(
        "UnionFlow<S, A>",
        "flow",
        "immutable completed dependence result with typed full and projected getters",
        "CowHandle<UnionFlowData>; data stores full_must: UnionMap<Dyn, Dyn> of S -> Pair<S, A>, non_must_may in the same full space, must_no_source: UnionMap<Dyn, Dyn> of S -> A, and may_no_source in that space; wrapper carries invariant S/A",
        public_generics="S: TupleSpec = Dyn, A: TupleSpec = Dyn",
        context_ownership="all four maps retain one Context",
        cow_clone_for_write="Clone is O(1); result is immutable after computation",
        semantic_flags="public full_may is full_must union non_must_may; projected must/may factor the accessed-data range exactly as C",
        mutation_validity="constructed only after all four completed maps validate their tuple equations; no partial flow escapes cancellation",
        send_sync=SEMANTIC_TRAITS,
        variance="invariant in S and A",
        equality="no public equality",
        hashing=NO_HASH,
        format_owner="flow owns canonical YAML Display",
        rationale="Storing C's non-definite may part prevents double counting while typed getters expose both full and projected relations.",
    ),
    entry(
        "Printer<W> / StringTarget",
        "printer",
        "stateful generic streaming formatter over an owned io::Write target; StringTarget is the explicit UTF-8 accumulator",
        "Printer<W> stores Context, W target, and PrinterState { indent, format: Format, yaml_style: YamlStyle, yaml_stack: Vec<YamlFrame>, line_prefix, item_prefix, item_suffix, ast_op_names: HashMap<AstOp, String> }; StringTarget stores Vec<u8> known to receive UTF-8 formatter output",
        public_generics="W: io::Write",
        context_ownership="Printer owns one cloned Context; target ownership is independent",
        cow_clone_for_write="not Clone and not COW; &mut printing advances target and formatter state in place, and consuming builders configure before output",
        semantic_flags="YAML stack is balanced at successful document boundaries; StringTarget finish validates UTF-8; no C FILE, raw buffer, or printer-note hmap is exposed",
        mutation_validity="each print step writes in order and returns the first io/unsupported/callback error; formatter state remains droppable after error and finish consumes only StringTarget printers",
        send_sync="no semantic Send/Sync promise; auto-traits follow Context (!Send + !Sync) and W",
        equality="no public equality",
        hashing="not hashed",
        iterator_lifetimes="print_ast_with mutably borrows callbacks only for that terminal computation",
        format_owner="printer is the sole multi-format/streaming owner; ordinary Display remains family-owned ISL text",
        rationale="Generic io::Write storage preserves streaming and errors without retaining C FILE/buffer duality or hidden notes.",
    ),
    entry(
        "stream::Value",
        "stream",
        "feature-gated exhaustive dynamic parse result replacing isl_obj vtables",
        "base enum variants are Value::{Val(Val), Set(Set<Dyn>), UnionSet(UnionSet<Dyn>), Map(Map<Dyn, Dyn>), UnionMap(UnionMap<Dyn, Dyn>), Schedule(Schedule<Dyn>)}; #[cfg(feature = \"polynomial\")] adds PwQPolynomial(PwQPolynomial<Dyn>), UnionPwQPolynomial(UnionPwQPolynomial<Dyn>), PwQPolynomialFold(PwQPolynomialFold<Dyn>), and UnionPwQPolynomialFold(UnionPwQPolynomialFold<Dyn>); C isl_obj_none/null becomes ParseError, while the unused isl_obj_int declaration and non-produced pw_multi_aff vtable do not create successful variants",
        context_ownership="each semantic variant owns its ordinary Context-bearing handle",
        cow_clone_for_write="Clone delegates to O(1) semantic handles and Integer; the enum itself is immutable",
        semantic_flags="tuple-bearing variants are deliberately Dyn; stream and polynomial remain independent features; no public tokenizer, token, or vtable state",
        mutation_validity="Value::parse selects exactly one completed variant or returns ParseError; polynomial input without the polynomial feature is a structured unsupported parse error; addition/printing dispatch is an exhaustive feature-aware match",
        send_sync="!Send + !Sync whenever a semantic variant is present",
        equality="no cross-variant equality contract",
        hashing="not Hash",
        parse_owner="stream feature dispatches syntax-format-core parsers without a second tokenizer",
        format_owner="exhaustive dispatch to the contained type/printer",
        feature="stream",
        rationale="The variants exactly cover successful isl_stream_read_obj results and make tool dispatch statically exhaustive without preserving C error sentinels.",
    ),
    entry(
        "PointIter<'a, 's, S>",
        "set::algorithms",
        "non-Clone lazy exact-point iterator tied to one source Set<S> or UnionSet<S> and one active cancellation scope",
        "private PointSource<'a, S>::Set(&'a Set<S>) or UnionSet(&'a UnionSet<S>) plus PointScanState::{Unstarted, UnionSets { sets: owned O(1)-clone member iterator, current: Option<SetScan> }, SetScan { disjoint: Set<S>, basic_index: usize, scan: BasicSetScan }, Done}; the iterator borrows its selected source and &'s CancelScope<'s> and yields owned Point<S>",
        public_generics="'a source lifetime, invariant 's cancellation lifetime, S: TupleSpec = Dyn",
        context_ownership="borrows the selected source handle and its matching active Context scope; yielded Points retain their own Context handles",
        cow_clone_for_write="not Clone; first advancement of a Set source O(1)-clones it before make_disjoint and compute_divs, while a UnionSet source O(1)-clones each member in its unspecified union iteration order before applying the same per-Set preparation; final scan state is owned",
        semantic_flags="Unstarted selects exactly one frozen source variant; each Set scan performs C's make_disjoint then compute_divs order exactly once; UnionSet traversal visits member Sets in unspecified hash order and each Set's basic sets/points in the normative scan order; Done is fused",
        mutation_validity="state advances only after a point is fully constructed; cancellation/quota unwinds through the borrowed scope without publishing partial state",
        send_sync="!Send + !Sync through borrowed Set/UnionSet, CancelScope, and scan state",
        variance="covariant in 'a, invariant in 's and S",
        equality="no equality contract",
        hashing="not a hash key",
        iterator_lifetimes="cannot outlive the selected &'a Set<S> or &'a UnionSet<S>, or the &'s CancelScope<'s>; Item is owned Point<S>",
        rationale="A final resumable form of both isl_set_foreach_point and isl_union_set_foreach_point preserves per-Set make-disjoint/div/scan ordering while making bounded traversal cancellation-safe and lifetime-checked.",
    ),
    entry(
        "Vertices<S>",
        "low_level::vertices",
        "opaque rational parametric vertex and chamber decomposition for BasicSet<S>",
        "TypedSetHandle<S, VerticesData>; data stores rational BasicSet<Dyn>, Vec<VertexRecord> where each record has parameter-domain BasicSet<Anonymous> and singleton BasicSet<Dyn>, plus Vec<ChamberRecord> where each chamber has Box<[usize]> vertex IDs and parameter-domain BasicSet<Anonymous>",
        public_generics="S: TupleSpec = Dyn",
        context_ownership="rational set, vertex records, and chambers retain one Context",
        cow_clone_for_write="Clone is O(1); completed decomposition is immutable",
        semantic_flags="vertex IDs are stable Vec indices; chamber IDs are valid and unique; activity domains are parameter-only; rational set retains source tuple S",
        mutation_validity="constructed privately in work buffers and published only when every singleton, activity domain, chamber index, and source-space equation validates",
        send_sync=SEMANTIC_TRAITS,
        variance="invariant in S",
        equality="no public equality",
        hashing=NO_HASH,
        iterator_lifetimes="vertices/cells borrow self and yield owned O(1) parent-backed Vertex<S>/Cell<S> handles; vertex iterator is ExactSizeIterator",
        feature="default",
        rationale="Contiguous records mirror C's final arrays while parent-backed views avoid copying chamber decomposition data.",
    ),
    entry(
        "Vertex<S>",
        "low_level::vertices",
        "owned stable vertex handle into a Vertices<S> decomposition",
        "Vertices<S> parent plus usize id and no duplicated vertex/domain payload",
        public_generics="S: TupleSpec = Dyn",
        context_ownership="parent Vertices owns the Context",
        cow_clone_for_write="Clone is O(1) by cloning parent handle and copying id; immutable",
        semantic_flags="id is always in bounds and identifies one singleton parametric vertex",
        mutation_validity="private constructor bounds-checks id; expression reconstructs MultiAff<Anonymous, S> from the final singleton exactly",
        send_sync=SEMANTIC_TRAITS,
        variance="invariant in S",
        equality="no public equality",
        hashing="not Hash",
        feature="default",
        rationale="This is the safe Rust equivalent of isl_external_vertex and preserves stable IDs without an extra allocation.",
    ),
    entry(
        "Cell<S>",
        "low_level::vertices",
        "owned stable chamber handle into a Vertices<S> decomposition",
        "Vertices<S> parent plus usize chamber index; active IDs and parameter domain remain in the parent's ChamberRecord",
        public_generics="S: TupleSpec = Dyn",
        context_ownership="parent Vertices owns the Context",
        cow_clone_for_write="Clone is O(1) by cloning parent handle and copying index; immutable",
        semantic_flags="chamber index and every referenced vertex ID are valid; domain is parameter-only",
        mutation_validity="private constructor bounds-checks chamber; vertices iterator reads the immutable ID slice and creates parent-backed Vertex handles",
        send_sync=SEMANTIC_TRAITS,
        variance="invariant in S",
        equality="no public equality",
        hashing="not Hash",
        iterator_lifetimes="vertices borrows the cell/parent ID slice and yields owned Vertex<S> handles",
        feature="default",
        rationale="A parent/index handle retains C cell semantics without duplicating its vertex ID array and domain.",
    ),
]


EXPECTED_TYPES = [item["type"] for item in ENTRIES]
REPLACED_TYPES = {"High-level value enums and focused errors"}
PUBLIC_COW = {
    "QPolynomial<S>", "Term<S>", "PwQPolynomial<S>", "UnionPwQPolynomial<S>",
    "QPolynomialFold<S>", "PwQPolynomialFold<S>", "UnionPwQPolynomialFold<S>",
    "ScheduleConstraints<S>", "Schedule<S>", "ScheduleNode<S>", "AstExpr / AstExprData",
    "AstNode / AstNodeData", "AstBuild", "AstPrintOptions", "UnionAccessInfo<S, A>",
    "UnionFlow<S, A>", "Vertices<S>", "Vertex<S>", "Cell<S>",
}
REQUIRED_API_TYPES = {
    "QPolynomial", "Term", "PwQPolynomial", "UnionPwQPolynomial", "QPolynomialFold",
    "PwQPolynomialFold", "UnionPwQPolynomialFold", "ScheduleConstraints", "Schedule",
    "ScheduleNode", "BandNode", "AstExpr", "AstNode", "AstBuild", "AstBuildCallbacks",
    "AstPrintOptions", "AstPrintCallbacks", "UnionAccessInfo", "UnionFlow", "Printer", "Value",
    "PointIter", "Vertices", "Vertex", "Cell",
}


def by_type(entries: list[dict[str, str]]) -> dict[str, dict[str, str]]:
    return {item["type"]: item for item in entries}


def require_fragments(
    errors: list[str], item: dict[str, str], field: str, fragments: tuple[str, ...]
) -> None:
    for fragment in fragments:
        if fragment not in item[field]:
            errors.append(f"{item['type']}: {field} missing {fragment!r}")


def validate(entries: list[dict[str, str]]) -> list[str]:
    schema: dict[str, Any] = json.loads(SCHEMA.read_text(encoding="utf-8"))["representations"]
    errors: list[str] = []
    types = [item.get("type") for item in entries]
    if types != EXPECTED_TYPES:
        errors.append("high representation type order/universe differs")
    if len(types) != len(set(types)):
        errors.append("high representation types are not unique")
    fields = set(schema["entry_fields"])
    for index, item in enumerate(entries):
        if set(item) != fields:
            errors.append(f"entry {index}: field set differs from schema")
        for field in fields:
            if not isinstance(item.get(field), str) or not item[field]:
                errors.append(f"entry {index}: {field} must be non-empty text")
        if item.get("status") != "FROZEN":
            errors.append(f"entry {index}: status must be FROZEN")

    indexed = by_type(entries)
    for type_name in PUBLIC_COW:
        item = indexed[type_name]
        if "!Send" not in item["send_sync"] or "!Sync" not in item["send_sync"]:
            errors.append(f"{type_name}: semantic handle must be !Send + !Sync")
        if "O(1)" not in item["cow_clone_for_write"]:
            errors.append(f"{type_name}: Clone must remain O(1)")
        if "<S" in type_name or "<S," in type_name:
            if "invariant" not in item["variance"]:
                errors.append(f"{type_name}: tuple descriptors must be invariant")
        for forbidden in ("Arc<", "Mutex<", "RwLock<", "unsafe", "#[repr"):
            if forbidden in item["private_payload"]:
                errors.append(f"{type_name}: forbidden payload token {forbidden}")

    poly_values = indexed["QPolynomialDim / PolynomialApproximation"]
    require_fragments(errors, poly_values, "private_payload", (
        "QPolynomialDim::{Param, In, Out, Div}", "PolynomialApproximation::{Lower, Neutral, Upper}",
    ))
    require_fragments(errors, indexed["FoldKind"], "private_payload", ("FoldKind::{Min, Max}",))
    ast_values = indexed["Descend / AstLoopType / AstOp / KindDowncastError<T, K>"]
    require_fragments(errors, ast_values, "private_payload", (
        "Descend::{Into, Skip}", "AstOp has exactly And, AndThen", "ZeroDivRemainder",
        "AddressOf", "value, expected, actual",
    ))
    require_fragments(errors, indexed["ScheduleError"], "private_payload", ("ScheduleError::UnableToCarryDependences",))
    require_fragments(errors, indexed["SeparationBounds / CallbackError<E>"], "private_payload", ("CallbackError<E>::{Callback(E), Unsupported",))
    require_fragments(errors, indexed["Format / YamlStyle / PrintError<E>"], "private_payload", ("PrintError<E>::{Io(io::Error)",))
    for type_name in ("QPolynomialDim / PolynomialApproximation", "FoldKind"):
        if indexed[type_name]["feature"] != "polynomial":
            errors.append(f"{type_name}: polynomial feature ownership is missing")
    for op in (
        "And", "AndThen", "Or", "OrElse", "Max", "Min", "Minus", "Add", "Sub", "Mul", "Div",
        "FloorDivQuotient", "PositiveDivQuotient", "PositiveDivRemainder", "ZeroDivRemainder",
        "Conditional", "Select", "Eq", "Le", "Lt", "Ge", "Gt", "Call", "Access", "Member", "AddressOf",
    ):
        if not re.search(rf"\b{op}\b", ast_values["private_payload"]):
            errors.append(f"AST values: missing AstOp::{op}")
    require_fragments(errors, indexed["PolyNode"], "private_payload", ("Constant { numerator", "Recursive { variable", "Vec<PolyNode>"))
    require_fragments(errors, indexed["PolyNode"], "semantic_flags", ("denominator=0", "NaN", "+infinity", "-infinity", "highest variable"))
    require_fragments(errors, indexed["QPolynomial<S>"], "coefficient_ordering", ("[parameters, input, output/set, local divisions]",))
    require_fragments(errors, indexed["QPolynomial<S>"], "div_ordering", ("[denominator, constant, parameters, input, output/set, all local divisions]", "denominator zero means unknown"))
    require_fragments(errors, indexed["Term<S>"], "private_payload", ("positive denominator", "Box<[usize]>",))
    require_fragments(errors, indexed["QPolynomialFold<S>"], "private_payload", ("FoldKind", "isl_fold_list sentinel is never representable"))
    require_fragments(errors, indexed["UnionPwQPolynomial<S>"], "private_payload", ("UnionData<PwQPolynomial<Dyn>>", "parameter-ignoring"))
    require_fragments(errors, indexed["ScheduleConstraints<S>"], "private_payload", ("exactly five", "validity, coincidence, condition, conditional_validity, proximity"))
    tree = indexed["ScheduleTree / ScheduleTreeKind / ScheduleChildren"]
    for kind in ("Band", "Context", "Domain", "Expansion", "Extension", "Filter", "Leaf", "Guard", "Mark", "Sequence", "Set"):
        if kind not in tree["private_payload"]:
            errors.append(f"schedule tree: missing {kind} kind")
    require_fragments(errors, tree, "private_payload", ("Unary(Option<ScheduleTree>)", "Unary(None) is C's implicit leaf"))
    require_fragments(errors, indexed["ScheduleNode<S>"], "private_payload", ("Vec<usize> child path", "cached current"))
    require_fragments(errors, indexed["ScheduleNode<S>"], "mutation_validity", ("atomically replace all three fields", "no stale cursor"))
    require_fragments(errors, indexed["Schedule borrowed/owned kind refinements"], "private_payload", ("exhaustive", "11 borrowed cases", "11 owned cases", "&'a ScheduleNode",))
    require_fragments(errors, indexed["AstExpr / AstExprData"], "private_payload", ("Op { op: AstOp", "Id(Id)", "Int(Val)"))
    require_fragments(errors, indexed["AstNode / AstNodeData"], "private_payload", ("Block", "If", "For", "User", "Mark", "else_node: Option", "degenerate: bool"))
    build = indexed["AstBuild"]
    require_fragments(errors, build, "private_payload", ("OnceCell<MultiAff", "OnceCell<Option<Set<Dyn>>>",))
    require_fragments(errors, build, "semantic_flags", ("callbacks are absent",))
    require_fragments(errors, build, "caches", ("success-only OnceCell", "tri-state", "checked-absent", "clears both"))
    require_fragments(errors, indexed["AstBuildCallbacks<'cb, E>"], "private_payload", ("six Option<Box<dyn FnMut", "at_each_domain", "create_leaf"))
    require_fragments(errors, indexed["AstBuildCallbacks<'cb, E>"], "mutation_validity", ("&mut sidecar", "never copied into AstBuild"))
    require_fragments(errors, indexed["AstPrintOptions"], "private_payload", ("Context", "does not allocate a vacuous payload"))
    require_fragments(errors, indexed["AstPrintCallbacks<'cb, E>"], "private_payload", ("for<'a> FnMut", "Result<Option<String>, E>"))
    require_fragments(errors, indexed["UnionAccessInfo<S, A>"], "private_payload", ("sink, must_source, may_source, kill", "ExecutionOrder::{Schedule"))
    require_fragments(errors, indexed["UnionFlow<S, A>"], "semantic_flags", ("full_must union non_must_may", "factor"))
    require_fragments(errors, indexed["Printer<W> / StringTarget"], "private_payload", ("W target", "yaml_stack", "HashMap<AstOp, String>"))
    require_fragments(errors, indexed["stream::Value"], "private_payload", ("base enum variants", "Val(Val)", "Schedule(Schedule<Dyn>)", "#[cfg(feature = \"polynomial\")]", "isl_obj_none/null becomes ParseError", "unused isl_obj_int"))
    require_fragments(errors, indexed["stream::Value"], "mutation_validity", ("polynomial input without the polynomial feature", "unsupported parse error", "feature-aware match"))
    require_fragments(errors, indexed["stream::Value"], "feature", ("stream",))
    require_fragments(errors, indexed["PointIter<'a, 's, S>"], "private_payload", ("PointSource", "&'a Set<S>", "&'a UnionSet<S>", "Unstarted", "UnionSets", "SetScan", "Done", "&'s CancelScope<'s>"))
    require_fragments(errors, indexed["PointIter<'a, 's, S>"], "semantic_flags", ("make_disjoint then compute_divs", "unspecified hash order", "normative scan order", "fused"))
    require_fragments(errors, indexed["Vertices<S>"], "private_payload", ("Vec<VertexRecord>", "Vec<ChamberRecord>", "Box<[usize]>"))
    require_fragments(errors, indexed["Vertex<S>"], "private_payload", ("Vertices<S> parent plus usize id",))
    require_fragments(errors, indexed["Cell<S>"], "private_payload", ("Vertices<S> parent plus usize chamber index",))

    with API.open(newline="", encoding="utf-8") as handle:
        rows = list(csv.DictReader(handle, delimiter="\t"))
    supported = "\n".join(
        row["target_type"] + " " + row["target_signature"]
        for row in rows if row["status"] == "SUPPORTED"
    )
    identifiers = set(re.findall(r"\b[A-Z][A-Za-z0-9_]*\b", supported))
    missing = sorted(REQUIRED_API_TYPES - identifiers)
    if missing:
        errors.append("high representation/API coverage missing: " + ", ".join(missing))
    return errors


def self_test() -> list[str]:
    failures: list[str] = []

    def mutate(type_name: str, field: str, transform: Callable[[str], str]) -> None:
        candidate = copy.deepcopy(ENTRIES)
        item = by_type(candidate)[type_name]
        item[field] = transform(item[field])
        if not validate(candidate):
            failures.append(f"mutation was accepted: {type_name}.{field}")

    mutate("Descend / AstLoopType / AstOp / KindDowncastError<T, K>", "private_payload", lambda x: x.replace("AstOp has exactly And, AndThen", "AstOp omits AndThen"))
    mutate("PolyNode", "semantic_flags", lambda x: x.replace("denominator=0", "denominator<0"))
    mutate("QPolynomial<S>", "coefficient_ordering", lambda x: x.replace("parameters, input", "input, parameters"))
    mutate("QPolynomial<S>", "div_ordering", lambda x: x.replace("denominator, constant", "constant, denominator"))
    mutate("Term<S>", "private_payload", lambda x: x.replace("positive denominator", "denominator"))
    mutate("QPolynomialFold<S>", "private_payload", lambda x: x.replace("isl_fold_list sentinel is never representable", "list is public"))
    mutate("ScheduleConstraints<S>", "private_payload", lambda x: x.replace("exactly five", "four"))
    mutate("ScheduleTree / ScheduleTreeKind / ScheduleChildren", "private_payload", lambda x: x.replace("Unary(None) is C's implicit leaf", "no implicit leaf"))
    mutate("ScheduleNode<S>", "mutation_validity", lambda x: x.replace("no stale cursor", "stale cursor allowed"))
    mutate("Schedule borrowed/owned kind refinements", "private_payload", lambda x: x.replace("11 borrowed cases", "10 borrowed cases"))
    mutate("AstNode / AstNodeData", "private_payload", lambda x: x.replace("else_node: Option", "else_node:"))
    mutate("AstBuild", "caches", lambda x: x.replace("tri-state", "boolean"))
    mutate("AstBuildCallbacks<'cb, E>", "mutation_validity", lambda x: x.replace("never copied into AstBuild", "copied into AstBuild"))
    mutate("AstPrintCallbacks<'cb, E>", "private_payload", lambda x: x.replace("for<'a> FnMut", "FnMut"))
    mutate("UnionAccessInfo<S, A>", "private_payload", lambda x: x.replace("ExecutionOrder::{Schedule", "Option<Schedule"))
    mutate("UnionFlow<S, A>", "semantic_flags", lambda x: x.replace("full_must union non_must_may", "non_must_may"))
    mutate("stream::Value", "private_payload", lambda x: x.replace("isl_obj_none/null becomes ParseError", "isl_obj_none becomes Value::None"))
    mutate("stream::Value", "private_payload", lambda x: x.replace("#[cfg(feature = \"polynomial\")]", "unconditionally"))
    mutate("PointIter<'a, 's, S>", "semantic_flags", lambda x: x.replace("make_disjoint then compute_divs", "compute_divs then make_disjoint"))
    mutate("PointIter<'a, 's, S>", "private_payload", lambda x: x.replace(" or UnionSet(&'a UnionSet<S>)", ""))
    mutate("Vertices<S>", "private_payload", lambda x: x.replace("Box<[usize]>", "raw pointer"))
    mutate("Cell<S>", "private_payload", lambda x: x.replace("usize chamber index", "copied chamber"))
    return failures


def document(entries: list[dict[str, str]]) -> dict[str, Any]:
    return {"ledger": "representations", "schema_version": 1, "representations": entries}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()

    errors = validate(ENTRIES)
    if errors:
        print("\n".join(errors), file=sys.stderr)
        return 1
    if args.self_test:
        failures = self_test()
        if failures:
            print("\n".join(failures), file=sys.stderr)
            return 1

    actual_document = json.loads(LEDGER.read_text(encoding="utf-8"))
    existing = actual_document.get("representations", [])
    owned = set(EXPECTED_TYPES)
    unowned = [item for item in existing if item.get("type") not in owned and item.get("type") not in REPLACED_TYPES]
    expected = document(unowned + ENTRIES)
    if args.write:
        LEDGER.write_text(json.dumps(expected, indent=2) + "\n", encoding="utf-8")

    actual = json.loads(LEDGER.read_text(encoding="utf-8"))
    actual_owned = [item for item in actual.get("representations", []) if item.get("type") in owned]
    if actual_owned != ENTRIES:
        print(f"{LEDGER}: owned high representation entries differ", file=sys.stderr)
        return 1
    mode = "wrote" if args.write else "verified"
    suffix = "; 21 semantic mutations rejected" if args.self_test else ""
    print(f"{mode} {len(ENTRIES)} frozen high representations{suffix}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
