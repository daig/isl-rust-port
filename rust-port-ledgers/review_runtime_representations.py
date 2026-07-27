#!/usr/bin/env python3
"""Review and write the frozen G07 runtime representation ledger entries."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
LEDGER = ROOT / "rust-port-ledgers" / "representations.json"
SCHEMA = ROOT / "rust-port-ledgers" / "schema.json"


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


ENTRIES = [
    entry(
        "Integer",
        "private::int",
        "private exact signed arbitrary-precision coefficient; never exposed by a public signature",
        "one rug::Integer behind a port-owned adapter implementing only required exact operations",
        mutation_validity="all mutation stays inside the adapter; normalize/demote after cancellation or gcd where profitable; no incomplete Rug computation escapes",
        equality="exact signed integer value",
        hashing="port-owned stable value hash compatible with exact equality; no backend hash leaks",
        parse_owner="private decimal/chunk parser used by syntax-format-core",
        format_owner="private exact decimal/chunk writer used by syntax-format-core",
        rationale="The deferred-evaluation decision fixes Rug/GMP for v1 while preserving a replaceable, port-owned coefficient boundary.",
    ),
    entry(
        "CowHandle<P>",
        "private::shared",
        "private universal opaque-handle mechanism; public concrete types never expose P or this generic",
        "Rc<P> where P: CloneForWrite",
        public_generics="private P only; no public generic object lattice",
        cow_clone_for_write="Clone is one Rc increment O(1); consuming mutation reuses unique Rc storage or calls P::clone_for_write exactly once before mutation",
        caches="payload-specific Cell/OnceCell slots declared by each representation entry",
        mutation_validity="clone_for_write preserves or clears each payload cache according to its frozen table; no implicit normalization, coalescing, or sorting",
        send_sync="!Send + !Sync through Rc and payload interior cells",
        variance="private and invariant in P so no public subtyping claim follows from phantom tuple descriptors",
        equality="delegated only to concrete public type contracts",
        hashing="delegated only to concrete public type contracts",
        rationale="One statically dispatched COW mechanism preserves O(1) handles and unique-owner mutation without exposing Rc or a generic public object hierarchy.",
    ),
    entry(
        "Context",
        "ctx",
        "allocation identity of Rc<ContextInner>; compatibility is one pointer comparison",
        "Rc<ContextInner> containing ContextOptions, IdInterner, OperationState, cached exact constants, and private allocation reuse state",
        context_ownership="root owner; every semantic payload stores a cloned Context so ContextInner drops after the last object",
        cow_clone_for_write="Context::clone is one Rc increment; ContextInner is intentionally interior-mutable and is never cloned for write",
        semantic_flags="none; no generic last-error or on-error mode",
        caches="weak Id interner entries, zero/one exact integer constants, and private allocation reuse state; cache contents never affect semantics",
        mutation_validity="typed option Cells may change at any time; operation frames are lexically pushed/restored; interner entries are inserted/expired without changing existing Id identity",
        send_sync="!Send + !Sync; one context universe is confined to one thread",
        equality="no public PartialEq; internal compatibility is Rc::ptr_eq",
        hashing="not public",
        parse_owner="Context::parse delegates to the requested family Parse implementation and syntax-format-core",
        rationale="This directly encodes C context lifetime, identity, mutable options, interning, and operation accounting without a global or borrowed context.",
    ),
    entry(
        "ContextOptions",
        "ctx::options",
        "private typed storage for every Context option accessor frozen in api.tsv",
        "one Cell<T> per final default option plus cfg(feature = \"polynomial\") bound-algorithm storage; no string-keyed map and no isl_arg overlay",
        context_ownership="stored once in ContextInner",
        mutation_validity="each accessor reads/writes only its dedicated typed slot; later subsystem implementation may consume but never relocate a slot",
        send_sync="!Sync through Cell; reachable only through !Send + !Sync Context",
        equality="not public",
        hashing="not public",
        rationale="Final slots prevent later schedule/AST/polynomial phases from changing Context layout or reintroducing command-line option machinery.",
    ),
    entry(
        "InactiveOptionError",
        "ctx::options",
        "the exact inactive Context option setter name exposed by setter()",
        "one private &'static str naming the rejected setter",
        mutation_validity="immutable Copy error value; construction records one static setter name and cannot mutate Context state",
        send_sync="Send + Sync; contains only a static string reference",
        equality="structural equality by setter name",
        format_owner="Display reports that the named option is inactive until its consuming algorithm is implemented",
        rationale="A focused error prevents inert option setters from appearing to succeed while preserving the rejected API name for callers.",
    ),
    entry(
        "ScheduleAlgorithm",
        "ctx::options",
        "closed typed schedule-algorithm option used by Context accessors",
        "fieldless enum ScheduleAlgorithm::{Isl, Feautrier}",
        mutation_validity="immutable Copy value; ContextOptions stores it in one dedicated Cell",
        send_sync="plain Copy enum; Context storage remains !Send + !Sync",
        equality="structural equality",
        hashing="structural hashing is allowed",
        rationale="A closed enum prevents arbitrary integer option values without coupling default builds to optional subsystems.",
    ),
    entry(
        "BoundAlgorithm",
        "ctx::options",
        "closed typed polynomial-bound algorithm option used only with the polynomial feature",
        "fieldless enum BoundAlgorithm::{Bernstein, Range}",
        mutation_validity="immutable Copy value; the feature-gated ContextOptions field stores it in one dedicated Cell",
        send_sync="plain Copy enum; Context storage remains !Send + !Sync",
        equality="structural equality",
        hashing="structural hashing is allowed",
        feature="polynomial",
        rationale="The polynomial feature owns both the enum definition and its Context option field, so default and stream-only builds do not name it.",
    ),
    entry(
        "OperationState",
        "ctx::cancel",
        "private per-Context operation accounting and active cancellation frame stack",
        "Cell<u64> cumulative checkpoints plus RefCell<Vec<OperationFrame>>; each frame stores limit baseline and optional CancelToken",
        context_ownership="stored once in ContextInner and borrowed only for a lexical operation checkpoint",
        semantic_flags="private unwind payload distinguishes quota/token cancellation from arbitrary panics",
        mutation_validity="nested frames charge child work to parents; every frame restores on success, user error, cancellation, or panic; sticky tokens are never reset",
        send_sync="!Send + !Sync with Context; cross-thread signaling occurs only through CancelToken",
        iterator_lifetimes="lazy unbounded work must borrow the matching invariant CancelScope",
        rationale="The final checkpoint mechanism lets later algorithms add cancellation from their first implementation without changing ordinary method signatures.",
    ),
    entry(
        "CancelToken",
        "ctx::cancel",
        "identity of one shared sticky cancellation flag",
        "Arc<AtomicBool> using acquire/release observation; no Context pointer",
        cow_clone_for_write="Clone is one Arc increment; cancel is an idempotent atomic store and the flag is never cloned for write",
        mutation_validity="false may transition to true exactly once semantically; no reset operation",
        send_sync="Send + Sync; the sole cross-thread runtime handle",
        equality="no public equality contract",
        hashing="not public",
        rationale="A context-free atomic token permits cancellation signaling without making any semantic object Send or Sync.",
    ),
    entry(
        "CancelScope<'scope>",
        "ctx::cancel",
        "unforgeable lexical capability tied to one active Context operation frame",
        "borrowed Context frame marker plus PhantomData<Cell<&'scope ()>>; user cannot construct or store beyond the closure",
        public_generics="invariant lexical lifetime 'scope only",
        context_ownership="borrows Context for the lexical call; never keeps it alive independently",
        mutation_validity="created only after frame push and invalid after guaranteed frame restoration",
        send_sync="!Send + !Sync",
        variance="invariant in 'scope",
        iterator_lifetimes="PointIter and future lazy unbounded iterators borrow the same 'scope and cannot escape it",
        rationale="The invariant capability prevents lazy cancellation-aware work from escaping the unwind boundary that converts private cancellation into Result.",
    ),
    entry(
        "Cancelled / CancelKind / ScopeError<E>",
        "ctx::cancel",
        "focused owned error values: quota limit or token cancellation, optionally separated from caller E",
        "plain enums/structs with CancelKind::{QuotaExceeded { limit }, TokenCancelled} and ScopeError::{Cancelled, User}",
        public_generics="E only on ScopeError<E>",
        mutation_validity="immutable owned error after construction",
        send_sync="Send/Sync exactly when E is Send/Sync; contains no Context",
        variance="ordinary covariance in E",
        equality="Cancelled and CancelKind support structural equality; ScopeError follows E only when useful",
        hashing="not required by v1 API",
        format_owner="Display/Error implementations in ctx::cancel",
        rationale="Focused errors replace the mutable C error slot and preserve user errors without catching unrelated panics.",
    ),
    entry(
        "Id",
        "id",
        "interned allocation identity; interning keys include Context, optional name, and optional IdToken",
        "Rc<IdInner> containing Context, Option<Rc<str>>, and Option<IdToken>; no application payload or type erasure",
        context_ownership="IdInner owns a cloned Context",
        cow_clone_for_write="immutable Rc handle; Clone is O(1), no mutation or clone-for-write path",
        caches="Context holds weak entries keyed by name, (name, token), or anonymous token; dead entries never keep an Id alive",
        mutation_validity="IdInner is immutable; plain anonymous construction is fresh and weak intern entries may be replaced after drop",
        send_sync="!Send + !Sync through branded Context and Rc",
        equality="PartialEq/Eq use pointer identity; false across contexts even for equal spelling and token",
        hashing="hash the same allocation identity used by Eq",
        parse_owner="not independently parsed; family parsers intern plain names in their target Context",
        format_owner="id module owns opaque Debug only; there is no ID Display or external text contract",
        rationale="Compact identity-only storage preserves native interning while owner-scoped HashMap<IdToken, T> registries own application data.",
    ),
    entry(
        "IdToken",
        "id",
        "opaque process-unique context-free identity salt with no public numeric access",
        "private NonZeroU64 minted by a process-global AtomicU64 using non-wrapping checked fetch_update",
        cow_clone_for_write="not a COW handle; Copy duplicates the scalar value with no allocation",
        mutation_validity="fresh advances the identity counter once; exhaustion panics permanently rather than wrapping",
        send_sync="Send + Sync; contains no Context or owner data",
        variance="not generic",
        equality="Eq compares the opaque identity token value",
        hashing="Hash uses the same opaque identity token value as Eq",
        iterator_lifetimes="not applicable",
        parse_owner="not parseable and not deserializable",
        format_owner="custom opaque Debug emits IdToken(..); no Display",
        rationale="The NonZeroU64 niche keeps Option<IdToken> scalar-sized while owner registries recover concrete data without core erasure.",
    ),
    entry(
        "IdArg<'a> / IntoIdArg<'a> / IntoName<'a>",
        "id",
        "sealed context-resolved argument vocabulary, not an isl semantic handle",
        "IdArg::{Id(Id), Name(Cow<'a, str>)}; sealed conversion traits for documented owned/borrowed strings and IDs",
        public_generics="covariant input lifetime 'a",
        context_ownership="none until a receiver or explicit Context resolves the argument",
        mutation_validity="immutable argument; resolution validates context or interns the name exactly once",
        send_sync="follows contained Id/Cow; no cross-thread guarantee is promised at semantic-operation boundaries",
        variance="covariant in 'a",
        equality="not public",
        hashing="not public",
        iterator_lifetimes="borrowed names remain valid only for the resolving call",
        rationale="A sealed enum supplies ergonomic strings without allowing context-free Id construction or silent cross-context re-interning.",
    ),
    entry(
        "Val",
        "val",
        "exact numeric value independent of Context identity, with f64-like NaN comparison semantics",
        "CowHandle<ValData>; ValData owns Context and ValKind::{Finite { num: Integer, den: Integer }, PosInf, NegInf, NaN}",
        context_ownership="ValData owns a cloned Context for new results and operand contract checks",
        coefficient_ordering="finite numerator signed; denominator strictly positive; gcd(abs(num), den)=1; zero is 0/1",
        cow_clone_for_write="Clone is O(1); consuming arithmetic reuses unique ValData or clone_for_write copies kind and exact integers; no cache fields",
        semantic_flags="ValKind is the complete special-value state; no sentinel integer encoding",
        mutation_validity="every finite result is normalized before publication; division by zero and NaN operands produce NaN; infinities follow frozen ISL value rules",
        send_sync="!Send + !Sync through Context/CowHandle",
        equality="PartialEq compares exact values across contexts; NaN is unequal to every value; PartialOrd returns None for NaN",
        hashing="Val does not implement Hash because its public equality is partial",
        parse_owner="val::syntax lowers a signed rational/infinity/NaN token through Parse under Context",
        format_owner="val writes canonical ISL numeric text through syntax-format-core; Debug adds the type wrapper",
        rationale="A port-owned normalized rational plus explicit special values preserves ISL behavior without exposing Rug Rational or backend types.",
    ),
    entry(
        "Lexer<'input>",
        "private::syntax::lexer",
        "private reusable context-free token/span stream; semantic objects remain family-owned",
        "borrowed UTF-8 input, byte cursor, one-based line/column tracker, and current token span",
        public_generics="input lifetime only; private type",
        mutation_validity="cursor advances monotonically and every emitted span is bounded by the original UTF-8 input",
        send_sync="private borrowed state; no public auto-trait promise",
        variance="covariant in 'input",
        iterator_lifetimes="tokens and borrowed lexemes cannot outlive input",
        parse_owner="private::syntax::lexer owns lexical tokens, spans, numeric literals, and names",
        rationale="A context-free lexer is reusable by every family parser and never retains Context or semantic objects.",
    ),
    entry(
        "Parser<'input>",
        "private::syntax::parser",
        "private reusable context-free parser state; semantic syntax and lowering remain family-owned",
        "Lexer<'input>, one-token lookahead, delimiter stack, parser context frames, and bounded checkpoint state",
        public_generics="input lifetime only; private type",
        mutation_validity="lookahead and delimiter/context stacks change transactionally; only explicit bounded checkpoints may restore parser position",
        send_sync="private borrowed state; no public auto-trait promise",
        variance="covariant in 'input",
        iterator_lifetimes="parser state and borrowed lexemes cannot outlive input",
        parse_owner="private::syntax::parser owns reusable grammar mechanics; family modules own syntax trees and lowering",
        rationale="A context-free reusable parser core avoids both C runtime fallback and a monolithic semantic AST that later phases would have to rewrite.",
    ),
    entry(
        "ParseError / SourceSpan / ParseErrorKind",
        "error",
        "owned structured parse failure with exact byte range and one-based line/column start/end",
        "ParseErrorKind plus SourceSpan and owned or shared source label/context stack; no Context error slot",
        mutation_validity="immutable after construction; parser frames add context before returning",
        send_sync="Send + Sync; contains no semantic Context or opaque handle",
        equality="structural equality for focused parser tests",
        hashing="not required",
        format_owner="error owns concise Display and std::error::Error source chaining",
        rationale="Structured owned spans make parser failures recoverable and testable without retaining a mutable Context error channel.",
    ),
    entry(
        "FormatSink<'a, W>",
        "private::format",
        "private canonical-format state shared by family Display implementations",
        "&'a mut W where W: fmt::Write + ?Sized, plus indentation and delimiter state",
        public_generics="private W: fmt::Write + ?Sized and borrowed sink lifetime",
        mutation_validity="writes advance monotonically; indentation/delimiter guards restore lexical state on fmt::Error",
        send_sync="private borrowed state; no public auto-trait promise",
        variance="invariant mutable sink lifetime",
        iterator_lifetimes="not applicable",
        format_owner="private::format owns canonical ISL sink mechanics; each family owns semantic ordering and Display; phase-8 Printer adapts rather than replaces it",
        rationale="The early sink supports canonical no-I/O-backedge formatting while leaving explicit format and io::Write policy to Printer.",
    ),
]

EXPECTED_TYPES = [item["type"] for item in ENTRIES]
REPLACED_TYPES = {"FormatSink<'a>", "Lexer<'input> / Parser<'input>", "IdUser<T>"}


def validate(entries: list[dict[str, str]]) -> list[str]:
    schema: dict[str, Any] = json.loads(SCHEMA.read_text(encoding="utf-8"))["representations"]
    errors: list[str] = []
    if [item.get("type") for item in entries] != EXPECTED_TYPES:
        errors.append("runtime representation type order/universe differs")
    expected_fields = set(schema["entry_fields"])
    for index, item in enumerate(entries):
        if set(item) != expected_fields:
            errors.append(f"entry {index}: field set differs from schema")
        for field in expected_fields:
            if not isinstance(item.get(field), str) or not item[field]:
                errors.append(f"entry {index}: {field} must be non-empty text")
        if item.get("status") != "FROZEN":
            errors.append(f"entry {index}: status must be FROZEN")
    by_type = {item["type"]: item for item in entries}
    if "rug::Integer" not in by_type["Integer"]["private_payload"]:
        errors.append("Integer: v1 Rug backend decision is missing")
    if "O(1)" not in by_type["CowHandle<P>"]["cow_clone_for_write"]:
        errors.append("CowHandle<P>: O(1) Clone is missing")
    if by_type["CancelToken"]["send_sync"] != "Send + Sync; the sole cross-thread runtime handle":
        errors.append("CancelToken: unique Send + Sync exception differs")
    for type_name, item in by_type.items():
        if type_name != "CancelToken" and type_name in ("Context", "Id", "Val", "CancelScope<'scope>"):
            if "!Send" not in item["send_sync"] or "!Sync" not in item["send_sync"]:
                errors.append(f"{type_name}: semantic runtime handle must be !Send + !Sync")
    if "Finite { num: Integer, den: Integer }" not in by_type["Val"]["private_payload"]:
        errors.append("Val: explicit normalized finite rational payload is missing")
    if "pointer identity" not in by_type["Id"]["equality"]:
        errors.append("Id: pointer-identity equality is missing")
    id_payload = by_type["Id"]["private_payload"]
    if "Rc<IdInner>" not in id_payload or "Option<IdToken>" not in id_payload:
        errors.append("Id: Rc<IdInner> and optional token storage are required")
    token = by_type["IdToken"]
    if "NonZeroU64" not in token["private_payload"] or "niche" not in token["rationale"]:
        errors.append("IdToken: NonZeroU64 niche representation is required")
    if "opaque" not in token["public_identity"] or "numeric access" not in token["public_identity"]:
        errors.append("IdToken: public scalar opacity is required")
    if token["send_sync"] != "Send + Sync; contains no Context or owner data":
        errors.append("IdToken: Send + Sync contract differs")
    if "Eq" not in token["equality"] or "Hash" not in token["hashing"]:
        errors.append("IdToken: Eq/Hash identity contract is missing")
    serialized_entries = json.dumps(entries)
    if "IdUser" in serialized_entries or "dyn Any" in serialized_entries:
        errors.append("runtime representations retain stale IdUser or dyn Any claims")
    if "invariant" not in by_type["CancelScope<'scope>"]["variance"]:
        errors.append("CancelScope: invariant lifetime is missing")
    context_payload = by_type["Context"]["private_payload"]
    for fragment in ("ContextOptions", "IdInterner", "OperationState"):
        if fragment not in context_payload:
            errors.append(f"Context: missing final runtime subsystem {fragment}")
    if "string-keyed map" not in by_type["ContextOptions"]["private_payload"]:
        errors.append("ContextOptions: typed dedicated-slot policy is missing")
    if "every frame restores" not in by_type["OperationState"]["mutation_validity"]:
        errors.append("OperationState: lexical restoration invariant is missing")
    if "context-free" not in by_type["Lexer<'input>"]["public_identity"] or "context-free" not in by_type["Parser<'input>"]["public_identity"]:
        errors.append("Lexer/Parser: context-free syntax boundary is missing")
    sink = by_type["FormatSink<'a, W>"]
    if "fmt::Write" not in sink["private_payload"]:
        errors.append("FormatSink: canonical formatting sink boundary is missing")
    return errors


def document(entries: list[dict[str, str]]) -> dict[str, Any]:
    return {"ledger": "representations", "schema_version": 1, "representations": entries}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    errors = validate(ENTRIES)
    if errors:
        print("\n".join(errors), file=sys.stderr)
        return 1
    actual_document = json.loads(LEDGER.read_text(encoding="utf-8"))
    existing = actual_document.get("representations", [])
    owned = set(EXPECTED_TYPES)
    unowned = [
        item for item in existing
        if item.get("type") not in owned and item.get("type") not in REPLACED_TYPES
    ]
    expected = document(ENTRIES + unowned)
    if args.write:
        LEDGER.write_text(json.dumps(expected, indent=2) + "\n", encoding="utf-8")
    actual = json.loads(LEDGER.read_text(encoding="utf-8"))
    actual_owned = [item for item in actual.get("representations", []) if item.get("type") in owned]
    if actual_owned != ENTRIES:
        print(f"{LEDGER}: owned runtime representation entries differ", file=sys.stderr)
        return 1
    print(f"{'wrote' if args.write else 'verified'} {len(ENTRIES)} frozen runtime representations")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
