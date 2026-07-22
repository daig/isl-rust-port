# Gate A audit remediation plan

**Status:** binding execution plan for the failed post-`G12` Gate A audit
**Date:** 2026-07-22
**Production implementation:** prohibited until this plan is complete and the repeat audit returns `PASS`

## 1. Purpose and authority

The stronger-model audit found that the recorded Gate A totals reproduce, but several required
relationships are incomplete or validated circularly. Gate A is therefore open again and `P0-00`
remains blocked.

This document defines the corrective work. It does not replace the architecture. Resolve conflicts
in this order:

1. current user instructions;
2. `rust-port-api-design.md`;
3. `rust-port-deferred-evaluations.md`;
4. `rust-port-migration-plan.md`;
5. this remediation plan;
6. `rust-port-migration-phases.json`;
7. `RUST_PORT_PROGRESS.md`;
8. C source, `c-dependency-map/`, `doc/user.pod`, and `doc/implementation.tex` as ground truth;
9. `rust/` as immutable cautionary/reference material only.

The C source remains normative for algorithms, exact arithmetic, invariants, ordering, caches,
rollback, termination, and performance-sensitive control flow. A C executable may be used only as
an external test oracle. Production Rust must never link to or invoke C isl.

## 2. Audit disposition

The earlier `G00` through `G12` evidence is historical and must remain recorded, but it does not
currently close Gate A. The following findings block Phase 0:

1. the public Rust API inventory omits required Rust-only definitions and contradicts the API design
   for `sccs_by`;
2. 38 of 83 representation rows do not literally resolve to a module in `modules.json`, and broad
   grouped rows conceal different owners or features;
3. `LocalSpace::div` and `LocalSpace::lifting` are assigned to Phase 1 although they require Phase-2
   `Aff` and `BasicMap` representations and algorithms;
4. oracle families reproduce coverage counts but several strategies lack an executable case,
   generator, operation, or semantic comparator; the native schedule comparator treats `Set`
   children as ordered contrary to the frozen protocol;
5. validators derive expected answers from the same hard-coded tables, ignore types appearing only
   in signatures, do not join representation modules to module owners, and do not derive signature
   dependency edges;
6. `rust-v2/Cargo.toml` declares neither `polynomial` nor `stream`, so `--all-features` is currently
   vacuous.

No expected count may be edited merely to make validation pass. Counts are consequences of corrected
artifacts.

## 3. Non-negotiable repair decisions

- Keep `api.tsv` as the one-row-per-C-candidate inventory. Its 3,433-candidate universe must not be
  polluted with synthetic C rows.
- Add a separate `rust-port-ledgers/rust_api.tsv` for public Rust definitions and operations that
  have no single supported C row as their canonical owner.
- Add explicit replacement IDs to excluded C rows that rely on an idiomatic Rust substitute.
- Treat the complete public surface as the union of supported `api.tsv` targets, `rust_api.tsv`, and
  structured public definitions owned by `modules.json`.
- Record public exports with name, kind, and feature; a module-level feature is not enough for a
  default module containing optional items.
- Resolve every representation row to exactly one recorded final module. Relabel to the real owner
  or add a genuinely intended final module; do not create one file per mismatch mechanically.
- Split every grouped representation that crosses modules, components, or Cargo features.
- Keep `LocalSpace` storage in Phase 1, but move methods that construct `Aff` or `BasicMap` to a final
  Phase-2 extension module. Never add a reverse component dependency.
- Keep `oracles.tsv` as a family summary and add executable case/template coverage underneath it.
- Keep all C helpers test-only and out of the production dependency graph.
- Validate semantics and cross-ledger relationships independently. Hard-coded totals are final
  snapshot assertions only.
- Do not create production placeholders, empty public API shells, temporary representations,
  compatibility aliases, runtime C fallbacks, or weaker APIs to evade the audit findings.

## 4. Repair packet graph

```text
GA-R00  Record audit disposition and remediation plan                 DONE by this documentation packet
  |
GA-R01  Close the complete public API contract
  |\
  | +-- GA-R03  Make oracle coverage executable
  +---- GA-R02  Repair representations, modules, dependencies, features
          \       /
           GA-R04  Replace circular validation
              |
           GA-R05  Full verification and repeat read-only audit
              |
           P0-00 may become READY only after GA-R05 returns PASS
```

`GA-R02` and `GA-R03` may run in parallel after `GA-R01`; their durable file ownership is disjoint
once the schema and public item IDs are frozen.

## 5. GA-R00 — record the failed audit

### Owned files

- `rust-port-gate-a-remediation.md`
- `RUST_PORT_PROGRESS.md`
- `RUST_PORT_GOAL.txt`

### Required state

- Gate A is open for remediation.
- `GA-R01` is the next ready packet.
- `P0-00` and every semantic implementation packet remain blocked.
- Original `G00`–`G12` evidence remains present and is explicitly identified as audit-invalidated
  closure evidence, not erased history.

### Acceptance

- The tracker, this document, and `/goal` prompt agree on the active packet and prohibition on Phase
  0 work.
- The `/goal` prompt points here rather than duplicating this plan.

## 6. GA-R01 — close the public API contract

### Owned files

- `rust-port-ledgers/schema.json`
- `rust-port-ledgers/api.tsv`
- new `rust-port-ledgers/rust_api.tsv`
- `rust-port-ledgers/extract_api.py`
- `rust-port-ledgers/review_runtime_api.py`
- `rust-port-ledgers/review_core_api.py`
- `rust-port-ledgers/review_high_api.py`
- `rust-port-ledgers/review_low_api.py`

### Schema

`rust_api.tsv` must contain at least:

```text
rust_item_id
namespace
item_kind
item_name
signature
receiver
ownership
fallibility
error_type
feature
module
component
phase
oracle_id
rationale
```

Add a semicolon-separated `replacement_ids` field to `api.tsv`. A supported C row may own multiple
Rust items where the design requires it; an excluded row may point to a real Rust substitute without
pretending the C compatibility entry point is supported.

`modules.json` public definitions will later be structured as:

```json
{"name": "BoundAlgorithm", "kind": "enum", "feature": "polynomial"}
```

### Required corrections

1. Update `isl_id_list_foreach_scc` so the frozen contract contains both:
   - `sccs_by`;
   - `try_sccs_by`.
2. Give every public signature type a canonical definition and owner, including:
   - `Parse`;
   - `ScopeError<E>`;
   - `BoundAlgorithm`;
   - `ScheduleAlgorithm`;
   - `PointIter<'a, 's, S>`;
   - `TupleMismatch`.
3. Freeze callback-sidecar constructors and their exact fallible/infallible composition.
4. Freeze the generic printer boundary rather than referring to it only in exclusion prose:
   - the public or sealed dispatch trait;
   - `Printer::print`;
   - per-value `write_to`;
   - target and callback error composition;
   - string and `io::Write` behavior.
5. Link every excluded per-type printer/list/compatibility operation to its actual replacement where
   one exists.
6. Ensure every public API example in `rust-port-api-design.md` resolves to a canonical ledger item.

### Independent acceptance

- The C candidate universe remains independently reproducible from configured installed headers.
- Every non-standard identifier in every public signature resolves to a generic parameter or exactly
  one public definition owner.
- Every Rust-only public item has one module, component, phase, feature, and oracle.
- Every excluded row either needs no replacement or links to an existing `rust_api.tsv` item.
- Both SCC variants and the exact printer/callback surfaces compile in a generated signature-only
  crate without unstable features or trait-coherence conflicts.
- No count is used as the source of expected membership.

## 7. GA-R02 — repair representation, module, dependency, and feature ownership

### Owned files

- `rust-port-ledgers/representations.json`
- `rust-port-ledgers/modules.json`
- `rust-port-ledgers/review_runtime_representations.py`
- `rust-port-ledgers/review_core_representations.py`
- `rust-port-ledgers/review_high_representations.py`
- `rust-port-ledgers/review_modules.py`
- `rust-port-migration-phases.json` only if a final component responsibility needs clarification
- `rust-v2/Cargo.toml`

### Representation and module repair

- Require an exact join from every `representations.json.module` to one `modules.json.module`.
- Map conceptual names to real destinations instead of preserving aliases such as
  `private::integer` versus `private::int` or `private::handle` versus `private::shared`.
- Decide whether `ctx::operation` is a real final private module. If so, record its file and owner;
  otherwise move its rows to the actual `ctx`/`ctx::cancel` owner.
- Split `High-level value enums and focused errors` into rows owned by their real polynomial, AST,
  schedule, printer, callback, and general error modules.
- Apply the same split to any other group crossing a module, component, or feature boundary.
- Add final contracts for missing exported values, errors, iterators, marker types, and traits. A
  trait has no runtime payload, but its sealing, associated types, coherence, and owner are still a
  frozen type contract.
- Freeze the real `PointIter` state and its invariant `Set`/`CancelScope` lifetimes before exposing
  the type. Do not defer its payload or use a temporary scanner representation.

### LocalSpace cut

Keep `LocalSpace` storage and division tables in `space-coefficients`, Phase 1. Move these rows to
`core-representations`, Phase 2:

- `isl_local_space_get_div` / `LocalSpace::div`;
- `isl_local_space_lifting` / `LocalSpace::lifting`.

The recommended final destination is:

```text
module:    space::local_relation
path:      src/space/local_relation.rs
component: core-representations
phase:     2
kind:      public-structural
```

Use another name only if it is demonstrably the existing module convention. Do not make Phase 1
depend on Phase 2.

### Cargo feature contract

Declare:

```toml
[features]
default = []
polynomial = []
stream = []
```

`stream` must not enable `polynomial`. Polynomial variants in stream values exist only when both
features are selected.

### Independent acceptance

- Zero representation rows refer to an unrecorded module.
- Every public definition has one owner and a feature-compatible type contract.
- Every planned `.rs` path has exactly one component owner.
- Signature-derived dependencies have no back-edge and are contained in the declared component
  closure.
- `LocalSpace::div` and `LocalSpace::lifting` are Phase-2 extension behavior with no temporary type.
- Default, polynomial-only, stream-only, and combined Cargo configurations are recognized.
- Representation, module, public-definition, and feature counts are recomputed from corrected
  artifacts.

## 8. GA-R03 — make oracle coverage executable

### Owned files

- `rust-port-ledgers/oracles.tsv`
- `rust-port-ledgers/oracle_protocol.md`
- new `rust-port-ledgers/oracle_cases.json`
- `rust-port-ledgers/review_oracles.py`
- `rust-port-ledgers/smoke_oracles.py`
- `port-completion/cases.json`
- `port-completion/reference_oracle.c`
- required test-only comparator/helper sources and their reference-build wiring

### Executable coverage manifest

Keep one summary row per oracle family. Add case or parameterized-template entries under it with:

```text
case_id
oracle_id
covered API/rust item IDs
driver kind and operation
fixture paths or a named generator
result kind and semantic comparator
expected success/error contract
feature set
```

A template may cover many related rows. Every supported C API row and every public Rust-only item
must resolve to at least one executable case/template in its assigned family. All fixture paths and
generators must exist.

Add a discovery command such as:

```text
isl_port_reference_oracle list
```

It must enumerate accepted evaluator operations and comparator kinds so validation can reject an
unknown operation without scraping source text.

### Required semantic comparators

- **Schedule:** exact recursive fields; `Set` children matched bijectively; `Sequence` children kept
  ordered. Reversed `Set` children must compare equal and reversed `Sequence` children unequal.
- **AST:** kind, operator, operands, annotations, and callback effects, distinct from generated-code
  byte comparison.
- **Polynomial:** polynomial, piecewise, union, fold, term, bound, and evaluation semantics, with
  unordered member matching where required.
- **Flow:** every must/may/full/false/no-source field by field name and mathematical map equality.
- **Printer:** exact bytes only for an explicitly selected format; semantic round trip otherwise;
  writer failure checked on the Rust side.
- **Stream:** exact successful `Value` variant followed by its family comparator; structured EOF,
  unsupported, and malformed errors.
- **Vertices:** chamber/domain incidence and semantic expression evaluation on representative
  parameter points.

### Rust-only profiles

Provide concrete test templates for:

- O(1) clone, unique mutation, and exactly-once shared clone-for-write;
- positive and negative tuple compilation;
- callback errors, early exit, borrowed sidecar lifetimes, and rejected reentrant mutable access;
- panic cleanup and resumed unwind;
- cancellation/quota checkpoints and nested restoration;
- independent and combined Cargo features.

### Independent acceptance

- Every assigned row/item has executable coverage metadata.
- Every referenced driver operation, comparator, fixture, and generator exists.
- No unresolved `generated ... edge matrix` prose remains.
- Smoke exercises every strategy and every special comparator class.
- C stderr wording and mutable C error codes never define the Rust error contract.
- All C execution remains test-only and out of process.

## 9. GA-R04 — replace circular validation

### Owned files

- `rust-port-ledgers/validate.py`
- all Gate A reviewer scripts as needed for cross-ledger checks
- schema mutation/self-test definitions

### Required independent checks

1. Reproduce the C candidate universe from configured installed headers.
2. Resolve identifiers appearing anywhere in public signatures, not only leading `target_type`
   names.
3. Validate all `rust_api.tsv` items and structured public definition owners.
4. Join every representation module to an exact final module and compatible feature.
5. Derive component edges from receiver, argument, return, callback, and private payload owners.
6. Check every exclusion replacement ID.
7. Check every oracle fixture, generator, operation, comparator, and coverage link.
8. Check actual Cargo features and their independence.
9. Compile a generated signature-only public surface on stable Rust 1.88.
10. Keep the immutable `rust/` fingerprint and production C/old-tree scans.

### Required semantic mutations

The self-tests must reject at least:

- removal of `sccs_by`;
- removal of the `Parse` or `ScopeError` owner;
- a representation module changed to a nonexistent name;
- a polynomial definition mislabeled as default;
- either LocalSpace Phase-1 back-edge;
- an unknown oracle operation, comparator, fixture, or generator;
- ordered comparison substituted for schedule `Set` children;
- `stream` made to imply `polynomial`;
- a count-preserving public-definition collision.

Each mutation must fail at the owning invariant, not only because a frozen count changed.

### Independent acceptance

- Reviewers no longer generate both the disputed artifact and its only expected answer from the same
  table.
- All semantic mutations are rejected for the intended reason.
- Totals are printed as corroborating output after membership and cross-ledger checks pass.

## 10. GA-R05 — full verification and repeat audit

Run the complete Gate A command set, including:

```sh
python3 rust-port-ledgers/extract_api.py
python3 rust-port-ledgers/review_runtime_api.py
python3 rust-port-ledgers/review_core_api.py
python3 rust-port-ledgers/review_high_api.py
python3 rust-port-ledgers/review_low_api.py
python3 rust-port-ledgers/review_runtime_representations.py
python3 rust-port-ledgers/review_core_representations.py --self-test
python3 rust-port-ledgers/review_high_representations.py --self-test
python3 rust-port-ledgers/review_modules.py --self-test
python3 rust-port-ledgers/review_oracles.py
python3 rust-port-ledgers/smoke_oracles.py
python3 rust-port-ledgers/validate.py --self-test
```

Run the real feature matrix:

```sh
cargo check --manifest-path rust-v2/Cargo.toml --no-default-features
cargo check --manifest-path rust-v2/Cargo.toml --no-default-features --features polynomial
cargo check --manifest-path rust-v2/Cargo.toml --no-default-features --features stream
cargo check --manifest-path rust-v2/Cargo.toml --all-features
cargo test --manifest-path rust-v2/Cargo.toml --all-features
cargo tree --manifest-path rust-v2/Cargo.toml -e all
```

Also run:

- the generated public API signature check on stable Rust 1.88;
- Python bytecode compilation with `PYTHONPYCACHEPREFIX` under `/tmp`;
- the immutable `rust/` fingerprint check;
- production C/FFI/reference-executable scans;
- `git diff --check`.

Then perform a new rigorous read-only audit against the same authority order. `GA-R05` is complete
only if that audit returns `PASS`, all evidence and new derived totals are recorded, and no blocking
finding remains.

## 11. Gate A re-close checklist

Gate A may close only when all are true:

- [x] the C candidate universe is independently reproducible;
- [x] the supported/excluded decision for every C row remains design-backed;
- [x] both SCC functions and every Rust-only public API are frozen;
- [x] every public signature identifier has one definition owner;
- [x] every public type/trait has a final feature-compatible contract;
- [x] every representation names one recorded final module;
- [x] every final file has one component owner;
- [x] no signature or implementation dependency points backward;
- [x] `polynomial` and `stream` exist and remain independent;
- [x] every supported/API-only item maps to executable oracle coverage;
- [x] schedule, AST, polynomial, flow, printer, stream, and vertices use the required semantic
      comparators;
- [x] Rust-only COW, tuple, callback, lifetime, panic, and cancellation checks are concrete;
- [x] validators reject semantic, count-preserving mutations;
- [x] the generated public surface compiles on stable Rust 1.88;
- [x] production has no C, FFI, reference-executable, or old-tree dependency;
- [x] `rust/` still matches its frozen content fingerprint;
- [x] the repeat independent audit returns `PASS`.

Closure is recorded in corrected `G12` and `GA-R05`; `P0-00` is `READY`.

## 12. Forbidden shortcuts

- Do not patch expected totals before correcting membership and ownership.
- Do not preserve 83 representations or 117 modules if correct splitting changes those derived
  counts.
- Do not add 38 arbitrary modules simply to satisfy a literal join.
- Do not move Phase-2 representations earlier or add a Phase-1 dependency on them.
- Do not replace semantic comparison with text equality or incidental printer order.
- Do not sort schedule `Sequence` children while fixing unordered `Set` children.
- Do not add temporary production stubs so signature checks compile.
- Do not expose raw C compatibility APIs, unsafe public plumbing, or runtime C fallback.
- Do not start `P0-00` on a conditional or partial Gate A result.

## 13. Handoff rule

At every continuation:

1. read this document and `RUST_PORT_PROGRESS.md`;
2. verify the active packet against repository state;
3. work only on the first dependency-ready `GA-R*` packet and its declared files;
4. exercise that packet's acceptance criteria;
5. record exact evidence, decisions, and status;
6. immediately advance to the next ready remediation packet;
7. keep all Phase-0 work blocked until the final repeat audit says `PASS`.
