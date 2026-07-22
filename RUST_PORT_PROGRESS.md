# Rust isl port implementation progress

This is the live execution queue and handoff record for the fresh Rust port. It tracks state and
proof; it does not redefine architecture. Update it in the same work packet that changes status.

## Current state

| Field | Value |
|---|---|
| Last updated | 2026-07-21 |
| Implementation root | `rust-v2/` |
| Immutable reference | `rust/` — read-only; never edit, move, or import as production code |
| Current gate | Gate A — mandatory design freeze |
| In progress | `G02` (`RuntimeApiG02`), `G03` (`CoreApiG03`), `G04` (`HighApiG04`), `G05` (`LowApiG05`), and `G11` (`OracleG11`) in isolated worktrees |
| Next ready packet | none — every packet made ready by `G01` is in progress |
| Last completed packet | `G01` |
| Blockers | none |
| Closed implementation phases | 0 of 10 |

The durable implementation boundary is `G01`. Commit `86f64535` checkpoints the verified Gate-A
baseline. The five disjoint lanes made ready by `G01` are active in isolated worktrees; integration
will merge and re-verify one completed packet at a time. Gate A must close before implementing
phase-0 runtime behavior.

## Authority and conflict order

When sources disagree, use this order:

1. Current user instructions.
2. `rust-port-api-design.md` — authoritative public Rust semantics and v1 decisions.
3. `rust-port-deferred-evaluations.md` — records fixed v1 dispositions; its alternatives are not open
   implementation choices.
4. `rust-port-migration-plan.md` — logical sequencing, stable cross-phase contracts, gates, and
   no-rewrite rules.
5. `rust-port-migration-phases.json` — machine-readable component dependencies and C anchors.
6. This file — current status, packet ownership, evidence, and handoff state.
7. `c-dependency-map/`, C source, `doc/user.pod`, and `doc/implementation.tex` — behavioral and
   implementation evidence.
8. `rust/` — read-only cautionary/reference implementation; never an architectural authority.

`CLAUDE.md` and repository/tooling rules remain mandatory.

## Non-negotiable execution rules

- All new production Rust work goes under `rust-v2/`.
- Do not modify `rust/`; do not depend on it, copy its temporary architecture wholesale, or retain
  compatibility shims for its accidental public surface.
- Gate A must close before phase-0 semantic implementation begins. Workspace and test-harness
  scaffolding may be created during Gate A, but it must expose no placeholder API.
- If a method is callable, it has real semantics. No mocks, fake algorithms, canned answers,
  `todo!`, `unimplemented!`, reachable placeholder panics, or runtime C fallback.
- C isl is an external test oracle only. The production crate never links to or invokes it.
- Freeze final ownership, tuple equations, errors, COW, caches, coefficient ordering, cancellation,
  parsing, and formatting ownership before their first implementation.
- No implicit normalization, coalescing, or sorting.
- Implement by target capability/function SCC, not by C translation unit.
- Verify every completed packet through its observable acceptance criteria. Tests defend behavior,
  invariants, and real error boundaries—not source text or scaffolding.
- After marking a packet `DONE`, immediately select and start the next dependency-ready packet. A
  progress report is not a stopping point unless the work is genuinely blocked.

## Tracker protocol

### Status vocabulary

| Status | Meaning |
|---|---|
| `READY` | All dependencies are `DONE`; may be started now. |
| `IN_PROGRESS` | Actively owned in the named integration branch/worktree. |
| `BLOCKED` | Waiting on listed packet dependencies or a concrete external prerequisite. |
| `DONE` | Acceptance criteria were exercised and evidence is recorded below. |
| `DROPPED` | Explicitly removed by a user decision, with the decision recorded. |

### Starting a packet

Before editing:

1. Read the packet, its ledger rows, governing design sections, C anchors, and prerequisite evidence.
2. Change its status to `IN_PROGRESS`, record owner/worktree, and update **Current state**.
3. Confirm its files are final destinations and do not overlap another active packet.
4. If the packet discovers a contract gap, stop implementation and repair Gate A/the owning earlier
   contract first. Do not bridge the gap with a temporary API or representation.

### Completing a packet

A packet is `DONE` only when:

1. Its listed production behavior is complete; no reachable stub remains.
2. Its narrow smoke path and required differential/property/compile-time checks pass.
3. Public API rows, representation/cache effects, cancellation points, and dependency ownership match
   the ledgers.
4. Evidence is appended to **Evidence log** with exact commands/scenarios and observed result.
5. Decisions or intentional graph cuts are appended to **Decision log**.
6. The packet row, summary counts, current packet, and next ready packet are updated together.

Then immediately begin the next ready packet. When several packets become ready, choose the earliest
packet on the serial spine unless the active phase explicitly declares parallel lanes.

### Parallel worktrees

- One integration owner controls shared manifests, root exports, representation declarations, macro
  definitions, and ledger reconciliation.
- Cut worktrees only after their shared prerequisite packet is merged and verified.
- Use subagents for declared disjoint components within a layer when parallel execution is effective;
  isolate each lane in its own Git worktree.
- Each worktree owns exact files, API-ledger rows, C symbols/SCCs, and acceptance checks.
- Worktrees may not invent mocks or local compatibility layers to avoid waiting on a prerequisite.
- Merge one completed packet at a time, re-run its smoke path after integration, then delete the
  worktree. Do not carry long-lived divergent worktrees across a gate.
- Formal top-level concurrency is narrow until phase 6. Practical lane caps are recorded in the
  roadmap below; they are coordination limits, not completion requirements.

## Fixed development paths

Gate `G00` creates these paths; names are frozen for the implementation effort:

```text
rust-v2/                         fresh single-crate implementation
├── Cargo.toml
├── src/                         final production module destinations only
├── tests/                       Rust behavior/differential/compile-fail tests
└── examples/                    added only with real APIs

rust-port-ledgers/               machine-checked design-freeze artifacts
├── api.tsv                      one supported/excluded decision per C API candidate
├── representations.json         final public type and private payload/cache contracts
├── modules.json                 final module/component ownership and allowed dependencies
├── oracles.tsv                  observable contract and oracle strategy per API family/row
├── schema.json                  frozen machine-readable schemas and inventory contract
├── extract_api.py              reproducible C-header/interface candidate extractor
└── validate.py                 deterministic cross-ledger and coverage validator
```

The ledger validator is development tooling, not production runtime code. Generated or extracted
inputs must be reproducible from checked-in C headers/interface metadata and the dependency map.

## Gate A — mandatory design freeze

**Objective:** close the four prerequisites in `rust-port-migration-plan.md` §3 before semantic code:
complete API, representation, dependency, and oracle ledgers.

The 717-function exported universe is an inventory source, not an automatic supported count. Every
candidate must resolve to exactly one supported target row or an explicit design-backed exclusion;
template/macro instantiations and deliberately low-level surfaces are included in reconciliation.

### Gate A queue

| ID | Status | Depends on | Lane | Deliverable and acceptance |
|---|---|---|---|---|
| `G00` | `DONE` | — | integration | Create `rust-v2/` and `rust-port-ledgers/`. Scaffold one safe Rust 2024 crate named `isl`, Rust 1.88 baseline, with no public placeholder modules or methods. Add ledger file headers/schemas. `cargo check --manifest-path rust-v2/Cargo.toml` passes; `rust/` is untouched. |
| `G01` | `DONE` | `G00` | integration | Freeze ledger schemas and the extracted API candidate universe. `api.tsv` fields cover C symbols/source, target item/signature, ownership, tuple equation/weakening, fallibility/error, alignment, callbacks, feature, component/phase, oracle, status, and rationale. Validator rejects duplicate or unclassified candidates. |
| `G02` | `IN_PROGRESS` | `G01` | API-runtime | Populate and review API rows for `ctx`, `id`, `val`, `tuple`, and `space`, including all final option accessors, refinements, equality exceptions, and runtime-only literal policy. |
| `G03` | `IN_PROGRESS` | `G01` | API-core | Populate and review API rows for `aff`, `set`, `map`, `union_map`, and their concrete multi/piecewise/union template instantiations. Record every tuple equation, consuming/borrowing receiver, parameter-alignment rule, and low-level split. |
| `G04` | `IN_PROGRESS` | `G01` | API-high | Populate and review API rows for `polynomial`, `schedule`, `ast`, `flow`, `printer`, and `stream`, including callback sidecars, user errors, feature gates, and superseded flow exclusions. |
| `G05` | `IN_PROGRESS` | `G01` | API-low | Populate `low_level` rows and reconcile deprecated, redundant C file/stream, `_si`/`_ui`/`_val`, copy/free, sentinel, and other deliberate exclusions. Every exclusion cites the governing design rule. |
| `G06` | `BLOCKED` | `G02`, `G03`, `G04`, `G05` | integration | Reconcile the complete API universe. No duplicate target ownership, unsupported row without rationale, unassigned template instance, premature `try_`, public generic object lattice, or accidental old-Rust compatibility item remains. |
| `G07` | `BLOCKED` | `G02` | repr-runtime | Freeze final `Context`, options, cancellation, error, Id/interner/payload, Val, private integer adapter, COW handle, parser-core, and format-core representations and invariants. |
| `G08` | `BLOCKED` | `G03`, `G07` | repr-core | Freeze tuple/space/coefficient/div ordering and final Aff/basic-relation/relation/composite payloads. Enumerate all semantic flags, sample/hull/normalized/disjoint caches, clone-for-write behavior, and mutation validity transitions. |
| `G09` | `BLOCKED` | `G04`, `G05`, `G07` | repr-high | Freeze polynomial, schedule/tree/node, AST/view/sidecar, flow, printer/stream, and low-level final shapes, feature ownership, iterator lifetimes, and cache/callback rules. |
| `G10` | `BLOCKED` | `G06`, `G07`, `G08`, `G09` | integration | Populate `modules.json`: every final file/module has one component owner and only declared prerequisites from `rust-port-migration-phases.json`. Record final structural versus algorithm submodules so later impl blocks need no relocation. |
| `G11` | `IN_PROGRESS` | `G01` | oracle | Define and smoke-test the external C-oracle protocol. Reuse C corpus/evidence where valid, but create no production dependency. Specify semantic comparison for unordered unions, textual context transfer, focused Rust errors, allocation/COW checks, tuple compile tests, and cancellation. Populate `oracles.tsv`. |
| `G12` | `BLOCKED` | `G06`, `G08`, `G09`, `G10`, `G11` | integration | Implement and run `validate.py`. It proves complete candidate classification, unique target ownership, representation coverage for every public handle, valid phase/module dependencies, an oracle for every supported row/family, and no forbidden old-tree/production-C dependency. Record exact counts and close Gate A. |

### Active packet ownership

| Packet | Owner | Worktree mode | Exact durable ownership |
|---|---|---|---|
| `G02` | `RuntimeApiG02` | isolated | `api.tsv` rows with `review_lane=API-runtime` |
| `G03` | `CoreApiG03` | isolated | `api.tsv` rows with `review_lane=API-core` |
| `G04` | `HighApiG04` | isolated | `api.tsv` rows with `review_lane=API-high` |
| `G05` | `LowApiG05` | isolated | `api.tsv` rows with `review_lane=API-low` |
| `G11` | `OracleG11` | isolated | `oracles.tsv` and dev/test-only oracle protocol artifacts |

### Gate A parallel schedule

- Serial: `G00 → G01`.
- First fan-out after `G01`: `G02`, `G03`, `G04`, `G05`, and `G11` may use separate
  worktrees because their row/file ownership is disjoint.
- Representation work follows its family API rows: `G07`; then `G08` and `G09` where dependencies
  allow.
- Serial integration: `G06 → G10 → G12`, with `G12` also waiting for the oracle and representation
  branches.

No phase-0 semantic implementation may be used to settle an unresolved Gate A decision.

## Phase 0 — semantic substrate

**Status:** `BLOCKED` on `G12`.

**Gate:** the phase-0 requirements in `rust-port-migration-plan.md` §6: real integer/COW/runtime/
parser/format behavior, numeric and C-differential Val proof, context/interner proof, COW allocation
proof, cancellation proof, and parser span/error proof.

### Phase 0 queue

These packets become `READY` only after `G12` is `DONE`.

| ID | Status | Depends on | Lane | Deliverable and acceptance |
|---|---|---|---|---|
| `P0-00` | `BLOCKED` | `G12` | integration | Reconcile the scaffold with the frozen module/dependency ledger. Add only final private module destinations and crate attributes; no empty public API shells. Baseline check/test passes. |
| `P0-01` | `BLOCKED` | `P0-00` | substrate-int | Implement the private Rug/GMP integer adapter and complete phase-0 exact arithmetic vocabulary: assignment/reuse, add/sub/mul, addmul/submul, gcd/lcm, exact/floor/ceiling/truncating division/remainder, comparison/sign/divisibility/hash, parse, and format. Differential/property tests pass. |
| `P0-02` | `BLOCKED` | `P0-00` | substrate-cow | Implement the final private O(1)-clone COW handle and `clone_for_write`/cache policy. Prove refcount-only clone, unique in-place mutation, shared copy-on-write, context retention, and intended `!Send + !Sync` behavior without exposing representation internals. |
| `P0-03` | `BLOCKED` | `P0-00` | substrate-graph | Implement `sccs_by` and `try_sccs_by` with deterministic contract tests, callback error propagation, and no stored/dynamic callback dispatch. |
| `P0-04` | `BLOCKED` | `P0-01`, `P0-02` | runtime | Implement final Context identity/lifetime, typed option storage, focused foundational errors, operation nesting, quotas, cancellation token/scope, and checkpoint semantics. Exercise context identity and nested cancellation/quota behavior. |
| `P0-05` | `BLOCKED` | `P0-04` | runtime-id | Implement final Id interning, name/equality/hash, O(1) handle behavior, typed `Any` payload ownership/downcast, `IdArg`, and `IntoIdArg`. Test interning, context locality, payload lifetime, and failed downcasts. |
| `P0-06` | `BLOCKED` | `P0-01`, `P0-04` | runtime-val | Implement final Val and `IntoVal`, including finite normalized rationals, infinities, NaN propagation/comparison, exact arithmetic, conversion boundaries, parsing, and ISL Display. Differential tests cover C Val semantics and edge cases. |
| `P0-07` | `BLOCKED` | `P0-01`, `P0-04` | syntax | Implement reusable tokenizer/parser state, source spans, family-lowering seam, `Parse`, and exact `ParseError` ownership. Test tokenization, nesting, numeric lexemes, positions, malformed input, and context-bound lowering without a monolithic future-family enum. |
| `P0-08` | `BLOCKED` | `P0-04` | format | Implement the private default ISL-format sink/trait contract used by family `Display` implementations. Test write/error propagation and prove it does not pre-commit the late multi-format Printer representation. |
| `P0-09` | `BLOCKED` | `P0-03`, `P0-05`, `P0-06`, `P0-07`, `P0-08` | integration | Wire only completed root exports, run the phase-0 smoke scenario, full phase-0 Rust/differential suite, ledger/dependency validator, prohibited-stub scan, and production-link check. Record evidence and close phase 0. |

### Phase 0 parallel schedule

- After `P0-00`: `P0-01`, `P0-02`, and `P0-03` are independent, but use at most two code
  worktrees unless there are three active implementers.
- Merge integer and COW before `P0-04`.
- After Context: `P0-05`, `P0-06`, `P0-07`, and `P0-08` have separate leaf ownership; cap practical
  concurrency at two to preserve integration focus.
- `P0-09` is serial integration. A packet may consist of several small commits; phase atomicity means
  no incomplete capability is declared done, not one giant commit.

## Long-range gate roadmap

Only Gate A and the next implementation phase are expanded into executable packets. Before closing a
phase, derive the following phase's packet rows from `api.tsv`, function SCCs, and component
prerequisites, then validate them before implementation. This keeps the live queue concrete without
maintaining a speculative duplicate of the migration plan.

| Gate | Status | Direct prerequisite | Planned practical lanes | Completion source |
|---|---|---|---:|---|
| Gate A — design freeze | `ACTIVE` | none | 5 inventory lanes after schema | Migration plan §3 |
| Phase 0 — semantic substrate | `BLOCKED` | Gate A | 1–2 | Migration plan phase 0 |
| Phase 1 — spaces/coefficient model | `BLOCKED` | Phase 0 | 2: tuple/space and vector/matrix, then LocalSpace integration | Migration plan phase 1 |
| Phase 2 — core representations | `BLOCKED` | Phase 1 | 1 code lane, optional oracle lane | Migration plan phase 2 |
| Phase 3 — composite lattice | `BLOCKED` | Phase 2 | 2 after shared macro/storage foundation | Migration plan phase 3 |
| Phase 4 — feasibility/normalization | `BLOCKED` | Phase 3 | 1 atomic kernel lane | Migration plan phase 4 |
| Phase 5 — Presburger completion | `BLOCKED` | Phase 4 | 3: PIP/ILP, closure, independent analyses | Migration plan phase 5 |
| Phase 6 — high-level models | `BLOCKED` | Phase 5 | 2: polynomial and AST→schedule | Migration plan phase 6 |
| Phase 7 — engines | `BLOCKED` | required phase-6 models | 3: flow, scheduler, AST codegen | Migration plan phase 7 |
| Phase 8 — tool I/O | `BLOCKED` | polynomial + AST codegen/models | 2: output and dynamic input | Migration plan phase 8 |
| Phase 9 — CLI/full validation | `BLOCKED` | each consumed subsystem | 4–7 after shared CLI conventions | Migration plan phase 9 |

Component prerequisites, not phase numbers alone, control safe pipelining after phase 5. For example,
flow/scheduler/AST-codegen need the finished schedule/AST/core models but not polynomial. Full gate
closure still requires every component assigned to that gate.

## Evidence log

Append concise, exact proof. Never replace observed output with an expectation.

| Date | Packet | Command or exercised scenario | Observed result |
|---|---|---|---|
| 2026-07-21 | `G00` | `cargo check --manifest-path rust-v2/Cargo.toml` | Passed; safe empty `isl` library compiled on the Rust 1.88 baseline manifest. |
| 2026-07-21 | `G00` | `python3 rust-port-ledgers/validate.py` | Passed: `api.tsv=0`, `oracles.tsv=0`, `representations.json=0`, `modules.json=0`; all headers and containers matched schema v1. |
| 2026-07-21 | `G00` | Placeholder/public-surface scan `\bpub\b|todo!|unimplemented!|panic!` over `rust-v2/src` | No matches; packet writes were confined to new `rust-v2/` and `rust-port-ledgers/` paths, leaving `rust/` untouched. |
| 2026-07-21 | `G01` | `python3 rust-port-ledgers/extract_api.py --write` followed by `python3 rust-port-ledgers/extract_api.py` | Wrote and independently reproduced 3,433 candidates: 1,112 curated binding exports, 14 annotated non-binding rows, 2,307 public low-level rows; lane counts runtime 431, core 1,932, high 879, low 191. |
| 2026-07-21 | `G01` | `python3 rust-port-ledgers/validate.py --allow-unclassified` | Passed frozen schema/inventory validation with exactly 3,433 intentionally unclassified rows and empty downstream ledgers. |
| 2026-07-21 | `G01` | `python3 rust-port-ledgers/validate.py` | Rejected the live inventory with status 1 and reported all 3,433 unclassified candidates, proving complete-mode rejection. |
| 2026-07-21 | `G01` | Alternate `api.tsv` containing a duplicate `isl_access_info_add_source`, validated with `--allow-unclassified --api` | Rejected with status 1; reported duplicate `candidate_id`, duplicate `c_symbol`, and count 3,434 instead of 3,433. |
| 2026-07-21 | Gate A state audit | Re-ran `cargo check --manifest-path rust-v2/Cargo.toml`, `python3 rust-port-ledgers/extract_api.py`, and `python3 rust-port-ledgers/validate.py --allow-unclassified`; inspected every lane's decision fields and all downstream ledgers. | `G00` and `G01` still pass. All 3,433 candidates remain `UNCLASSIFIED`; runtime 431, core 1,932, high 879, and low 191 each have zero populated decision fields. Representations, modules, and oracles are empty, so no partial `G02`–`G05` or `G11` deliverable survives. |
| 2026-07-21 | Gate A worktree baseline | Ran `git worktree list --porcelain` and focused `git status --short` over the port authorities and artifacts. | Only the main worktree exists. The authority documents, `rust-v2/`, `rust-port-ledgers/`, and this tracker are untracked, so a new Git worktree cannot inherit the verified `G00`/`G01` baseline until it is checkpointed. |
| 2026-07-21 | Gate A worktree baseline | `cargo check --manifest-path rust-v2/Cargo.toml`; `python3 rust-port-ledgers/extract_api.py`; `python3 rust-port-ledgers/validate.py --allow-unclassified`; checkpoint commit `86f64535` | All checks passed with 3,433 reproducible unclassified candidates; the authority stack, ledgers, and empty safe crate were committed, resolving the fan-out blocker. |

## Decision log

| ID | Date | Decision | Reason/evidence |
|---|---|---|---|
| `D001` | 2026-07-21 | New implementation root is `rust-v2/`; `rust/` remains immutable reference. | User requirement and migration plan lines 8–11. |
| `D002` | 2026-07-21 | Track phase gates but schedule work by direct component dependencies. | Component DAG permits controlled later parallelism without destabilizing prerequisites. |
| `D003` | 2026-07-21 | Expand only the active gate and its immediate successor into executable packets. | Keeps this file operational and avoids duplicating the detailed migration plan. |
| `D004` | 2026-07-21 | Use a serial integration spine with worktrees only for declared disjoint lanes. | Early representations and phase-4 algorithms are tightly coupled; phases 6–9 expose real fan-out. |
| `D005` | 2026-07-21 | Keep the Gate-A crate root API-empty and forbid unsafe code; make the initial ledger validator enforce the real container/header contracts immediately. | Satisfies `G00` without exposing placeholders; later Gate-A packets extend the validator rather than replacing a no-op. |
| `D006` | 2026-07-21 | Define the candidate universe as every unique `isl_*` function declaration produced by the installed C API headers, with binding curation recorded separately. | Clang expansion yields 3,433 unique C symbols. The authority's 717 count is the reproducible count of physical `__isl_export` markers; macro expansion yields 1,126 annotated functions, of which `all.h` curates 1,112. This retains every template instance and low-level candidate rather than treating 717 textual markers as functions. |
| `D007` | 2026-07-21 | Freeze API review ownership by concrete declaration/instantiation header: runtime, core, high-level, or low-level. Extraction facts remain immutable while target type/signature fields may assign a different Rust owner. | Produces disjoint Gate-A row sets of 431, 1,932, 879, and 191 candidates for `G02`–`G05`; `extract_api.py` verifies the facts after later decisions are populated. |
| `D008` | 2026-07-21 | Start the five `G01`-ready lanes in isolated worktrees with one exact review-lane owner each; keep tracker and final ledger reconciliation under the integration owner. | The Gate-A schedule explicitly declares these row sets disjoint, and commit `86f64535` gives every worktree the same verified prerequisite. |

## Blocker log

| Date | Packet | Missing prerequisite | Attempts/evidence | Resolution |
|---|---|---|---|---|
| 2026-07-21 | Gate A worktree fan-out | The verified `G00`/`G01` baseline and authority documents were initially untracked by Git. | Focused `git status --short` reported the port authorities, `rust-v2/`, `rust-port-ledgers/`, and this tracker as untracked; `git worktree list --porcelain` showed only the main worktree. | Resolved: checkpoint commit `86f64535` records the verified baseline; the five declared disjoint lanes can inherit it. |

## Handoff checklist

At any interruption or context reset, the continuing session must:

1. Read **Current state**, then the active packet row and its authorities.
2. Verify the recorded status against files/evidence rather than assuming it is current.
3. Resume `IN_PROGRESS`; otherwise start the first `READY` packet whose dependencies are `DONE`.
4. Do the work, exercise the acceptance path, update evidence/status/decisions, and advance.
5. Never stop merely because one packet or one chat turn completed.
