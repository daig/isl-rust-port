# External oracle protocol v1

This document freezes the test-oracle boundary for the Rust port. It is a Gate A design artifact,
not a production dependency. `oracles.tsv` assigns every supported `api.tsv` row and every frozen
`rust_api.tsv` row to exactly one profile defined here.

## Isolation

- Production code under `rust-v2/src/` must neither link to nor invoke C isl. It may not contain an
  FFI declaration, a C build script, a C library dependency, or an oracle executable path.
- C isl is used only by development and test drivers. A driver starts a separate executable and
  exchanges UTF-8 text, command arguments, exit status, stdout, and stderr. No pointer, context,
  callback, allocation, file descriptor, or in-memory object crosses the process boundary.
- The reference build is isolated at `.rust-port-completion/reference-build`. Drivers resolve the
  libtool wrapper in the build root before any binary in `.libs`; the wrapper supplies the private
  dynamic-library path. Direct `.libs` execution is permitted only when the driver explicitly sets
  that build's platform library-search variable.
- The reference executable and source fingerprint are prepared by `port-completion/run.py`. The C
  source remains the normative algorithm blueprint, while executable results are observational test
  evidence only.

## Process v1

Each invocation uses an argument vector without a shell, an empty per-case temporary working
directory, `LC_ALL=C`, `LANG=C`, a 60 second timeout, and a 1 MiB limit for each captured stream.
Inputs are complete UTF-8 files or complete stdin byte strings. A timeout, signal, invalid UTF-8,
or output-limit breach is an infrastructure failure, not a Rust semantic result.

The generic evaluator is invoked as:

```text
isl_port_reference_oracle eval OP ARG_FILE...
isl_port_reference_oracle compare KIND LEFT_FILE RIGHT_FILE
```

The evaluator returns zero for a valid evaluation and writes one result to stdout. An expected
invalid case must return nonzero. Comparator exit zero means semantically equal, exit one means
unequal or invalid, and exit two means a protocol error; both candidate files are therefore first
self-compared to distinguish inequality from malformed interchange text.

CLI profiles invoke the corresponding build-root wrapper (`isl_cat`, `isl_closure`, `isl_codegen`,
`isl_flow`, `isl_flow_cmp`, `isl_schedule`, or `isl_schedule_cmp`) using its native stdin/argv
contract. The same timeout, output limits, locale, and temporary-directory rules apply.

`port-completion/cases.json` schema 1 is the reusable evaluator corpus. Its `args` strings become
separate argument files, `op` is passed verbatim, and `result` selects the comparator or the
expected-error path. The C test inputs and scripts listed in `oracles.tsv` remain additional fixture
sources; a Rust packet may add minimized regression and property cases without changing this
transport.

`isl_port_reference_oracle list` prints the protocol version followed by every accepted evaluator
operation and generic C comparator kind. `python3 rust-port-ledgers/oracle_generators.py list`
independently discovers the parameterized-template operations, named generators, and structured
semantic comparators. Validators consume these discovery outputs rather than inferring names from
source text.

## Profiles

`eval-compare` uses the generic evaluator and a type-aware comparator. `cli` uses a native C tool
and, where available, its comparison tool. `hybrid` combines an external result with Rust-only
structural or contract assertions. `rust-property` is reserved for a Rust contract that has no
stable C executable surface. For algorithm replacements such as generic fallible SCC callbacks, C
source defines the algorithm and Rust tests check deterministic properties and fixed examples
without linking C. For standard-library replacement contracts, the frozen Rust signature and the
Rust language or standard-library behavior define the contract; no C oracle is applicable.

Every differential case runs the C and Rust sides as separate processes or independent in-process
Rust operations. Their only common representation is fixture text. Inputs are reparsed into a fresh
Rust `Context`; outputs passed back to C are written as text and reparsed by a fresh C process. This
is the required textual context-transfer boundary.

## Executable coverage manifest

`oracle_cases.json` contains one executable parameterized template for each oracle family. Its
`covered_api_ids` and `covered_rust_ids` join every supported C row and frozen Rust-only row exactly
once. Each template names a discovered driver operation, comparator-specific generator, real fixture
paths, result/error contract, feature set, and all Rust-only sidecar profiles. The command

```text
python3 rust-port-ledgers/oracle_generators.py emit ORACLE_ID.contract-v1
```

expands the template into one invocation contract per covered row. Each invocation includes the
exact frozen signature, concrete ordered driver steps, and one bound generated case per finite
boundary axis. `oracle_generators.py list` discovers the callable driver and generator registries;
`self-test` executes every registry entry and semantic comparator. This emitted contract is the
implementation input for the owning semantic packet; there is no unresolved prose-only edge matrix.

## Semantic comparison

Text equality is never the default semantic oracle. Comparisons use the result type declared by the
frozen API row:

| Profile | Comparison rule |
|---|---|
| `graph-partition` | Exact SCC partition and deterministic component/member order for the documented traversal order; fallible and infallible variants share the partition. |
| `context-state` | Exact option/cancellation state transitions and post-operation restoration; no context identity crosses processes. |
| `identity-only` | Exact context-local interning and allocation-identity relations; opaque token and owner-registry lifecycle checks are Rust sidecars, never numeric token or payload/text comparisons. |
| `exact-value` | Normalized exact rational or the exact `NaN`, `+infinity`, or `-infinity` state; booleans and orderings compare exactly. |
| `typed-structural` | Exact dimension kinds, counts, tuple nesting, ids, names, coefficient/division positions, and refinement kind after parsing in fresh contexts. |
| `type-directed-semantic` | Scalars compare exactly; affine values use plain semantic equality; sets/maps/basic relations use mathematical equality; tuples and metadata use `typed-structural`. |
| `polynomial-semantic` | Exact polynomial/fold kind and semantic equality through the C polynomial comparator, supplemented by point evaluation on domains and term structure where equality is unavailable. |
| `schedule-structural` | `isl_port_reference_oracle compare schedule_structural` checks the exact schedule domain and recursive node kind/fields, matches `Set` children bijectively, and preserves `Sequence` child order. |
| `schedule-validity` | `isl_schedule_cmp` plus domain, validity, proximity, and option-specific schedule constraints; textual schedule-tree spelling is not compared. |
| `ast-structural` | Exact recursive AST expression/node kind, operator, operands, annotations, and callback effects. |
| `generated-code` | Exact normalized line endings and trailing whitespace for code-generation fixtures, plus reparsing/compilation where the fixture contract requires it. |
| `dependence-semantic` | Mathematical equality for all six public `UnionFlow` result maps by exact field name: regular must/may, full must/may, and must/may no-source. Killed-source fixtures cover false-dependence outcomes; isl 0.27 exposes no separate `false_*` result getter. `isl_flow_cmp` validates the four fields in serialized flow fixtures, while the generic `union_map` comparator validates all six getters. |
| `formatted-round-trip` | Exact bytes for an explicitly selected output format; otherwise parse and compare the represented object semantically. Writer failure type and retained bytes are checked separately. |
| `stream-variant-round-trip` | Exact successful `Value` variant followed by that family's semantic comparator; EOF, unsupported objects, and malformed input are `ParseError`. |
| `parse-contract` | Successful construction is compared by the parsed result type's semantic profile; failures compare `ParseError` family, span, and category, and compile checks prove dispatch through the context-bound `Parse` trait. |
| `standard-contract` | Compile checks and deterministic Rust properties establish the exact frozen standard-library trait, collection, iterator, ownership, formatting, option, result, and operator behavior; no C result is consulted. |
| `vertex-geometry` | Exact chamber/domain incidence and semantic equality of vertex expressions evaluated on representative parameter points. |

Structured comparator inputs use JSON objects whose scalar and ordered-list fields are exact.
Mathematical members already compared by the external C kind are carried as semantic results;
explicit `unordered_members` arrays are matched bijectively. `oracle_generators.py compare` implements
the non-generic profiles and `self-test` proves a positive and negative pair for all 17 profiles.
The C `schedule_structural` comparator recursively compares every node field, matches `Set` children
bijectively, and preserves `Sequence` order.
The dependence profile rejects a missing, merged, or renamed field. Its structured result uses
`must_dependence`, `may_dependence`, `full_must_dependence`, `full_may_dependence`,
`must_no_source`, and `may_no_source`; killed-source cases establish false-dependence behavior rather
than inventing a non-existent C `false_*` API.

Unions are unordered. `UnionSet`, `UnionMap`, union piecewise values, and union folds compare by
semantic equality after named-parameter alignment. When no direct comparator exists, members are
partitioned by tuple key and matched bijectively by the corresponding member comparator. Printer
order, hash iteration order, piece order, and harmless constraint order are not evidence of a
difference. Schedule `Set` children use the same unordered rule; schedule `Sequence` children remain
ordered.

## Errors and callbacks

C failure establishes accept/reject behavior and, where observable, whether a value such as NaN or
infinity is returned. Rust tests compare the focused public error variant and structured fields from
`api.tsv` and `rust_api.tsv`, never C stderr wording or mutable internal C error codes. Contract
panics are tested only at the documented Rust boundary. Parser errors assert family, span, and
category without requiring C diagnostic prose.

Fallible callbacks use a unique non-string sentinel error and must return that exact value unchanged.
Early exit is distinguished from error. A callback panic must resume unwinding after cleanup rather
than become a C-style status. Compile-fail tests prove borrowed callback sidecars cannot outlive
their captures and that reentrant mutable access is rejected.

`callback-lifetime-profile-v1` is assigned to every family with a callback surface. It requires:

- infallible success and deliberate early exit;
- exact propagation of a non-string callback error;
- cleanup followed by resumed unwind for a callback panic;
- positive compilation for an immediate borrowed closure;
- compile failure when a sidecar outlives a capture or reentrant mutable access is attempted; and
- unchanged owned state and valid caches after every exit path.

`bounded-callback-free-v1` records that no row in the family accepts or stores a callback; it creates
no callback behavior.

## Allocation and COW profile v1

Rows marked `representation-profile-v1` inherit the concrete representation obligations in
`representations.json`. Tests use the real production handle and payload type. Scoped allocation
counts and private unit-test strong-count inspection prove:

1. An immutable handle clone changes only the reference count and performs no payload clone.
2. Mutation of a unique payload happens in place.
3. Mutation of a shared payload performs exactly one payload clone before the write.
4. Context ownership and public identity survive cloning and detachment.
5. Each mutation preserves, clears, or recomputes flags and caches exactly as its representation row
   specifies; observation alone never invalidates a cache.

Owned non-COW values still run their representation-specific allocation checks. A packet may mark a
particular operation inapplicable only when its frozen representation and API signature contain no
handle clone or mutation; the family remains covered by the profile.

`standard-ownership-profile-v1` applies only to `rust.language`. Compile and runtime checks use the
real frozen signatures to prove that `Vec`/`HashMap` own their elements, `Clone` produces the
language-defined value or handle clone, `Drop` runs exactly once per owned value, and no compatibility
wrapper or hidden C allocation is introduced. It does not claim an isl payload-COW obligation.

## Tuple compile profile v1

Rows marked `tuple-profile-v1` derive positive and negative compile cases from every distinct generic
tuple equation in `api.tsv` and `rust_api.tsv`. Tests compile against the real public crate using the
frozen signature.
Positive cases exercise the exact and explicitly weakened equations. Negative cases cover reversed
domain/range, set/map confusion, wrong `Pair` nesting, wrong parameter role, forbidden implicit
`Dyn` recovery, and selector misuse. Runtime mismatch tests remain necessary only at deliberate
`Dyn`, independent-witness, or named-parameter-alignment boundaries.

`standard-type-profile-v1` applies only to `rust.language`. Positive compile and runtime cases cover
the exact `Iterator`, `Option`, `Result`, `Display`, `Debug`, `Write`, `Not`, and `bool` contracts
listed in `rust_api.tsv`; negative compile cases reject legacy list wrappers, compatibility traits,
invalid item/error types, and nonstandard operator return types.

## Cancellation and work-budget profiles

`checkpoint-profile-v1` is required for every oracle family containing a row whose frozen error or
behavior mentions cancellation or future work-budget exhaustion. It uses real nontrivial fixtures
and the production `Context`.

Current cancellation cases prove:

- an already-cancelled token scope fails at the first documented checkpoint;
- nested token scopes restore the outer cancellation state after success, caller error, and unwind;
- no partial mutation or invalid cache state is observable after cancellation; and
- the same input without cancellation completes and matches the C executable semantically.

When Phase 4 introduces `WorkBudget` with the first solver meter, the same profile also proves exact
Rust fuel boundaries for every unbounded kernel, parent/child charging and first-exhausted
precedence, typed caller-error/cancellation/budget separation, invariant lazy-scope non-escape, and
RAII restoration after every exit. Fuel cases compare Rust runs against documented Rust semantic
events; they never compare budget numbers to C isl `max_operations`. C remains the semantic-result
oracle for the corresponding unbudgeted computation.

`bounded-structural-v1` means no row in the family exposes a cancellation or work-budget boundary.
Such cases still exercise realistic maximum-small fixtures to catch accidental unbounded traversal,
but do not invent a public stop result.

## Feature matrix

Default, `polynomial`, and `stream` suites run independently and in combination. An oracle row's
feature field is the exact union of features on its supported `api.tsv` rows and frozen
`rust_api.tsv` rows. `stream` must not enable polynomial variants unless `polynomial` is also
enabled. Compile and link inspection for every feature set rejects a production dependency on C isl
or any reference executable.

## G11 smoke

`python3 rust-port-ledgers/smoke_oracles.py` exercises the cached build-root wrappers, selected real
cases from `port-completion/cases.json`, a semantic union comparison with deliberately reversed
member order, textual transfer through independent files/processes, expected invalid input, and
native stdin through `isl_cat`. It also discovers and executes every generator/comparator registry,
then emits a template for each of the four transport strategies and rejects missing driver steps or
unbound generated cases. This proves the frozen protocol itself before Rust semantic packets consume
it.
