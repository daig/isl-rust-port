# Practical phased migration plan for the Rust port

This plan turns the physical C dependency map into a logical implementation order for the API in
`rust-port-api-design.md`. The design document remains authoritative for public Rust semantics. The
machine-readable companion is `rust-port-migration-phases.json`; the extracted facts behind the plan
are in `c-dependency-map/`.

The existing `rust/` tree is read-only reference material. Implementation must start in a fresh tree
and may copy neither its temporary architecture nor its public accidents into the new port. An old
algorithm may be consulted, but any reuse must be written directly against the final representation
and contract assigned below.

## 1. Decision

Do **not** migrate in translation-unit order. The configured C object graph has 81 translation units,
836 object-level edges, 19 SCCs, and one 56-unit SCC. That SCC mixes representations, parser/printer
convenience, normalization, tableau code, scheduling, AST generation, and polynomial code. Treating
it as a single layer would reproduce C's accidental architecture.

Use capability-complete phases instead:

1. Freeze the complete public contract and final private representation ledger before code.
2. Establish final runtime, tuple, coefficient, handle, parser, and formatting contracts first.
3. Declare every mathematical type with its final tuple parameters and final COW payload shape.
4. Land the genuinely recursive feasibility/normalization kernel as one production unit.
5. Complete the entire Presburger core before building higher-level engines.
6. Build polynomial, schedule/AST models, flow, scheduler, and code generation as DAG branches.
7. Add tool-grade dynamic I/O last, by composing the per-type parse/format implementations already
   present—not by replacing them.

A phase is a completion gate for a coherent capability. It is not a C-file batch and is not synonymous
with a Rust module. `Set`, for example, receives its final representation in phase 2, real feasibility
methods in phase 4, and the rest of its Presburger methods in phase 5. Those later phases add impl
blocks; they do not replace phase-2 code.

## 2. What the physical graph says

The graph supports several important logical cuts:

- The 56-translation-unit SCC is too coarse to guide Rust layering.
- The function/symbol graph is much more useful: 6,469 nodes, 32,168 edges, 6,278 SCCs, and 54 cyclic
  SCCs containing 245 functions.
- The selected tableau, normalization, sampling/lattice, and hull/coalesce packages form one real
  SCC. Direct function-reference counts include:
  - normalization -> hull/coalesce: 7; hull/coalesce -> normalization: 43;
  - normalization -> sampling/lattice: 7; sampling/lattice -> normalization: 8;
  - normalization -> tableau: 33; tableau -> normalization: 3;
  - hull/coalesce -> tableau: 122; sampling/lattice -> tableau: 25.
- The selected ILP/PIP package has 188 direct references into that kernel and no selected reverse
  package edge. This gives a sound cut: kernel first, ILP/PIP completion second.
- Important atomic function SCCs align with later phases:
  - 19 functions around map equality/subset/div computation and PIP/partial lexicographic
    optimization belong to Presburger completion;
  - 22 AST-codegen functions belong to the AST engine;
  - 17 recursive generic-input/schedule-read functions belong to tool-grade I/O;
  - 10 polynomial/bound functions belong to the optional polynomial branch;
  - 9 scheduler functions belong to the scheduling engine;
  - 6 map-simplification functions belong to the feasibility/normalization kernel;
  - 6 transitive-closure functions belong to Presburger completion.
- Many back-edges to `isl_input`, `isl_output`, and `isl_printer` are convenience dependencies. The
  target cuts them with stable per-family `Parse` lowering and default-format contracts.
- C translation units mix responsibilities. `isl_map.c` contains representation code and methods that
  require PIP. Therefore phase ownership is assigned per target method/function SCC, never per whole
  C file.

The C graph is evidence, not the target architecture. Any intentional logical cut must be expressed by
one of the stable contracts in section 4 and recorded in the API ledger.

## 3. Mandatory design freeze before phase 0

No implementation begins until four ledgers are complete. This is the main protection against
painting early code into a corner.

### 3.1 Public API ledger

Create one row for every non-deprecated C operation considered by `rust-port-api-design.md`, including
macro/template instantiations. Each row must contain:

- C symbol(s) and source location;
- target Rust type, item name, and owning component;
- receiver form (`&self`, `&mut self`, consuming `self`, or associated function);
- complete argument and return type;
- tuple equation and every typed-to-`Dyn` weakening transition;
- infallible/operationally fallible/domain-specific fallibility class and exact error type;
- parameter-alignment behavior;
- callback/user-error behavior, if any;
- Cargo feature and migration phase;
- differential or property-test oracle.

The ledger must reject duplicate ownership, unassigned supported operations, aliases retained only for
C compatibility, and premature `try_` methods. A method is not added to the public crate until its row
can be implemented for real.

### 3.2 Type and representation ledger

For every public handle, freeze before its declaration:

- final generic parameters and defaults;
- distinct public wrapper identity (`Set` is never a `Map` alias, and similarly for basic objects);
- final private payload and context ownership;
- coefficient/div ordering;
- COW clone-for-write behavior;
- every semantic flag and memoized cache slot needed by later algorithms;
- cache validity and reset/preservation rules after each mutation class;
- `Send`/`Sync`, variance, equality, hashing, and iterator-lifetime policy;
- parse and default-format ownership.

For the core relation payload this includes the semantic equivalents of final/empty/no-implicit/
no-redundant/rational/sorted/normalized-div/all-equalities/reduced-coefficient states, sample caches,
normalized/disjoint states, and simple-hull caches. Rust need not copy the C bit layout, but it must
reserve the final semantic state before algorithms depend on it.

### 3.3 Dependency policy

Record every final Rust module/submodule and its component owner. Imports may point only to declared
component prerequisites. Same-phase dependencies must follow the phase's internal order. A later
phase may add an impl block for an earlier type, but an earlier component may not call a later engine.

Use final file destinations from the start. For example, phase-2 relation methods go directly in the
final structural submodule and phase-4/5 algorithms go directly in final algorithm submodules; no
`temporary_relation`, `native_relation`, or compatibility layer is moved later.

### 3.4 Oracle harness

Build a dev/test-only harness that can run the frozen C reference as a separate process or compare via
text accepted by both implementations. It must never link C isl into the production crate. Comparisons
must be semantic where order or canonical text can differ: reparse and compare sets/relations, compare
union members as sets, and compare errors by contract rather than C's mutable error slot.

The gate closes only when all supported API rows, type equations, payloads, caches, component edges,
and oracle strategies are assigned.

## 4. Cross-phase contracts that may not change

### 4.1 Context, identity, errors, and cancellation

Phase 0 fixes these semantics permanently:

- `Context` is a cheap `Rc` handle with identity-based compatibility checks and is `!Send + !Sync`.
- Every semantic object keeps the originating context alive through its payload.
- `Id` interning, typed `Any` payloads, downcasts, equality, and hash behavior are final.
- Context options use their final storage slots even when the consuming subsystem arrives later.
- There is no mutable generic "last error". Focused errors are returned at the API boundary defined
  by the ledger.
- `isl_ctx_set_max_operations` is explicitly excluded. Rust cost control is a distinct lexical
  `WorkBudget`, deferred until Phase 4 can introduce it with the first solver-informed meter.
- `CancelScope<'ctx>` is unwind-only and remains the independent cancellation mechanism; lazy
  iterators borrow it. No iterator first appears as an unscoped convenience and is repaired later.
- Every unbounded solver loop or recursion path added in Phase 4 or later charges semantic fuel from
  its first implementation. Ordinary bounded substrate operations do not grow placeholder counters.

### 4.2 Handles, COW, and caches

All opaque isl handles use one private statically dispatched handle mechanism:

- cloning the public handle is O(1);
- mutations reuse uniquely owned storage and clone shared storage before mutation;
- payload cloning follows an explicit production `clone_for_write` policy so caches are preserved or
  invalidated intentionally;
- no public method exposes `Rc`, `RefCell`, locks, or raw representation access;
- no object is retrofitted from owned-by-value storage to COW later;
- caches are in their final payload from the representation phase and may only transition according
  to the frozen validity table.

`Vec<T>` and `HashMap<K, V>` remain standard Rust containers at aggregation boundaries. Semantic isl
objects such as `UnionSet`, `UnionMap`, schedules, and piecewise expressions remain opaque COW
handles. A helper trait is justified only for the latter.

### 4.3 Tuple typing and parameter alignment

`Dyn`, `Role`, `Fixed<N>`, `Exact<M>`, `Pair<I, O>`, and `Anonymous<T>` are final sealed tuple
specifications. Every tuple-carrying type has its final generic parameters at first declaration. The
crate never starts with untyped `Set`/`Map`/`Aff` and migrates to typed wrappers later.

- `TupleSpec::Weakened` and every checked refinement/erasure are fixed in phase 1.
- Binary operations encode their tuple equations in the API ledger before either method is written.
- Checked methods prove stronger tuple facts; tuple-changing methods return the correct weakened
  marker rather than retaining a lie.
- Parameter alignment is one private, stable algorithm and is invoked implicitly by every binary
  operation that requires it.
- Set/map distinction is enforced by distinct public types even if they share private storage.
- `Space` equality remains its special allocation-free structural comparison: it performs no
  alignment, ignores ordinary input/output dimension IDs, and may compare fully anonymous spaces
  equal across contexts. Operational context checks are not incorrectly applied to this predicate.

### 4.4 Coefficient and relation model

Phase 1 freezes exact integer, vector, matrix, local-division, and coefficient ordering. Phase 2 freezes
basic and union-of-basic relation payloads. Later solvers consume these through narrow private traits;
they do not introduce a second tableau-oriented representation and force conversion throughout the
crate.

Temporary formulas, alternative native relations, and duplicated owned row formats are prohibited.
A production intermediate representation is allowed only if it remains the final internal form for
its algorithm and has an explicit boundary conversion owned by that algorithm.

Normalization flags and memo caches never authorize hidden normalization, coalescing, or sorting.
Those costs remain explicit public operations from the first working implementation.

### 4.5 Parsing and formatting

The parser infrastructure is complete in phase 0, but semantic grammars land with their type family:
relation/affine syntax in phases 2-3, polynomial and schedule syntax with those models, and dynamic
object dispatch in phase 8. This avoids both early I/O back-edges and a monolithic syntax enum that
must be edited every phase.

Each family owns:

- a family-specific syntax tree if semantic lowering needs one;
- lowering into final COW objects under a `Context`;
- its real `Parse` implementation;
- its canonical ISL `Display` implementation.

The late `Printer` is an output policy/state machine over the same formatting implementations. It may
add C/LaTeX/JSON/YAML modes and `io::Write`, but it may not replace early parsing or default formatting.
Text remains the deliberate context-transfer boundary.

### 4.6 Algorithm seams

Private traits may break implementation dependencies only when they describe a final, useful
production capability. Expected seams include:

- `CowData`/clone-for-write and sealed context ownership;
- tuple validation/refinement and parameter alignment;
- family-specific syntax lowering/default formatting;
- read-only constraint-system/tableau input access;
- real mutation hooks with cache invalidation;
- concrete internal piece/multi/union storage operations.

They are generic/static in hot paths. No test mock implements them, and no `dyn` trait is introduced
merely to make an incomplete phase compile. Explicit boxed dynamic dispatch remains limited to
`AstBuildCallbacks` and `AstPrintCallbacks`, exactly where the API design requires stored heterogeneous
closures.

### 4.7 Callback lifetimes

Immediate traversal takes `FnMut` directly. Stored AST callbacks live in explicit sidecars carrying a
borrowed lifetime; the underlying `AstBuild`/printer object never stores a callback and never gains a
lifetime parameter. The closure's `Result<_, E>` is returned independently of isl operational errors.
This split is fixed before AST codegen begins.

## 5. Target component DAG

```mermaid
graph TD
  A[0 substrate] --> B[0 runtime scalars]
  B --> C[0 syntax and format core]
  B --> D[1 spaces and coefficients]
  C --> D
  D --> E[2 core representations]
  C --> E
  E --> F[3 composite lattice]
  F --> G[4 feasibility and normalization]
  G --> H[5 Presburger completion]
  H --> I[6 polynomial]
  H --> J[6 AST model]
  H --> K[6 schedule model]
  J --> K
  H --> L[7 flow]
  K --> L
  H --> M[7 scheduler]
  K --> M
  H --> N[7 AST codegen]
  J --> N
  K --> N
  H --> O[8 printer and stream]
  I --> O
  J --> O
  K --> O
  N --> O
  I --> P[9 CLI and full validation]
  L --> P
  M --> P
  N --> P
  O --> P
```

Phases 6 and 7 intentionally expose parallel branches. Within phase 6, the AST model precedes the
schedule model only because the final scheduling surface uses the small AST-loop vocabulary. The
polynomial branch is independent. Flow, scheduler, and AST codegen are independent consumers of the
finished schedule/core model in phase 7.

Machine component IDs used by `rust-port-migration-phases.json`:

| Phase | Component IDs |
|---:|---|
| 0 | `substrate`, `runtime-scalars`, `syntax-format-core` |
| 1 | `space-coefficients` |
| 2 | `core-representations` |
| 3 | `composite-lattice` |
| 4 | `feasibility-normalization` |
| 5 | `presburger-completion` |
| 6 | `polynomial`, `ast-model`, `schedule-model` |
| 7 | `flow`, `scheduler`, `ast-codegen` |
| 8 | `printer-stream` |
| 9 | `cli-validation` |

## 6. Implementation phases

### Phase 0 — Semantic substrate

**Depends on:** design-freeze gate only.

**Complete components:** private integer/shared substrate; `ctx`; `id`; `val`; parser/default-format
infrastructure; generic SCC utility.

Implement the final Rug-backed integer adapter, exact division/floor/gcd/hash helpers, shared COW
handle machinery, context identity, all final option storage, cancellation checkpoints and scope
types, Id interning and typed payloads, `Val`, `IntoVal`, foundational errors, reusable lexer/parser
state, spans, and a formatting sink. Implement `sccs_by`/`try_sccs_by` as ordinary generic Rust
algorithms.

This is production behavior, not scaffolding. Context/Val/Id parsing and formatting work. Clone and
unique-mutation behavior is measured. Cancellation unwinds correctly. No operation-limit counter,
solver trait object, C fallback, object parser stub, or generic error slot is pre-seeded.

**Gate:** numeric property tests; C-differential Val cases; context identity/interner tests; exact Id
payload downcasts; O(1) clone and unique-write allocation checks; nested cancellation tests; parser
span/error tests.

### Phase 1 — Spaces and coefficient model

**Depends on:** phase 0.

**Complete components:** `tuple`; `space`; `LocalSpace`; `IntVec`; `IntMat`; `MultiVal`; `MultiId`;
parameter alignment/reordering.

Declare the final tuple marker vocabulary and sealed `TupleSpec`, `TupleSchema`, refinement/erasure
rules, dynamic `Space`, checked `SetSpace<S>`/`MapSpace<I, O>`, tuple IDs/names, parameter alignment,
reordering plans, `LocalSpace` storage and ordered local-division tables, vector/matrix operations,
and complete MultiVal/MultiId behavior. Freeze the matrix/constraint column order used by every later
affine and tableau algorithm. Phase 1 implements only `LocalSpace` behavior whose public signatures
use Phase-0/1 types; it does not expose `LocalSpace::div` or `LocalSpace::lifting`.

Do not introduce an untyped temporary affine or relation object. Any public type referenced by a
signature has its final generic shape.

**Gate:** compile-time positive/negative tuple-equation tests; differential space/reordering/local-space
operations; matrix algebra properties; parse/Display round trips; context mismatch behavior; no
unchecked typed-space construction.

### Phase 2 — Core representation universe

**Depends on:** phase 1.

**Complete components:** final affine/basic-relation/relation payloads; `Aff`; `MultiAff`;
`BasicSet`; `BasicMap`; `Set`; `Map`; `Constraint`; `Point`.

Create distinct public set/map wrappers over final private relation payloads. Implement all structural
construction and inspection that requires no solver: dimensions, tuple metadata, coefficients,
constraint insertion/removal, domain/range structural transforms, wrapping/unwrapping, universe/
empty constructors, basic-piece ownership and borrowing, structural equality/hash where semantically
valid, parser lowering, and canonical ISL `Display`.

The final `space::local_relation` extension module is owned here. It adds
`LocalSpace::div -> Aff<Dyn>` and `LocalSpace::lifting -> BasicMap<Dyn, Dyn>` only after those final
Phase-2 types exist; `LocalSpace` storage remains in `space::local`, with no reverse dependency or
relocation.

Predeclare all semantic flags and caches required by phases 4-5, with explicit validity rules. Define
algorithm-facing private read/write traits now, but give them only real payload implementations. Do
not expose `is_empty`, `is_subset`, `lexmin`, or any other method whose correct implementation needs
the later kernel.

**Gate:** representation invariants after every structural operation; C-compatible parse corpus for
core aff/set/map forms; parse-print-parse semantic round trips; basic COW cache invalidation tests;
set/map type separation and tuple-refinement compile tests.

### Phase 3 — Concrete composite type lattice

**Depends on:** phase 2.

**Complete components:** all supported concrete multi/piecewise/union affine families;
`UnionSet`; `UnionMap`; explicit-domain variants; representation-level generated operations.

Instantiate the exact type and operation inventory from the design ledger with private macros. Keep
public concrete names; do not expose `Pw<T>`, `Multi<T>`, or `Union<T>`. Implement final semantic COW
storage, piece iteration, union member iteration, structural conversions, context/space access,
parameter alignment, domain bookkeeping, standard-container collection boundaries, parsing, and
default formatting.

Macro invocations must enumerate capabilities per concrete family. A macro may remove boilerplate but
may not synthesize operations merely because their spelling appears mechanically possible.

**Gate:** every curated concrete type exists exactly once with final tuple parameters; conversion and
weakening equations compile; context/parameter alignment is differential-tested; empty semantic
collections retain required context/parameter witnesses; no public generic lattice leaks into rustdoc.

### Phase 4 — Feasibility and normalization kernel

**Depends on:** phase 3.

**Complete component:** the real mutually recursive tableau/normalization/sampling/hull kernel.

Land these capabilities atomically:

- tableau state, pivots, feasibility, and rational LP (`isl_tab`, `isl_lp`, basis reduction);
- simplification, equality detection, affine hull, and finalization;
- exact sampling and lattice/factorization/morphism support;
- convex/simple hulls, coalescing, and relation subtraction.

This grouping follows the real SCC identified in section 2. Splitting it by C file would require a fake
solver or temporary relation representation and is therefore prohibited. Implement against the phase-2
payload traits with static dispatch.

The first working tableau pivot, normalization loop, or recursive search introduces the private
semantic fuel meter and the lexical `WorkBudget` API together. Charge every unbounded pivot,
enumeration, hull, and recursive normalization path from its first implementation. Fuel units are
documented deterministic Rust semantic events; they have no numeric equality or conversion contract
with C isl `max_operations`. Nested scopes charge parents and children, the first exhausted scope wins,
and an invariant RAII frame restores state on every exit. Keep event weights and counters private to
the solver kernels. `CancelToken` remains separate and composes through nested typed `Result` scopes.

Only public methods fully provided by this kernel are added. Methods participating in the PIP/map-
equality SCC stay absent until phase 5.

**Gate:** differential tests for feasibility, sample validity, normalization/finalization, equality
elimination, affine/convex/simple hull, coalesce, subtraction, and LP; adversarial empty/unbounded/
large-coefficient cases; cancellation and work-budget exhaustion at each long-running family; nested
budget precedence; RAII restoration after success, user error, exhaustion, cancellation, and unrelated
panic; cache consistency before/after COW mutation. No solver stub or fallback remains.

### Phase 5 — Presburger core completion

**Depends on:** phase 4.

**Complete component:** the entire curated core API over Set/Map/Aff/piecewise/union objects.

Add real PIP and ILP, partial/full lexicographic optimization, solver-backed subset/equality and
extrema, point scanning, Farkas, stride/fixed-box analysis, closure/power, and every remaining supported
cross-type affine/set/map operation. Implement implicit parameter alignment consistently. Lazy point
and solution iteration borrows `CancelScope<'ctx>`.

Treat the 19-function map/PIP SCC and the 6-function transitive-closure SCC as atomic work packets.
Methods scattered through `isl_map.c`, `isl_aff.c`, or `isl_union_map.c` remain assigned by capability,
not source file. At this gate every non-deprecated core API row is either implemented or explicitly
excluded by the governing design; there is no "basic now, exact later" public behavior.

**Gate:** differential PIP/ILP/lexmin/lexmax tests; `pip` and `closure` reference corpora; semantic
subset/equality laws; scanning and cancellation tests; fixed-box/stride/Farkas cases; the core subset of
`isl_test.c`; a ledger check proving no supported core row remains unimplemented.

### Phase 6 — Independent high-level models

**Depends on:** phase 5.

This phase has three real components. They share a gate but may be implemented on separate branches.

#### 6A. Polynomial feature and default low-level vertices

Implement the complete optional `QPolynomial`, piecewise/union polynomial, fold, term, Bernstein,
bound, and range surface. Complete the default `low_level::Vertices`/`Vertex`/`Cell` family in the
same phase because it uses the mature tableau core, but do not make it a polynomial feature API.
Use the same concrete-type-generation rules as phase 3 and keep feature-gated dependencies out of
a minimal build.

#### 6B. AST model

Implement final `AstExpr`/`AstNode` payloads, exhaustive kind enums, borrowed views, owned refinements,
immediate traversal, and C-expression/default formatting. AST objects contain no callbacks.

#### 6C. Schedule model

After the small AST-loop vocabulary is fixed, implement final schedule/tree/band/node/constraints
payloads, consuming cursor navigation, borrowed and owned kind refinement, structural surgery,
traversal, and default formatting. The model is complete without scheduling: `compute_schedule` is a
phase-7 engine method, not a stub returning a placeholder schedule.

**Gate:** polynomial differential/bound tests and feature-off build; AST non-lossy downcasts and
traversal laws; schedule navigation/surgery/round-trip tests; COW behavior for all three models; no
callback lifetime on base AST objects; no fake scheduler method.

### Phase 7 — High-level engines

**Depends on:** phase 6 schedule/AST models and phase 5 core. The three engines are mutually
independent.

#### 7A. Flow

Implement only the modern `UnionAccessInfo` builder and `UnionFlow` result pipeline. Superseded
callback-based C flow APIs remain absent.

#### 7B. Scheduler

Implement scheduling, SCC/clustering, schedule construction, `ScheduleError`, and the real
`ScheduleConstraints::compute_schedule`. Treat the 9-function scheduler SCC atomically.

#### 7C. AST code generation

Implement `AstBuild`, expression building, grafting, schedule-to-AST generation, and the 22-function
AST-codegen SCC. Add `AstBuildCallbacks<'a, E>` as the explicit boxed sidecar; preserve user callback
errors separately from operational errors.

**Gate:** differential `flow`, `schedule`, and `codegen` corpora; independent cancellation tests for
all engines; callback lifetime compile tests and exact error round trips; scheduler/codegen result
validation under C semantic equality; no engine imports another phase-7 sibling.

### Phase 8 — Tool-grade I/O

**Depends on:** completed type models and AST codegen.

Implement `Printer<W: io::Write>` policy/state, C/ISL/LaTeX/JSON/YAML modes where specified,
`PrintError`, AST print callback sidecars, schedule YAML, and feature-aware dynamic `stream::Value`.
Treat the 17-function recursive input/schedule-read SCC as an atomic parser work packet.

This phase composes existing per-family syntax lowerers and default formatters. It may add dispatch and
output policies, but it may not replace phase-2/3/6 parsing, change existing textual semantics, or move
formatting logic out of its owning types. File helpers use standard `std::fs::File` and `io::Write`;
there are no Rust equivalents of C stream/file constructors that add no value.

**Gate:** full `test_inputs/` parse compatibility; schedule YAML round trips; generic short-write and
I/O-error propagation tests; dynamic-value dispatch with each feature combination; AST print callback
error/lifetime tests; proof that a minimal build excludes optional dynamic variants and dependencies.

### Phase 9 — CLI and compatibility validation

**Depends on:** all library components.

Reimplement the reference tools (`cat`, `pip`, `closure`, `bound`, `flow`, `schedule`, and `codegen` as
applicable) directly over the public Rust API. These are real consumers, not privileged internal
clients. Port dense `isl_test.c` assertions mechanically where they defend semantic contracts and run
the reference script corpora.

The C executable may be invoked only by the test harness. Inspect the final Rust binary/library link
closure to prove there is no C-isl or GMP link introduced outside Rug's chosen backend.

**Gate:** complete supported API ledger; full Rust suite; reference `codegen_test.sh`, `pip_test.sh`,
`flow_test.sh`, `bound_test.sh`, and `schedule_test.sh` equivalents; feature matrix; documentation
examples; no production `todo!`, `unimplemented!`, placeholder panic, mock, compatibility alias,
deprecated export, or runtime C fallback.

## 7. Stub and trait policy

Stubs are permitted only to express a final compile-time dependency. They are not permitted to stand
in for behavior.

### Allowed

- A final-shape opaque handle declaration needed by an earlier signature, with no callable placeholder
  constructors or methods.
- A sealed public marker/conversion trait whose semantics are already final: `TupleSpec`,
  `TupleSchema`, `IntoVal`, `IntoIdArg`, `Parse`.
- A private statically dispatched trait at a real representation/algorithm seam, implemented only by
  production storage.
- A production IR that remains part of the final algorithm.
- A feature-gated module that is not publicly exported until it works.
- An inherent impl block added later to a type whose representation and existing methods remain
  unchanged.

### Forbidden

- Mocks, fake tableau/PIP implementations, fake parsers, canned-output tables, or approximate behavior
  presented as exact.
- `todo!`, `unimplemented!`, or reachable placeholder panics.
- Runtime C FFI or the old Rust port as a fallback.
- Temporary public types, untyped handles, `Option` used to mimic NULL ownership, or temporary error/
  ownership signatures.
- A broad public generic lattice or `dyn` dispatch created only to make incomplete layers compile.
- A trait with no architectural meaning whose sole purpose is to inject test doubles.
- Adding caches, typed tuple parameters, context checks, COW, or cancellation after an algorithm is
  already implemented.

The practical rule: if a method can be called, it must have its real semantics. If a dependency is not
implemented, expose only the final type/trait fact required to compile—not a callable lie.

## 8. Final module ownership

Rust modules span phases, but ownership is fixed up front:

| Target area | First/final capability phases | Principal C anchors |
|---|---:|---|
| private integer/shared/graph | 0 | `isl_gmp`, `isl_seq`, `isl_blk`, `isl_hash`, `isl_tarjan` |
| `ctx`, `id`, `val` | 0 | `isl_ctx`, `isl_options`, `isl_id`, `isl_val` |
| parser/default-format core | 0, family impls later | `isl_stream`, `isl_input`, `isl_output`, `isl_printer` |
| `tuple`, `space` | 1 | `isl_space`, `isl_reordering`, `isl_local_space` |
| `low_level` | 1, 2, 5, 6 | vec/mat/constraint/vertices families |
| `aff` | 1-5 | `isl_aff`, `isl_aff_map`, generated affine templates |
| `set`, `map` | 2-5 | `isl_map`, simplify/equalities/hulls/tableau/PIP/ILP |
| `union_map` | 3-5 | `isl_union_map`, union templates |
| `polynomial` | 6 | polynomial/fold/Bernstein/bound |
| `ast` | 6-8 | AST model/build/graft/codegen/printing |
| `schedule` | 6-8 | schedule tree/node/band/constraints/scheduler/read |
| `flow` | 7 | `isl_flow` |
| `printer`, `stream` | 8 | printer/output/input/stream/object/schedule read |
| public CLI consumers | 9 | cat/pip/closure/bound/flow/schedule/codegen |

Physical C source ownership never authorizes a logical back-edge. A target method that needs phase 5
belongs in the phase-5 algorithm submodule even if its C definition sits in `isl_map.c` beside phase-2
constructors.

## 9. Work-packet rule for cyclic code

For each implementation phase, derive work packets from `c-dependency-map/symbol-nodes.tsv` and
`symbol-edges.tsv`:

1. Select C symbols mapped to that phase's API/component ledger rows.
2. Close over their function SCCs.
3. If closure reaches an earlier component, consume its stable trait/API.
4. If closure reaches a later component, either move the whole capability to that later phase or
   record a deliberate logical cut implemented by an already frozen trait. Never fabricate a stub.
5. Implement and verify the whole SCC before exposing any public method that depends on it.

Every packet records C symbols, target Rust items, representation invariants, cancellation points,
semantic fuel charges for unbounded control flow, cache effects, and differential cases.
Translation-unit SCCs remain a review signal; function SCCs are the atomic implementation signal.

## 10. No-rewrite enforcement

Later phases are add-only with respect to completed contracts.

| Frozen at gate | Later phases may do | Later phases may not do |
|---|---|---|
| Phase 0 runtime/COW/error/checkpoint | call it; add subsystem errors | change context identity, handle ownership, clone cost, or cancellation model |
| Phase 1 tuple/space/coefficient order | add checked operations over it | add tuple parameters, retain false tuple facts, or reorder coefficients |
| Phase 2 relation payload/caches | add algorithm impl blocks and fill caches | replace payloads, add missing cache fields, or alias set/map |
| Phase 3 concrete lattice/storage | add exact semantic operations | introduce a public generic lattice or change empty-union witnesses |
| Phase 4 kernel | call it from higher algorithms | swap in another representation/solver or weaken exactness |
| Phase 5 core surface | consume it from high-level models | change signatures/tuple equations or add deferred core semantics |
| Phase 6 models | add engines and I/O | add callback lifetimes to base objects or change tree cursor ownership |
| Phase 7 engines/sidecars | add printer/CLI clients | store callbacks in semantic objects or merge user/operational errors |
| Phase 8 I/O | add tools | replace per-type parse/default format or add C-like redundant file APIs |

At every phase gate:

- compare the public API ledger to the generated public surface; completed rows may only be added, not
  changed or removed;
- compare payload/cache declarations to the representation ledger;
- validate the component import DAG;
- scan production code for prohibited stubs and C linkage;
- run the phase-specific semantic smoke path and differential/property suite;
- test context mismatch, COW mutation, cancellation, and tuple equations for every newly applicable
  family;
- record any intentional physical-graph back-edge and the exact stable contract that cuts it.

A phase does not close merely because it compiles. It closes when its listed component works end to
end and no caller needs a temporary behavior.

## 11. Validation matrix

| Phase | Behavioral proof |
|---:|---|
| 0 | Val/Id/context operations, allocation/COW checks, cancellation scopes, parser error spans |
| 1 | space/reordering/local-space differential cases, matrix laws, compile-time tuple checks |
| 2 | core parse/format corpus, representation invariants, structural transforms, cache validity |
| 3 | concrete-lattice conversions, empty witness semantics, implicit parameter alignment |
| 4 | real feasibility/sample/LP/normalize/hull/coalesce/subtract differential cases |
| 5 | PIP/ILP/lexopt/scan/closure/stride/box/Farkas and complete core ledger |
| 6 | polynomial/bound feature matrix and default vertices; AST/schedule model traversal and surgery |
| 7 | flow, scheduler, and codegen reference corpora; callback errors and cancellation |
| 8 | all textual inputs, YAML, dynamic values, generic-writer failures, print callbacks |
| 9 | all Rust CLIs and complete reference-diff suite; production link-closure inspection |

Differential tests compare mathematical meaning, not incidental C allocation, pointer identity, union
iteration order, or mutable error-slot behavior. Rust-only contracts—typed tuple preservation,
borrowed views, COW reuse, callback error typing, and cancellation lifetimes—require direct Rust tests.

## 12. Completion criteria

The migration is complete only when:

- every supported API-ledger row has one real implementation and one owning component;
- every target module in `rust-port-api-design.md` is covered by the component DAG;
- all function SCCs needed by supported APIs are implemented or deliberately cut by a documented
  stable contract;
- every earlier public signature, tuple equation, payload, cache rule, and error classification
  survived later phases unchanged;
- optional polynomial/stream features do not contaminate a minimal build;
- the old `rust/` tree remains unmodified reference material;
- the production crate has no mocks, placeholders, deprecated compatibility exports, or C fallback;
- the full semantic/reference validation matrix passes.
