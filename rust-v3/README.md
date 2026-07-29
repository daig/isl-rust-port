# Rust v3

`rust-v3/` is the native Rust implementation of the Integer Set Library (ISL)
data model and, incrementally, its algorithms. The crate is named `isl`, uses no
FFI in production, and forbids unsafe code.

The current crate is a **completed foundational substrate**, not a complete ISL
replacement. It provides exact values, spaces, coefficient storage, local
spaces, persistent relation and expression representations, and the object
shapes needed by later engines. General polyhedral algebra, solvers,
scheduling, AST generation, flow computation, and text interchange are not yet
implemented.

## Documentation and authority

The current project story has four sources, in this order:

1. This file: current status, settled architecture, exclusions, and direction.
2. [`../QUICKSTART_REF.md`](../QUICKSTART_REF.md): how to use the API that exists
   today.
3. [`src/lib.rs`](src/lib.rs) and item rustdoc: the exact public surface and
   method contracts.
4. [`substrate-checklist.json`](substrate-checklist.json): row-level evidence for
   the completed foundation.

For behavior inherited from ISL, the public C headers under `include/isl/` define
the operation inventory and the checked-in C implementation defines semantics,
edge cases, and canonical output. No other Rust design document overrides these
sources.

## Current status

### Foundation: complete

The completed foundation covers the selected non-text scalar, option, graph,
space, local-space, integer-vector, integer-matrix, `MultiVal`, and `MultiId`
surface, plus the `LocalSpace::div` and `LocalSpace::lifting` relation bridges.

The machine checklist currently records:

- 399 rows closed;
- 371 implemented rows;
- 28 deliberate exclusions;
- a proof reference for every row.

The implementation has same-source C differential coverage for the ported value,
space, storage, local-space, multi, SCC, and selected structural relation
families. COW, allocation reuse, atomic failure, context isolation, feature
availability, and compile-time brand rules have separate observable tests.

### Persistent model: broad but mostly structural

| Area | Available now | Not implied |
|---|---|---|
| Context | Generative universe, options at C defaults, sticky abort, scoped cancellation | Mutable live options, operation-limit counter |
| Values and IDs | Exact extended rationals, chunk interchange, identity-only IDs and owner tokens | Text parsing, ID-owned user payloads |
| Storage | Exact vector/matrix surgery and dense algebra, including inverse/solve/basis helpers | Polyhedral feasibility or optimization |
| Spaces | Runtime set/map witnesses, metadata, nesting, alignment, products and tuple transforms | Static tuple phantom proofs |
| Local spaces | Known/unknown divisions, exact coefficient surgery, extraction, intersection, `div`, lifting | General relation simplification |
| Affine/relations | Exact rows, constraints, basic/disjunctive containers, points, metadata and dimension surgery | General intersection, projection, hull, sampling, lexicographic optimization, solver equality |
| Piecewise/unions | Persistent pieces/members, witnesses, insertion, parameter alignment and surgery | Full affine or set/map algebra |
| Schedules | Schedule-tree values and a persistent zipper | Schedule synthesis |
| AST | Expression/node values and build/print-option state | Schedule-to-AST generation or printing |
| Flow | Access-info and result representations | Dependence computation |
| Polynomials | Feature-gated recursive/piecewise/union representations | Evaluation, bounds, optimization, or a complete polynomial engine |
| Text | None | Parser, semantic `Display`, printer, or stream objects |

Queries on structural relation containers report represented state and retained
facts. They do not silently invoke a missing solver.

### Release status

The crate is `publish = false`. It is ready to support the next implementation
milestone and useful for exact model construction and inspection, but it is not
yet a general-purpose replacement for C ISL.

## Settled architecture

These are current constraints, not topics to redesign incidentally while adding
an operation.

### Context universes

- `Context::with` and `Context::with_options` are the only safe context roots.
- Each call mints an invariant `'id` brand. Context-bearing values cannot escape
  the closure or participate in cross-context algebra.
- Values own or transitively own the context. The brand is not a borrow of the
  local `ctx` binding.
- Context-bearing graphs are `!Send + !Sync`. `CancelToken` is the intentional
  context-free, `Send + Sync` exception.

### Persistent COW values

- Public handles are owned `Rc`-backed values with O(1) `Clone`.
- Transformations normally consume `self` and return a new value.
- Unique mutation reuses storage; shared mutation detaches only the affected
  path and preserves retained siblings.
- Multi-step validation completes before mutation is published.
- Integer, row, matrix, piece, disjunct, and tree storage must not be cloned
  before uniqueness is known.

### Runtime shape model

- Runtime `Space` metadata is authoritative for parameters, tuple identity,
  nested shape, dimension labels, and arity.
- `SetSpace` and `MapSpace` are checked outer-shape witnesses.
- There is no tuple-spec phantom lattice. Dimension surgery returns the same
  brand-only handle type and updates runtime shape exactly.
- Parameter alignment is a structural rewrite, not a boolean shortcut.

### Numeric and identity model

- Exact integers use the private `rug::Integer` backend; public APIs expose
  primitive conversions and backend-neutral chunk interchange.
- `Val` includes normalized rationals, both infinities, and NaN.
- `Id` equality and hashing use context-local allocation identity, not names.
- `IdToken` lets an application keep typed payloads in its own owner-scoped
  table; the core library owns no `dyn Any` payload registry.

### Errors and cancellation

- Invalid positions, wrong dimension categories, wrong shapes, and violated
  same-space contracts are programmer contract failures and panic.
- Checked refinements, cancellation, and validly shaped matrix failures use
  focused `Result` types.
- C's context-global error slot is not reproduced.
- Bounded structural work uses cancellation checkpoints. A semantic work budget
  arrives with the first unbounded solver, not before it.

### Native implementation boundary

- Production code contains no C pointers, C linkage, subprocess calls, or text
  round-trip implementation shortcuts.
- The checked-in C implementation is a test oracle only.
- Ported operations must preserve C branch order, exact arithmetic, floor
  division, zero-extent behavior, metadata, result ordering, and canonical
  scaling where observable.
- Rust-only algebraic identities supplement but never replace C differential
  evidence for C-defined behavior.

## Public surface map

The crate root intentionally presents one flat public namespace. Implementation
modules are private.

| Source | Main public families |
|---|---|
| `context.rs` | `Context`, `ContextOptions`, cancellation and option enums |
| `val.rs` / `id.rs` | `Val`, `IntoVal`, `Id`, `IdToken`, name/ID argument traits |
| `storage.rs` | `IntVec`, `IntMat` |
| `space.rs` / `local_space.rs` | `Space`, `SetSpace`, `MapSpace`, selectors, `LocalSpace` |
| `aff.rs` | `Constraint`, `Aff`, `MultiAff`, `MultiVal`, `MultiId` |
| `relation.rs` | `BasicSet`, `BasicMap`, `Set`, `Map`, `Point` |
| `expression.rs` | Piecewise, multi-piecewise, and union affine/set/map families |
| `schedule.rs` | Schedule tree, zipper, node views, constraints state |
| `ast_model.rs` | AST expressions/nodes, build state, print-option state |
| `flow_model.rs` | `UnionAccessInfo`, `ExecutionOrder`, `UnionFlow` |
| `derived.rs` | `FixedBox`, `StrideInfo`, vertices/cell views |
| `polynomial.rs` | Feature-gated quasi-polynomial structural families |
| `decl.rs` | Optional declarative construction and batch-update sugar |
| `graph.rs` | `sccs_by`, `try_sccs_by` |

See [`../QUICKSTART_REF.md`](../QUICKSTART_REF.md) for constructors and common
flows, and [`src/lib.rs`](src/lib.rs) for the definitive export list.

## Known current limitations

1. `QPolynomial::node_kind()` returns `QPolynomialNodeKind`, but that enum is not
   re-exported from the private polynomial module. Downstream code cannot name
   its variants through the crate root. This is an API defect, not a planned
   abstraction.
2. Every public context-option setter and consuming `with_*` builder currently
   returns `InactiveOptionError`. Defaults are available, but accepting changes
   before a consuming native algorithm exists would create a silent no-op.
3. The `stream` feature is reserved and currently exposes no API.
4. Schedule, AST, flow, derived-result, and polynomial types establish durable
   model shapes; their presence is not evidence that the corresponding engines
   exist.

## Intended direction

Work proceeds by capability dependency, not by translating C files wholesale.
Each milestone gets an explicit supported-row inventory, exact Rust contracts,
and same-source C proof before implementation is called complete.

### 1. Relation and affine semantics — next

Build the exact semantic core rooted in `BasicSet` and `BasicMap`, then expose
`Set`, `Map`, and affine operations on top of it. The milestone must cover its
chosen inventory completely rather than landing representative methods.

Required foundation for this stage includes:

- compatibility and parameter-alignment behavior;
- normalization/finalization and local-division handling;
- exact emptiness/equality/subset-style queries selected for the milestone;
- intersection, projection, composition, and related structural transforms
  selected from the C inventory;
- canonical result state, COW behavior, cancellation, and strong failure;
- differential fixtures that compare complete coefficients, spaces, metadata,
  and errors rather than only mathematical plausibility.

### 2. Composite algebra

Once base relations and affine expressions are semantic rather than merely
structural, complete the piecewise, multi, and union operation lattice. Member
iteration remains deterministic where promised; hash-backed unions are compared
semantically rather than by incidental iteration order.

### 3. Solver kernels and lexical work budgets

The first unbounded tableau, PIP, normalization search, or recursive solver must
introduce semantic fuel accounting in the same change.

The intended public boundary is a lexical `WorkBudget`, with typed outcomes that
distinguish budget exhaustion, token cancellation, and caller errors. Fuel units
are Rust semantic events such as pivots or search-node expansion; they make no
numeric-parity claim with C's persistent `max_operations` counter. RAII scopes
must restore state on every exit path.

### 4. Schedule, flow, and AST engines

After relation and solver prerequisites exist:

1. dependence/flow computation;
2. schedule synthesis;
3. schedule-to-AST generation;
4. callback-aware AST emission if selected.

The existing schedule zipper remains the algorithm-facing editing primitive.
Path navigation, edit batches, or a declarative tree constructor may be added as
human-facing layers, but must lower to the same persistent tree and preserve its
validation rules.

### 5. Text interchange — separate activation decision

Parsing and printing are not active work and must not become implementation
shortcuts for algebra. A future text milestone should decide its breadth before
coding:

- which C-readable families receive parsers;
- prefix parsing versus strict whole-input conveniences;
- default semantic `Display` versus a writer-backed multi-format printer;
- AST formatting separately from AST parsing;
- whether dynamic dispatch belongs behind `stream`;
- how `FixedBox` invalid text and other non-model states are represented.

Any selected parser is explicit-context and invariant-preserving. It must handle
arbitrary integers, special values, nested spaces, local divisions, empty
witnesses, metadata, and escaping; pass same-source C and corpus tests; and add no
production C dependency.

### 6. Ergonomics and performance after semantics

Potential additive work, only when demanded by real consumers:

- convenience constructors or sparse update declarations only when they add
  clarity beyond the existing full-state and witness constructors;
- schedule path/declaration sugar without replacing the zipper;
- an optional admitted parameter-universe type for passes that repeatedly share
  one parameter order;
- private context-free math cores and export/import boundaries for expensive
  kernels;
- deterministic algorithm-boundary parallelism over independent union members,
  sinks, or schedule components.

The default object graph remains non-atomic `Rc` COW and `!Send + !Sync`. Do not
introduce `Arc`, lock the context, add a second public “parallel” object lattice,
or publish parallel APIs before sequential semantics match C.

## Open decisions for future milestones

The foundation is settled, but future computational APIs are not mechanically
frozen by the C signature inventory. Each affected milestone must resolve these
questions before publishing its surface:

- **Data-dependent compatibility failure.** Current structural constructors and
  surgery treat a violated same-space contract as a panic. General algebra will
  combine independently constructed runtime spaces; decide whether valid but
  incompatible inputs require a focused `CompatibilityError` before exposing
  `intersect`, subset, composition, or operator overloads.
- **Low-level flow capability.** `UnionAccessInfo` models the modern union flow
  input, but C's lower-level flow path also supports caller-defined source order
  and restrictions. The flow milestone must either provide those capabilities
  through borrowed Rust closures/records or disposition them explicitly.
- **Structural iteration versus computation.** Borrowed iteration over stored
  pieces is infallible. Point scanning, optimization, and other lazy
  computations may fail or be cancelled and need distinct APIs whose lifetimes
  cannot escape their operation scope.
- **Text and AST formatting breadth.** Default ISL syntax, C-expression syntax,
  writer-backed printers, callback-aware AST emission, and parsing are separate
  choices. Do not infer one from another.
- **Associative containers.** Standard Rust maps replace C wrappers only when
  empty-input context, key identity, ordering, and callback-error behavior are
  preserved. Non-ID map families need their own representation decision.

Until a milestone resolves one of these questions, absence is preferred to an
infallible or lossy placeholder API.

## Deliberate exclusions

The completed foundation deliberately excludes or renames the following; they
are not missing implementations:

- text readers, `dump`, semantic `Display`, and printer entry points;
- every `reset_user` operation and ID-owned user payload;
- a public `Id::hash32`; ordinary `Hash` preserves allocation identity;
- C's raw error slot, `on_error`, and persistent `max_operations` API;
- C list allocation/callback wrappers where Rust iterators, `Vec`, and closures
  preserve the required semantics;
- duplicate `Val::{zero,one,nan,infty,...}` root constructors. Use
  `Context::{val,val_nan,val_infty,val_neg_infty,...}`;
- alternate `is_infty` naming. The public predicate is `is_infinity`.

## Verification

Run from `rust-v3/`:

```sh
cargo test --all-features
cargo test --no-default-features
cargo test --no-default-features --features polynomial
cargo test --no-default-features --features stream
cargo test --test c_structural_differential --all-features
cargo test --test context_brand_compile --all-features
cargo run --example minimal --all-features
```

The C differential suite builds a test-only oracle from this checkout. Production
artifacts still depend only on `rug`.

At this documentation refresh, the observed test totals were:

- all features: 202 passed;
- no default features: 193 passed;
- polynomial only: 202 passed;
- stream only: 193 passed;
- focused C structural differential: 54 passed.

## Rules for the next milestone

- Inventory the exact supported surface before editing.
- Read the corresponding C implementation before implementing each operation.
- Fix behavior at its source; do not add input-specific exceptions or aliases.
- Keep one canonical public name and receiver placement.
- Add observable Rust tests and same-source C differential evidence with each
  operation family.
- Cover exceptional values, zero extents, unnamed parameters, nested metadata,
  COW isolation, atomic failure, and cancellation where applicable.
- Do not close a row because a similarly named method exists or a weaker
  algebraic property happens to pass.
