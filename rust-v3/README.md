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

Each source has one job:

1. [`../rust-port-api-design.md`](../rust-port-api-design.md): normative target
   architecture, including intended but unimplemented APIs.
2. This file: the sole project-level source for current status, the active
   milestone, capability dependencies, and available forward branches.
3. The plan and machine checklist linked under **Active milestone**: the exact
   scope, packet order, and completion evidence for that milestone only.
4. [`src/lib.rs`](src/lib.rs) and item rustdoc: the exact public surface and
   method contracts that compile today.
5. [`../QUICKSTART_REF.md`](../QUICKSTART_REF.md): current construction and
   usage patterns.
6. [`substrate-checklist.json`](substrate-checklist.json): row-level evidence for
   the completed foundation.
7. [`../c-dependency-map/`](../c-dependency-map/): extracted and curated C
   component dependencies; it informs capability boundaries but never declares
   project status.

For current behavior, source and rustdoc win. For intended Rust API shape, the
API design controls. Public C headers under `include/isl/` define the operation
inventory, while the checked-in C implementation defines inherited semantics,
edge cases, and canonical output.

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

### Active milestone: relation and affine semantics

[`../relation-affine-semantics-plan.md`](../relation-affine-semantics-plan.md)
is the sole active completion contract. Its machine inventory is
[`relation-affine-checklist.json`](relation-affine-checklist.json), which
currently has 80 of 282 rows formally closed. Existing or in-progress methods do
not count as closed until their required implementation, Rust, same-source C,
COW, failure, and cancellation/budget evidence exists.

The milestone takes one coherent vertical slice through the local-affine,
polyhedron-core, and solver/normalization dependency layers. Its packet order,
not a repository-wide numbering scheme, controls work within that slice.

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

The crate is `publish = false`. It supports the active semantic-kernel work and
is useful for exact model construction and inspection, but it is not yet a
general-purpose replacement for C ISL.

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

1. The `stream` feature is reserved and currently exposes no API. Its intended
   heterogeneous `Value<'id>` role is specified in the
   [API design](../rust-port-api-design.md#152-the-stream-feature).
2. Schedule, AST, flow, derived-result, and polynomial types establish durable
   model shapes; their presence is not evidence that the corresponding engines
   exist.

## Capability dependency map

This section is the only project-level answer to “what is active?”, “what must
come first?”, and “what can proceed independently?”. Milestones have names, not
numbers. Each milestone selects an explicit compatibility inventory and closes
it as one tested contract.

A **dependency layer** is different: it is a topological rank for implementation
capabilities. Lower layers provide prerequisites for higher layers. Components
in one layer can usually proceed independently after their own prerequisites
exist. A layer says nothing about project status, and a milestone may take a
vertical slice through several adjacent layers.

The detailed C-source model lives in
[`../c-dependency-map/components.json`](../c-dependency-map/components.json);
[`capability-layers.dot`](../c-dependency-map/capability-layers.dot) renders its
curated DAG. Those artifacts use `consumer -> prerequisite` edges. The
compatibility ledgers instead group public candidates with `component` and
`oracle_id`; ledger order never schedules work.

### Dependency layers

| Layer | Natural capability chunks | Dependency boundary |
|---:|---|---|
| 0 | Runtime; integer backend | Independent roots. |
| 1 | Identity and spaces | Requires the runtime contracts. |
| 2 | Exact scalar values | Requires runtime, integer backend, and identity/space. |
| 3 | Integer linear algebra | Requires exact values and the integer backend; remains independent of polyhedral algorithms. |
| 4 | Local spaces and affine representations | Requires identity/space, values, and linear algebra. |
| 5 | Polyhedral representation | Requires local-affine representation plus the lower structural layers. |
| 6 | Tableau/optimization; normalization and polyhedral algorithms | Requires the polyhedral core. These two chunks contain real bidirectional function SCCs, so each crossing SCC lands atomically rather than pretending the chunks are fully ordered. |
| 7 | Typed containers and union algebra | Requires the exact layer-6 operations used by the selected container inventory. |
| 8 | Polynomial capabilities; schedule model | Independent sibling chunks once their respective container and semantic prerequisites exist. Structural models already exist; that does not imply their computations do. |
| 9 | Flow/closure/derived analyses; affine scheduler | Independent sibling engines over the shared relation, solver, container, and schedule-model prerequisites. |
| 10 | AST construction and schedule-to-AST generation | Requires the schedule model and the selected analysis capabilities. |
| 11 | Text interchange and AST emission | Activated per represented family; full heterogeneous I/O additionally requires every selected family and AST output capability. Text is never an algebra prerequisite. |
| 12 | Deprecated C compatibility adapters | Source-coverage classification only; deliberately not a native Rust capability. |

### Compatibility inventory groups

For a numbered or named compatibility candidate, its ledger `component` maps it
to the dependency DAG as follows:

| Ledger `component` | Capability placement |
|---|---|
| `runtime-scalars`, `space-coefficients`, `substrate` | Foundation slices across layers 0–5; their selected foundation inventory is complete. |
| `core-representations` | Local-affine and polyhedron representation, primarily layers 4–5. |
| `feasibility-normalization`, `presburger-completion` | Layer-6 normalization, tableau, and exact Presburger capabilities. |
| `composite-lattice` | Layer-7 piecewise, multi, and union algebra. |
| `polynomial`, `schedule-model` | Independent layer-8 branches. |
| `flow`, `scheduler` | Independent layer-9 engines. |
| `ast-model`, `ast-codegen` | Layer-10 AST representation and generation; a structural model may land before its engine. |
| `syntax-format-core`, `printer-stream` | Separately activated layer-11 text capabilities. |
| `standard-library` in `rust_api.tsv` | Language/library substitutions, not implementation work. |
| empty component on an excluded C row | No native capability; the row's replacement or exclusion rationale is final. |

This placement is intentionally rough. The active checklist assigns exact packet
boundaries and can select rows from several groups when one observable operation
needs them together.

The table is deliberately not an all-or-nothing ladder. A selected operation may
begin as soon as its exact transitive prerequisites exist; unrelated rows in a
lower layer need not be completed first. Same-layer placement identifies useful
parallel branches, except for an explicitly documented SCC or shared contract.

### Forward capability branches

The active relation/affine contract supplies the selected layer-4–6 semantic
base, including the first exact integer-feasibility consumer and lexical work
budget. Once that contract closes, later contracts can be cut along these
branches rather than forced into one total order:

- **Composite algebra** and **remaining solver/Presburger capabilities** can
  proceed independently over the common relation/affine base. An operation that
  lifts solver behavior through piecewise or union containers waits for both.
- **Polynomial computations** and further **schedule-model semantics** are
  sibling layer-8 work after their own container and solver prerequisites.
- **Flow/derived analyses** and **schedule synthesis** are sibling layer-9
  engines. Neither is a blanket prerequisite for the other.
- **AST construction and schedule-to-AST generation** follow the selected
  schedule and analysis capabilities.
- **Text interchange** may be activated separately for a frozen family set. It
  can proceed alongside unrelated semantic branches, but cannot implement or
  validate algebra through text round trips.
- **Ergonomics and performance** are gated per stable capability rather than
  postponed or applied globally. Add only consumer-driven conveniences,
  context-free kernel boundaries, or deterministic algorithm-boundary
  parallelism that lower to the same canonical values and algorithms.

The default object graph remains non-atomic `Rc` COW and `!Send + !Sync`.
Parallel work means independent implementation or algorithm boundaries, not an
`Arc` mirror of the public object lattice.

## Cross-cutting milestone contracts

The target API design resolves the architectural questions shared by later
milestones:

- General algebra over independently constructed runtime spaces reports valid
  incompatibility through a focused `CompatibilityError`; structural
  constructors and surgery retain documented contract panics.
- The modern `UnionAccessInfo` flow path is primary, while unique lower-level
  source-order and restriction capabilities survive through one-shot borrowed
  Rust closures or records rather than C callback wrappers.
- Iteration over stored pieces is infallible and structural. Point scanning,
  optimization, and other computed traversal use distinct fallible APIs tied to
  cancellation/work scopes where necessary.
- Typed parsing, family-default formatting, explicit printers, callback-aware
  AST emission, and heterogeneous `stream::Value` dispatch are separate text
  capabilities.
- Standard containers replace C wrappers only when empty-input context, key
  identity, ordering, and callback-error behavior are preserved. Other map
  families receive specialized representations.

Exact signatures and selected C rows still belong to each milestone inventory.
Until that inventory and its proof exist, absence is preferred to an infallible
or lossy placeholder API.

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

- all features: 203 passed;
- no default features: 194 passed;
- polynomial only: 203 passed;
- stream only: 194 passed;
- focused C structural differential: 54 passed.

## Milestone execution rules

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
