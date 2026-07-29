# QUICKSTART_REF

Developer reference for the current native Rust ISL crate in
[`rust-v3/`](rust-v3). This file documents only APIs that exist now.
[`rust-port-api-design.md`](rust-port-api-design.md) defines the complete target
API; current status, limitations, exclusions, and roadmap live in
[`rust-v3/README.md`](rust-v3/README.md).

## What This Library Is

`rust-v3` is a `#![forbid(unsafe_code)]` Rust crate for exact ISL-shaped values.
It uses owned, persistent, O(1)-clone `Rc` handles and a generative lifetime brand
to keep every context-bearing graph inside one context universe.

```rust
use isl::Context;

let answer = Context::with(|ctx| {
    let value = ctx.val(40) + ctx.val(2);
    value.to_i64()
});
assert_eq!(answer, Some(42));
```

The completed foundation supports exact scalar, space, local-space, dense
storage, multi-value, and multi-ID behavior. The crate also contains structural
relation, expression, schedule, AST, flow, derived-result, and polynomial
models. It does **not** yet provide general set/map algebra, solvers, schedule
synthesis, AST generation, dependence computation, parsing, or printing.

Local dependency:

```toml
[dependencies]
isl = { path = "rust-v3" }
# Optional structural quasi-polynomial API:
# isl = { path = "rust-v3", features = ["polynomial"] }
```

- Rust 1.88+, edition 2024
- `publish = false`
- Production dependency: `rug` with integer support
- Features: `default = []`, `polynomial`, and reserved empty `stream`

## Repository Map

| Path | Role |
|---|---|
| [`rust-v3/README.md`](rust-v3/README.md) | Canonical current status, architecture, and roadmap |
| [`rust-v3/src/lib.rs`](rust-v3/src/lib.rs) | Definitive public re-export list and crate-level lifecycle docs |
| [`rust-v3/src/context.rs`](rust-v3/src/context.rs) | Context universes, options, abort, cancellation |
| [`rust-v3/src/val.rs`](rust-v3/src/val.rs) | Exact extended rationals |
| [`rust-v3/src/id.rs`](rust-v3/src/id.rs) | Context-local ID identity and owner tokens |
| [`rust-v3/src/storage.rs`](rust-v3/src/storage.rs) | `IntVec` / `IntMat` and dense algebra |
| [`rust-v3/src/space.rs`](rust-v3/src/space.rs) | Runtime spaces and checked set/map witnesses |
| [`rust-v3/src/local_space.rs`](rust-v3/src/local_space.rs) | Spaces with local divisions |
| [`rust-v3/src/aff.rs`](rust-v3/src/aff.rs) | Constraints, affine values, multi containers |
| [`rust-v3/src/relation.rs`](rust-v3/src/relation.rs) | Basic/disjunctive sets and maps, points |
| [`rust-v3/src/expression.rs`](rust-v3/src/expression.rs) | Piecewise, multi, and union structural models |
| [`rust-v3/src/schedule.rs`](rust-v3/src/schedule.rs) | Schedule trees and persistent zipper |
| [`rust-v3/src/ast_model.rs`](rust-v3/src/ast_model.rs) | AST values and build/print-option state |
| [`rust-v3/src/flow_model.rs`](rust-v3/src/flow_model.rs) | Flow input/result shapes |
| [`rust-v3/src/derived.rs`](rust-v3/src/derived.rs) | Fixed-box, stride, vertex, and cell result shapes |
| [`rust-v3/src/polynomial.rs`](rust-v3/src/polynomial.rs) | Feature-gated structural quasi-polynomials |
| [`rust-v3/src/decl.rs`](rust-v3/src/decl.rs) | Optional declarative construction/update sugar |
| [`rust-v3/src/graph.rs`](rust-v3/src/graph.rs) | Deterministic Tarjan SCC helpers |
| [`rust-v3/examples/minimal.rs`](rust-v3/examples/minimal.rs) | End-to-end native construction example |
| [`rust-v3/tests/`](rust-v3/tests) | Model, property, C differential, and compile-contract suites |

Implementation modules are private. Consumers import the flat `isl::*` surface.

## Primary Entry Points

### Context boundary

```rust
Context::with(|ctx| { /* build and consume one object universe */ })
Context::with_options(options, |ctx| { /* same, with frozen defaults */ })
```

The higher-ranked closure creates a fresh invariant `'id`. The closure may
return context-free data, but neither `Context<'id>` nor any branded value can
escape.

All context-bearing handles are `!Send + !Sync`. `CancelToken` is the deliberate
`Send + Sync` exception for signalling owner-thread work.

### Context-only factories

| Family | Methods on `Context<'id>` |
|---|---|
| Values | `val`, `val_nan`, `val_infty`, `val_neg_infty`, `val_fraction`, `val_from_chunks` |
| IDs | `id`, `anonymous_id`, `id_with_token`, `anonymous_id_with_token` |
| Spaces | `params_space`, `set_space`, `map_space` |
| Dense storage | `int_vec`, `int_mat` |
| AST roots | `ast_block`, `ast_print_options` |
| Declarative sugar | `declare(D)` where `D: Declare` |
| Control | `abort`, `is_aborted`, `cancel_token`, scoped cancellation methods |

Use `ctx.val(0)` and `ctx.val(1)` rather than duplicate `Val::zero` or
`Val::one` constructors. Zero-filled storage uses `IntVec::zero(&ctx, len)` and
`IntMat::zero(&ctx, rows, columns)`.

### Witness-rooted constructors

Constructors stay on the result type when an input already proves the context and
shape:

- `LocalSpace::from(space)`
- `Constraint::{new,equality,inequality}`
- `Aff::{zero_on_domain,nan_on_domain,from_coefficients}`
- `BasicSet` / `BasicMap::{universe,empty,from_local_space,from_constraints}`
- `Set` / `Map::{empty,universe,from_basic_set,from_basic_map}`
- `Point::{void,new}`
- `Schedule::from_domain`, `ScheduleConstraints::on_domain`
- `AstBuild::from_context`, AST expression/node constructors
- `UnionAccessInfo::from_sink`
- piecewise and union `empty` / `from_*` constructors

### Common relation construction flow

```text
Context
  -> Space
  -> SetSpace or MapSpace checked witness
  -> LocalSpace
  -> Constraint rows
  -> BasicSet or BasicMap
  -> Set or Map
```

```rust
use isl::{BasicSet, Constraint, Context, LocalSpace, Set, SetSpace, SpaceDim};

let basic_count = Context::with(|ctx| {
    let set_space = SetSpace::try_from_space(ctx.set_space(1, 2))
        .expect("set-shaped space");
    let local = LocalSpace::from(set_space.into_space());

    // Set-row layout: [constant, params..., set dims..., local divs...]
    // i >= 0 with [constant=0, param=0, i=1, j=0].
    let constraint =
        Constraint::inequality(local.clone(), ctx.int_vec([0, 0, 1, 0]));
    let set = Set::from_basic_set(BasicSet::from_constraints(
        local,
        vec![constraint],
    ));
    set.n_basic_set()
});
assert_eq!(basic_count, 1);
```

Full runnable example:

```sh
cargo run --manifest-path rust-v3/Cargo.toml --example minimal --all-features
```

## Core Types and Concepts

### Context brand and runtime shape

The crate has one static axis and one runtime axis:

| Concern | Representation |
|---|---|
| Context universe | invariant lifetime brand `'id` |
| Parameters, tuple identity, nesting, dimensions | runtime `Space<'id>` metadata |

There is no `Dyn`, `Exact`, `Role`, or other tuple phantom lattice. Use
`SetSpace::try_from_space`, `MapSpace::try_from_space`, or
`Space::try_into_set` / `try_into_map` for checked outer-shape refinement.

### Persistent COW

- `Clone` bumps an `Rc`; it does not copy matrices, rows, pieces, or trees.
- Most transformers consume `self`, are `#[must_use]`, and return the updated
  value.
- A uniquely owned value reuses storage.
- Mutating a shared clone detaches the changed path and leaves siblings intact.
- Failed multi-step operations publish no partial state.

### Equality

| API | Meaning |
|---|---|
| `Val` `==` / `partial_cmp` | Numeric; NaN prevents `Eq` |
| `Id` `==` / `Hash` | Context-local allocation identity |
| `Space` `==` / `Hash` | Structural shape and metadata semantics |
| `plain_is_equal` | Representation equality where publicly available |
| `is_equal` | Stronger structural equality for selected completed types |

Most relation and expression types intentionally omit `PartialEq`. Their current
queries do not run a missing semantic solver.

### Errors

`Result` is used for checked refinement, cancellation, and validly shaped matrix
failure:

- set/map and schedule/AST downcasts;
- `IntMat::{right_inverse,solve_vector,solve_matrix,unimodular_complete}`;
- inactive context options;
- scoped cancellation.

Bad indices, widths, dimension categories, and space contracts panic. These are
programmer contract failures in the current API.

## Public API by Family

### Values and IDs

`Val<'id>` supports exact arithmetic, floor/ceiling/truncation, inverse, powers,
min/max, floor modulus, gcd/extended gcd, special values, primitive conversions,
numerator/denominator extraction, and absolute-numerator chunk interchange.

`Id<'id>` is interned by identity rules, not merely by name. `IdToken::fresh()`
lets applications associate typed data in their own `HashMap<IdToken, T>` without
putting a payload registry in the core library.

### Dense storage

`IntVec<'id>` provides element access, zero insertion/removal/moves,
concatenation, normalization, rational-vector ceiling, sorting, and row-vector ×
matrix multiplication.

`IntMat<'id>` provides exact shape surgery, products, transpose, matrix × vector,
block and affine transforms, rank/kernel/basis, Hermite helpers, inverse/solve,
and unimodular completion. Algebraic failure uses `MatrixError::{Singular,
RankDeficient, NonPrimitive}`.

### Spaces and local spaces

Use `SpaceDim`, `SpaceTuple`, `SetDim`, `MapDim`, `AffCoeffDim`, and
`LocalSpaceDim` rather than raw integer selector conventions. Spaces support
metadata, nesting, insertion/removal/moves, parameter alignment, wrapping,
products, factors, curry, and zip operations.

`LocalSpace` adds known or unknown local divisions and exact coefficient-aware
surgery. `division(position)` returns denominator/coefficients when known;
`div(position)` returns the corresponding `Aff`; `lifting()` builds the exact
lifting relation.

### Affine, multi, and relation values

- `Constraint`: one equality or inequality row over a local space.
- `Aff`: rational affine or NaN value over a set-shaped local space.
- `MultiAff`: affine tuple over a map space.
- `MultiVal` / `MultiId`: constructed from a result `SetSpace`, then capable of
  carrying a general multi `Space`; `from_range()` produces a map-shaped value
  with a zero-dimensional domain.
- `BasicSet` / `BasicMap`: conjunctions of exact rows.
- `Set` / `Map`: ordered disjunction containers.
- `Point`: void or normalized rational coordinates.

These types support structural construction, inspection, metadata, iteration,
and dimension surgery. General polyhedral algebra and semantic solver queries are
not yet present.

### Piecewise and union values

The current structural families are `PwAff`, `PwMultiAff`, `MultiPwAff`,
`UnionSet`, `UnionMap`, `UnionPwAff`, `UnionPwMultiAff`, and
`MultiUnionPwAff`. `PwMultiAff` and `MultiPwAff` are distinct shapes.

Parameters participating in unions should use `Id` identity, not only display
names. Union insertion aligns supported parameter layouts and preserves explicit
empty/domain witnesses; it is not a substitute for the missing complete union
algebra.

### Schedule, AST, flow, and derived results

- `Schedule` and `ScheduleNode` provide an immutable tree and consuming zipper
  navigation/editing.
- AST types provide typed expression/node views and owned downcasts.
- `AstBuild` and `AstPrintOptions` store configuration; they do not generate or
  print an AST.
- `UnionAccessInfo` stores flow inputs and execution order; no compute method is
  public because the engine does not exist.
- `UnionFlow`, `FixedBox`, `StrideInfo`, and vertex/cell families are durable
  result shapes, mostly constructed by future internal algorithms.

### Graph helpers

```rust
sccs_by(items, follows) -> Vec<Vec<T>>
try_sccs_by(items, follows) -> Result<Vec<Vec<T>>, E>
```

`follows(a, b)` means `a` depends on/follows `b`. Component and member ordering
matches the checked-in C Tarjan extraction behavior. The fallible variant returns
the first predicate error unchanged and performs no later callback calls.

### Polynomials

With `feature = "polynomial"`, the crate exports recursive, term, fold,
piecewise, and union quasi-polynomial representations. They are structural
models, not a completed evaluation or optimization engine.

Known API defect: `QPolynomial::node_kind()` returns
`QPolynomialNodeKind`, but that enum is not re-exported from the private module,
so downstream callers cannot name its variants yet.

## Configuration and Lifecycle

1. Build and consume a whole object graph inside one `Context::with` call.
2. Pass owned handles through functions generic over `'id`; return context-free
   results at the boundary.
3. Frameworks requiring `'static` state must scope a context to a session or
   callback and retain only context-free output between invocations.
4. `ctx.abort()` is sticky for later checkpointed operations.
5. A `CancelToken` may cross threads, but the work and branded objects stay on
   the owner thread.
6. `ContextOptions` exposes C-compatible defaults. Every setter and consuming
   `with_*` builder currently returns `InactiveOptionError` because no native
   consumer exists yet. `BoundAlgorithm` is public only with `polynomial`.
7. The `stream` feature is reserved and currently empty; its intended target is
   heterogeneous `Value<'id>` text dispatch, not asynchronous computation.

## Verification

```sh
cargo test --manifest-path rust-v3/Cargo.toml --all-features
cargo test --manifest-path rust-v3/Cargo.toml --no-default-features
cargo test --manifest-path rust-v3/Cargo.toml \
  --no-default-features --features polynomial
cargo test --manifest-path rust-v3/Cargo.toml \
  --test c_structural_differential --all-features
cargo test --manifest-path rust-v3/Cargo.toml \
  --test context_brand_compile --all-features
cargo run --manifest-path rust-v3/Cargo.toml --example minimal --all-features
```

The C differential suite builds against the checked-in C source as a test oracle.
Production code has no C dependency.

## Gaps and Intended Next Step

The next substantive milestone is exact relation and affine semantics rooted in
`BasicSet` and `BasicMap`, followed by composite algebra, solver kernels,
scheduling/flow/AST engines, and a separately activated text-interchange
milestone. See [`rust-v3/README.md`](rust-v3/README.md#intended-direction) for the
ordered roadmap and
[`rust-port-api-design.md`](rust-port-api-design.md) for the complete target
contracts.

No current type should be interpreted as evidence that its future engine is
already present. Current method-level authority remains
[`rust-v3/src/lib.rs`](rust-v3/src/lib.rs) and item rustdoc.
