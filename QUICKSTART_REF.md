# QUICKSTART_REF

Native Rust data model for Integer Set Library (ISL) objects, crate path
[`rust-v3/`](.), package name `isl`.

**Scope of this file:** the implemented public API in `rust-v3`, not the older
ports (`rust/`, `rust-v2/`), the C headers under `include/isl/`, or the broader
future surface in `rust-port-api-design.md`.

**Status:** persistent object graph only. Context branding, exact coefficient
storage, copy-on-write handles, relations, piecewise/union expressions, schedule
trees, AST values, flow inputs/results, derived geometry shapes, mutable context
options, dense matrix algebra helpers, and optional quasi-polynomials
are present. Parsing, printing, set/map algebra, scheduling solvers, AST
generation, dependence computation, and most polynomial algorithms are **not**
in this milestone.

---

## What This Library Is

A `#![forbid(unsafe_code)]` Rust crate that models ISL-shaped values as ordinary
owned, O(1)-clone `Rc` handles. Every context-bearing type carries an invariant
lifetime brand `'id` that identifies one context universe. Values own (or
transitively own) the context; `'id` is **not** a borrow of the local `ctx`
variable.

```rust
use isl::Context;

let answer = Context::with(|ctx| {
    let value = ctx.val(40) + ctx.val(2);
    value.to_i64()
});
assert_eq!(answer, Some(42));
```

Depend on it locally:

```toml
[dependencies]
isl = { path = "rust-v3" }
# optional:
# isl = { path = "rust-v3", features = ["polynomial"] }
```

- Rust 1.88+, edition 2024, `publish = false`
- Runtime dependencies are `num-bigint`, `num-integer`, and `num-traits`
- Features: `default = []`, `polynomial`, `stream` (declared; currently exposes no API)

---

## Repository Map

| Path | Role |
|---|---|
| [`rust-v3/src/lib.rs`](src/lib.rs) | crate root, sole public re-export list |
| [`rust-v3/src/context.rs`](src/context.rs) | `Context`, options, cancel tokens/scopes |
| [`rust-v3/src/val.rs`](src/val.rs) | exact extended rationals |
| [`rust-v3/src/id.rs`](src/id.rs) | interned IDs + owner tokens |
| [`rust-v3/src/storage.rs`](src/storage.rs) | `IntVec` / `IntMat` (+ dense linear algebra) |
| [`rust-v3/src/space.rs`](src/space.rs) | runtime spaces + `SetSpace` / `MapSpace` |
| [`rust-v3/src/local_space.rs`](src/local_space.rs) | space + local divisions |
| [`rust-v3/src/aff.rs`](src/aff.rs) | constraints, affine, multi containers |
| [`rust-v3/src/relation.rs`](src/relation.rs) | basic/disjunctive sets & maps, points |
| [`rust-v3/src/expression.rs`](src/expression.rs) | pw/multi/union expression families |
| [`rust-v3/src/schedule.rs`](src/schedule.rs) | schedule trees + constraints bag |
| [`rust-v3/src/ast_model.rs`](src/ast_model.rs) | AST expr/node/build/print-options |
| [`rust-v3/src/flow_model.rs`](src/flow_model.rs) | access-info + flow result shapes |
| [`rust-v3/src/derived.rs`](src/derived.rs) | fixed box / stride / vertices views |
| [`rust-v3/src/graph.rs`](src/graph.rs) | Tarjan SCC helpers (`sccs_by`) |
| [`rust-v3/src/polynomial.rs`](src/polynomial.rs) | feature-gated quasi-polynomials |
| [`rust-v3/src/error.rs`](src/error.rs) | `MatrixError` |
| [`rust-v3/src/cow.rs`](src/cow.rs) | internal COW helpers (private) |
| [`rust-v3/examples/minimal.rs`](examples/minimal.rs) | end-to-end construction walkthrough |
| [`rust-v3/tests/`](tests) | model + compile-fail UI suites |
| [`rust-v3/archive/`](archive) | historical data-model design notes |

Implementation modules are **private**. Consumers only see the flat `isl::*`
re-exports from `lib.rs`.

---

## Primary Entry Points

### 1. Context boundary

```rust
Context::with(|ctx| { ... })
Context::with_options(options, |ctx| { ... })
```

Higher-ranked closures mint a fresh brand. The closure may return only
context-free data; `Context` and branded objects cannot escape.

### 2. Context factories (context-only roots)

| Family | Methods on `Context<'id>` |
|---|---|
| Scalars | `val`, `val_nan`, `val_infty`, `val_neg_infty`, `val_fraction`, `val_from_chunks` |
| IDs | `id`, `anonymous_id`, `id_with_token`, `anonymous_id_with_token` |
| Spaces | `params_space`, `set_space`, `map_space` |
| Dense storage | `int_vec`, `int_mat` |
| AST roots | `ast_block` |
| Options | Option getters and live `set_*` methods |
| Control | `abort`, `resume`, `is_aborted`, `cancel_token`, `check`, `operations`, `reset_operations`, `with_max_operations` |

There is **no** `val_zero` / `val_one`; use `ctx.val(0)` / `ctx.val(1)`.
Zero-filled dense storage uses the frozen associated constructors
`IntVec::zero(&ctx, len)` and `IntMat::zero(&ctx, rows, columns)`.

### 3. Witness-rooted constructors

Constructors that already receive a branded witness stay on the result type
(no redundant `&Context`):

- `LocalSpace::from`
- `Constraint::{new,equality,inequality}`
- `Aff::{zero_on_domain,nan_on_domain,from_coefficients}`
- `BasicSet` / `BasicMap::{universe,empty,from_local_space,from_constraints}`
- `Set` / `Map::{empty,universe,from_basic_*}`
- `Point::{void,new}`
- `Schedule::from_domain`, `ScheduleConstraints::on_domain`
- `AstBuild::from_context`, `AstExpr::{integer,identifier,operation}`, `AstNode::{if_node,for_node,…}`
- `UnionAccessInfo::from_sink`
- piecewise/union empties: `PwAff::empty`, `UnionSet::empty`, …

### 4. Common construction path (relations)

```text
Context
  -> Space / SetSpace|MapSpace
  -> LocalSpace
  -> Constraint rows  (row = [cst | params | in | out/set | divs])
  -> BasicSet|BasicMap
  -> Set|Map
```

```rust
use isl::{
    BasicSet, Constraint, Context, LocalSpace, Set, SetSpace, SpaceDim, SpaceTuple,
};

let n = Context::with(|ctx| {
    let runtime = ctx
        .set_space(1, 2)
        .set_tuple_name(SpaceTuple::Set, "S")
        .set_dim_name(SpaceDim::Param, 0, "n")
        .set_dim_name(SpaceDim::Set, 0, "i")
        .set_dim_name(SpaceDim::Set, 1, "j");
    let space = SetSpace::try_from_space(runtime).unwrap();
    let local = LocalSpace::from(space.into_space());
    // inequality i >= 0  =>  coefficients [cst=0, n=0, i=1, j=0]
    let c = Constraint::inequality(local.clone(), ctx.int_vec([0, 0, 1, 0]));
    let set = Set::from_basic_set(BasicSet::from_constraints(local, vec![c]));
    set.n_basic_set()
});
assert_eq!(n, 1);
```

Full walkthrough: `cargo run --manifest-path rust-v3/Cargo.toml --example minimal`.

---

## Core Types and Concepts

### Branding axis

| Axis | Encoding | Prevents |
|---|---|---|
| Context universe | invariant `'id` | cross-context algebra / escape |
| Runtime space shape | `Space<'id>` data + `SetSpace`/`MapSpace` wrappers | mismatched params/tuples at construction |

There is **no** static tuple-spec lattice (`Dyn` / `Exact` / `TupleSpec` are gone).
Shape checks are runtime (`SetSpace::try_from_space`, `MapSpace::try_from_space`,
`Space::try_into_set` / `try_into_map`).

### Ownership / COW

- Handles are `Clone` via `Rc` bump.
- Transformers generally **consume `self`**, return a new value, and are
  `#[must_use]`. Discarding the result does not mutate other clones.
- Nested COW: outer collections and inner disjuncts/pieces detach independently.
- All branded graphs are `!Send + !Sync`. Exception: `CancelToken` (`Send + Sync`).

### Equality

| API | Meaning |
|---|---|
| `Val` `==` / `partial_cmp` | numeric; cross-brand OK; no `Eq` (NaN) |
| `Id` `==` / `Hash` | pointer identity; cross-brand observation OK |
| `Space` `==` / `Hash` | structural metadata (+ ID identity) |
| `plain_is_equal` | representation equality (order/flags matter) |
| `is_equal` (selected types) | stronger structural compare where defined |
| `is_disjoint` etc. | retained facts/caches, not newly proved |

Most relation/expression types intentionally omit `PartialEq`.

### Error policy

`Result` reports failed refinements, cancellation, and matrix errors.

- `SetSpace::try_from_space`, `MapSpace::try_from_space`, `Space::try_into_*`
- `IntMat::{right_inverse,solve_*,unimodular_complete}` → `MatrixError`
- `Context::{check,with_max_operations}` and `IntMat::try_right_inverse` → `IslResult<T>`

`IslResult<T>` is an alias for `Result<T, IslError>`. Checked operations report
`IslError::Aborted` or `IslError::QuotaExceeded { max_operations }` as appropriate.
`IntMat::try_right_inverse` wraps algebraic errors in `IslError::Matrix`.
Programmer errors in infallible APIs, such as bad indices or mismatched widths,
typically panic with `#[track_caller]`.

---

## Public API Surface (crate root)

See the crate root re-exports. [`rust-v3/src/lib.rs`](rust-v3/src/lib.rs)

### Context & control — `context.rs`

- `Context<'id>`, `ContextOptions`
- `CancelToken`, `IslError`, `IslResult<T>`
- `PipContext`, `GbrMode`, `ClosureAlgorithm`, `ConvexHullAlgorithm`, `OnError`,
  `SeparationBounds`, and `ScheduleAlgorithm`
- `BoundAlgorithm` and `BernsteinRecurse` with `feature = "polynomial"`

`ContextOptions::default()` uses the C isl defaults. Configure an initial
value with fluent `with_*` builders and pass it to `Context::with_options`.
Read and update options through the matching getter and `set_*` method on any
handle to that context. Algorithm implementations can read the live settings
as they are ported.

```rust
use isl::{Context, ContextOptions, GbrMode};

let options = ContextOptions::default()
    .with_gbr(GbrMode::Once)
    .with_schedule_serialize_sccs(true);
Context::with_options(options, |ctx| {
    assert!(ctx.schedule_serialize_sccs());
    assert_eq!(ctx.gbr(), GbrMode::Once);
    let other = ctx.clone();
    ctx.set_schedule_serialize_sccs(false);
    assert!(!other.schedule_serialize_sccs());
});
```

Defaults include `PipContext::Gbr`, `GbrMode::Always`, `ClosureAlgorithm::Isl`,
`ConvexHullAlgorithm::Wrap`, `OnError::Warn`, `schedule_parametric = true`,
`ast_iterator_type = "int"`, and `max_operations = 0` (unlimited).
With `polynomial`, `bound_algorithm` defaults to `BoundAlgorithm::Bernstein`,
`bernstein_recurse` to `BernsteinRecurse::Factors`, and `bernstein_triangulate`
to `true`.

### Scalars — `val.rs`

- `Val<'id>`, `IntoVal<'id>`
- Factories on context (above)
- Predicates: `is_nan`, `is_infinity`, `is_pos_infinity`, `is_neg_infinity`,
  `is_finite`, `is_integer`, `is_rational`, `is_zero` / `is_one` / `is_neg_one`,
  sign tests, `sign`
- Extraction: `to_i64`, `to_u64`, `to_f64`, `num_i64` / `den_i64`,
  `numerator` / `denominator`, `abs_num_chunks`
- Compare helpers: `abs_eq`, `is_divisible_by`
- Ops: `Add`/`Sub`/`Mul`/`Div`/`Neg` for `Val` and `&Val`, RHS via `IntoVal`
  (integer primitives + same-brand `Val`)
- Methods: `abs`, `floor`, `ceil`, `trunc`, `inv`, `pow2`, `min`, `max`,
  `mod_floor`, `gcd`, `gcdext`

### IDs — `id.rs`

- `Id<'id>`, `IdToken`, `IdArg<'id, 'name>`, `IntoIdArg`, `IntoName`
- Interned plain names (weak table); anonymous always fresh
- Optional owner identity via `IdToken::fresh()` + `id_with_token` /
  `anonymous_id_with_token` (process-unique; never reused)
- `Id` equality/hash is allocation identity (`Rc` pointer), not name string
- No typed user-payload wrapper (`IdUser` is gone)

### Storage — `storage.rs`

- `IntVec<'id>`: `zero`, `len`, `is_empty`, `element`/`set_element`,
  `insert_zeros`/`drop`/`move_elements`/`concat`/`resize_zeroed`, `sort`,
  `normalize`, `ceil`, `mul_matrix`, `is_equal`, `cmp_element`, `clear`, `fill`
- `IntMat<'id>`: `zero`, `rows`/`cols`, `element`/`set_element`, row/column
  geometry edits (`append_zero_*`, `insert_zero_*`, `drop_*`, `swap_*`,
  `move_cols`, `transpose`, `concat_rows`), `identity`, `from_row`, `product`,
  `mul_vector`, block/affine helpers, rank/kernel/basis, `left_hermite`,
  `right_inverse`, `solve_vector` / `solve_matrix`, `unimodular_complete`
  → `Result<_, MatrixError>`
- `IntMat::try_right_inverse(&self)` → `IslResult<IntMat<'id>>` with checks during Hermite reduction
- Empty `ctx.int_mat(Vec::new())` is `0×0`

### Spaces — `space.rs`

- Runtime: `Space<'id>`
- Selectors: `SpaceDim`, `SpaceTuple`, `SetDim`, `MapDim`, `AffCoeffDim`
- Checked wrappers: `SetSpace<'id>`, `MapSpace<'id>` (no type parameters beyond brand)
- Factories: `ctx.params_space(p)`, `ctx.set_space(p, n)`, `ctx.map_space(p, in, out)`
- Queries: shape flags, `n_param`, `dim`, `total_dim`, tuple/dim ids & names, nested
- Edits: set/reset tuple & dim ids/names, nested attach/clear, insert/drop/move dims,
  align/project helpers, wrap/unwrap/product/factor/curry/zip family on map spaces
- Checked wrappers: `try_from_space` / `try_into_set` / `try_into_map`,
  `as_space` / `into_space`, domain/range/product geometry

### Local space — `local_space.rs`

- `LocalSpace<'id>`, `LocalSpaceDim`
- `From<Space>`, `space`, `is_set` / `is_params`, `n_div`, `div_is_known`,
  `divs_known`
- `add_unknown`, `add_division`, `division` → `Option<(Val, IntVec)>`, `div` → `Aff`
- dim surgery: `insert_dims`, `drop_unused_dims`, `move_dims`, local-aware variants
- geometry: `domain` / `range` / `wrap` / `flatten_*` / `intersect` / `lifting`
- `is_equal`

### Affine & constraints — `aff.rs`

| Type | Role |
|---|---|
| `ConstraintKind` | `Equality` / `Inequality` |
| `Constraint<'id>` | one exact integer row over a local space |
| `Aff<'id>` | rational affine or NaN over set-shaped domain |
| `MultiAff<'id>` | tuple of `Aff` sharing a map space |
| `MultiVal<'id>` | tuple of `Val` over a set space |
| `MultiId<'id>` | tuple of `Id` over a set space |

`Aff` constructors: `zero_on_domain`, `nan_on_domain`, `from_coefficients`.
No public `Aff::constant` / `Aff::variable` helpers—build coefficients explicitly.
Dimension surgery on `Aff`/`MultiAff`/`MultiVal`/`MultiId`.
`MultiVal` also exposes elementwise arithmetic and range geometry helpers.

Constraint row layout for a set local space:

```text
[ constant, params..., set dims..., local divs... ]
```

An inequality row is the nonnegative form `expr >= 0`.

### Relations — `relation.rs`

| Type | Model |
|---|---|
| `BasicSet<'id>` | one conjunction; explicit empty supported |
| `BasicMap<'id>` | one conjunction over map local space |
| `Set<'id>` | ordered disjunction of same-space basic sets |
| `Map<'id>` | ordered disjunction of same-space basic maps |
| `Point<'id>` | void or normalized rational coordinates |

Shared patterns:

- ctors: `universe`/`empty`/`from_local_space`/`from_constraints` (basic);
  `empty`/`universe`/`from_basic_*` (disjunctive)
- views: `ctx`, `space`/`local_space`, constraint counts, `constraints()`,
  `is_rational`, `is_explicit_empty`, `is_universe`, `is_empty`, `n_basic_*`,
  `is_disjoint`, `basic_sets()` / `basic_maps()` iterators
- local division extraction: `BasicSet::local_div`; map rows remain available
  structurally through `BasicMap::local_space().division(position)`
- edits: `add_constraint`, `set_rational`, `add_basic_*`, param/domain/range/set
  dim insert/remove/move, `plain_is_equal`
- `Point`: `void`, `new`, `coordinate`/`coordinates`/`set_coordinate`,
  param alignment, dim surgery

**No** public intersection, union algebra, projection, image, hull, or solver
equality.

### Piecewise / multi / union expressions — `expression.rs`

| Type | Meaning |
|---|---|
| `PwAff<'id>` | ordered `(Set, Aff)` pieces |
| `PwMultiAff<'id>` | piecewise `MultiAff` |
| `MultiPwAff<'id>` | tuple of `PwAff` |
| `UnionSet<'id>` | heterogeneous sets by tuple key |
| `UnionMap<'id>` | heterogeneous maps |
| `UnionPwAff<'id>` | heterogeneous `PwAff` |
| `UnionPwMultiAff<'id>` | heterogeneous `PwMultiAff` |
| `MultiUnionPwAff<'id>` | result tuple of union pw-affs |

Typical API: `empty` / `from_*` / `new`, `pieces`/`entries`/`at`/`iter`,
dimension surgery, `plain_is_equal`, optional `explicit_domain`.
`PwMultiAff` ≠ `MultiPwAff`.

Union containers key members by tuple identity; parameters that participate in
unions should be identified by `Id`, not only a display name
(see `examples/minimal.rs`).

### Schedule — `schedule.rs`

- `Schedule<'id>`: `from_domain`, `domain`, `root`
- `ScheduleNode<'id>` is a persistent zipper cursor. Insertion and band edits
  return a cursor at the edited node, ready for further edits or navigation.
- `ScheduleNodeKind` identifies the node kind. `ScheduleNodeView` exposes its
  borrowed payload. Direct queries include `domain_set`, `mark_id`, and
  `band_partial_schedule`. Band edits include `band_set_permutable` and
  `band_member_set_coincident`.
- `ScheduleConstraints<'id>` / `ScheduleConstraintsData`: bag of
  domain/context/validity/proximity/coincidence/condition/conditional_validity —
  **storage only**, no solver

Navigation methods consume `self` and return the moved cursor (clone first if
you need both positions). Compile-fail suite covers this.

### AST — `ast_model.rs`

- `AstExprView` borrows integer values, identifiers, or operation arguments
  from an `AstExpr`. Use `integer_val`, `identifier_id`, `op`, and `arguments`
  for individual queries, and `replace_argument` to edit an operation.
- `AstNodeView` borrows block, if, for, user, and mark payloads from an
  `AstNode`. Edit nodes with `block_replace_child`, `if_set_else`,
  `for_set_body`, `mark_set_node`, and `set_annotation`.
- Create `AstBuild` with `from_context`. Its `context`, `options`, and
  `iterators` getters each have a matching copy-on-write setter.
- Create `AstPrintOptions` with `new(&ctx)`. Configure
  `ast_print_outermost_block` and `ast_print_macro_once` on the context.

### Flow — `flow_model.rs`

- `ExecutionOrder<'id>` = `Schedule` | schedule `UnionMap`
- `UnionAccessInfoData` / `UnionAccessInfo`: `from_sink`, getters,
  `set_must_source` / `set_may_source` / `set_kill` / `set_schedule` /
  `set_schedule_map`
- `UnionFlow`: must/may dependence + no-source accessors
  Public construction is not part of the consumer API (`pub(crate)` ctor). No
  dependence algorithm.

### Derived geometry — `derived.rs`

- `FixedBox` (`offset: MultiAff`, `size: MultiVal`)
- `StrideInfo` (`stride: Val`, `offset: Aff`)
- `Vertices` / `Vertex` / `Cell` / `ExternalVertex`
  Mostly accessors; production constructors are `pub(crate)`.


### Graph helpers — `graph.rs`

- `sccs_by(items, follows) -> Vec<Vec<T>>`
- `try_sccs_by(items, follows) -> Result<Vec<Vec<T>>, E>`

Tarjan extraction; component member order and component order match C ISL.

### Polynomials — `polynomial.rs` (`feature = "polynomial"`)

- `QPolynomial`, `Term`, `FoldKind`, `QPolynomialFold`
- `PwQPolynomial`, `PwQPolynomialFold`
- `UnionPwQPolynomial`, `UnionPwQPolynomialFold`
- Construction/views/pieces/union insert/`plain_is_equal`
- **API gap:** `QPolynomial::node_kind()` returns `QPolynomialNodeKind`, but that
  enum is **not** re-exported from the crate root (module is private). Callers
  cannot name the variants through a public path.

### Errors — `error.rs`

- `MatrixError`: `Singular` | `RankDeficient` | `NonPrimitive`

---

## Common Usage Patterns

### Owned graph inside one brand

```rust
use isl::{Context, Set, SetSpace};

struct Model<'id> {
    ctx: Context<'id>,
    domain: Set<'id>,
}

impl<'id> Model<'id> {
    fn new(ctx: Context<'id>) -> Self {
        let space = SetSpace::try_from_space(ctx.set_space(0, 2)).unwrap();
        Self {
            domain: Set::universe(space),
            ctx,
        }
    }
}

let dims = Context::with(|ctx| Model::new(ctx).domain.space().total_dim());
assert_eq!(dims, 2);
```

### Named parameters for unions

```rust
use isl::{Context, SpaceDim, UnionSet};

Context::with(|ctx| {
    let n = ctx.id("n");
    let params = ctx.params_space(1).set_dim_id(SpaceDim::Param, 0, n);
    let _domain = UnionSet::empty(params);
});
```

### Schedule cursor edit

```rust
use isl::{Context, MultiUnionPwAff, Schedule, SetSpace, UnionPwAff, UnionSet};
Context::with(|ctx| {
    let params = ctx.params_space(0);
    let union_set = UnionSet::empty(params.clone());
    let range = SetSpace::try_from_space(ctx.set_space(0, 1)).unwrap();
    let partial_schedule = MultiUnionPwAff::new(range, vec![UnionPwAff::empty(params)], None);
    let child = Schedule::from_domain(union_set)
        .root()
        .child(0)
        .insert_partial_schedule(partial_schedule)
        .band_set_permutable(true)
        .child(0);
    let _ = child;
});
```

### Cancellation and operation budgets

```rust
use isl::{Context, IslError};

Context::with(|ctx| {
    let token = ctx.cancel_token();
    std::thread::spawn(move || token.cancel()).join().unwrap();
    assert_eq!(ctx.check(), Err(IslError::Aborted));

    ctx.resume();
    let result = ctx.with_max_operations(2, |ctx| {
        for _ in 0..3 {
            ctx.check()?;
        }
        Ok(())
    });
    assert_eq!(result, Err(IslError::QuotaExceeded { max_operations: 2 }));
    assert_eq!(ctx.operations(), 2);
    ctx.reset_operations();
});
```

Each successful check consumes one operation. A nonzero limit allows exactly
that many operations after a reset, and a rejected check leaves the count
unchanged. Infallible operations such as `ctx.val(1)` also count toward the
quota and can run while the context is aborted or over budget.
`with_max_operations` starts a fresh count, restores the previous limit on
exit, and adds the scoped count to the previous count.

### Named space construction

```rust
use isl::{Context, SpaceDim, SpaceTuple};

Context::with(|ctx| {
    let space = ctx.set_space(1, 2)
        .set_dim_name(SpaceDim::Param, 0, "n")
        .set_tuple_name(SpaceTuple::Set, "S")
        .set_dim_name(SpaceDim::Set, 0, "i")
        .set_dim_name(SpaceDim::Set, 1, "j");
    assert_eq!(space.tuple_dim(SpaceTuple::Set), Some(2));
});
```

---

## Configuration and Lifecycle Notes

1. **One `Context::with` is the universe.** Build and consume the whole graph
   inside it; return context-free results at the boundary.
2. **No escaping constructor.** No `Context::new` / `Default` / safe brand erase /
   runtime-checked owner wrapper in the primary API.
3. **`'static` hosts** (GUI, plugin, service) cannot store branded graphs across
   callbacks. Scope a context per session/callback, or keep only context-free
   output between invocations.
4. **Recoverable abort.** `ctx.abort()` or a current `CancelToken` stops checked
   operations. `ctx.resume()` clears the flag and invalidates earlier tokens.
   The operation count persists across resume. Cancellation works with both
   `panic = "unwind"` and `panic = "abort"`.
5. **Nested contexts** may coexist; pure comparisons of `Val`/`Id`/`Space` allow
   cross-brand observation, but algebraic operands must share a brand.
6. **Options are shared** by all handles to the same context. Bound and
   Bernstein options require the `polynomial` feature.
7. **Compile-fail coverage:**
   [`rust-v3/tests/ui/context_brand/`](tests/ui/context_brand)
   (including the polynomial and no-polynomial feature subsuites).

---

## Source Pointers

| Concern | Start here |
|---|---|
| Public export list | [`rust-v3/src/lib.rs`](src/lib.rs) |
| Brand / cancel / options | [`rust-v3/src/context.rs`](src/context.rs) |
| Spaces | [`rust-v3/src/space.rs`](src/space.rs) |
| Rows & relations | [`local_space.rs`](src/local_space.rs), [`aff.rs`](src/aff.rs), [`relation.rs`](src/relation.rs) |
| Composites | [`expression.rs`](src/expression.rs) |
| Schedule / AST / flow | [`schedule.rs`](src/schedule.rs), [`ast_model.rs`](src/ast_model.rs), [`flow_model.rs`](src/flow_model.rs) |
| Minimal end-to-end | [`rust-v3/examples/minimal.rs`](examples/minimal.rs) |
| Design contracts (archive) | [`rust-v3/archive/data-model-design.md`](archive/data-model-design.md) |

Validation:

```sh
cargo test --manifest-path rust-v3/Cargo.toml --all-targets --all-features
cargo test --manifest-path rust-v3/Cargo.toml --test context_brand_compile --all-features
cargo run  --manifest-path rust-v3/Cargo.toml --example minimal
```

| Suite | Contract |
|---|---|
| `tests/core_model.rs` | context, ids, vals, storage, spaces, aff, relations |
| `tests/expression_model.rs` | pw/multi/union + points |
| `tests/subsystem_fixtures.rs` | AST, schedule, flow, derived, polynomial |
| `tests/model_properties.rs` | property tests for surgery/empties |
| `tests/c_structural_differential.rs` | selected C-oracle structural diffs |
| `tests/context_brand_compile.rs` | UI pass/fail brand/escape/mix rules |

---

## What Is Intentionally Absent

- Escaping context constructors / brand erasure / `Send` branded graphs
- Static tuple-spec generics (`Dyn` / `Role` / `Fixed` / `Exact` / `TupleSchema`)
- Typed ID user payloads (`IdUser`)
- Parse / print / ISL text `Display` / stream objects (`stream` feature empty)
- Set/map algebra, projection, image, hulls, lexopt, sampling solvers
- Schedule generation, AST codegen, dependence/flow computation
- Polynomial evaluation/optimization beyond structural model ops
- Universal `Eq`/`Ord` or solver-backed semantic equality
- Fully fallible mirrors of panic contracts
- FFI / `unsafe` / C ABI storage

---

## Gaps or Inferences

- `[INFERENCE]` `QPolynomialNodeKind` not crate-exported is an API defect, not an
  intentional omission.
- `[INFERENCE]` `UnionFlow` and most `derived` types exist so future algorithms
  have stable result shapes; they are not evidence those algorithms exist.
- Method-level authority is source / rustdoc. This file tracks the stable shape
  of the surface, not every dim-surgery overload.
