# QUICKSTART_REF

Native Rust data model for Integer Set Library (ISL) objects, crate path
[`rust-v3/`](rust-v3), package name `isl`.

**Scope of this file:** the implemented public API in [`rust-v3/`](rust-v3), not the independent
`v2` branch, the C headers under `include/isl/`, or the broader future surface in
`rust-port-api-design.md`.

**Status:** persistent object graph only. Context branding, exact coefficient
storage, copy-on-write handles, relations, piecewise/union expressions, schedule
trees, AST values, flow inputs/results, derived geometry shapes, declare-style
construction sugar, dense matrix algebra helpers, and optional quasi-polynomials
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
- Runtime dep: `rug` (integer feature only)
- Features: `default = []`, `polynomial`, `stream` (declared; currently exposes no API)

---

## Repository Map

| Path | Role |
|---|---|
| [`rust-v3/src/lib.rs`](rust-v3/src/lib.rs) | crate root, sole public re-export list |
| [`rust-v3/src/context.rs`](rust-v3/src/context.rs) | `Context`, options, cancel tokens/scopes |
| [`rust-v3/src/val.rs`](rust-v3/src/val.rs) | exact extended rationals |
| [`rust-v3/src/id.rs`](rust-v3/src/id.rs) | interned IDs + owner tokens |
| [`rust-v3/src/storage.rs`](rust-v3/src/storage.rs) | `IntVec` / `IntMat` (+ dense linear algebra) |
| [`rust-v3/src/space.rs`](rust-v3/src/space.rs) | runtime spaces + `SetSpace` / `MapSpace` |
| [`rust-v3/src/local_space.rs`](rust-v3/src/local_space.rs) | space + local divisions |
| [`rust-v3/src/aff.rs`](rust-v3/src/aff.rs) | constraints, affine, multi containers |
| [`rust-v3/src/relation.rs`](rust-v3/src/relation.rs) | basic/disjunctive sets & maps, points |
| [`rust-v3/src/expression.rs`](rust-v3/src/expression.rs) | pw/multi/union expression families |
| [`rust-v3/src/schedule.rs`](rust-v3/src/schedule.rs) | schedule trees + constraints bag |
| [`rust-v3/src/ast_model.rs`](rust-v3/src/ast_model.rs) | AST expr/node/build/print-options |
| [`rust-v3/src/flow_model.rs`](rust-v3/src/flow_model.rs) | access-info + flow result shapes |
| [`rust-v3/src/derived.rs`](rust-v3/src/derived.rs) | fixed box / stride / vertices views |
| [`rust-v3/src/decl.rs`](rust-v3/src/decl.rs) | declare-style construction / batch `apply` |
| [`rust-v3/src/graph.rs`](rust-v3/src/graph.rs) | Tarjan SCC helpers (`sccs_by`) |
| [`rust-v3/src/polynomial.rs`](rust-v3/src/polynomial.rs) | feature-gated quasi-polynomials |
| [`rust-v3/src/error.rs`](rust-v3/src/error.rs) | `KindDowncastError`, `MatrixError` |
| [`rust-v3/src/cow.rs`](rust-v3/src/cow.rs) | internal COW helpers (private) |
| [`rust-v3/examples/minimal.rs`](rust-v3/examples/minimal.rs) | end-to-end construction walkthrough |
| [`rust-v3/tests/`](rust-v3/tests) | model + compile-fail UI suites |
| [`rust-v3/archive/`](rust-v3/archive) | historical data-model design notes |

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
| AST roots | `ast_block`, `ast_print_options` |
| Declare sugar | `declare(D)` where `D: Declare` |
| Options | getters always work; setters currently return `InactiveOptionError` |
| Control | `abort`, `is_aborted`, `cancel_token`; unwind-only `with_cancellation` / `try_with_cancellation` |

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

`Result` for genuine checks/refinements/cancellation/matrix failure:

- `SetSpace::try_from_space`, `MapSpace::try_from_space`, `Space::try_into_*`
- schedule/AST `try_into_*` → `KindDowncastError<T, K>`
- `IntMat::{right_inverse,solve_*,unimodular_complete}` → `MatrixError`
- inactive option builders/setters → `InactiveOptionError`; `bound_algorithm` is available with `polynomial`
- `with_cancellation` / `try_with_cancellation` → `Cancelled` / `ScopeError<E>`

Everything else (bad index, width mismatch, wrong space, aborted context, …)
**panics**, usually with `#[track_caller]`.

---

## Public API Surface (crate root)

Authoritative list: [`rust-v3/src/lib.rs`](rust-v3/src/lib.rs) re-exports.

### Context & control — `context.rs`

- `Context<'id>`, `ContextOptions`
- `CancelToken`, `CancelScope<'id, 'scope>`, `CancelKind`, `Cancelled`, `ScopeError<E>`
- `InactiveOptionError`, `SeparationBounds`, `ScheduleAlgorithm`
- `BoundAlgorithm` (also re-exported under `feature = "polynomial"`)

`ContextOptions` stores the full ISL-shaped option bag and exposes
`with_*` builders plus matching `Context` getters/setters. **Every setter /
builder currently returns `InactiveOptionError`** — options are readable at
defaults only. Algorithms that would consume them are not implemented yet.

Defaults of note (from `ContextOptions::default`):

- `ast_build_atomic_upper_bound = true`
- `schedule_serialize_sccs = false`
- `schedule_algorithm = Isl`, `bound_algorithm = Bernstein`
- `ast_iterator_type = "int"`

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
- `ScheduleNode<'id>`: immutable zipper cursor (`parent`/`child`/siblings/
  ancestors, `kind`, `view`, `into_owned`, `try_into_*`, insert band/context/
  filter/guard/mark/sequence/set, `replace_with`)
- Kind enums/views: `ScheduleNodeKind`, `ScheduleNodeView`, `ScheduleNodeOwned`
- Per-kind owned/ref pairs: `BandNode`/`BandNodeRef`, `ContextNode`/`…`,
  `DomainNode`, `ExpansionNode`, `ExtensionNode`, `FilterNode`, `GuardNode`,
  `LeafNode`, `MarkNode`, `SequenceNode`, `SetNode`
- Band payload: partial schedule, coincidence, permutability, AST loop types
  (`AstLoopType`), build options
- `ScheduleConstraints<'id>` / `ScheduleConstraintsData`: bag of
  domain/context/validity/proximity/coincidence/condition/conditional_validity —
  **storage only**, no solver

Navigation methods consume `self` and return the moved cursor (clone first if
you need both positions). Compile-fail suite covers this.

### AST — `ast_model.rs`

- Expr: `AstExpr`, `AstExprKind`, `AstOp`, `AstExprView`, `AstExprOwned`,
  `AstInteger{Ref,Owned}`, `AstIdentifier{Ref,Owned}`, `AstOperation{Ref,Owned}`
- Node: `AstNode`, `AstNodeKind`, `AstNodeView`, `AstNodeOwned`,
  block/if/for/user/mark ref+owned pairs
- Build/print state: `AstBuild` / `AstBuildData` (`from_context`, `set_options`,
  `set_iterators`), `AstPrintOptions` / `AstPrintOptionsData` (two boolean flags;
  not a printer)
- Pattern: `view()` borrow, `into_owned` / `try_into_*` consume with
  `KindDowncastError`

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

### Declare sugar — `decl.rs`

Thin façades over existing constructors/setters. Observationally equivalent to
the imperative chain they expand to.

- Trait: `Declare<'id>` + `Context::declare`
- Batch updates: `value.apply(decl)` on many types
- Decls: `ContextOptionsDecl`, `LabelDecl`, `ParamsSpaceDecl`, `SetSpaceDecl`,
  `MapSpaceDecl`, `SpaceLabelsDecl`, `IntVecDecl`, `IntMatDecl`,
  `BasicRelationDecl`, `PointCoordDecl`, `PointDecl`, `UnionAccessInfoDecl`,
  `ScheduleConstraintsDecl`, `BandMemberDecl`, `BandNodeDecl`, `AstBuildDecl`,
  `AstPrintOptionsDecl`, `AstNodeDecl`, `AstIfDecl`, `AstForDecl`, `AstMarkDecl`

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

- `KindDowncastError<T, K>`: `value`, `expected`, `actual`, `into_value`, `into_parts`
- `MatrixError`: `Singular` | `RankDeficient` | `NonPrimitive`
- `InactiveOptionError`: `setter()` names the inactive option API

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

```text
Schedule::from_domain(union_set)
  .root()                          // ScheduleNode cursor
  .insert_filter(...) / insert_partial_schedule(...) / ...
  .into_owned() / view() / try_into_band() ...
```

### Cancellation (unwind panics only)

```rust
// cfg(panic = "unwind")
let token = ctx.cancel_token(); // Send+Sync; may cancel from another thread
ctx.with_cancellation(&token, |scope| {
    scope.checkpoint(); // observes token / abort
    // ...
})?;
```

### Declare-style space construction

```rust
use isl::{Context, Declare, LabelDecl, SetSpaceDecl};

Context::with(|ctx| {
    let space = ctx.declare(SetSpaceDecl {
        params: &[LabelDecl::Name("n")],
        tuple: LabelDecl::Name("S"),
        dims: &[LabelDecl::Name("i"), LabelDecl::Name("j")],
    });
    let _ = space;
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
4. **Sticky abort:** `ctx.abort()` makes later checkpointed ops panic.
5. **Nested contexts** may coexist; pure comparisons of `Val`/`Id`/`Space` allow
   cross-brand observation, but algebraic operands must share a brand.
6. **Most options are currently inert.** Their builders/setters return
   `InactiveOptionError`; `bound_algorithm` is available with `polynomial`.
7. **Compile-fail coverage:**
   [`rust-v3/tests/ui/context_brand/`](rust-v3/tests/ui/context_brand)
   (including the polynomial and no-polynomial feature subsuites).

---

## Source Pointers

| Concern | Start here |
|---|---|
| Public export list | [`rust-v3/src/lib.rs`](rust-v3/src/lib.rs) |
| Brand / cancel / options | [`rust-v3/src/context.rs`](rust-v3/src/context.rs) |
| Spaces | [`rust-v3/src/space.rs`](rust-v3/src/space.rs) |
| Rows & relations | [`local_space.rs`](rust-v3/src/local_space.rs), [`aff.rs`](rust-v3/src/aff.rs), [`relation.rs`](rust-v3/src/relation.rs) |
| Composites | [`expression.rs`](rust-v3/src/expression.rs) |
| Schedule / AST / flow | [`schedule.rs`](rust-v3/src/schedule.rs), [`ast_model.rs`](rust-v3/src/ast_model.rs), [`flow_model.rs`](rust-v3/src/flow_model.rs) |
| Declare sugar | [`rust-v3/src/decl.rs`](rust-v3/src/decl.rs) |
| Minimal end-to-end | [`rust-v3/examples/minimal.rs`](rust-v3/examples/minimal.rs) |
| Design contracts (archive) | [`rust-v3/archive/data-model-design.md`](rust-v3/archive/data-model-design.md) |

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
- Live context option mutation (all setters inactive)
- Polynomial evaluation/optimization beyond structural model ops
- Universal `Eq`/`Ord` or solver-backed semantic equality
- Fully fallible mirrors of panic contracts
- FFI / `unsafe` / C ABI storage

---

## Gaps or Inferences

- `[INFERENCE]` `QPolynomialNodeKind` not crate-exported is an API defect, not an
  intentional omission.
- `[INFERENCE]` Option getters/setters exist so a future activation pass can flip
  individual knobs without reshaping the type; current `InactiveOptionError` on
  every setter is deliberate scaffolding, not unfinished wiring left half-done.
- Work budgeting and solver fuel are intentionally deferred until the first Phase-4
  solver kernel. They will use a Rust-only lexical `WorkBudget`, not expose or emulate
  C's persistent `isl_ctx_set_max_operations` counter.
- `[INFERENCE]` `UnionFlow` and most `derived` types exist so future algorithms
  have stable result shapes; they are not evidence those algorithms exist.
- Method-level authority is source / rustdoc. This file tracks the stable shape
  of the surface, not every dim-surgery overload.
