# QUICKSTART_REF

Native Rust data model for Integer Set Library (ISL) objects, crate path
[`rust-v3/`](rust-v3), package name `isl`.

**Scope of this file:** the implemented public API in `rust-v3`, not the older
ports (`rust/`, `rust-v2/`), the C headers under `include/isl/`, or the broader
future surface in `rust-port-api-design.md`.

**Status:** persistent object graph only. Context branding, tuple typing, exact
coefficient storage, copy-on-write handles, relations, piecewise/union
expressions, schedule trees, AST values, flow inputs/results, derived geometry
shapes, and optional quasi-polynomials are present. Parsing, printing, set/map
algebra, scheduling, AST generation, dependence computation, and most polynomial
algorithms are **not** in this milestone.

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
| [`rust-v3/src/id.rs`](rust-v3/src/id.rs) | interned IDs + typed user payloads |
| [`rust-v3/src/storage.rs`](rust-v3/src/storage.rs) | `IntVec` / `IntMat` |
| [`rust-v3/src/tuple.rs`](rust-v3/src/tuple.rs) | static tuple specs |
| [`rust-v3/src/space.rs`](rust-v3/src/space.rs) | runtime spaces + checked wrappers |
| [`rust-v3/src/local_space.rs`](rust-v3/src/local_space.rs) | space + local divisions |
| [`rust-v3/src/aff.rs`](rust-v3/src/aff.rs) | constraints, affine, multi containers |
| [`rust-v3/src/relation.rs`](rust-v3/src/relation.rs) | basic/disjunctive sets & maps, points |
| [`rust-v3/src/expression.rs`](rust-v3/src/expression.rs) | pw/multi/union expression families |
| [`rust-v3/src/schedule.rs`](rust-v3/src/schedule.rs) | schedule trees + constraints bag |
| [`rust-v3/src/ast_model.rs`](rust-v3/src/ast_model.rs) | AST expr/node/build/print-options |
| [`rust-v3/src/flow_model.rs`](rust-v3/src/flow_model.rs) | access-info + flow result shapes |
| [`rust-v3/src/derived.rs`](rust-v3/src/derived.rs) | fixed box / stride / vertices views |
| [`rust-v3/src/polynomial.rs`](rust-v3/src/polynomial.rs) | feature-gated quasi-polynomials |
| [`rust-v3/src/error.rs`](rust-v3/src/error.rs) | `KindDowncastError` |
| [`rust-v3/src/cow.rs`](rust-v3/src/cow.rs) | internal COW helpers (private) |
| [`rust-v3/tests/`](rust-v3/tests) | model + compile-fail UI suites |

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
| Scalars | `val`, `val_nan`, `val_infty`, `val_neg_infty`, `val_fraction` |
| IDs | `id`, `anonymous_id`, `id_with_user`, `anonymous_id_with_user` |
| Spaces | `params_space`, `set_space`, `map_space` |
| Dense storage | `int_vec`, `int_vec_zero`, `int_mat`, `int_mat_zero` |
| AST roots | `ast_block`, `ast_print_options` |
| Options | `schedule_serialize_sccs` / `set_…`, `ast_build_atomic_upper_bound` / `set_…` |
| Control | `abort`, `is_aborted`, `cancel_token`; unwind-only `with_cancellation` / `try_with_cancellation` |

There is **no** `val_zero` / `val_one`; use `ctx.val(0)` / `ctx.val(1)`.

### 3. Witness-rooted constructors

Constructors that already receive a branded witness stay on the result type
(no redundant `&Context`):

- `LocalSpace::from_space`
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
    BasicSet, Constraint, Context, Dyn, LocalSpace, Set, SetSpace, SpaceDim, SpaceTuple,
};

let n = Context::with(|ctx| {
    let runtime = ctx
        .set_space(1, 2)
        .set_tuple_name(SpaceTuple::Set, "S")
        .set_dim_name(SpaceDim::Param, 0, "n")
        .set_dim_name(SpaceDim::Set, 0, "i")
        .set_dim_name(SpaceDim::Set, 1, "j");
    let space = SetSpace::<Dyn>::try_from_space(runtime).unwrap();
    let local = LocalSpace::from_space(space.into_space());
    // inequality i >= 0  =>  coefficients [cst=0, n=0, i=1, j=0]
    let c = Constraint::inequality(local.clone(), ctx.int_vec([0, 0, 1, 0]));
    let set = Set::<Dyn>::from_basic_set(BasicSet::from_constraints(local, vec![c]));
    set.n_basic_set()
});
assert_eq!(n, 1);
```

---

## Core Types and Concepts

### Three axes to keep separate

| Axis | Encoding | Prevents |
|---|---|---|
| Context universe | invariant `'id` | cross-context algebra / escape |
| Runtime space | `Space<'id>` data | mismatched params/tuples at runtime |
| Static tuple claim | `S`, `D`, `R: TupleSpec` | selected wrong-role/arity compositions |

### Ownership / COW

- Handles are `Clone` via `Rc` bump.
- Transformers generally **consume `self`**, return a new value, and are
  `#[must_use]`. Discarding the result does not mutate other clones.
- Nested COW: outer collections and inner disjuncts/pieces detach independently.
- All branded graphs are `!Send + !Sync`. Exception: `CancelToken` (`Send + Sync`).

### Tuple specifications (`tuple.rs`)

| Spec | Meaning |
|---|---|
| `Dyn` | no static claim (default; `erase()`) |
| `Role<R>` | unchecked app role marker (`assume_role`) |
| `Fixed<R, N>` | role + arity N |
| `Exact<S: TupleSchema>` | user `matches(&Space, SpaceTuple)` contract |
| `Anonymous` | runtime tuple has no ID |
| `Pair<A, B>` | nested/wrapped product |

`TupleSpec` is sealed. Users implement `TupleSchema`. Parameter-only edits keep
the claim; tuple-dimension edits return `S::Weakened`:

```text
Dyn -> Dyn
Role<R> -> Role<R>
Fixed<R,N> -> Role<R>
Exact<S> -> Role<S::Role>
Anonymous -> Anonymous
Pair<A,B> -> Pair<A::Weakened, B::Weakened>
```

### Equality

| API | Meaning |
|---|---|
| `Val` `==` / `partial_cmp` | numeric; cross-brand OK; no `Eq` (NaN) |
| `Id` `==` / `Hash` | pointer identity; cross-brand observation OK |
| `Space` `==` / `Hash` | structural metadata (+ ID identity) |
| `plain_is_equal` | representation equality (order/flags matter) |
| `is_disjoint` etc. | retained facts/caches, not newly proved |

Most relation/expression types intentionally omit `PartialEq`.

### Error policy

`Result` for genuine checks/refinements/cancellation:

- `SetSpace::try_from_space`, `MapSpace::try_from_space`, `Space::try_into_*`
- `try_exact`, `try_fix_arity` / `try_fix_arities` → `TupleMismatch`
- `try_refine` on many families (returns original value on mismatch)
- schedule/AST `try_into_*` → `KindDowncastError<T, K>`
- `with_cancellation` / `try_with_cancellation` → `Cancelled` / `ScopeError<E>`

Everything else (bad index, width mismatch, wrong space, aborted context, …)
**panics**, usually with `#[track_caller]`.

---

## Public API Surface (crate root)

Authoritative list: [`rust-v3/src/lib.rs`](rust-v3/src/lib.rs) lines 109–144.

### Context & control — `context.rs`

- `Context<'id>`, `ContextOptions`
- `CancelToken`, `CancelScope<'id, 'scope>`, `CancelKind`, `Cancelled`, `ScopeError<E>`

`ContextOptions::{with_schedule_serialize_sccs, with_ast_build_atomic_upper_bound}`
plus `Default`. Options are stored state; scheduler/AST-gen algorithms that would
consume them are not implemented yet.

### Scalars — `val.rs`

- `Val<'id>`, `IntoVal<'id>`
- Factories on context (above)
- Predicates: `is_nan`, `is_infinity`, `is_pos_infinity`, `is_neg_infinity`,
  `is_finite`, `is_integer`
- Extraction: `to_i64`, `to_u64`
- Ops: `Add`/`Sub`/`Mul`/`Div`/`Neg` for `Val` and `&Val`, RHS via `IntoVal`
  (all integer primitives + same-brand `Val`)
- **Not present:** floor/ceil/trunc/abs/gcd method surface

### IDs — `id.rs`

- `Id<'id>`, `IdUser<T>`, `IdArg<'id, 'name>`, `IntoIdArg`, `IntoName`
- Interned plain names (weak table); anonymous always fresh
- `IdUser` is context-free typed payload; identity is payload `Rc` pointer
- `id.user::<T>()` downcast

### Storage — `storage.rs`

- `IntVec<'id>`: `len`, `is_empty`, `get`→`Val`, `set(i64)`, `insert`/`remove`/`move_range`
- `IntMat<'id>`: `rows`, `columns`, `get`→`Val`, `set(i64)`, `plain_is_equal`
- Empty `ctx.int_mat(Vec::new())` is `0×0` (column count not inferred from empty rows)

### Spaces — `space.rs`

- Runtime: `Space<'id>`
- Selectors: `SpaceDim`, `SpaceTuple`, `SetDim`, `MapDim`, `AffCoeffDim`
- Checked: `SetSpace<'id, S>`, `MapSpace<'id, D, R>`
- Factories: `ctx.params_space(p)`, `ctx.set_space(p, n)`, `ctx.map_space(p, in, out)`
- Queries: shape flags, `n_param`, `dim`, `total_dim`, tuple/dim ids & names, `nested`
- Edits: set/reset tuple & dim ids/names, nested attach/clear, insert/drop/move dims,
  `reverse`, `wrap`, `unwrap`, `parameter_space`
- Checked wrappers: `try_from_space`, dimension surgery with weakening,
  `erase`, `widen_roles`, `try_fix_arity(s)`, `try_exact`, `assume_role(s)`,
  `as_space` / `into_space`

### Local space — `local_space.rs`

- `LocalSpace<'id, S=Dyn>`
- `from_space`, `space`, `is_set`, `n_div`, `div_is_known`, `divs_known`
- `add_unknown`, `add_division`, `division` → `Option<(Val, IntVec)>`
- dim surgery: `insert_dims`, `drop_unused_dims`, `move_dims`
- `plain_is_equal`

### Affine & constraints — `aff.rs`

| Type | Role |
|---|---|
| `ConstraintKind` | `Equality` / `Inequality` |
| `Constraint<'id>` | one exact integer row over a local space |
| `Aff<'id, D>` | rational affine or NaN over set-shaped domain |
| `MultiAff<'id, D, R>` | tuple of `Aff` sharing a map space |
| `MultiVal<'id, R>` | tuple of `Val` |
| `MultiId<'id, R>` | tuple of `Id` |

`Aff` constructors: `zero_on_domain`, `nan_on_domain`, `from_coefficients`.
No public `Aff::constant` / `Aff::variable` helpers—build coefficients explicitly.
Dimension surgery + `erase` / `try_refine` on `Aff`/`MultiAff`.

### Relations — `relation.rs`

| Type | Model |
|---|---|
| `BasicSet<'id, S>` | one conjunction; explicit empty supported |
| `BasicMap<'id, D, R>` | one conjunction over map local space |
| `Set<'id, S>` | ordered disjunction of same-space basic sets |
| `Map<'id, D, R>` | ordered disjunction of same-space basic maps |
| `Point<'id, S>` | void or normalized rational coordinates |

Shared patterns:

- ctors: `universe`/`empty`/`from_local_space`/`from_constraints` (basic);
  `empty`/`universe`/`from_basic_*` (disjunctive)
- views: `ctx`, `space`/`local_space`, constraint counts, `constraints()`,
  `is_rational`, `is_explicit_empty`, `is_universe`, `is_empty`, `n_basic_*`,
  `is_disjoint`, `basic_sets()` / `basic_maps()` iterators
- edits: `add_constraint`, `set_rational`, `add_basic_*`, param/domain/range/set
  dim insert/remove/move (with weakening), `plain_is_equal`, `erase` /
  `erase_domain` / `erase_range`, `try_refine`
- `Point`: `void`, `new`, `coordinate`/`coordinates`/`set_coordinate`,
  param alignment, dim surgery

**No** public intersection, union algebra, projection, image, hull, or solver
equality.

### Piecewise / multi / union expressions — `expression.rs`

| Type | Meaning |
|---|---|
| `PwAff<'id, D>` | ordered `(Set, Aff)` pieces |
| `PwMultiAff<'id, D, R>` | piecewise `MultiAff` |
| `MultiPwAff<'id, D, R>` | tuple of `PwAff` |
| `UnionSet<'id, S>` | heterogeneous sets by tuple key |
| `UnionMap<'id, D, R>` | heterogeneous maps |
| `UnionPwAff<'id, S>` | heterogeneous `PwAff` |
| `UnionPwMultiAff<'id, D, R>` | heterogeneous `PwMultiAff` |
| `MultiUnionPwAff<'id, D, R>` | result tuple of union pw-affs |

Typical API: `empty` / `from_*` / `new`, `pieces`/`entries`/`at`/`iter`,
dimension surgery, `plain_is_equal`, `erase*`, optional `explicit_domain`.
`PwMultiAff` ≠ `MultiPwAff`.

### Schedule — `schedule.rs`

- `Schedule<'id, S>`: `from_domain`, `domain`, `root`
- `ScheduleNode<'id, S>`: immutable zipper cursor (`parent`/`child`/siblings/
  ancestors, `kind`, `view`, `into_owned`, `try_into_*`, insert band/context/
  filter/guard/mark/sequence/set, `replace_with`)
- Kind enums/views: `ScheduleNodeKind`, `ScheduleNodeView`, `ScheduleNodeOwned`
- Per-kind owned/ref pairs: `BandNode`/`BandNodeRef`, `ContextNode`/`…`,
  `DomainNode`, `ExpansionNode`, `ExtensionNode`, `FilterNode`, `GuardNode`,
  `LeafNode`, `MarkNode`, `SequenceNode`, `SetNode`
- Band payload: partial schedule, coincidence, permutability, AST loop types
  (`AstLoopType`), build options
- `ScheduleConstraints<'id, S>`: bag of domain/context/validity/proximity/
  coincidence/condition/conditional_validity — **storage only**, no solver

### AST — `ast_model.rs`

- Expr: `AstExpr`, `AstExprKind`, `AstOp`, `AstExprView`, `AstExprOwned`,
  `AstInteger{Ref,Owned}`, `AstIdentifier{Ref,Owned}`, `AstOperation{Ref,Owned}`
- Node: `AstNode`, `AstNodeKind`, `AstNodeView`, `AstNodeOwned`,
  block/if/for/user/mark ref+owned pairs
- Build/print state: `AstBuild` (`from_context`, `set_options`, `set_iterators`),
  `AstPrintOptions` (two boolean flags; not a printer)
- Pattern: `view()` borrow, `into_owned` / `try_into_*` consume with
  `KindDowncastError`

### Flow — `flow_model.rs`

- `ExecutionOrder<'id, S>` = `Schedule` | schedule `UnionMap`
- `UnionAccessInfo<'id, S, A>`: `from_sink`, getters, `set_must_source` /
  `set_may_source` / `set_kill` / `set_schedule` / `set_schedule_map`
- `UnionFlow<'id, S, A>`: must/may dependence + no-source accessors  
  Public construction is not part of the consumer API (test-only ctor). No
  dependence algorithm.

### Derived geometry — `derived.rs`

- `FixedBox` (`offset: MultiAff`, `size: MultiVal`)
- `StrideInfo` (`stride: Val`, `offset: Aff`)
- `Vertices` / `Vertex` / `Cell` / `ExternalVertex`  
  Mostly accessors; production constructors are not the milestone surface.

### Polynomials — `polynomial.rs` (`feature = "polynomial"`)

- `QPolynomial`, `Term`, `FoldKind`, `QPolynomialFold`
- `PwQPolynomial`, `PwQPolynomialFold`
- `UnionPwQPolynomial`, `UnionPwQPolynomialFold`
- Construction/views/pieces/union insert/`plain_is_equal`/`erase`/`try_refine`
- **API gap:** `QPolynomial::node_kind()` returns `QPolynomialNodeKind`, but that
  enum is **not** re-exported from the crate root (module is private). Callers
  cannot name the variants through a public path.

### Errors — `error.rs` / `tuple.rs`

- `KindDowncastError<T, K>`: `value`, `expected`, `actual`, `into_value`, `into_parts`
- `TupleMismatch`: displayable mismatch from checked tuple refinements

---

## Common Usage Patterns

### Owned graph inside one brand

```rust
use isl::{Context, Dyn, Set, SetSpace};

struct Model<'id> {
    ctx: Context<'id>,
    domain: Set<'id, Dyn>,
}

impl<'id> Model<'id> {
    fn new(ctx: Context<'id>) -> Self {
        let space = SetSpace::<Dyn>::try_from_space(ctx.set_space(0, 2)).unwrap();
        Self { domain: Set::universe(space), ctx }
    }
}

let dims = Context::with(|ctx| Model::new(ctx).domain.space().total_dim());
assert_eq!(dims, 2);
```

### Exact tuple schema

```rust
use isl::{Context, Dyn, Exact, Set, SetSpace, Space, SpaceTuple, TupleSchema};

struct Stmt;
struct StmtSchema;
impl TupleSchema for StmtSchema {
    type Role = Stmt;
    fn matches(space: &Space<'_>, tuple: SpaceTuple) -> bool {
        space.tuple_name(tuple) == Some("S") && space.tuple_dim(tuple) == Some(2)
    }
}

Context::with(|ctx| {
    let space = SetSpace::<Dyn>::try_from_space(
        ctx.set_space(0, 2).set_tuple_name(SpaceTuple::Set, "S"),
    )
    .unwrap()
    .try_exact::<StmtSchema>()
    .unwrap();
    let _s: Set<'_, Exact<StmtSchema>> = Set::universe(space);
});
```

### Schedule cursor edit

```text
Schedule::from_domain(union_set)
  .root()                          // ScheduleNode cursor
  .insert_filter(...) / insert_partial_schedule(...) / ...
  .into_owned() / view() / try_into_band() ...
```

Navigation methods consume `self` and return the moved cursor (clone first if
you need both positions).

### Cancellation (unwind panics only)

```rust
// cfg(panic = "unwind")
let token = ctx.cancel_token(); // Send+Sync; may cancel from another thread
ctx.with_cancellation(&token, |scope| {
    scope.checkpoint(); // observes token / abort
    // ...
})?;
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
6. **Compile-fail coverage:**  
   [`rust-v3/tests/ui/context_brand/`](rust-v3/tests/ui/context_brand) and
   [`rust-v3/tests/ui/tuple/`](rust-v3/tests/ui/tuple).

---

## Source Pointers

| Concern | Start here |
|---|---|
| Public export list | [`rust-v3/src/lib.rs`](rust-v3/src/lib.rs) |
| Brand / cancel | [`rust-v3/src/context.rs`](rust-v3/src/context.rs) |
| Tuple lattice | [`rust-v3/src/tuple.rs`](rust-v3/src/tuple.rs) |
| Spaces | [`rust-v3/src/space.rs`](rust-v3/src/space.rs) |
| Rows & relations | [`local_space.rs`](rust-v3/src/local_space.rs), [`aff.rs`](rust-v3/src/aff.rs), [`relation.rs`](rust-v3/src/relation.rs) |
| Composites | [`expression.rs`](rust-v3/src/expression.rs) |
| Schedule / AST / flow | [`schedule.rs`](rust-v3/src/schedule.rs), [`ast_model.rs`](rust-v3/src/ast_model.rs), [`flow_model.rs`](rust-v3/src/flow_model.rs) |
| Design contracts | [`rust-v3/data-model-design.md`](rust-v3/data-model-design.md), brand addendum + acceptance criteria beside it |

Validation:

```sh
cargo test --manifest-path rust-v3/Cargo.toml --all-targets --all-features
cargo test --manifest-path rust-v3/Cargo.toml --test context_brand_compile --all-features
cargo test --manifest-path rust-v3/Cargo.toml --test tuple_compile --all-features
```

| Suite | Contract |
|---|---|
| `tests/core_model.rs` | context, ids, vals, storage, spaces, aff, relations |
| `tests/expression_model.rs` | pw/multi/union + points |
| `tests/subsystem_fixtures.rs` | AST, schedule, flow, derived, polynomial |
| `tests/model_properties.rs` | property tests for surgery/empties |
| `tests/c_structural_differential.rs` | selected C-oracle structural diffs |
| `tests/context_brand_compile.rs` / `tuple_compile.rs` | UI pass/fail |

---

## What Is Intentionally Absent

- Escaping context constructors / brand erasure / `Send` branded graphs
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
- `[INFERENCE]` Options on `Context` / `AstBuild` / `AstPrintOptions` /
  `ScheduleConstraints` are forward-looking storage for algorithms not yet ported.
- `[INFERENCE]` `UnionFlow` and most `derived` types exist so future algorithms
  have stable result shapes; they are not evidence those algorithms exist.
- Method-level authority is generated rustdoc / source. This file tracks the
  stable shape of the surface, not every dim-surgery overload.
