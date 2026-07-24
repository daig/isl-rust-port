# ISL Rust v3 data-model quickstart reference

**Scope:** the implemented crate in [`rust-v3/`](rust-v3), not the older Rust ports, the C API in
[`include/isl/`](include/isl), or the broader future API in `rust-port-api-design.md`.

**Current status:** a native, safe Rust model for persistent ISL-shaped values. It implements the
object graph, context identity, tuple typing, exact coefficient storage, copy-on-write updates,
schedules, AST values, flow inputs/results, and optional quasi-polynomials. It is **not yet an ISL
solver or text interface**: parsing, printing, set/map algebra, scheduling, AST generation,
dependence computation, and most polynomial algorithms are outside this milestone.

## Read this first

1. The crate is local-only (`publish = false`), requires Rust 1.88, and exports its public API from
   the `isl` crate root. Implementation modules are private.
2. Every context-bearing type has a leading invariant brand lifetime, conventionally `'id`:
   `Context<'id>`, `Val<'id>`, `Space<'id>`, `Set<'id, S>`, `Map<'id, D, R>`, and so on.
3. A context can only be created by `Context::with` or `Context::with_options`. The higher-ranked
   closure creates a fresh brand and prevents the context or any value carrying that brand from
   escaping.
4. The lifetime is a **context identity brand**, not a borrow of the local `ctx` variable. Values
   own or transitively own an `Rc` context handle. A normal owned graph can contain both a
   `Context<'id>` and its values inside the closure.
5. Public transformations generally consume `self` and return a new persistent value. `Clone` is
   normally an `Rc` bump; editing a shared value detaches through copy-on-write.
6. Static tuple parameters describe only tuple role/shape. Runtime dimensions, names, IDs, nesting,
   coefficients, and pieces remain in the value.
7. Invalid indexes, incompatible spaces, malformed coefficient widths, and violated constructor
   contracts usually panic. `Result` is reserved for genuine checked refinements, downcasts,
   cancellation, and user errors.

Primary contracts:

- [`rust-v3/data-model-design.md`](rust-v3/data-model-design.md) — base representation design.
- [`rust-v3/data-model-design-context-brand-addendum.md`](rust-v3/data-model-design-context-brand-addendum.md)
  — normative branded-context amendment.
- [`rust-v3/data-model-acceptance-criteria.md`](rust-v3/data-model-acceptance-criteria.md) and
  [`rust-v3/data-model-context-brand-migration-completion-criteria.md`](rust-v3/data-model-context-brand-migration-completion-criteria.md)
  — executable completion boundaries.
- [`rust-v3/src/lib.rs`](rust-v3/src/lib.rs) — authoritative public re-export list.

## 1. Add the crate

The package has no runtime C dependency. Its only normal dependency is `rug` for arbitrary-precision
integers.

```toml
[dependencies]
isl = { path = "/path/to/isl/rust-v3" }
```

Enable the optional polynomial family explicitly:

```toml
[dependencies]
isl = { path = "/path/to/isl/rust-v3", features = ["polynomial"] }
```

`default = []`. The declared `stream` feature currently exposes no module or API. See
[`rust-v3/Cargo.toml`](rust-v3/Cargo.toml).

## 2. Mental model

```text
Context::with
    |
    +-- Context<'id> -------------------------------+
    |       | canonical factories                   |
    |       +-- Val / Id / Space / IntVec / IntMat |
    |                                               |
    +-- spaces -> local spaces -> affine rows ------+-- all retain the same Rc context
    |                    |                          |
    |                    +-- relations/expressions -+
    |                                               |
    +-- schedules / AST / flow / polynomials -------+

' id  = fresh invariant context identity
S,D,R = tuple specifications (shape/semantic role), independent of 'id
```

There are three different notions to keep separate:

| Notion | Encoded by | What it prevents |
|---|---|---|
| Context universe | invariant `'id` | composing values created by different contexts |
| Runtime space | `Space<'id>` data | incompatible parameter/tuple metadata |
| Static tuple claim | `S`, `D`, `R: TupleSpec` | selected wrong-role/wrong-arity compositions |

The brand proves context sameness at compile time. Tuple specifications add optional semantic/shape
information. Runtime checks still enforce all facts that are not represented in those types.

## 3. Context lifecycle and ownership

### 3.1 The only construction boundary

```rust
use isl::Context;

let answer = Context::with(|ctx| {
    let answer = ctx.val(40) + ctx.val(2);
    answer.to_i64()
});

assert_eq!(answer, Some(42));
```

The public signatures are conceptually:

```rust,ignore
pub fn with<R>(f: impl for<'fresh> FnOnce(Context<'fresh>) -> R) -> R;
pub fn with_options<R>(
    options: ContextOptions,
    f: impl for<'fresh> FnOnce(Context<'fresh>) -> R,
) -> R;
```

`R` cannot depend on the fresh lifetime chosen for that invocation. Consequently, none of these can
escape safely:

```rust,compile_fail
let context = Context::with(|ctx| ctx);
let value = Context::with(|ctx| ctx.val(1));
let space = Context::with(|ctx| ctx.set_space(0, 2));
```

This also makes separately nested invocations different types:

```rust,compile_fail
use isl::{Context, Dyn, Set, SetSpace};

Context::with(|left| {
    Context::with(|right| {
        let left_set = Set::<Dyn>::universe(
            SetSpace::try_from_space(left.set_space(0, 1)).unwrap(),
        );
        let right_basic = Set::<Dyn>::universe(
            SetSpace::try_from_space(right.set_space(0, 1)).unwrap(),
        )
        .basic_set(0)
        .clone();
        let _mixed = left_set.add_basic_set(right_basic); // distinct brands
    });
});
```

The compile-fail matrix under
[`rust-v3/tests/ui/context_brand/fail/`](rust-v3/tests/ui/context_brand/fail) covers direct roots,
containers, expressions, schedules, AST views/refinements, errors, cancellation scopes, unions,
low-level values, cross-brand composition, static storage, and thread transfer.

### 3.2 `'id` is not a borrow of `ctx`

This ordinary owned graph is valid. No field borrows another field:

```rust
use isl::{Context, Dyn, Set, SetSpace};

struct Model<'id> {
    ctx: Context<'id>,
    domain: Set<'id, Dyn>,
}

impl<'id> Model<'id> {
    fn new(ctx: Context<'id>) -> Self {
        let space = SetSpace::<Dyn>::try_from_space(ctx.set_space(0, 2))
            .expect("set-shaped space");
        let domain = Set::universe(space);
        Self { ctx, domain }
    }
}

let dimensions = Context::with(|ctx| {
    let model = Model::new(ctx);
    let _context_option = model.ctx.ast_build_atomic_upper_bound();
    model.domain.space().total_dim()
});
assert_eq!(dimensions, 2);
```

Each value keeps the context state alive directly or through a contained witness. `Context::clone`
is an `Rc` handle clone. The inner context drops after the last branded object in the invocation is
dropped. The outer closure is still the maximum safe lifetime of the entire universe.

A bounded synchronous pipeline can keep its complete graph inside one `Context::with` scope. A GUI,
plugin host, service registry, or executor that requires ordinary `'static` application state
cannot directly store that graph. Such a host must keep use inside the scope, expose
callback-scoped access, or introduce its own identity-erased owner boundary. There is no safe
constructor that returns an independently owned `Context` plus branded graph.

Implementation: [`rust-v3/src/context.rs:58-151`](rust-v3/src/context.rs#L58-L151).

### 3.3 Context factories and state

`Context<'id>` is the canonical factory for context-only roots:

| Family | Entry points |
|---|---|
| Scalars | `val`, `val_zero`, `val_one`, `val_nan`, `val_infty`, `val_neg_infty`, `val_fraction` |
| IDs | `id`, `id_with_user`, `anonymous_id`, `anonymous_id_with_user` |
| Spaces | `params_space`, `set_space`, `map_space` |
| Dense storage | `int_vec`, `int_vec_zero`, `int_mat` |
| AST roots | `ast_block`, `ast_print_options` |
| Operation state | `abort`, `is_aborted`, `cancel_token`; unwind-only cancellation scopes |
| Options | getters/setters for schedule SCC serialization and atomic AST upper bounds |

Constructors that already receive a context-bearing witness stay on the result type: for example
`LocalSpace::from_space`, `BasicSet::from_constraints`, `Set::universe`,
`Schedule::from_domain`, `AstBuild::from_context`, and `UnionAccessInfo::from_sink`. Do not pass a
redundant `&Context` to those constructors.

`ContextOptions` is a pre-construction builder with two booleans:

```rust
use isl::{Context, ContextOptions};

let enabled = Context::with_options(
    ContextOptions::default()
        .with_schedule_serialize_sccs(true)
        .with_ast_build_atomic_upper_bound(false),
    |ctx| ctx.schedule_serialize_sccs(),
);
assert!(enabled);
```

The options are retained mutable state; this model-only crate does not yet implement the scheduler
or AST-generation algorithms that would consume them.

### 3.4 Threading, abort, and cancellation

All branded object graphs are `!Send + !Sync`; the implementation uses `Rc`, `Cell`, `RefCell`, and
`OnceCell`. `CancelToken` is the deliberate exception: it is cloneable, `Send + Sync`, and uses an
`Arc<AtomicBool>` so another thread can signal work in the owning context.

- `ctx.abort()` is sticky. Later checkpointed operations panic with `"context is aborted"`.
- `ctx.cancel_token()` creates a token associated with that context.
- With `panic = "unwind"`, `with_cancellation` converts its private cancellation unwind into
  `Result<T, Cancelled>`; `try_with_cancellation` also preserves a user error as
  `ScopeError::User(E)`.
- `CancelScope<'id, 'scope>` cannot outlive the active call. Lazy iterators/callbacks that need
  cancellation should carry this second scope lifetime, not only `'id`.
- With `panic = "abort"`, the scoped conversion methods are absent; the token can still be signaled.

Implementation: [`rust-v3/src/context.rs:182-455`](rust-v3/src/context.rs#L182-L455).

## 4. The persistent-value contract

Most public model objects are opaque `Rc` handles.

```text
let b = a.clone();       // normally O(1), shares immutable core
let c = a.edit(...);     // consumes a; edits uniquely owned core or detaches
                         // b retains the old value
```

Important details:

- Transformations usually consume `self`, return `Self` or a weakened type, and are `#[must_use]`.
  Bind the result; calling a transformation and discarding it does not mutate another clone.
- Handle structs themselves are generally not annotated `#[must_use]`.
- Copy-on-write exists at multiple layers. Editing an outer collection can detach its outer vector;
  editing one nested relation can detach only that relation.
- A cached borrowed view (`basic_set`, `entry`, AST/schedule view) may materialize cheap typed
  wrappers. Clone resets some wrapper view caches while sharing the underlying core.
- Do not infer that every transformation is allocation-free when uniquely owned. Some dimension
  surgery and reconstruction paths build fresh outer storage even though ordinary `Rc::make_mut`
  edits can stay in place.
- Empty and zero-arity values retain an explicit `Space` or domain witness; shape/context never has
  to be guessed from a first element.

The COW instrumentation lives at [`rust-v3/src/cow.rs`](rust-v3/src/cow.rs). Behavioral allocation
contracts are exercised by module tests and release-mode tests.

## 5. Spaces, dimensions, and tuple typing

### 5.1 Runtime spaces

`Space<'id>` stores parameters plus one of three shapes:

| Shape | Runtime tuple dimensions | Typical factory |
|---|---|---|
| Parameter-only | parameters | `ctx.params_space(p)` |
| Set | parameters + set tuple | `ctx.set_space(p, set)` |
| Map | parameters + input + output tuple | `ctx.map_space(p, in, out)` |

Use the correct selector enum:

- `SpaceDim`: generic `Param`, `Set`, `In`, `Out` operations on `Space`/`LocalSpace`.
- `SetDim`: only `Param` or `Set` for set-family surgery.
- `MapDim`: only `Param`, `In`, or `Out` for map-family surgery.
- `AffCoeffDim`: `Constant`, `Param`, `In`, or local `Div` coefficient access on `Aff`.
- `SpaceTuple`: tuple metadata (`Set`, `In`, `Out`).
- `SetSpace<'id, S>` and `MapSpace<'id, D, R>` are checked shape wrappers. Convert with
  `try_from_space`, or use `Space::try_into_set` / `try_into_map` when preserving the original value
  on failure matters.

A `Space` owns optional `Id`s for parameter/dimension/tuple names and optional nested tuple spaces.
It publicly supports metadata edits, insertion/removal/movement of dimensions, map wrapping/
unwrapping, and structural equality/hash. Parameter reordering itself is internal machinery used
by operations such as `Point::align_params` and heterogeneous-union insertion.

Implementation: [`rust-v3/src/space.rs`](rust-v3/src/space.rs).

### 5.2 Static tuple specifications

The tuple parameter lattice is deliberately narrower than the runtime space:

| Specification | Meaning | How obtained |
|---|---|---|
| `Dyn` | no static tuple claim | default; `erase()` |
| `Role<R>` | application semantic role `R`; no arity check | `assume_role::<R>()` |
| `Fixed<R, N>` | role `R` and arity `N` | `Role<R>::try_fix_arity::<N>()` |
| `Exact<S>` | user-defined `TupleSchema` matches runtime metadata | `try_exact::<S>()` |
| `Anonymous` | runtime tuple has no tuple ID | checked refinement |
| `Pair<A, B>` | wrapped/nested tuple consisting of `A` and `B` | checked refinement |

`TupleSpec` is sealed; users define exact contracts through `TupleSchema`:

```rust
use isl::{Context, Dyn, Exact, Set, SetSpace, Space, SpaceTuple, TupleSchema};

struct Statement;
struct StatementSchema;

impl TupleSchema for StatementSchema {
    type Role = Statement;

    fn matches(space: &Space<'_>, tuple: SpaceTuple) -> bool {
        space.tuple_name(tuple) == Some("S") && space.tuple_dim(tuple) == Some(2)
    }
}

Context::with(|ctx| {
    let runtime = ctx
        .set_space(0, 2)
        .set_tuple_name(SpaceTuple::Set, "S");
    let checked = SetSpace::<Dyn>::try_from_space(runtime).expect("set-shaped space");
    let exact = checked
        .try_exact::<StatementSchema>()
        .expect("StatementSchema");
    let statements: Set<'_, Exact<StatementSchema>> = Set::universe(exact);
    assert_eq!(statements.space().tuple_name(SpaceTuple::Set), Some("S"));
});
```

`Role<R>` is an unchecked application assertion. It does **not** inspect tuple name, ID, or arity.
Use `Exact<S>` when that evidence matters, or `Fixed<R, N>` when only arity matters.

### 5.3 Weakening after shape changes

Every `TupleSpec` has `type Weakened`. Parameter-only edits preserve tuple claims; tuple-dimension
edits return the weakened claim:

```text
Dyn                  -> Dyn
Role<R>              -> Role<R>
Fixed<R, N>          -> Role<R>
Exact<S>             -> Role<S::Role>
Anonymous            -> Anonymous
Pair<A, B>           -> Pair<A::Weakened, B::Weakened>
```

Examples:

```text
Set<'id, Fixed<Statement, 2>>::add_params(1)
    -> Set<'id, Fixed<Statement, 2>>

Set<'id, Fixed<Statement, 2>>::add_set_dims(1)
    -> Set<'id, Role<Statement>>
```

Use `erase`, `erase_domain`, or `erase_range` to discard claims explicitly. Core relation families
also expose `try_refine`; checked space wrappers expose `try_exact` and arity refinement. Refinement
coverage is not perfectly uniform across every composite family, so inspect the concrete type's
Rustdoc rather than assuming a universal conversion trait.

Implementation: [`rust-v3/src/tuple.rs`](rust-v3/src/tuple.rs) and checked wrappers in
[`rust-v3/src/space.rs:842-1191`](rust-v3/src/space.rs#L842-L1191).

## 6. Constructing a relation from exact rows

Until parsing and algebra land, the fundamental construction path is explicit:

```text
Context -> Space -> checked SetSpace/MapSpace -> LocalSpace
        -> Constraint rows -> BasicSet/BasicMap -> Set/Map
```

Example: one parameter `n`, two set dimensions `(i, j)`, and the inequality `i >= 0`.
Constraint row order is constant, parameters, inputs, outputs/set dimensions, then local divisions.
An inequality row represents a nonnegative affine expression.

```rust
use isl::{
    BasicSet, Constraint, Context, Dyn, LocalSpace, Set, SetSpace, SpaceDim, SpaceTuple,
};

let disjuncts = Context::with(|ctx| {
    let runtime = ctx
        .set_space(1, 2)
        .set_tuple_name(SpaceTuple::Set, "S")
        .set_dim_name(SpaceDim::Param, 0, "n")
        .set_dim_name(SpaceDim::Set, 0, "i")
        .set_dim_name(SpaceDim::Set, 1, "j");
    let checked = SetSpace::<Dyn>::try_from_space(runtime).expect("set-shaped space");
    let local = LocalSpace::from_space(checked.into_space());

    // [constant, n, i, j]
    let i_nonnegative = Constraint::inequality(local.clone(), ctx.int_vec([0, 0, 1, 0]));
    let basic = BasicSet::<Dyn>::from_constraints(local, vec![i_nonnegative]);
    let set = Set::<Dyn>::from_basic_set(basic);

    assert!(!set.is_empty());
    assert_eq!(set.basic_set(0).constraints().len(), 1);
    set.n_basic_set()
});
assert_eq!(disjuncts, 1);
```

For maps, use a map-shaped `LocalSpace`, `BasicMap`, and `Map`. Constructor checks reject rows whose
width/local space disagrees. Dimension surgery updates spaces, constraints, affine coefficients,
local divisions, nested relation members, and relevant caches throughout the containing family.

## 7. Core value families

### 7.1 IDs

`Id<'id>` is an interned identity, not a string:

- `ctx.id(name)` weakly interns a plain name. Repeated creation returns the same live identity.
- `ctx.anonymous_id()` has no name and is always a fresh identity.
- `IdUser<T>` is a context-free, typed, reference-identity token holding `T: Any`.
  `id_with_user(name, token)` and `anonymous_id_with_user(token)` reuse identity when the same token
  is reused. `user::<T>()` downcasts safely.
- Equality and hash are pointer identity. Same spelling in different contexts is unequal.
- `Id` has `Eq + Hash`, but intentionally no `Ord` or `Borrow<str>`.
- Intern-table entries are weak; dropping the last `Id` allows replacement without leaking its user
  payload.

Cross-brand `Id` comparison is allowed for observation; branded composition is not.
Implementation: [`rust-v3/src/id.rs`](rust-v3/src/id.rs).

### 7.2 Exact scalar values

`Val<'id>` stores one of:

- normalized arbitrary-precision rational `numerator / positive denominator`;
- positive infinity;
- negative infinity;
- NaN.

Factories live on `Context`; finite construction normalizes sign and gcd. `IntoVal<'id>` lets integer
primitives and same-brand `Val`s feed arithmetic. The crate implements `+`, `-`, `*`, `/`, unary
`-`, numeric predicates, sign predicates, floor/ceil/truncation, absolute value, gcd, comparisons,
and exact integer extraction.

`Val` has cross-brand `PartialEq`/`PartialOrd`, but not `Eq`/`Ord` because NaN is unordered and unequal
to itself. Arithmetic is same-brand. Implementation: [`rust-v3/src/val.rs`](rust-v3/src/val.rs).

### 7.3 Dense integer storage

- `IntVec<'id>`: opaque arbitrary-precision integer vector; `get` returns a `Val`, while public
  constructors and `set` accept `i64`. Supports insert/drop/move and COW.
- `IntMat<'id>`: row-major dense matrix; validates rectangular construction, supports indexed
  `get`/`set`, and structural equality.
- Empty `0 x N` matrices cannot infer `N` from rows; `ctx.int_mat(Vec::new())` represents `0 x 0`.

Implementation: [`rust-v3/src/storage.rs`](rust-v3/src/storage.rs).

### 7.4 Local spaces, affine rows, and constraints

- `LocalSpace<'id, S>` = runtime `Space` plus ordered local integer-division rows. Divisions may
  be unknown or normalized known rows. Dimension surgery rewrites every division consistently.
- `Constraint<'id>` = equality or nonnegative inequality over one local space and one exact integer
  row.
- `Aff<'id, D>` = finite rational affine expression or NaN over a set-shaped local space. Build with
  `zero_on_domain`, `constant`, `variable`, or `from_coefficients`.
- `MultiAff`, `MultiVal`, and `MultiId` are tuple-valued containers with an explicit result space and
  arity checks.

These are representation operations, not affine simplification/optimization algorithms.
Implementation: [`rust-v3/src/local_space.rs`](rust-v3/src/local_space.rs) and
[`rust-v3/src/aff.rs`](rust-v3/src/aff.rs).

### 7.5 Relations

| Type | Model |
|---|---|
| `BasicSet<'id, S>` | one conjunction of constraints over a set local space; explicit empty supported |
| `BasicMap<'id, D, R>` | one conjunction over a map local space; explicit empty supported |
| `Set<'id, S>` | ordered disjunction of same-space basic sets plus disjointness/sample/hull facts |
| `Map<'id, D, R>` | ordered disjunction of same-space basic maps plus equivalent facts |
| `Point<'id, S>` | void point or normalized rational coordinates in a checked set space |
| `UnionSet<'id, S>` | heterogeneous sets keyed by parameter-insensitive tuple identity |
| `UnionMap<'id, D, R>` | heterogeneous maps keyed by domain/range tuple identity |

Available operations are constructors, views, metadata/dimension surgery, union-entry insertion,
parameter alignment inside unions, type erasure/refinement, and representation equality. There is no
public intersection, union algebra, projection, image/preimage, hull computation, satisfiability, or
solver-backed semantic equality in this milestone.

Implementation: [`rust-v3/src/relation.rs`](rust-v3/src/relation.rs) and union containers in
[`rust-v3/src/expression.rs`](rust-v3/src/expression.rs).

### 7.6 Piecewise, multi, and union expressions

| Family | Meaning |
|---|---|
| `PwAff` | ordered `(Set, Aff)` pieces over one domain space; optional disjoint fact |
| `MultiAff` | tuple of affine expressions sharing one domain |
| `PwMultiAff` | ordered piecewise `MultiAff` values |
| `MultiPwAff` | tuple whose elements are `PwAff`s |
| `UnionPwAff` | heterogeneous scalar `PwAff` entries |
| `UnionPwMultiAff` | heterogeneous `PwMultiAff` entries |
| `MultiUnionPwAff` | result tuple whose elements are union piecewise-affine expressions; explicit domain witness |
| `MultiVal`, `MultiId` | tuple containers without affine domain semantics |

Names are intentionally similar but the structures are not interchangeable. In particular,
`PwMultiAff` is piecewise tuples, while `MultiPwAff` is a tuple of piecewise scalars. Empty
heterogeneous containers retain a parameter-only space; zero-result multi values require an
explicit domain witness where element inference is impossible.

Implementation: [`rust-v3/src/expression.rs`](rust-v3/src/expression.rs) and tuple-valued affine
containers in [`rust-v3/src/aff.rs`](rust-v3/src/aff.rs).

## 8. Higher-level persistent models

### 8.1 Schedule trees and cursors

`Schedule<'id, S>` owns a domain `UnionSet` and a persistent internal tree. Construct with
`Schedule::from_domain`; navigate the public tree surface from `schedule.root()`.

`ScheduleNode<'id, S>` is an immutable cursor: a schedule plus a persistent child-index path. It
supports `parent`, `child`, sibling traversal, ancestor navigation, `kind`, borrowed `view`, owned
kind downcasts, and consuming subtree edits. Nodes cover leaf, band, context, domain, expansion,
extension, filter, guard, mark, sequence, and set. Kind-specific refs/nodes expose only their valid
payload and update operations.

This is schedule **state and tree editing**, not schedule-constraint solving or schedule generation.
`ScheduleConstraints` stores domain, context, validity/proximity/coincidence/conditional relations;
it does not compute a schedule.

Implementation: [`rust-v3/src/schedule.rs`](rust-v3/src/schedule.rs).

### 8.2 AST values, views, and build state

- `AstExpr` variants: integer, identifier, operation. `AstOp` validates arity. `AstExprView` and
  borrowed kind refs avoid exposing representation; `AstExprOwned` preserves owned downcasts.
- `AstNode` variants: block, if, for, user, mark. Borrowed views, owned downcasts, and kind-specific
  persistent edits preserve unaffected clones.
- `ctx.ast_block(children)` is the canonical context-only node root. Other variants are rooted in
  mandatory IDs/expressions/nodes.
- `AstBuild::from_context(parameter_set)` stores build context, loop options, generated/provided
  iterator IDs, and optional schedule-node state. It explicitly has no generation algorithms or
  stored callbacks.
- `ctx.ast_print_options()` stores two callback-free formatting flags. It is not a printer.

Implementation: [`rust-v3/src/ast_model.rs`](rust-v3/src/ast_model.rs).

### 8.3 Flow model

`UnionAccessInfo<'id, S, A>` stores sink, must-source, may-source, kill relations, and execution order
(`Schedule` or schedule `UnionMap`). `UnionFlow` is the shape of a materialized must/may dependence
and no-source result.

Dependence computation is intentionally absent. `UnionFlow` construction is crate-private outside
tests, so consumers can inspect a result once a future algorithm or internal producer supplies it
but cannot claim to compute one through this crate today.

Implementation: [`rust-v3/src/flow_model.rs`](rust-v3/src/flow_model.rs).

### 8.4 Derived geometry

`FixedBox`, `StrideInfo`, `Vertices`, `Vertex`, `Cell`, and `ExternalVertex` preserve the intended
result/view shapes for fixed boxes, strides, and parametric chamber/vertex decompositions. Public
APIs are predominantly accessors and persistent views; production constructors/computations are not
part of this milestone.

Implementation: [`rust-v3/src/derived.rs`](rust-v3/src/derived.rs).

### 8.5 Polynomial feature

With `features = ["polynomial"]`:

- `QPolynomial` stores a recursive quasi-polynomial node: constant or polynomial in one variable.
- `Term` stores one exact rational coefficient with a complete exponent vector.
- `FoldKind` selects min or max for `QPolynomialFold`.
- `QPolynomialFold` stores min/max folds of quasi-polynomials.
- `PwQPolynomial` and `PwQPolynomialFold` store ordered domain pieces.
- `UnionPwQPolynomial` and `UnionPwQPolynomialFold` store heterogeneous tuple-keyed entries.
- APIs cover construction, views, dimension surgery, folds, union insertion, and structural
  equality. They do not provide general evaluation, optimization, or algebra.

Implementation: [`rust-v3/src/polynomial.rs`](rust-v3/src/polynomial.rs).

## 9. Equality, identity, and cached facts

Do not treat every `*_is_equal` spelling as mathematical equivalence.

| API | Meaning |
|---|---|
| `Val` `==` / `partial_cmp` | numeric extended-rational observation, cross-brand allowed |
| `Id` `==` / `Hash` | interned pointer identity, cross-brand observation allowed |
| `Space` `==` / `Hash` | structural tuple/parameter metadata; IDs retain identity semantics |
| `plain_is_equal` | representation-oriented equality for rows, piece order, members, and relevant flags |
| `is_disjoint`, sample/hull/normalization fields | retained or invalidated facts/caches, not newly solver-proved facts |

Many relation/expression/schedule types intentionally do not implement `PartialEq`; use their
explicit observation methods. A value can be mathematically equivalent yet fail `plain_is_equal`
because disjunct/piece order or representation differs. Conversely, a flag reports retained model
state, not the output of a missing analysis.

## 10. Errors and panic policy

### Expected `Result` surfaces

- `SetSpace::try_from_space`, `MapSpace::try_from_space`, `Space::try_into_*` — shape checks.
- `try_exact`, `try_fix_arity` / `try_fix_arities` — tuple checks returning `TupleMismatch`.
- `try_refine` — typed relation refinement; often returns the original value on mismatch.
- `try_into_*` on schedule/AST owned kinds — `KindDowncastError<T, K>` retains the original value.
- `with_cancellation` / `try_with_cancellation` — cancellation and user errors under unwind.

### Expected panics

- out-of-range indexing or dimension ranges;
- integer/shape overflow;
- wrong coefficient width or element arity;
- incompatible spaces/parameters/tuple keys;
- invalid AST operation arity or schedule-node applicability;
- use after sticky context abort or inactive cancellation scope;
- private invariant failures.

This API treats most of these as programmer contract violations. It does not currently offer a
fully fallible mirror. `#[track_caller]` is used widely to put the panic at the caller. Error types
live in [`rust-v3/src/error.rs`](rust-v3/src/error.rs); constructor panic contracts are documented on
the concrete methods.

## 11. Complete crate-root API map

All names below are re-exported directly from `isl`; implementation modules are not public.

| Source | Public crate-root surface |
|---|---|
| [`context.rs`](rust-v3/src/context.rs) | `Context`, `ContextOptions`, `CancelToken`, `CancelScope`, `CancelKind`, `Cancelled`, `ScopeError` |
| [`val.rs`](rust-v3/src/val.rs) | `Val`, `IntoVal` |
| [`id.rs`](rust-v3/src/id.rs) | `Id`, `IdArg`, `IdUser`, `IntoIdArg`, `IntoName` |
| [`storage.rs`](rust-v3/src/storage.rs) | `IntVec`, `IntMat` |
| [`tuple.rs`](rust-v3/src/tuple.rs) | `Dyn`, `Role`, `Fixed`, `Exact`, `Anonymous`, `Pair`, `TupleSpec`, `TupleSchema`, `TupleMismatch` |
| [`space.rs`](rust-v3/src/space.rs) | `Space`, `SetSpace`, `MapSpace`, `SpaceDim`, `SpaceTuple`, `SetDim`, `MapDim`, `AffCoeffDim` |
| [`local_space.rs`](rust-v3/src/local_space.rs) | `LocalSpace` |
| [`aff.rs`](rust-v3/src/aff.rs) | `Constraint`, `ConstraintKind`, `Aff`, `MultiAff`, `MultiVal`, `MultiId` |
| [`relation.rs`](rust-v3/src/relation.rs) | `BasicSet`, `BasicMap`, `Set`, `Map`, `Point` |
| [`expression.rs`](rust-v3/src/expression.rs) | `PwAff`, `PwMultiAff`, `MultiPwAff`, `UnionSet`, `UnionMap`, `UnionPwAff`, `UnionPwMultiAff`, `MultiUnionPwAff` |
| [`schedule.rs`](rust-v3/src/schedule.rs) | `Schedule`, `ScheduleConstraints`, `ScheduleNode`, `ScheduleNodeKind`, `ScheduleNodeView`, `ScheduleNodeOwned`, `AstLoopType`; `BandNode`/`BandNodeRef`, `ContextNode`/`ContextNodeRef`, `DomainNode`/`DomainNodeRef`, `ExpansionNode`/`ExpansionNodeRef`, `ExtensionNode`/`ExtensionNodeRef`, `FilterNode`/`FilterNodeRef`, `GuardNode`/`GuardNodeRef`, `LeafNode`/`LeafNodeRef`, `MarkNode`/`MarkNodeRef`, `SequenceNode`/`SequenceNodeRef`, `SetNode`/`SetNodeRef` |
| [`ast_model.rs`](rust-v3/src/ast_model.rs) | `AstOp`, `AstExprKind`, `AstExpr`, `AstExprView`, `AstExprOwned`, `AstIntegerRef`/`AstIntegerOwned`, `AstIdentifierRef`/`AstIdentifierOwned`, `AstOperationRef`/`AstOperationOwned`; `AstNodeKind`, `AstNode`, `AstNodeView`, `AstNodeOwned`, `AstBlockRef`/`AstBlockOwned`, `AstIfRef`/`AstIfOwned`, `AstForRef`/`AstForOwned`, `AstUserRef`/`AstUserOwned`, `AstMarkRef`/`AstMarkOwned`; `AstBuild`, `AstPrintOptions` |
| [`flow_model.rs`](rust-v3/src/flow_model.rs) | `ExecutionOrder`, `UnionAccessInfo`, `UnionFlow` |
| [`derived.rs`](rust-v3/src/derived.rs) | `FixedBox`, `StrideInfo`, `Vertices`, `Vertex`, `Cell`, `ExternalVertex` |
| [`error.rs`](rust-v3/src/error.rs) | `KindDowncastError` (`TupleMismatch` is re-exported with the tuple API) |
| [`polynomial.rs`](rust-v3/src/polynomial.rs), feature `polynomial` | `FoldKind`, `Term`, `QPolynomial`, `QPolynomialFold`, `PwQPolynomial`, `PwQPolynomialFold`, `UnionPwQPolynomial`, `UnionPwQPolynomialFold` |

`MultiAff` appears in both conceptual family rows but is exported once. The exact authoritative list
is [`rust-v3/src/lib.rs:109-144`](rust-v3/src/lib.rs#L109-L144).

One current reachability rough edge: `QPolynomial::node_kind()` publicly returns
`QPolynomialNodeKind`, but that enum is not re-exported from the private `polynomial` module.
Callers cannot name its variants through a public path. `[INFERENCE]` This is an API defect to
resolve, not an omitted crate-root export to document around.

## 12. What is intentionally absent

Do not infer these from names or from the broader design documents:

- `Context::new`, `Context::default`, or any safe escaping context constructor;
- parsing and text printing (`parse`, `Display` as ISL syntax, printer/stream objects);
- the broad C `isl_*` algorithm surface;
- runtime mixed-context fallback checks for composition—the type system prevents it;
- `Send`/`Sync` branded graphs;
- a general serializable/identity-erased owner wrapper;
- public unsafe code, raw C pointers, or FFI-backed storage;
- flow/schedule/AST/derived-result computation;
- universal `Eq`, `Ord`, or solver-backed semantic equality;
- a uniform fallible alternative to contract panics.

The parser/printer split is explicit in
[`rust-v3/parse-print-acceptance-criteria.md`](rust-v3/parse-print-acceptance-criteria.md). The broad
future-facing design in `rust-port-api-design.md` is not a statement that those APIs already exist.

## 13. Practical critique checklist

Use these questions when reviewing whether this model fits the next stage.

`[INFERENCE]` **Strongest decisions:** generative branding makes cross-context composition and
escape compile failures; explicit empty witnesses remove shape guessing; invariant-preserving
weakening makes dimension edits honest; value-preserving downcasts/refinements avoid destructive
type probes; native `Rc` COW keeps the representation independent of the C ABI.

`[INFERENCE]` **Main risks:** the current crate models far more than it can compute; the lexical
brand conflicts with ordinary `'static` ownership; panic-first contracts are harsh at untrusted
boundaries; tuple generics add a second pervasive type axis; direct coefficient rows are a low-level
construction interface; and at least one public polynomial discriminator is not publicly nameable.

### Lifecycle and integration

- Can the whole consumer run inside one `Context::with` scope?
- Does any framework require the resulting model to be `'static`, `Send`, or stored after a callback
  returns? If yes, the current brand boundary is a real integration constraint, not cosmetic syntax.
- Will multiple independent contexts coexist dynamically? Arbitrary heterogeneous collections of
  distinct brands need sequential processing, static nesting, callback-scoped access, or identity
  erasure plus runtime checks.
- Is the lack of parsing/serialization acceptable? Today there is no built-in textual bridge for
  moving a model between scopes or threads.

### Static tuple claims

- Is `Role<R>` being mistaken for checked evidence? `assume_role` is deliberately unchecked.
- Does a shape-changing method weaken `Fixed`/`Exact` at the right boundary?
- Are `Dyn` erasures hiding a useful invariant, or are tuple generics spreading into user data
  structures without paying for themselves?
- Does a custom `TupleSchema::matches` encode only stable identity/shape facts and avoid facts that
  normal transformations invalidate?

### Representation semantics

- Is `plain_is_equal` being used where mathematical equality is actually required?
- Are ordered pieces/disjuncts, explicit-empty sentinels, disjoint flags, unknown local divisions,
  and empty witnesses preserved across every mutation?
- Does a cache invalidate on every relevant edit, including nested edits and parameter alignment?
- Is code accidentally treating flow, schedule constraints, AST build state, or derived result
  shapes as if the missing algorithm had run?

### Ergonomics and failure behavior

- Are explicit coefficient vectors acceptable for callers before a parser or symbolic builder
  exists?
- Are panics appropriate for all malformed runtime inputs at the intended trust boundary?
- Do consuming transformations and `S::Weakened` return types remain legible in generic application
  code?
- Does the very large flat crate-root namespace remain discoverable as more algorithm families
  arrive?
- Should persistent handle types themselves gain `#[must_use]`, rather than only transformations?

### Performance

- Is a claimed hot edit actually unique at every nested `Rc` layer?
- Does it rebuild an outer `Vec` or cached view even when the core is unique?
- Are borrowed views retained only as long as needed, and are clone/view-cache costs measured in the
  real access pattern?
- Do zero-element constructors carry the minimum required witness without fabricating values?

## 14. Where to read and how to validate

Suggested reading order:

1. [`rust-v3/src/lib.rs`](rust-v3/src/lib.rs) — scope and exports.
2. [`rust-v3/src/context.rs`](rust-v3/src/context.rs),
   [`rust-v3/src/tuple.rs`](rust-v3/src/tuple.rs), and
   [`rust-v3/src/space.rs`](rust-v3/src/space.rs) — the three type-system axes.
3. [`rust-v3/src/local_space.rs`](rust-v3/src/local_space.rs),
   [`rust-v3/src/aff.rs`](rust-v3/src/aff.rs), and
   [`rust-v3/src/relation.rs`](rust-v3/src/relation.rs) — coefficient and relation core.
4. [`rust-v3/src/expression.rs`](rust-v3/src/expression.rs) — composites and heterogeneous unions.
5. Schedule, AST, flow, derived geometry, and polynomial modules only as needed.

Validation suites:

| Suite | Contract exercised |
|---|---|
| [`tests/core_model.rs`](rust-v3/tests/core_model.rs) | context/thread traits, IDs, values, storage, spaces, local divisions, affine rows, relations, lifecycle/cancellation |
| [`tests/expression_model.rs`](rust-v3/tests/expression_model.rs) | multi/piecewise/union families, points, cross-family dimension surgery |
| [`tests/subsystem_fixtures.rs`](rust-v3/tests/subsystem_fixtures.rs) | AST, schedule, flow, derived, and polynomial fixtures |
| [`tests/model_properties.rs`](rust-v3/tests/model_properties.rs) | deterministic property tests for surgery, inverses, storage, and empty states |
| [`tests/c_structural_differential.rs`](rust-v3/tests/c_structural_differential.rs) | selected structural results against a compiled C ISL oracle |
| [`tests/context_brand_compile.rs`](rust-v3/tests/context_brand_compile.rs) | pass/fail compile contracts for brand escape and composition |
| [`tests/tuple_compile.rs`](rust-v3/tests/tuple_compile.rs) | pass/fail compile contracts for tuple typing and weakening |

Useful commands from the repository root:

```sh
cargo check --manifest-path rust-v3/Cargo.toml --all-targets --all-features
cargo test --manifest-path rust-v3/Cargo.toml --all-targets --all-features
cargo test --manifest-path rust-v3/Cargo.toml --test context_brand_compile --all-features
cargo test --manifest-path rust-v3/Cargo.toml --test tuple_compile --all-features
RUSTDOCFLAGS="-D warnings" cargo doc --manifest-path rust-v3/Cargo.toml --no-deps --all-features
```

For API questions, generated Rustdoc is the signature-level authority; the source and normative
contracts above explain why the signatures have their current shape.
