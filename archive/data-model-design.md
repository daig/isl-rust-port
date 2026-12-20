# ISL Rust v3: data-model architecture

**Status:** Archived 2026-07-25. Historical base architecture for the v3 representation-first
data model. Tuple-phantom sections are superseded by the brand-only cutover recorded in
[`../TODO.md`](../TODO.md). Context-brand rules live in the sibling addendum below.

**Normative context amendment (historical):**
[`data-model-design-context-brand-addendum.md`](data-model-design-context-brand-addendum.md)
supersedes this document wherever it discusses context construction, context identity, object
brands, mixed-context validation, or context-rooted factories. The separate completion checklist
was removed after that migration completed.

**Research scope:** This base document was derived from `../../rust-port-api-design.md` and the
original isl C source and headers. Its original exclusion of later migration documents describes
how the base study was conducted; it does not override the normative context amendment above.

## 1. Decision summary

V3 should be a **representation-first port, not a struct-for-struct translation**.

The architecture has three hard layers:

```text
public typed Rust handle
    ↓
private shared semantic representation
    ↓
private mutable coefficient and algorithm storage
```

The irreversible decisions are:

1. Opaque `Rc`/copy-on-write handles.
2. Tuple-specification generics on public types from the beginning.
3. An exact runtime `Space` model, including IDs, parameters, tuple identities, dimension metadata, and nesting.
4. Faithful coefficient and local-division layouts.
5. Concrete, intentionally irregular `Multi`/`Pw`/`Union` families rather than a generic public object lattice.
6. Explicit modeling of semantic C sentinels such as NaN, infinity, void points, unknown local divisions, and zero-result explicit domains.
7. Separation of persistent mathematical objects from transient algorithm working state.

If these decisions are correct, complex algorithms can be ported incrementally without redesigning the public API. Deferring them would later change nearly every core type and method signature.

## 2. Port semantic state, not every C field

The C structures combine:

- semantic state;
- allocation capacity;
- refcount and lifecycle plumbing;
- memoized facts;
- transient algorithm state.

Rust should preserve the semantic state and required performance properties without mechanically reproducing the plumbing.

For example, `isl_basic_map` contains constraints, local divisions, semantic flags, proof/cache flags, capacity fields, a sample cache, and raw allocation blocks (`../../isl_map_private.h:37-79`). A Rust representation should retain:

- exact constraint coefficients;
- exact local-division definitions;
- rational/integer semantics;
- facts required by later algorithms;
- the feasibility-sample cache;

while `c_size`, `extra`, `block`, `block2`, pointer arrays, and manual refcounts become private matrix/`Vec` capacities, `Rc`, and cache cells.

Fields that look incidental must not be discarded without checking their semantic role. Later APIs and algorithms depend on:

- parameter order and parameter IDs;
- tuple IDs and nested tuple structure;
- ordinary dimension IDs for printing and name lookup;
- unknown local divisions;
- zero-result explicit domains;
- rational-set mode;
- schedule cursor position;
- point void state;
- memoized sample, simple-hull, and normalization state.

## 3. Opaque handle and copy-on-write architecture

Every public isl mathematical object should be an opaque handle with an explicitly cheap `Clone`.

Illustrative public shapes:

```rust
#[must_use]
pub struct Set<S = Dyn> {
    core: Shared<RelationRepr>,
    marker: PhantomData<fn() -> S>,
}

#[must_use]
pub struct Map<D = Dyn, R = Dyn> {
    core: Shared<RelationRepr>,
    marker: PhantomData<fn() -> (D, R)>,
}
```

Illustrative private infrastructure:

```rust
struct Shared<T>(Rc<Object<T>>);

struct Object<T> {
    ctx: Context,
    repr: T,
    // Object-specific memo state where required.
}
```

These sketches are not public representation commitments.

### 3.1 Required ownership behavior

- Public `Clone` clones only an `Rc` handle. It never clones a `Vec`, matrix, tree, or bigint.
- Consuming transformations use `Rc::make_mut` or an equivalent private COW helper.
- A unique consuming chain mutates in place.
- Queries borrow.
- `Drop` replaces all public `isl_X_free` traffic.
- Core handles never contain a null or deferred-error state.
- All types and consuming results are `#[must_use]`.
- No public fields and no `#[repr]` commitments are made.

This matches the existing C ownership discipline. `isl_space`, `isl_val`, `isl_local_space`, basic maps, maps, unions, affine values, schedule trees, and AST nodes all have explicit COW paths. Representative implementations are in `../../isl_map.c:2064-2115`.

### 3.2 Forking a shared payload is object-specific

The private operation used when a shared payload becomes mutable must not be an accidental derived clone. It needs to:

- copy semantic children as cheap handles;
- preserve facts that remain valid;
- clear caches invalidated by mutation;
- avoid copying transient state that should be recomputed.

For example, the C map duplicate copies disjunct handles but not the simple-hull cache (`../../isl_map.c:7003-7013`), while basic-map duplication preserves its cached sample (`../../isl_map.c:1441-1454`). The Rust fork policy needs the same semantic distinction even if the exact cache implementation differs.

### 3.3 Interior mutability is limited to memoization

C sometimes mutates shared objects in mathematically invisible ways:

- feasibility-sample caching in `../../isl_sample.c:674-676`;
- simple-hull caching in `../../isl_convex_hull.c:2438-2466`;
- map normalization in `../../isl_map.c:11169-11193`.

Rust must not reproduce this through unsafe mutation of aliased payloads. Appropriate tools include:

- `Cell` for small monotonic fact flags;
- `OnceCell<Option<T>>` when “not computed” differs from “computed absent”;
- `OnceCell<Handle>` for derived representations;
- a separately cached normalized representation when normalization would otherwise rewrite shared payload.

Do not put an entire mathematical object behind `RefCell` as a substitute for COW. That obscures ownership, introduces runtime borrow failures, and prevents the unique-owner fast path from being obvious.

## 4. Tuple specifications belong on the first public types

The designed primary API includes tuple specifications directly:

```rust
Set<S>
Map<D, R>
Aff<D>
MultiAff<D, R>
UnionMap<D, R>
Schedule<S>
ScheduleNode<S>
```

V3 must not begin with unparameterized public versions and plan to retrofit typing later. Adding these parameters later would change every struct, impl, conversion, iterator item, subsystem builder, and composition signature.

The descriptor vocabulary is:

- `Dyn`
- `Role<R>`
- `Fixed<R, N>`
- `Exact<S>`
- `Pair<A, B>`
- `Anonymous`

The descriptors are zero-cost phantom information over the same runtime handle.

### 4.1 Static typing rules

- `Dyn` is not an implicit wildcard.
- `erase()` moves the same core handle without allocation.
- exact and fixed-arity refinement validate the runtime `Space`.
- role assertion is explicit because application semantics cannot generally be recovered from isl metadata.
- dimension-changing operations weaken only the affected endpoint.
- parameter operations preserve tuple specifications.
- arbitrary parameter lists, dimension names, context identity, emptiness, boundedness, injectivity, and complete tree shape remain runtime facts.
- no nightly const arithmetic or dependent-style proof vocabulary enters the public API.

### 4.2 Checked space wrappers

`Space` remains the dynamic reflection type. Typed construction uses checked wrappers around the same handle:

```rust
pub struct SetSpace<S = Dyn> { /* checked Space */ }
pub struct MapSpace<D = Dyn, R = Dyn> { /* checked Space */ }
```

These wrappers are required for `empty`, `universe`, and any other construction where an empty input cannot supply a context or tuple specification.

## 5. Runtime `Space` is foundational algebra

The Rust model should not preserve C’s sentinel representation. In C, a set is marked partly through the special `isl_id_none`; a zero-input map, zero-dimensional set, and parameter domain can otherwise have similar counts (`../../isl_space.c:56-78`). Rust should represent those states explicitly.

An illustrative private model is:

```rust
struct SpaceRepr {
    params: Box<[Option<Id>]>,
    kind: SpaceKind,
}

enum SpaceKind {
    Params,
    Set(TupleRepr),
    Map {
        domain: TupleRepr,
        range: TupleRepr,
    },
}

struct TupleRepr {
    id: Option<Id>,
    dim_ids: Box<[Option<Id>]>,
    nested: Option<Space>, // Required to be map-shaped when present.
}
```

The exact storage is private. It must preserve the information held by `isl_space` (`../../isl_space_private.h:10-24`):

- parameter count, order, and IDs;
- domain/range/set arity;
- tuple IDs;
- ordinary dimension IDs;
- recursively nested/wrapped tuple structure.

A nested space should remain cheaply shared so duplicating an outer space does not recursively deep-copy every wrapped tuple.

### 5.1 Space has several distinct equality relations

ISL distinguishes:

- exact `Space` equality;
- equal parameter spaces;
- equal tuples while ignoring parameters;
- tuple equality that ignores ordinary dimension IDs;
- domain/range compatibility;
- operation-specific applicability such as `can_zip` and `can_curry`.

`Space::PartialEq` follows `isl_space_is_equal`: positional parameter IDs plus tuple arity, tuple IDs, and nested structure; ordinary input/output dimension IDs are ignored (`../../isl_space.c:1027-1107`, `../../isl_space.c:2603-2617`).

Therefore:

- do not derive `Eq` from all stored fields;
- do not derive one hash and reuse it for every relation;
- define private key types such as `TupleKey` for union storage;
- ensure every hash is consistent with the exact equality it serves.

Union relation keys specifically ignore parameters (`../../isl_union_map.c:456-486`, `../../isl_space.c:2816-2847`).

### 5.2 Dimension selectors are object-specific

The public C alias `isl_dim_set = isl_dim_out` must disappear. Public APIs use:

- `SetDim`
- `MapDim`
- `SpaceDim`
- `SpaceTuple`
- `AffCoeffDim`
- broader but still object-specific low-level selectors.

A universal internal column-layout helper is appropriate, but a universal public dimension enum is not.

### 5.3 Parameter alignment is ID-based and order-preserving

Binary operations retain implicit parameter alignment. The C reordering:

- keeps the model’s parameters first in model order;
- appends remaining parameters;
- matches parameters by interned `isl_id` identity;
- rejects unnamed parameters (`../../isl_reordering.c:137-202`).

Do not sort parameters by spelling, use `HashMap<String, …>`, or silently align unnamed parameters positionally.

A private value such as the following is foundational and should be implemented alongside `Space`:

```rust
struct Reordering {
    source_len: usize,
    destination_len: usize,
    positions: Box<[usize]>,
    target_space: Space,
}
```

It must apply consistently to spaces, constraints, affine coefficients, local divisions, points, and every container built from them.

## 6. Context and identity are part of every object

`Context` should be a cheap-clone `Rc` handle without a lifetime parameter on the object lattice:

```rust
pub struct Context(Rc<CtxInner>);
```

`CtxInner` requires private storage for:

- typed mutable options;
- the ID intern table;
- operation and budget-scope state;
- cancellation observation;
- retained allocation caches, if any.

Every object keeps a `Context` alive. Every composite constructor validates that all components belong to the same context. Binary operations check context identity before space matching or parameter alignment.

Do not use:

- a global or thread-local implicit context;
- `Arc<Mutex<_>>` for core handles;
- `Set<'ctx>`-style context lifetimes;
- a context brand parameter on every object.

Those conflict with the designed API and the original single-thread-per-context contract (`../../include/isl/ctx.h:48-59`). Core handles are intentionally `!Send + !Sync`; `CancelToken` is the separate `Send + Sync` exception.

### 6.1 ID interning must avoid reference cycles

The C context owns an ID intern table while each ID references the context, and an ID removes itself from the table on final release (`../../isl_id.c:204-235`). The Rust context’s intern table should therefore hold `Weak<IdInner>` entries.

Required behavior:

- repeated `Id::new(ctx, "S")` returns the same identity;
- each `Id::with_user(ctx, "S", payload)` call creates a fresh identity;
- cloning that ID preserves its identity;
- equality and hashing use allocation identity, not spelling;
- `name()` is a stable borrow;
- `user::<T>()` performs an `Any` downcast;
- `Id` does not implement `Ord` or `Borrow<str>`.

An `IdArg::Name` is resolved in the receiver’s context. An `IdArg::Id` preserves payload identity and must already belong to that context.

### 6.2 Operation accounting must be centralized early

The later cancellation API cannot be faithful if allocations and simplex pivots are scattered without a checkpoint abstraction. Relevant private allocations and later pivot sites should pass through a context checkpoint from the beginning.

This does not make every algebra method return `Result`. The designed quota and cancellation recovery remains lexical at a context scope. The storage layer only needs one place to observe active budgets and cancellation.

## 7. Integer and coefficient storage stays private

Use the Rug/GMP baseline behind a private `Int` adapter. Do not expose:

- Rug's integer type;
- raw GMP types;
- the coefficient matrix representation;
- a public numeric-backend trait.

Coefficient-heavy algorithms need mutable, contiguous storage. A row-major matrix is a safer basis than one allocation per coefficient:

```rust
struct DenseRows {
    n_rows: usize,
    n_cols: usize,
    data: Vec<Int>,
}
```

Private typed row-layout helpers should replace scattered arithmetic such as `1 + nparam + n_in`.

### 7.1 Constraint layout

A basic relation constraint row is:

```text
[constant | params | input | output | locals]
```

with semantics:

```text
equality:   row == 0
inequality: row >= 0
```

### 7.2 Local-division layout

A local integer division row is:

```text
[denominator | constant | params | input | output | locals]
```

A zero denominator denotes an unknown local division in the C representation. Known divisions represent floored affine expressions and may depend on earlier local divisions (`../../doc/user.pod:2475-2479`, `../../isl_local_space.c:708-785`).

Unknown divisions must remain representable. An `Aff` requires a set-shaped `LocalSpace` whose local divisions are all known; the C constructor rejects unknown divisions (`../../isl_aff.c:95-120`).

### 7.3 Avoid per-coefficient sharing

Public handle cloning should be O(1), but coefficients inside a unique payload should be ordinary owned `Int` values. Per-coefficient `Rc` would add refcount traffic to every row operation. The matrix is copied only when a shared containing object takes its COW path.

## 8. Core relation representation

`BasicSet` and `BasicMap` remain distinct public types, while sharing one private relation representation is both sensible and faithful to the C implementation.

Illustrative private shape:

```rust
struct BasicRelationRepr {
    space: Space,
    equalities: DenseRows,
    inequalities: DenseRows,
    locals: LocalDefs,
    rational: bool,
    facts: Cell<FactFlags>,
    sample: OnceCell<Option<Sample>>,
}
```

Public wrappers enforce shape:

- `BasicSet<S>` accepts set-like or parameter-domain spaces as defined by the final API contract;
- `BasicMap<D, R>` accepts map spaces;
- no unchecked public cast exists between them.

The representation must support the original basic-map distinctions:

- empty;
- rational versus integer semantics;
- finalized versus private construction state;
- sorted constraints;
- normalized divisions;
- known implicit equalities and redundancies;
- cached feasibility sample.

Not all C flags need to remain literal flags, but their distinctions must remain expressible. Some are semantic; others are proven facts or construction state. Every row or dimension mutation needs centralized fact/cache invalidation.

Partially initialized objects belong in private builders. A public handle should never temporarily contain missing components because C internally uses an “allocate invalid, then initialize” pattern.

### 8.1 Finite-union `Set` and `Map`

An illustrative shared representation is:

```rust
struct RelationRepr {
    space: Space,
    disjuncts: Vec<BasicRelationHandle>,
    facts: Cell<RelationFacts>,
    memo: RelationMemo,
}
```

Invariants:

- each child has exactly the parent space;
- empty disjuncts are omitted;
- an empty relation retains its full space;
- disjunct order is retained;
- overlap is allowed unless a disjoint fact is known;
- normalization, sorting, coalescing, and deduplication are never implicit.

This preserves the private set/map sharing in `../../isl_map_private.h:86-114` without leaking the C `#define isl_set isl_map` into the public Rust API.

## 9. Empty objects require explicit witnesses

A naïve `Vec` loses required information in several families:

1. An empty `Set` or `Map` still has a full space.
2. An empty `UnionSet` or `UnionMap` still has a context and parameter space.
3. A zero-piece piecewise expression still has its result space.
4. A zero-element multi-expression still has its result space.
5. `MultiPwAff` and `MultiUnionPwAff` additionally have an explicit domain when result arity is zero.

The last case is particularly important. C overlays `u.p[0]` with `u.dom`, and the explicit domain exists only when `n == 0` (`../../isl_multi_templ.h:5-25`, `../../isl_multi_explicit_domain.c:17-76`).

Do not represent these objects as only `Vec<Element>`. For explicit-domain families, an internal representation may look like:

```rust
enum ExplicitDomainElements<E, D> {
    NonEmpty(Box<[E]>),
    Empty { domain: D },
}
```

Only the concrete types that actually support explicit domains should use this form. `MultiVal` and `MultiId` must not acquire invented domain semantics.

## 10. Preserve the intentionally irregular expression lattice

Do not expose public generic constructors such as:

```rust
pub struct Pw<T>;
pub struct Multi<T>;
pub struct Union<T>;
```

The C template matrix is deliberately irregular:

- explicit domains occur only on selected multi types;
- `MultiVal` supports arithmetic while `MultiId` does not;
- fold families carry an additional kind;
- `UnionPwMultiAff` uses grouped storage unlike the single-expression unions;
- concrete types include different subsets of helper templates.

Use concrete public types:

```text
Aff
PwAff
MultiAff
PwMultiAff
MultiPwAff
UnionPwAff
UnionPwMultiAff
MultiUnionPwAff
MultiVal
MultiId
...
```

Small private generic storage helpers and internal code-generation macros are appropriate. Public marker-trait bounds that simulate every theoretical composition are not.

### 10.1 Family invariants

| Family | Required invariant |
|---|---|
| `Aff` | Set-shaped domain `LocalSpace`; all local divisions known; exact rational coefficient form or NaN |
| `MultiX` | Element count equals output arity; elements share an aligned domain |
| `PwX` | Full result space retained; every cell matches the element domain; piece domains are disjoint |
| simple `UnionX` | At most one expression per domain tuple space |
| grouped union family | Group by domain tuple and then full expression space |
| `UnionSet`/`UnionMap` | Shared parameter space; one member per tuple key; empty members omitted; same-key insertion merges |
| qpolynomial folds | Fold kind is part of the representation |

The designed `MultiAff::at(&self) -> &Aff` also means its elements need to be stored as stable first-class `Aff` handles rather than reconstructed into temporary values.

## 11. Semantic unions are not ordinary public maps

`UnionSet`, `UnionMap`, and the union expression families remain opaque COW handles.

For `UnionMap`, insertion in C:

- drops empty maps;
- aligns parameters;
- keys by tuple structure while ignoring parameters;
- merges a same-space member using map union (`../../isl_union_map.c:502-540`).

A private hash table is appropriate, but public `HashMap` semantics are not:

- no public map fields;
- no public ordering guarantee;
- no automatic sorting for deterministic output;
- no bare `FromIterator`, because empty input supplies no context or parameter space.

Standard `HashMap<Id, T>` is appropriate only for inert public ID dictionaries. An isl operation consuming such a map validates every key and value against its target context.

## 12. Model semantic sentinels explicitly

Not every C sentinel maps to `Option`.

### 12.1 `Val`

Use an explicit extended-rational representation:

```rust
enum ValRepr {
    Finite {
        numerator: Int,
        denominator: PositiveInt,
    },
    PosInfinity,
    NegInfinity,
    NaN,
}
```

Finite values are normalized with a positive denominator and coprime numerator/denominator, matching `../../isl_val.c:376-405`.

Required behavior:

- NaN propagates through arithmetic;
- `PartialEq` and `PartialOrd` behave like `f64`;
- numeric comparison across contexts is allowed;
- arithmetic across contexts is a contract panic;
- public `Clone` is O(1), even though cloning a bigint is not.

### 12.2 `Point`

C represents a void point with a zero-length vector (`../../isl_point.c:164-177`). This is a semantic value, not a null object:

```rust
enum PointRepr {
    Void,
    Coordinates {
        denominator: PositiveInt,
        values: Box<[Int]>,
    },
}
```

### 12.3 `FixedBox`

C uses NaN offsets to denote failure (`../../isl_box.c:22-31`). The Rust API returns `Option<FixedBox>`, so a Rust `FixedBox` should contain only a valid box. The operation boundary converts failure into `None`.

### 12.4 Other cases

- `maybe_X` becomes `Option<X>`.
- empty sets and maps remain actual context-bearing values.
- infinity and NaN remain `Val` values.
- inexact closure remains a value plus an exactness flag.
- an unknown local division remains an internal local-division state.

## 13. Equality is API semantics, not derivation convenience

The public equality rules differ by type:

- `Id`: allocation identity; different contexts are unequal.
- `Val`: exact numeric equality across contexts, with NaN semantics.
- `Space`: structural isl equality; anonymous shapes may compare equal across contexts, while context-local IDs make named spaces unequal.
- `Set`, `Map`, and affine families: no `PartialEq`; mathematical `is_equal` and syntactic `plain_is_equal` remain distinct named operations.

Operations consuming two context-bearing objects still reject mixed contexts even where equality itself is defined across contexts.

## 14. Lists, maps, and iteration boundaries

Public C list and maybe wrapper families should disappear:

- lists become `Vec`, slices, `IntoIterator`, and iterators;
- maybe values become `Option`;
- inert ID maps become `HashMap`.

This does not mean all private storage must use eager standard-container clones. A parent COW payload can store `Vec<Handle>`, and a private independently shared list may remain `Rc`-backed where the original cost model needs it.

Structural iterators yield owned O(1)-clone handles unless the API deliberately promises a stable borrow. Examples:

- set basic disjuncts;
- union members;
- piecewise pieces.

Lazy computational traversals are different. Point enumeration creates intermediate disjoint/div-computed state and must be tied to a `CancelScope`; it should not materialize an unconditional `Vec<Point>`.

## 15. Schedule and AST persistent models

When these persistent data models are reached, represent their kind information as Rust enums rather than a C tag plus union.

Illustrative AST storage:

```rust
enum AstExprData {
    Int(Val),
    Id(Id),
    Op {
        op: AstOp,
        args: Vec<AstExpr>,
    },
}

enum AstNodeData {
    Block(Vec<AstNode>),
    If {
        guard: AstExpr,
        then_node: AstNode,
        else_node: Option<AstNode>,
    },
    For {
        // Exact fields, including the degenerate-loop state.
    },
    User(AstExpr),
    Mark {
        id: Id,
        node: AstNode,
    },
}
```

This supports the designed borrowed and owned refinements:

- `view()` borrows the outer handle;
- `into_kind()` moves it;
- failed `try_into_*` returns the original unchanged;
- typed kind refinements wrap the same core handle;
- no `Deref` is used between refinement types.

### 15.1 Schedule nodes are cursors, not tree identities

The original source explicitly notes that the same schedule-tree object may appear in multiple positions (`../../isl_schedule_node_private.h:20-22`). A cursor therefore needs a path or zipper, not only an `Rc<TreeNode>`.

Recommended model:

- persistent COW schedule tree;
- cursor containing the schedule plus an ancestor/path zipper;
- cursor itself behind `Rc`, keeping `ScheduleNode::clone()` O(1);
- consuming navigation mutates the cursor path when unique;
- tree surgery rebuilds the affected path;
- no parent pointers or reference cycles.

Implicit-leaf behavior from `../../isl_schedule_private.h:8-23` and `../../isl_schedule_tree.h:14-73` must be preserved.

### 15.2 Callbacks do not belong in core objects

Do not reproduce callback pointers stored in the C `isl_ast_build` and `isl_ast_print_options` objects. The Rust architecture passes explicit lifetime-bearing callback sidecars to a computation. Core `AstBuild` and `AstPrintOptions` handles remain non-generic and do not acquire callback lifetimes.

## 16. Subsystem builders should not contain invalid partial objects

C builders often allocate a temporarily invalid struct and initialize its fields afterward. Rust constructors should instead create a valid initial state and use enums/options only where absence is part of the builder protocol.

Examples:

- `UnionAccessInfo` has four access relations and either a schedule or schedule map (`../../isl_flow.c:1489-1508`). Represent mutually exclusive execution-order choices with an enum rather than two unrelated optional fields.
- `ScheduleConstraints` is created on a domain with valid default constraint relations (`../../isl_schedule_constraints.c:20-46`).
- builder setters consume and return the builder, preserving the normal COW path.
- computation results contain fully valid semantic objects rather than C-style sentinel fields.

Tuple parameters should be present where the subsystem has a stable tuple equation:

```text
UnionAccessInfo<S, A>
UnionFlow<S, A>
ScheduleConstraints<S>
Schedule<S>
ScheduleNode<S>
```

`AstNode` remains unparameterized because a whole AST does not carry one stable tuple equation.

## 17. Persistent data model versus algorithm state

### 17.1 Persistent semantic model

The representation-first work includes, in dependency order:

1. private integer adapter, `Context`, and shared-handle/COW machinery;
2. `Val` and `Id`;
3. runtime `Space`, recursive tuple shape, static tuple descriptors, and checked space wrappers;
4. object-specific dimension selectors and private `Reordering`;
5. dense vectors/matrices and row-layout helpers;
6. local-division storage and `LocalSpace`;
7. `Point`, `Aff`, and low-level `Constraint`;
8. the shared private `BasicSet`/`BasicMap` relation core;
9. the shared private `Set`/`Map` finite-union core;
10. parsing and ISL-format printing for those families;
11. `UnionSet`/`UnionMap`;
12. concrete multi, piecewise, and union expression representations;
13. persistent schedule and AST representations;
14. subsystem builder and result data models.

This is a dependency ordering, not yet the concrete implementation plan.

### 17.2 Algorithm state deferred until its algorithm

Do not pre-port these merely to broaden the apparent model:

- tableaus and simplex state;
- PIP/ILP working structures;
- scheduler graphs and clustering structures;
- coalescing and hull work queues;
- Farkas, morph, factorization, and basis-reduction scratch objects;
- AST-generation transient state;
- callback trampolines;
- printer and stream machinery beyond early representation validation.

These are private owned mutable structures to introduce with their algorithms. They generally do not need public COW handles or tuple parameters.

## 18. Parsing and printing are the first end-to-end validation

Although parsing is functionality, it is the strongest early validation of the data model and should precede expensive algorithms.

The ISL textual format carries:

- parameter identity and order;
- tuple shape and nesting;
- dimension names;
- local divisions;
- rational mode;
- empty-space witnesses;
- piecewise and union structure.

For each completed family:

1. parse C-compatible input;
2. print it in ISL format;
3. reparse it;
4. compare structural or mathematical semantics against the original C implementation;
5. compare hash-backed unions as semantic member sets rather than raw text order.

The validation requirement comes from `../../rust-port-api-design.md:2043-2052` and the original tests’ extensive parse/operate/compare usage.

## 19. Required design gates before algorithm migration

These gates define when the persistent data-model foundation is trustworthy. Their concrete commands and test organization belong in the later plan.

### 19.1 Handle gate

- Every public isl handle has O(1) `Clone`.
- Mutating a clone cannot affect the original semantically.
- A consuming chain on an unshared handle does not fork the payload.
- Cache invalidation is object-specific and covered.

### 19.2 Context and identity gate

- Objects keep their context alive.
- Mixed-context algebra panics before mutation.
- `Id::new` interns while user-payload IDs remain distinct.
- `Val`, `Id`, and `Space` cross-context equality follow their different contracts.
- Dropping all handles leaves no context/ID reference cycle.

### 19.3 Space gate

Cover:

- parameter domain versus zero-dimensional set versus zero-dimensional map;
- tuple IDs with and without payloads;
- dimension IDs;
- wrap/unwrap and nested pairs;
- domain/range reversal;
- anonymous spaces across contexts;
- named-parameter alignment order;
- unnamed-parameter alignment rejection.

### 19.4 Coefficient gate

Cover:

- insertion, removal, and movement of parameters/domain/range/local columns;
- row-width invariants;
- identical reorderings across constraints and division definitions;
- known and unknown divisions;
- rational and integer basic relations;
- fact/cache invalidation after structural mutation.

### 19.5 Empty-object gate

Verify retained context and shape for:

- empty set/map;
- empty union;
- zero-piece piecewise expression;
- zero-result multi-expression;
- zero-result explicit-domain multi-expression.

### 19.6 Tuple-typing gate

Compile-time cases cover:

- domain/range extraction;
- reverse;
- composition;
- product and `Pair`;
- wrapping/unwrapping;
- side-specific weakening;
- explicit erasure, exact refinement, arity refinement, and role widening;
- rejection of implicit `Dyn` weakening.

### 19.7 Text gate

- foundational types parse original C-compatible input;
- `Display` emits valid ISL format;
- print/reparse preserves semantics;
- differential comparisons against C succeed for the implemented families;
- union iteration order is never treated as semantic.

## 20. Migration traps

1. Do not emulate nullable C objects with `Option<Inner>` inside ordinary handles.
2. Do not derive a deep `Clone` over `Vec`, matrix, bigint, or tree fields.
3. Do not defer tuple generics to a later typed layer.
4. Do not expose public `Pw<T>`, `Multi<T>`, or `Union<T>` constructors.
5. Do not derive equality or hashing from all stored `Space` fields.
6. Do not identify IDs by strings.
7. Do not use `Arc`, locks, global contexts, or context lifetimes for the core lattice.
8. Do not mutate aliased `Rc` payloads with unsafe code.
9. Do not hide whole mathematical objects behind `RefCell`.
10. Do not normalize, coalesce, sort, or deduplicate implicitly.
11. Do not represent semantic unions as public `HashMap`s.
12. Do not infer context or space from the first collection element.
13. Do not lose zero-result explicit domains.
14. Do not assume every local division is known or already ordered.
15. Do not conflate parameter domains with anonymous zero-dimensional sets.
16. Do not give `Set` and `Map` the same public type because C shares their representation.
17. Do not store callbacks inside `AstBuild` or AST print options.
18. Do not identify a schedule cursor only by subtree allocation identity.
19. Do not expose Rug, GMP, coefficient layouts, public fields, or representation attributes.
20. Do not implement `PartialEq` for sets, maps, or affine objects.
21. Do not make every ordinary algebra operation return a catch-all `Result`.
22. Do not recreate public list, maybe, and hmap wrapper families.
23. Do not port transient algorithm structures before the persistent objects they consume are sound.

## 21. V3 representation milestone

The first meaningful v3 milestone is:

> Context and identity, exact runtime spaces, tuple-typed opaque handles, coefficient and local-division storage, core set/map/affine containers, and C-compatible parse/print all working with O(1) public clone and verified COW isolation.

At that point, complex algorithms can be added without changing the public ownership model, tuple equations, context semantics, or core storage vocabulary.

## 22. Deferred to the concrete plan

The next planning session should convert this architecture into:

- exact v3 crate/module boundaries;
- concrete private and public type definitions;
- dependency-ordered implementation phases;
- per-phase acceptance criteria;
- differential oracle strategy against the original C implementation;
- targeted tests and smoke scenarios;
- explicit boundaries between reusable storage kernels and concrete type implementations;
- a decision log for any point where this document permits more than one private representation.

Those planning decisions must preserve the invariants and API constraints recorded here rather than reopening the architecture through implementation convenience.
