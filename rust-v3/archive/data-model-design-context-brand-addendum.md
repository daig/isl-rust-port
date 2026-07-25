# ISL Rust v3 data-model addendum: generative context brands

**Status:** Archived 2026-07-25. Historical generative-context-brand architecture for the v3
persistent data model. Tuple-descriptor framing is superseded by the brand-only cutover in
[`../TODO.md`](../TODO.md). Parser, printer, stream, callback-sidecar, and algorithm-only rules
remain forward constraints for their separately gated milestones.

**Amends:** [`data-model-design.md`](./data-model-design.md).

**Derived from:**
[`../../rust-port-api-design-context-brand-addendum.md`](../../rust-port-api-design-context-brand-addendum.md),
which remains authoritative for the public API and context-brand architecture. This document maps
that architecture onto the narrower persistent data model. If this document conflicts with the
base data-model design, this document controls. It does not reopen unaffected representation
choices.

**Implementation boundary:** Apply this addendum as one clean data-model cutover. The internal work
may be phased, but there is no supported intermediate unbranded public object model and no
compatibility surface preserving the former constructors or runtime mixed-context checks.

---

## D.0 Decision

The representation-first architecture remains correct, but its context model must change
substantially:

1. `Context<'id>` is created only by a higher-ranked generative closure.
2. Every context-bearing public type carries invariant `'id` as its first generic parameter.
3. Every persistent context-bearing value directly or transitively owns a strong path to the one
   `CtxInner` represented by `'id`; the brand is not a stack borrow.
4. Context-only roots are canonical methods on `Context<'id>`. Existing values and richer witnesses
   supply their own context, so those paths do not accept redundant `&Context<'id>` arguments.
5. Safe operations that combine objects require one shared `'id`. Runtime mixed-context checks and
   mixed-context contract panics disappear from the safe public path.
6. Cross-context pure comparisons retain their established semantics through cross-brand
   `PartialEq`/`PartialOrd` implementations.
7. Coefficient storage, mathematical representations, COW behavior, tuple specifications, semantic
   sentinels, union rules, schedule cursors, and the persistent-versus-transient split remain as
   designed.

The new irreversible data-model decision is therefore:

> An invariant generative brand is orthogonal to tuple specifications and is carried by every
> context-bearing handle, wrapper, view, iterator, builder, result, and persistent representation
> edge that contains such a handle.

---

## D.1 Impact map against the base data-model design

| Base section | Disposition under this addendum |
|---|---|
| §1 decision summary | Retain all seven decisions; add generative invariant context brands as an eighth irreversible decision. |
| §2 semantic-state rule | Retain. Re-evaluate `ctx` fields under the direct-or-transitive ownership rule rather than copying one into every object. |
| §3 opaque handles/COW | Retain O(1) `Clone` and object-specific forks; parameterize handles and context-bearing shared payloads by `'id`. Replace the illustrative universal `Object { ctx, repr }`. |
| §4 tuple specifications | Retain descriptors and equations. Add leading `'id` independently of `S`, `D`, and `R`; context identity is no longer only a runtime fact. |
| §5 runtime `Space` | Retain all space semantics. Brand `Space`, IDs, nested spaces, checked wrappers, and reorderings. |
| §6 context and identity | Replace in full. Its unbranded `Context`, runtime-mixing rules, and rejection of a brand parameter are superseded. |
| §7 integer/coefficient storage | Retain unchanged. Raw numeric storage remains context-free when it contains no handle. |
| §8 core relation representation | Retain invariants and COW policy. Brand spaces, relation payloads, child handles, and public wrappers. Derive context through the stored space. |
| §9 empty witnesses | Retain and strengthen: every empty witness carries `'id` and supplies the strong context path. |
| §10 expression lattice | Retain concrete irregular families. Add `'id` to every context-bearing family and its stored children. |
| §11 semantic unions | Retain semantic insertion/key rules. Brand union storage and remove runtime context scans from homogeneous branded inputs. |
| §12 semantic sentinels | Retain representations. Brand public `Val`, `Point`, and `FixedBox`; replace mixed-context arithmetic panics with type-level rejection. |
| §13 equality | Retain mathematical comparison semantics through explicit cross-brand implementations. Algebra remains same-brand only. |
| §14 containers/iteration | Retain standard-container boundaries. Homogeneous containers carry one `'id`; iterators and lazy traversals propagate it. |
| §15 schedule/AST | Retain persistent models and cursor rules. Add `'id`; `AstBuild` and `AstPrintOptions` avoid callback lifetimes, not the context brand. |
| §16 subsystem builders | Retain validity rules and tuple equations. Add `'id` to builders, choices, and results. |
| §17 implementation ordering | Amend so the generative boundary, invariant marker, and context-path rule precede every object type. |
| §18 parse/print validation | Retain the oracle strategy. Enter through `Context<'id>` factories and branded traits. |
| §19 design gates | Replace the context gate and extend handle, tuple, text, callback, and surface gates with brand checks. |
| §20 migration traps | Reverse the prohibition on brands/context lifetimes; add clean-cutover and no-duplicate-context rules. |
| §21 milestone | Amend to require branded lifecycle, compile-fail mixing/escape checks, and canonical factories. |
| §22 concrete-plan inputs | Retain, with brand propagation and compile-fail coverage added to every affected phase. |

All unlisted details of the base document remain normative.

---

## D.2 Generative context lifecycle

### D.2.1 Sole safe construction boundary

The public shape is generative:

```rust
impl<'outer> Context<'outer> {
    pub fn with<R>(
        f: impl for<'fresh> FnOnce(Context<'fresh>) -> R,
    ) -> R;

    pub fn with_options<R>(
        options: ContextOptions,
        f: impl for<'fresh> FnOnce(Context<'fresh>) -> R,
    ) -> R;
}
```

There is no public `Context::new`, no public constructor from `Rc<CtxInner>`, and no ambient default
context. `R` may contain only values that do not retain `'id`; the higher-ranked closure prevents a
`Context<'id>` or any branded object from escaping.

Each invocation:

1. allocates and initializes exactly one `CtxInner`;
2. chooses a fresh unnameable `'id`;
3. creates the initial `Context<'id>` owning that inner;
4. invokes the closure;
5. normally destroys the inner after the closure and all branded values created in it have been dropped.

A panic still unwinds through ordinary Rust ownership. `Context::with` does not catch an unrelated
panic or convert it into an isl error.

### D.2.2 Context representation

The brand is a zero-sized type invariant, while the owned inner remains lifetime-free:

```rust
use std::cell::Cell;
use std::marker::PhantomData;
use std::rc::Rc;

type Invariant<'id> = PhantomData<Cell<&'id ()>>;

pub struct Context<'id> {
    inner: Rc<CtxInner>,
    brand: Invariant<'id>,
}
```

`Context<'id>::clone` copies the `Rc` and preserves the same `'id`. Safe code cannot create a
`Context<'id>` for a different inner, shorten or widen the brand, or assign one invocation's brand
to another. Private constructors must preserve that invariant; they are not general rebranding
utilities.

`CtxInner` continues to own context-global runtime state such as typed options and the weak ID intern
table. It must not contain `'id`; the lifetime is a static proof at the handle boundary, not a
self-reference inside the allocation.

### D.2.3 The brand is not a borrow

A value such as `Set<'id, S>` does not contain `&'id Context<'id>` and does not borrow the closure's
local `ctx` variable. It is an ordinary movable, cloneable, COW handle that owns or reaches an owned
`Context<'id>`. Within the generative closure it may be moved into `Vec`, `Rc`, cyclic application
graphs, helper functions, or local tasks subject to the existing `!Send + !Sync` rule.

The only lexical restriction is that no branded graph can leave the generative invocation. Do not
introduce self-referential owner/borrow structures to hold a context beside its objects.

---

## D.3 Shared handles and context ownership

### D.3.1 Revised private handle sketch

The base sketch's universal direct `ctx: Context` field is no longer the right rule. A representative
private abstraction is:

```rust
struct Shared<'id, T> {
    inner: Rc<T>,
    brand: Invariant<'id>,
}

trait HasContext<'id> {
    fn ctx(&self) -> &Context<'id>;
}
```

The exact helper names and trait factoring remain private. The required properties are:

- `Shared<'id, T>` is invariant in `'id`;
- cloning it is one `Rc` increment;
- its payload has one unambiguous strong context path;
- a private `ctx()` implementation can borrow the stored or transitively stored `Context<'id>`;
- its object-specific fork-for-write operation cannot change the context or brand.

A root with no mandatory context-bearing component stores the context directly:

```rust
struct ValObject<'id> {
    ctx: Context<'id>,
    repr: ValRepr,
}
```

A composite derives context through a stable owned component instead of adding another field:

```rust
struct BasicRelationRepr<'id> {
    space: Space<'id>,
    equalities: DenseRows,
    inequalities: DenseRows,
    locals: LocalDefs,
    // facts and memoization
}
```

`BasicRelationRepr::ctx()` delegates to `space.ctx()`. A relation must not also store a direct
`Context<'id>` solely for convenience.

### D.3.2 Direct-or-transitive ownership invariant

Every persistent context-bearing object must satisfy all of the following:

1. There is a strong path to exactly one `CtxInner`.
2. The public handle and all context-bearing components use the same `'id`.
3. `ctx() -> &Context<'id>` returns a stable borrow from that path.
4. Empty states retain the path even when they have no mathematical children.
5. Forking, erasure, refinement, wrapping, and conversion preserve that path.
6. Private builders may hold several same-brand components, but a finalized object stores no
   redundant context field when a stable component already supplies it.

The rule is per representation, not a mandate for a single generic object header. Suitable paths
include:

- direct `Context<'id>` for `Val`, `Id`, and root `Space` data;
- `Space<'id>` for relations, affine objects, points, and checked space wrappers;
- parameter space for empty unions;
- explicit domain/full result space for zero-piece and zero-result expression families;
- schedule, tree, or branded child handles for composites whose invariant requires one.

A zero-sized brand without a strong context path is invalid. A strong context path without an
invariant brand is also invalid.

### D.3.3 COW and caches

Branding does not change the base COW contract:

- public `Clone` remains O(1);
- unique consuming chains still mutate in place;
- object-specific forks preserve valid facts and clear invalid caches;
- interior mutability remains limited to mathematically invisible memoization;
- `DenseRows`, `Int`, and other handle-free storage are not branded merely because their owner is.

A fork may clone the stored `Space<'id>` or `Context<'id>` handle. It must never allocate a new
context, regenerate a brand, compare context pointers as part of normal safe dispatch, or deep-copy
context-free coefficient storage unless the containing COW payload actually forks.

Internal debug assertions may compare `Rc` identity when validating unsafe/private construction
invariants. They are not public mixed-context behavior.

---

## D.4 Public type propagation

### D.4.1 Leading parameter rule

Every context-bearing public type receives `'id` first. Tuple and role descriptors retain their
current positions after it:

```rust
pub struct Val<'id>;
pub struct Id<'id>;
pub struct Space<'id>;
pub struct LocalSpace<'id, S = Dyn>;
pub struct Point<'id, S = Dyn>;
pub struct Aff<'id, D = Dyn>;

pub struct BasicSet<'id, S = Dyn>;
pub struct Set<'id, S = Dyn>;
pub struct BasicMap<'id, D = Dyn, R = Dyn>;
pub struct Map<'id, D = Dyn, R = Dyn>;
pub struct UnionSet<'id, S = Dyn>;
pub struct UnionMap<'id, D = Dyn, R = Dyn>;

pub struct SetSpace<'id, S = Dyn>;
pub struct MapSpace<'id, D = Dyn, R = Dyn>;

pub struct Schedule<'id, S = Dyn>;
pub struct ScheduleNode<'id, S = Dyn>;
pub struct AstExpr<'id>;
pub struct AstNode<'id>;
pub struct AstBuild<'id>;
pub struct AstPrintOptions<'id>;
```

The same rule applies to every omitted concrete multi, piecewise, union, polynomial, flow, access,
scheduler, and AST handle. There is no default for `'id`; tuple descriptors may keep their existing
`Dyn` defaults.

### D.4.2 Orthogonality to tuple specifications

Brand and tuple parameters prove different facts:

- `'id` identifies one live context universe;
- `S`, `D`, and `R` describe stable tuple equations over runtime `Space` data.

Operations may weaken tuple information while preserving `'id`. `erase()` erases only tuple
specification information and moves the same branded core. No tuple descriptor erases, substitutes,
or acts as a wildcard for `'id`.

The base statement that context identity remains a runtime fact is superseded. Context identity is
static; runtime space identity, IDs, parameter order, arity, names, and applicability remain dynamic.

### D.4.3 Views, iterators, and sidecars

Additional lifetimes follow the brand:

```rust
pub struct ScheduleNodeView<'id, 'view, S = Dyn>;
pub struct PieceIter<'id, 'a, D = Dyn, R = Dyn>;
pub struct CancelScope<'id, 'scope>;
pub struct AstBuildCallbacks<'id, 'cb, E>;
```

`'id` always denotes the context universe. `'view`, `'a`, `'scope`, and `'cb` retain their ordinary
borrow/scope meanings. Do not overload one lifetime to serve both purposes.

---

## D.5 Context-rooted construction and inference

### D.5.1 Canonical root factories

When a supported root needs only a context, its sole public constructor is a `Context<'id>` method:

```rust
impl<'id> Context<'id> {
    pub fn val(&self, value: impl IntoVal<'id>) -> Val<'id>;
    pub fn val_nan(&self) -> Val<'id>;
    pub fn val_infty(&self) -> Val<'id>;
    pub fn val_neg_infty(&self) -> Val<'id>;
    pub fn val_fraction(&self, numerator: i64, denominator: i64) -> Val<'id>;

    pub fn id(&self, name: impl IntoName) -> Id<'id>;
    pub fn anonymous_id(&self) -> Id<'id>;
    pub fn id_with_user<T>(
        &self,
        name: impl IntoName,
        user: &IdUser<T>,
    ) -> Id<'id>;
    pub fn anonymous_id_with_user<T>(&self, user: &IdUser<T>) -> Id<'id>;

    pub fn params_space(&self, parameters: usize) -> Space<'id>;
    pub fn set_space(&self, parameters: usize, dimensions: usize) -> Space<'id>;
    pub fn map_space(
        &self,
        parameters: usize,
        input: usize,
        output: usize,
    ) -> Space<'id>;

    pub fn int_vec(&self, values: impl IntoIterator<Item = i64>) -> IntVec<'id>;
    pub fn int_vec_zero(&self, len: usize) -> IntVec<'id>;
    pub fn int_mat(&self, rows: Vec<Vec<i64>>) -> IntMat<'id>;
    pub fn int_mat_zero(&self, rows: usize, columns: usize) -> IntMat<'id>;

    pub fn ast_block(&self, children: Vec<AstNode<'id>>) -> AstNode<'id>;
    pub fn ast_print_options(&self) -> AstPrintOptions<'id>;
}

```
When the separately gated text surface is activated, its only public entry points are likewise
context-rooted:

```rust
impl<'id> Context<'id> {
    pub fn parse<T: Parse<'id>>(&self, text: &str) -> Result<T, ParseError>;
    pub fn parse_prefix<T: Parse<'id>>(&self, text: &str) -> Result<T, ParseError>;
}
```

Space, AST-build, AST-print-option, printer, and other context-only roots approved by the API ledger
follow the same placement rule. Private construction helpers may remain type-oriented, but they are
not public aliases.

The data model must not preserve public forms such as:

```rust
Val::from_i64(&ctx, value)
Id::new(&ctx, name)
Map::parse(&ctx, text)
AstBuild::new(&ctx)
```

### D.5.2 Receiver and witness inference

Existing values and richer witnesses determine context without another argument:

```rust
impl<'id, S> Set<'id, S> {
    pub fn add_basic_set(self, basic: BasicSet<'id, S>) -> Set<'id, S>;
    pub fn empty(space: SetSpace<'id, S>) -> Set<'id, S>;
    pub fn universe(space: SetSpace<'id, S>) -> Set<'id, S>;
}
```

A constructor rooted in `Space<'id>`, `SetSpace<'id, S>`, `MapSpace<'id, D, R>`, `LocalSpace<'id, S>`,
a domain/range pair, a schedule, or another semantic witness stays associated with that witness or
result type. It neither moves to `Context` nor accepts a redundant context parameter.

Empty-input constructors continue to require explicit space/parameter witnesses. Branding does not
make `Vec::first()` context inference acceptable.

### D.5.3 One internal construction invariant

Every finalized constructor must be able to answer these questions without pointer-searching:

1. Which input supplies `'id`?
2. Which stored component owns or reaches `Context<'id>`?
3. Which runtime witness supplies space/parameter shape for an empty result?
4. Does the final object store any context path twice?

If an input already supplies the brand, public construction must not accept a separate context. If
several inputs are required, their shared `'id` is the compile-time same-context proof.

---

## D.6 Space, tuple identity, and reordering

The base `Space` algebra remains unchanged, but every context-bearing edge is branded:

```rust
struct SpaceRepr<'id> {
    params: Box<[Option<Id<'id>>]>,
    kind: SpaceKind<'id>,
}

enum SpaceKind<'id> {
    Params,
    Set(TupleRepr<'id>),
    Map {
        domain: TupleRepr<'id>,
        range: TupleRepr<'id>,
    },
}

struct TupleRepr<'id> {
    id: Option<Id<'id>>,
    dim_ids: Box<[Option<Id<'id>>]>,
    nested: Option<Space<'id>>,
}

struct Reordering<'id> {
    source_len: usize,
    destination_len: usize,
    positions: Box<[usize]>,
    target_space: Space<'id>,
}
```

A `Space<'id>` needs a direct strong context path because a parameter-only or fully anonymous space
may contain no `Id<'id>` or nested space from which to derive one. Relations and checked wrappers can
then derive context transitively from their `Space<'id>`.

Parameter alignment still uses ID identity and preserves model order. Its operands now share `'id`
by construction, so parameter alignment does not begin with a context-pointer check. Unnamed
parameter rejection and every runtime space/applicability check remain.

### D.6.1 Space equality across brands

Brand equality is not itself the `Space` equality relation. Explicit implementations preserve the
base semantics:

```rust
impl<'left, 'right> PartialEq<Space<'right>> for Space<'left> {
    fn eq(&self, other: &Space<'right>) -> bool;
}
```

Anonymous compatible spaces may compare equal across brands. Named spaces compare according to
their context-local `Id` identities and therefore normally differ across brands. Algebraic methods
such as alignment, product, wrap, curry, and composition require one `'id` even when a pure equality
query accepts two.

Private union `TupleKey<'id>` and related keys must retain their operation-specific equality and
hashing rules. Adding `'id` must not accidentally make full `Space` equality the union-key relation.

---

## D.7 ID representation and interning

### D.7.1 Branded IDs and weak tables

`Id<'id>` owns a direct `Context<'id>` path. The context's intern table remains weak so the
context/ID graph cannot cycle:

```text
CtxInner --weak table entry--> IdInner
IdInner  --strong handle-----> Context<'id> --Rc--> CtxInner
```

The table is per `CtxInner`; its key does not need to encode the Rust brand. Dead weak entries are
replaced or swept without changing observable identity.

### D.7.2 Correct user-token identity

The base statement that every payload-bearing factory call creates a fresh identity is superseded by
the unified token contract:

- `ctx.id("S")` repeatedly returns the same interned identity in that context;
- reusing one `IdUser<T>` token with `ctx.id_with_user(...)` returns the same interned identity for
  the same supported name/anonymous form;
- distinct `IdUser<T>` tokens remain distinct even when their payload values compare equal;
- the same token used in two contexts creates two differently branded IDs with different identity;
- an `Id<'id>` retains its token payload and supports typed `Any` downcast;
- the context table holds `Weak` entries and must not keep the ID or payload alive by itself.

`IdUser<T>` is a context-free ownership token. Its private allocation identity, not the payload's
`Eq` implementation or address of a temporary reference, participates in interning. The exact
`IdKey` storage may use a private stable token key; it must not require a strong table reference that
recreates the cycle.

### D.7.3 `IdArg` and dictionaries

`IdArg<'id>` and conversions that can contain an existing ID are branded:

```rust
pub enum IdArg<'id, 'a> {
    Name(&'a str),
    Id(Id<'id>),
}
```

A spelling is interned in the receiver's context. An existing `Id<'id>` is accepted because the type
already proves the context. There is no runtime foreign-ID branch in the safe conversion.

A `HashMap<Id<'id>, T>` is homogeneous in `'id`. If `T` is also context-bearing, it uses the same
brand in an isl-facing typed API. Arbitrarily heterogeneous live-context dictionaries require an
explicit brand-erased owner design and are outside this data-model milestone; they are not recovered
by runtime-scanning a branded map.

---

## D.8 Core persistent representations

### D.8.1 Relations and affine families

Representative private shapes become:

```rust
struct BasicRelationRepr<'id> {
    space: Space<'id>,
    equalities: DenseRows,
    inequalities: DenseRows,
    locals: LocalDefs,
    rational: bool,
    facts: Cell<FactFlags>,
    sample: OnceCell<Option<Sample<'id>>>,
}

struct RelationRepr<'id> {
    space: Space<'id>,
    disjuncts: Vec<BasicRelationHandle<'id>>,
    facts: Cell<RelationFacts>,
    memo: RelationMemo<'id>,
}
```

Whether a cache result itself needs `'id` depends on whether it retains a handle. Context-free fact
bits and coefficient samples stay unbranded; cached sets, hulls, affine values, or points carry the
same `'id`.

The existing child/parent invariants strengthen from runtime context agreement to type agreement:

- parent space and every child use one `'id`;
- a finalized relation never contains an independently created context;
- empty relations retain `Space<'id>` and therefore retain their context;
- COW forks preserve `'id` and the exact stored space;
- runtime shape equality, tuple compatibility, and parameter alignment still execute normally.

`BasicSet<'id, S>` and `BasicMap<'id, D, R>` remain distinct public types over the shared private
shape. Branding does not justify a public set/map alias or generic relation lattice.

### D.8.2 Empty and explicit-domain families

Every empty-state witness is branded:

- empty `Set`/`Map`: full `Space<'id>`;
- empty `UnionSet`/`UnionMap`: context-bearing parameter space;
- zero-piece expression: full result space;
- zero-result multi-expression: result space;
- selected zero-result explicit-domain multi-expression: explicit domain handle carrying `'id`.

The existing `ExplicitDomainElements<E, D>` helper remains suitable when instantiated with
same-brand `E` and `D`. It must not be generalized to families such as `MultiVal` or `MultiId` that
do not have explicit-domain semantics.

### D.8.3 Concrete expression lattice

All concrete expression families gain `'id`; the public lattice remains intentionally irregular:

```text
Aff<'id, D>
PwAff<'id, D>
MultiAff<'id, D, R>
PwMultiAff<'id, D, R>
MultiPwAff<'id, D, R>
UnionPwAff<'id, D>
UnionPwMultiAff<'id, D, R>
MultiUnionPwAff<'id, D, R>
MultiVal<'id, R>
MultiId<'id, R>
```

Stable borrowed element access, such as `MultiAff::at`, returns a branded reference to a stored
first-class handle. Element vectors, piece cells, explicit domains, and grouped-union members all
share one `'id` by construction.

### D.8.4 Semantic unions

Union payloads retain their parameter-space/context witness even when empty. Member maps and key
IDs use the same `'id`. Insertion still:

- drops empty members;
- aligns parameters;
- keys by the correct tuple relation;
- merges same-key members;
- preserves non-semantic iteration order.

The initial context-pointer validation is removed from safe insertion because the method signature
already unifies the brands. Parameter/space checks remain. A private invariant assertion is
appropriate when deserializing or crossing an unsafe boundary.

---

## D.9 `Val`, sentinels, and equality

### D.9.1 `Val` storage

`ValRepr` remains the context-free normalized extended-rational enum from the base design. The public
handle is branded and owns context separately at the root-object level:

```rust
struct ValObject<'id> {
    ctx: Context<'id>,
    repr: ValRepr,
}

pub struct Val<'id> {
    core: Shared<'id, ValObject<'id>>,
}
```

This preserves O(1) public clone without polluting integer storage with context metadata.
`ctx.val(...)`, `ctx.val_nan()`, and `ctx.val_infty()` create the root. Arithmetic consumes operands
with one `'id`; it no longer has a mixed-context panic branch.

### D.9.2 Cross-brand pure comparison

The following semantics remain deliberate:

```rust
impl<'left, 'right> PartialEq<Val<'right>> for Val<'left>;
impl<'left, 'right> PartialOrd<Val<'right>> for Val<'left>;
impl<'left, 'right> PartialEq<Id<'right>> for Id<'left>;
impl<'left, 'right> PartialEq<Space<'right>> for Space<'left>;
```

- finite `Val` equality is exact across contexts;
- NaN behavior remains `f64`-like;
- IDs compare by allocation identity and are unequal across context allocations;
- anonymous spaces may compare structurally equal across contexts;
- named space identity follows ID identity.

These implementations perform observations only. They do not create a common brand or authorize
mixed-brand arithmetic. Mathematical `Set`/`Map` equality methods remain named same-brand
operations; no `PartialEq` is introduced for them.

### D.9.3 Other sentinel-bearing types

`Point<'id, S>`, `FixedBox<'id, S>`, and any handle-bearing exactness result gain the context brand.
Their void/valid/optional sentinel modeling remains unchanged. Internal enums such as `PointRepr`
need `'id` only if they retain a branded `Space`, ID, value handle, or other context-bearing child;
raw coordinate storage itself remains ordinary owned numeric data.

---

## D.10 Schedule, AST, builders, and callbacks

### D.10.1 Persistent schedule and AST data

Schedule cursor semantics remain unchanged, with branded edges:

- `Schedule<'id, S>` owns a persistent same-brand tree;
- `ScheduleNode<'id, S>` owns the schedule plus its path/zipper;
- navigation and surgery preserve `'id`;
- cloning remains O(1);
- no parent-pointer cycles are added.

AST data becomes branded even though it has no stable tuple descriptor:

```rust
enum AstExprData<'id> {
    Int(Val<'id>),
    Id(Id<'id>),
    Op {
        op: AstOp,
        args: Vec<AstExpr<'id>>,
    },
}

enum AstNodeData<'id> {
    Block(Vec<AstNode<'id>>),
    If {
        guard: AstExpr<'id>,
        then_node: AstNode<'id>,
        else_node: Option<AstNode<'id>>,
    },
    For {
        // Exact same-brand persistent fields.
    },
    User(AstExpr<'id>),
    Mark {
        id: Id<'id>,
        node: AstNode<'id>,
    },
}
```

The base statement that `AstNode` is unparameterized remains true only for tuple specifications. Its
actual public type is `AstNode<'id>`.

### D.10.2 Callback sidecars

`AstBuild<'id>` and `AstPrintOptions<'id>` carry the context brand but no callback borrow. Callback
state remains outside persistent COW objects:

```rust
pub struct AstBuildCallbacks<'id, 'cb, E> {
    // Same-brand build witnesses plus borrowed callback state.
}
```

The sidecar cannot outlive its callback captures, build, or context. Storing callback closures in an
`AstBuild`/`AstPrintOptions` payload, erasing `'id`, or using one sidecar with another brand is
invalid.

### D.10.3 Subsystem builders and results

Every stable tuple equation from the base design gains a leading brand:

```text
UnionAccessInfo<'id, S, A>
UnionFlow<'id, S, A>
ScheduleConstraints<'id, S>
Schedule<'id, S>
ScheduleNode<'id, S>
```

Mutually exclusive choices, valid initial states, consuming setters, and fully valid result objects
remain unchanged. Same-context fields use one `'id`, not independent runtime context handles that
are checked at computation time.

---

## D.11 Cancellation, accounting, and concurrency

`CancelToken` remains the sole context-related `Send + Sync` handle and carries no `'id`. Attaching
it to a context creates a branded lexical scope:

```rust
pub struct CancelScope<'id, 'scope> {
    // private reference to Context<'id> cancellation state
    // and scoped restoration state
}
```

Lazy computations tied to cancellation propagate both lifetimes, for example a point iterator cannot
outlive either its `CancelScope<'id, 'scope>` or its borrowed inputs.

The base data model's reference to a designed recoverable quota/budget scope is no longer a settled
public contract. Therefore:

- keep cancellation observation centralized;
- keep allocation/pivot accounting hooks private and representation-neutral where later exact C
  operation-limit semantics may need them;
- do not bake an abandoned quota error or checkpoint-budget API into `CtxInner`;
- do not make every algebra operation return `Result`;
- do not remove exact C operation-counter behavior merely because mixed-context checks moved to the
  type system.

The final operation-limit disposition belongs to the governing API ledger. This data model only
requires that accounting not be scattered irreversibly.

All context-bearing handles remain `!Send + !Sync` through `Rc`, memoization cells, and the
single-thread-per-context contract. Branding does not make a context transferable. Cross-thread
transport remains context-free text or another explicitly context-free artifact.

---

## D.12 Parsing, printing, and container boundaries

### D.12.1 Parse entry

Parsing remains the first end-to-end data-model validation, but public entry is context-rooted:

```rust
Context::with(|ctx| {
    let set: Set<'_, Dyn> = ctx.parse("{ [i] : 0 <= i < 10 }")?;
    let text = set.to_string();
    let reparsed: Set<'_, Dyn> = ctx.parse(&text)?;
    // same-brand semantic comparison
    Ok::<_, ParseError>(())
})
```

`Parse<'id>` is a sealed public marker whose callable parse hooks are private. Do not leave a public
`Set::parse(&ctx, ...)` or `Map::parse(&ctx, ...)` twin. Complete-input and prefix parsing remain
distinct context methods.

The parser's internal builders, interned IDs, spaces, local divisions, and final handles all use the
one `'id` supplied by the receiving context. It does not create another context during lowering.

### D.12.2 Printing and streams

Borrowed formatting still returns context-free text. Owned printers and streams that retain a
context are branded, for example `Printer<'id, W>` and `Stream<'id, R>`. Context-rooted printer
factories live on `Context<'id>`; a formatter for an existing value derives its brand from that
value where the API contract says so.

A plain writer or reader is not a context witness. An independently usable printer or stream must
therefore store a direct `Context<'id>` unless another mandatory stored component supplies the
stable path; it cannot rely on an object that might be printed later. A `String` may leave
`Context::with`, but a printer, stream, AST, schedule, or parsed object may not.

### D.12.3 Iteration and standard containers

Structural iterators propagate `'id` in their item and iterator types. Parent COW storage may still
use `Vec<Handle<'id, ...>>`; this does not change clone costs because elements remain O(1) handles.

A same-brand `Vec`, slice, or `HashMap` needs no runtime context scan before a typed isl operation.
It still needs all non-context validation required by the operation: tuple shape, dimensions,
parameters, ordering, and empty-input witnesses. Brand-erased heterogeneous containers are not part
of the primary data model.

---

## D.13 Revised dependency order for the migrated model

Apply the data-model cutover in this order, allowing temporary internal compile failures but no
public compatibility layer:

1. Replace the unbranded `Context` constructor with the generative boundary, invariant marker, and
   private same-inner construction rules.
2. Parameterize private shared handles and establish the direct-or-transitive `HasContext<'id>`
   invariant.
3. Brand `Val`, `Id`, `IdArg`, `IdUser` integration, and weak interning; move context-only roots to
   `Context<'id>`.
4. Brand `Space`, tuple representations, checked wrappers, and `Reordering`; make `Space<'id>` the
   stable context path for space-owned families.
5. Brand local spaces, points, affine objects, basic relations, finite unions, and their caches.
6. Brand semantic unions and all concrete multi/piecewise/union expression families, including
   empty and explicit-domain witnesses.
7. Brand schedules, ASTs, subsystem builders/results, views, iterators, and cancellation scopes.
   Apply the same rules to callback sidecars, printers, and streams if those separate surfaces are
   activated.
8. Remove public type-associated context-only constructors, redundant context parameters,
   release-mode context-pointer checks, and mixed-context panic/error wording.
9. Add the compile-pass, compile-fail, runtime, COW, documentation, and surface checks below.

Do not introduce a temporary `type Set<S> = Set<'static, S>`, a universal erased brand, an unbranded
parallel object family, or a hidden global context to keep intermediate code compiling. Such a shim
would destroy the generative proof and make later cleanup a second migration.

The raw numeric/storage dependency order from base §17 remains intact inside these branded phases.
Only types that retain branded handles need lifetime propagation; `Int`, `DenseRows`, row layouts,
and isolated algorithm scratch data remain context-free.

---

## D.14 Revised design gates

### D.14.1 Generativity and escape gate

Compile-pass cases prove:

- one `Context::with` body can build, clone, store, and transform arbitrary same-brand object
  graphs;
- helper functions generic over `'id` can accept and return branded values within the invocation;
- nested computations can retain an outer-brand value while an inner context exists;
- context-free output such as integers, booleans, diagnostics, and user results can leave the
  closure;
- if the separately gated text surface is activated, printed text can leave one invocation and be
  parsed inside another.

Compile-fail cases prove:

- `Context<'id>` cannot leave its generating closure;
- no `Set<'id, _>`, `Map<'id, _, _>`, `Val<'id>`, `Id<'id>`, `Space<'id>`, AST, schedule, iterator,
  view, callback sidecar, printer, or branded composite can escape;
- values from nested `Context::with` invocations cannot be passed to same-brand algebra;
- no safe API fabricates, erases, substitutes, widens, or narrows `'id`;
- there is no public `Context::new` or owner-wrapper bypass.

Tests must compile snippets and types, not search source text.

### D.14.2 Context ownership and teardown gate

Runtime checks prove:

- dropping the local `Context<'id>` handle while an object still exists inside the invocation does
  not destroy `CtxInner`;
- root and transitive owners both keep the context alive;
- a composite does not retain duplicate context handles solely for convenience;
- dropping all branded handles tears down the context exactly once;
- the ID intern table and payload-token path leave no strong cycle;
- COW forks preserve the same context identity and do not allocate a context.

Representation inspection may be used in private tests for duplicate-path and refcount invariants;
those details remain absent from the public API.

### D.14.3 Same-brand algebra gate

- Same-brand algebra compiles and retains its original shape/parameter validation.
- Mixed-brand algebra fails to compile before any mutation.
- Release builds do not pay a context-pointer comparison on normal same-brand operations.
- Private unsafe/deserialization boundaries retain debug or explicit invariant validation.
- An operation with multiple required components cannot accidentally store components belonging to
  different inners under one brand.

### D.14.4 Equality and identity gate

Within nested live contexts, cover:

- equal finite `Val`s compare equal across brands;
- NaN and ordering behavior remain unchanged;
- IDs from different contexts compare unequal;
- repeated plain-ID and repeated same-`IdUser` construction intern correctly;
- distinct `IdUser` tokens remain distinct;
- anonymous spaces can compare equal across brands;
- named spaces preserve context-local identity;
- cross-brand comparison does not make cross-brand algebra callable.

### D.14.5 Space, empty, coefficient, and tuple gates

All base §19.3–§19.6 cases remain. Add these requirements:

- every checked space and nested space preserves one `'id`;
- empty objects retain both runtime shape and the branded context path;
- reordering and parameter alignment never change `'id`;
- tuple erasure/refinement changes only tuple markers;
- compile-time tuple equations are tested together with the leading brand;
- coefficient/local-division mutation remains independent of branding and preserves context through
  its containing object.

### D.14.6 Callback, cancellation, and text gate

- Implemented scoped sidecars cannot outlive captures, branded owners, or context.
- `CancelScope<'id, 'scope>` cannot be used with another brand or beyond its lexical scope.
- `CancelToken` remains `Send + Sync`; branded objects remain `!Send + !Sync`.
- When parsing, printing, streams, or callback sidecars are separately activated, they carry the
  same brand, use canonical context-rooted entry points, and receive their own executable gates.
- Their absence from the current persistent model is not a placeholder and does not block this
  milestone.

### D.14.7 Public surface gate

For each implemented family, the ledger and Rustdoc must show:

1. leading `'id` on every context-bearing public type;
2. exactly one context-only root factory on `Context<'id>`;
3. no redundant `&Context<'id>` where an input supplies the brand;
4. richer-witness constructors retained on the witness/result type;
5. no unbranded aliases, erased-brand fallbacks, or public rebranding hooks;
6. no mixed-context panic/error contract in safe branded operations.

---

## D.15 Revised migration traps

Replace base §20 item 7 with:

> Do not use `Arc`, locks, global/ambient contexts, ordinary `Set<'ctx>` stack borrowing, or an
> unbranded object lattice. Use the invariant generative `'id` architecture defined here.

Add these traps:

1. Do not implement `'id` as a covariant marker; every context-bearing type must be invariant.
2. Do not expose `Context::new`, `Context::from_inner`, public rebranding, or a `'static` brand.
3. Do not retain both a direct `Context<'id>` and a stable context-bearing component merely to make
   `ctx()` convenient.
4. Do not use a phantom brand without a strong context ownership path.
5. Do not keep runtime context-pointer checks or mixed-context panic branches in ordinary safe
   algebra after signatures unify `'id`.
6. Do not remove runtime space, parameter, dimension, applicability, or empty-witness validation;
   branding proves context identity only.
7. Do not add `'id` to handle-free integers, matrices, row layouts, or scratch storage that retains
   no branded value.
8. Do not treat `'id` as a tuple descriptor or allow tuple erasure to erase it.
9. Do not create duplicate public constructor families while moving roots to `Context<'id>`.
10. Do not let parsing, deserialization, builders, or COW forks allocate an implicit second context.
11. Do not infer an empty result's context or space from the first collection element.
12. Do not weaken `IdUser` identity into payload equality or make the weak intern table strongly own
    payload IDs.
13. Do not make pure cross-brand equality require equal brands; equally, do not let comparison
    manufacture a brand usable by algebra.
14. Do not mistake “AST has no tuple parameter” for “AST has no context brand.”
15. Do not store callback lifetimes in persistent `AstBuild<'id>` or `AstPrintOptions<'id>` handles.
16. Do not recover dynamic heterogeneous live contexts by erasing `'id` from the primary model.
17. Do not expose an intermediate unbranded compatibility feature; migrate every affected caller in
    the same cutover.

Every other base migration trap remains in force.

---

## D.16 Decisions that do not change

The context-brand addendum does **not** alter these data-model choices:

- representation-first layering rather than struct-for-struct C translation;
- opaque public handles and private representations;
- O(1) handle clone, consuming COW, unique-owner mutation, and object-specific fork policy;
- memoization-only interior mutability and no whole-object `RefCell`;
- exact runtime space information, recursive tuple nesting, object-specific selectors, and
  operation-specific equality/key relations;
- tuple descriptor vocabulary, explicit erasure/refinement, and no implicit `Dyn` wildcard;
- ID-based order-preserving parameter alignment and unnamed-parameter rejection;
- private Rug/GMP adapter, row-major coefficient storage, exact row layouts, and unknown divisions;
- distinct public `Set`/`Map` and `BasicSet`/`BasicMap` types over shared private relation kernels;
- full witnesses for empty objects and zero-result explicit domains;
- concrete irregular multi/piecewise/union families rather than public `Pw<T>`/`Multi<T>`/`Union<T>`;
- semantic-union merge/key behavior and non-semantic iteration order;
- explicit NaN, infinity, void point, unknown division, exactness, and optional-result modeling;
- no `PartialEq` for sets/maps/affine objects;
- standard container boundaries without recreating C list/maybe/hmap wrappers;
- persistent schedule trees with zipper/path cursors and no parent cycles;
- valid Rust builders rather than public partially initialized objects;
- callback sidecars rather than callback pointers in persistent handles;
- persistent semantic state separated from transient algorithm state;
- C-compatible parse/print round trips and differential semantic validation;
- `!Send + !Sync` core handles and textual cross-thread/context transport.

Implementers should not use the brand migration as a reason to revisit any item in this list.

---

## D.17 Amended v3 representation milestone

The implemented v3 persistent-data-model milestone is:

> A generative `Context<'id>` and weak branded identity model; exact branded runtime spaces;
> tuple-typed opaque handles with direct-or-transitive context ownership; coefficient and
> local-division storage; core branded set/map/affine containers; canonical context-rooted
> construction; O(1) public clone; verified COW isolation; compile-time mixed-context rejection;
> and compile-time non-escape.

For the implemented persistent surface, the milestone is not complete until:

1. all implemented context-bearing public and stored types propagate invariant `'id`;
2. root, composite, and empty objects retain exactly the required strong context path;
3. context-only constructors use the canonical `Context<'id>` surface with no duplicate public
   spellings;
4. same-brand algebra has no release-mode context-pointer check;
5. cross-brand `Val`, `Id`, and `Space` comparisons preserve their distinct semantics;
6. ID interning, user-token identity, and teardown are cycle-free;
7. all compile-pass, compile-fail, ownership, COW, space, coefficient, tuple, empty-object,
   cancellation, documentation, and public-surface gates pass.

Parsing, printing, streams, and callback sidecars are separate gated surfaces under D.12 and the
partitioned acceptance contracts. If activated, they must obey this architecture, but their current
absence does not block completion of the persistent data model.

After this cutover, algorithm migration can rely simultaneously on the base document's storage and
tuple invariants and the unified API's compile-time context identity. No later algorithm should need
to redesign context ownership, add a second public object lattice, or restore runtime mixed-context
contracts.

---

*End of data-model context-brand addendum.*
