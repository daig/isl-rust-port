# isl → Rust: generative context-brand architecture addendum

**Status:** Superseded design-history record.

**Superseded by:** [`rust-port-api-design-context-brand-addendum.md`](./rust-port-api-design-context-brand-addendum.md).
This file is non-normative and retained only as rationale for the generative-brand portion of the
unified design. The historical proposal begins below; its former scope and decision statements do
not govern implementation.

**Scope:** This is not a second API study. The core design remains authoritative for the curated
surface, ownership mapping, error classification, concrete type lattice, tuple specifications,
operators, callbacks, subsystem behavior, naming, performance requirements, and migration rules
except where this addendum explicitly says otherwise.

**Decision under proposal:** Each live context universe receives a fresh, invariant, generative Rust
brand. Every context-bearing public type carries that brand. Safe operations that combine objects
require the same brand, making mixed-context operations compile-time errors rather than runtime
contract panics.

---

## A.0 Relationship to the core design

The core design chose independently owned, unbranded `Rc` handles and rejected both ordinary
borrowing and GhostCell-style branding in §2.3. This addendum adopts branding after establishing
that compiler-style clients can place all context-bearing intermediate state inside an explicit
compilation/session scope and return context-free results.

Branding changes **identity typing**, not the mathematical API. The following core decisions remain
unchanged:

- `__isl_take`/`__isl_keep`/`__isl_give` map to values, borrows, and owned returns (§§2.0, 2.2).
- Handles retain value semantics, O(1) `Clone`, automatic `Drop`, and copy-on-write mutation (§2.2).
- Public mathematical families remain concrete types with deliberately non-uniform operation sets
  (§2.5).
- Tuple specifications remain the primary orthogonal domain/range type axis (§2.15).
- Focused `Result` boundaries, contract panics, and internal-bug panics retain their classifications
  except that mixed contexts become a type error (§2.4).
- Immediate traversals remain iterators; AST build/print hooks remain explicit callback sidecars
  (§§2.9–2.10).
- Objects remain `!Send + !Sync`; textual serialization remains the cross-thread and cross-context
  interchange (§§2.12, 2.16).
- All performance guarantees in §2.17 remain mandatory.

### A.0.1 Supersession map

| Core section | Addendum effect |
|---|---|
| §2.0 design principles | Adds compile-time context identity and an explicit context-free session boundary. |
| §2.1 crate layout | Module and export names remain; context-bearing definitions gain a leading `'id` brand parameter. |
| §2.2 handles | Replaces `Set` with `Set<'id, S = Dyn>` and analogous forms. Handles still own their context; they do not borrow a stack field. |
| §2.3 `Context` | Superseded. `Context::new` is replaced by generative `Context::with`; mixed-context checks move from runtime to types. |
| §2.4 errors | “Mixed contexts” is removed from public contract panics. `CancelScope` gains the context brand. All other classifications remain. |
| §§2.5–2.8 lattice/scalars/operators | Every context-bearing type and conversion trait gains `'id`; binary algebra requires one shared brand. Pure cross-context equality remains available where the core design requires it. |
| §§2.9–2.10 iteration/callbacks | Iterators preserve the object brand. Cancellation scopes and callback sidecars carry both the context brand and their local borrow/callback lifetime. |
| §§2.11–2.14 IDs/printing/kinds/subsystems | Context-bound arguments, printers, dynamic values, views, and subsystem builders propagate `'id`. |
| §2.15 tuple specifications | Tuple equations are unchanged. The sentence excluding context identity from types is superseded only for the new orthogonal brand parameter. |
| §2.16 concurrency | Superseded by §A.7. Branding does not make handles `Send` or `Sync`. |
| §2.17 performance | Extended by §A.8: brands are zero-sized and erased, and normal binary operations no longer need a public runtime context-pointer check. |
| §§2.18–2.20 | Naming and unrelated settled decisions remain. Adoption reopens only the previously rejected branding decision and requires the frozen signature ledgers to be regenerated. |
| Part III migration reference | Retains the ownership and idiom mappings, with the additional mechanical brand rules in §A.9. |

No compatibility alias or unbranded parallel surface is introduced. Adoption is a clean cutover.

---

## A.1 Goals and non-goals

### A.1.1 Goals

1. Make it impossible in safe Rust to pass an object from one context to an operation in another.
2. Preserve owned, movable, self-contained object graphs rather than borrowing a `Context` field.
3. Require only one generative closure at the lifetime boundary of a compilation/session; ordinary
   implementation functions remain normal lifetime-generic Rust.
4. Preserve all core API behavior and performance properties unrelated to context identity.
5. Make the boundary between context-bearing intermediate state and context-free output explicit.
6. Support one or many object graphs in a context, nested contexts, sequential fresh contexts, and
   one context per worker thread.
7. Keep application identity separate from context identity: a context brand proves only that two
   isl objects inhabit the same context universe.

### A.1.2 Non-goals

1. Branding does not make handles `Send` or `Sync` and does not add locking.
2. Branding does not encode spaces, parameter lists, emptiness, boundedness, program identity, or
   complete schedule/AST shape. The tuple model and runtime checks retain those jobs.
3. The core API does not erase brands into an `AnyContextObject`, existential owner, or runtime
   checked compatibility layer.
4. The API does not support an ordinary homogeneous `Vec` of live values whose elements each hide a
   different freshly created context while still exposing direct isl operations.
5. The brand lifetime is not a borrow of a stack `Context`; it must not force self-referential
   containers or pinning.
6. No public `unsafe` constructor, rebranding operation, or lifetime extension exists.

---

## A.2 Core model

### A.2.1 Generative construction

`Context::new() -> Context` from core §2.3 is removed. A context can be created only by a
higher-ranked scope:

```rust
#[must_use]
pub struct Context<'id> {
    /* private */
}

impl<'id> Context<'id> {
    pub fn with<R>(
        f: impl for<'fresh> FnOnce(Context<'fresh>) -> R,
    ) -> R;
}
```

Canonical use:

```rust
let output: Result<String, Error> = Context::with(|ctx| {
    ctx.set_schedule_serialize_sccs(true);

    let set: Set<'_> = ctx.parse("{ S[i] : 0 <= i < 10 }")?;
    Ok(set.coalesce().to_string())
});
```

`'fresh` is chosen inside `Context::with` and cannot be named by the caller. `R` is chosen outside
that binder, so it cannot contain `Context<'fresh>`, `Set<'fresh>`, a branded iterator, a callback
sidecar tied to the context, or any other context-bearing value. `Result<T, E>` works normally as
long as both `T` and `E` can leave the scope.

There is no safely constructible `Context<'static>`. `Context::clone()` is available, but every
clone has the same brand and points to the same inner context.

### A.2.2 Invariance and representation

The representative private shape is:

```rust
use std::cell::Cell;
use std::marker::PhantomData;
use std::rc::Rc;

pub struct Context<'id> {
    inner: Rc<CtxInner>,
    brand: PhantomData<Cell<&'id ()>>, // invariant in 'id
}

pub struct Set<'id, S = Dyn> {
    payload: Rc<SetData>,
    ctx: Context<'id>,
    tuple: PhantomData<S>,
}
```

The exact private payload may differ, but these invariants are mandatory:

1. Each `Context::with` invocation creates one fresh brand and one new `CtxInner`.
2. Safe code can obtain another `Context<'id>` only by cloning the context from that invocation or
   borrowing/cloning one stored in an object of that brand.
3. Every context-bearing object stores an owned `Context<'id>` handle.
4. `Context<'id>` is invariant in `'id`; storing it makes every object containing it invariant too.
5. No safe API erases, substitutes, shortens, widens, or fabricates a brand.
6. A safe API requiring two objects from one context uses one shared `'id` parameter.

Invariance is essential. A covariant marker could permit two brands to be shortened to a common
lifetime and would recreate the failure mode of ordinary `Set<'ctx>` borrowing described in core
§2.3.

### A.2.3 The brand is not a borrow

A `Set<'id>` does **not** contain `&'id Context<'id>` and does not borrow the local variable named
`ctx`. It owns an O(1)-clone `Context<'id>` handle. Therefore this is an ordinary movable graph:

```rust
struct Analysis<'id> {
    // Retained explicitly because an empty analysis still needs a context witness.
    ctx: Context<'id>,
    domains: Vec<Set<'id, Role<Statement>>>,
    dependences: Vec<Map<'id, Role<Statement>, Role<Statement>>>,
}

fn build_analysis<'id>(ctx: &Context<'id>, input: &Input) -> Analysis<'id> {
    let domains = load_domains(ctx, input);
    let dependences = compute_dependences(&domains);
    Analysis { ctx: ctx.clone(), domains, dependences }
}
```

`Analysis<'id>` can move, be placed in `Vec`/`HashMap`, contain cycles through `Rc`, and be passed
through arbitrary helper functions inside the enclosing `Context::with`. It is not self-referential:
its values do not borrow its `ctx` field.

The scope lifetime says “this value belongs to this unforgeable context universe,” not “this value
borrows this stack address.” This is the central distinction from the first rejected alternative in
core §2.3.

### A.2.4 Same-context operations

All context-sensitive operations unify one brand:

```rust
impl<'id, S: TupleSpec> Set<'id, S> {
    pub fn intersect(self, other: Set<'id, S>) -> Set<'id, S>;
    pub fn is_subset(&self, other: &Set<'id, S>) -> bool;
    pub fn ctx(&self) -> &Context<'id>;
}

impl<'id, D: TupleSpec, R: TupleSpec> Map<'id, D, R> {
    pub fn apply_range<X: TupleSpec>(
        self,
        next: Map<'id, R, X>,
    ) -> Map<'id, D, X>;
}
```

This does not merely check that two ordinary borrows overlap. Two distinct generative brands are
invariant and cannot unify:

```rust,compile_fail
Context::with(|left_ctx| {
    let left: Set<'_> = left_ctx.parse("{ [i] }").unwrap();

    Context::with(|right_ctx| {
        let right: Set<'_> = right_ctx.parse("{ [i] }").unwrap();
        let _ = left.intersect(right); // different brands
    });
});
```

Same-brand safe operations require no public mixed-context error path. A private
`debug_assert!(Rc::ptr_eq(...))` may defend implementation invariants during development; failure is
an internal library bug, not a caller contract violation.

### A.2.5 Scope exit and context-free output

A context scope may return anything that does not retain `'id`:

- strings, bytes, numbers, statistics, diagnostics, and application IDs;
- generated source, LLVM/Halide-style external IR, object files, or other independently owned IR;
- context-free parse plans or transformation descriptions;
- `Result`, `Option`, and collections containing only such values.

It may not return:

- an isl handle, branded view, branded iterator, or branded callback sidecar;
- a closure or future capturing one of those values;
- an error that retains a branded original value.

This is enforced by the `for<'fresh>` constructor rather than documentation.

---

## A.3 Public type and signature propagation

### A.3.1 Parameter order

`'id` is the first generic parameter on every context-bearing type. Existing tuple parameters keep
their order and defaults:

```rust
pub struct Val<'id> { /* ... */ }
pub struct Id<'id> { /* ... */ }
pub struct Space<'id> { /* ... */ }
pub struct LocalSpace<'id> { /* ... */ }

pub struct BasicSet<'id, S = Dyn> { /* ... */ }
pub struct Set<'id, S = Dyn> { /* ... */ }
pub struct Point<'id, S = Dyn> { /* ... */ }

pub struct BasicMap<'id, D = Dyn, R = Dyn> { /* ... */ }
pub struct Map<'id, D = Dyn, R = Dyn> { /* ... */ }

pub struct Aff<'id, D = Dyn> { /* ... */ }
pub struct PwAff<'id, D = Dyn> { /* ... */ }
pub struct MultiAff<'id, D = Dyn, R = Dyn> { /* ... */ }

pub struct UnionSet<'id, S = Dyn> { /* ... */ }
pub struct UnionMap<'id, D = Dyn, R = Dyn> { /* ... */ }

pub struct Schedule<'id, S = Dyn> { /* ... */ }
pub struct ScheduleNode<'id, S = Dyn> { /* ... */ }
pub struct AstBuild<'id> { /* ... */ }
pub struct AstNode<'id> { /* ... */ }
```

This rule applies to all context-bearing families in core §2.1, including polynomial and low-level
feature types. It also applies to private context-bearing helpers. It does not turn the concrete
object lattice into a public generic `Pw<T>`/`Multi<T>`/`Union<T>` abstraction; core §2.5 remains
unchanged.

### A.3.2 Context-free types

Types that do not own, borrow, return, or index context-bound data remain unbranded. This includes:

- tuple descriptors and traits: `Dyn`, `Role`, `Fixed`, `Exact`, `Pair`, `Anonymous`, `TupleSpec`;
- dimension, tuple-side, kind, format, YAML-style, and control-flow enums;
- context-free focused error payloads such as `ParseError`, `ScheduleError`, and
  `UnsupportedError`;
- `IdUser<T>`, whose allocation identity may be reused when constructing distinct IDs in distinct
  contexts;
- `CancelToken`, which remains the one `Send + Sync` cancellation handle;
- context-free application artifacts and transformation descriptions.

A generic error or result that stores a branded value is naturally branded through that value. For
example, `KindDowncastError<ScheduleNode<'id, S>, ScheduleNodeKind>` cannot escape the context.

### A.3.3 Lifetime naming convention

Public signatures use lifetimes in this order:

1. `'id` — invariant context brand;
2. `'view`, `'iter`, `'scope`, or `'cb` — ordinary local borrow/callback lifetime.

Representative forms:

```rust
ScheduleNodeView<'id, 'view, S>
BandNodeRef<'id, 'view, S>
PointIter<'id, 'iter, 'scope, S>
AstBuildCallbacks<'id, 'cb, E>
AstPrintCallbacks<'id, 'cb, E>
CancelScope<'id, 'scope>
```

The brand and local borrow are independent. A borrowed view cannot outlive its owner, and neither
the owner nor the view can leave the context scope.

### A.3.4 Conversions preserve brands

Every structural conversion in core §2.5 preserves `'id`:

```rust
impl<'id, S> From<BasicSet<'id, S>> for Set<'id, S> { /* ... */ }
impl<'id, S> From<Set<'id, S>> for UnionSet<'id, S> { /* ... */ }
impl<'id, D, R> From<BasicMap<'id, D, R>> for Map<'id, D, R> { /* ... */ }
```

No `From` implementation reparses, clones into another context, or erases a brand. Cross-context
transport remains explicit text serialization followed by parsing in the target context.

---

## A.4 Context-aware traits and arguments

### A.4.1 Parsing

The strict parser trait becomes brand-parameterized:

```rust
pub trait Parse<'id>: Sized {
    fn parse(ctx: &Context<'id>, text: &str) -> Result<Self, ParseError>;
    fn parse_prefix(ctx: &Context<'id>, text: &str) -> Result<Self, ParseError>;
}

impl<'id> Context<'id> {
    pub fn parse<T: Parse<'id>>(&self, text: &str) -> Result<T, ParseError>;
}
```

Examples:

```rust
fn load_domain<'id>(ctx: &Context<'id>, text: &str) -> Result<Set<'id>, ParseError> {
    ctx.parse(text)
}

Context::with(|ctx| -> Result<String, ParseError> {
    let domain: Set<'_> = load_domain(&ctx, "{ S[i] : i >= 0 }")?;
    Ok(domain.to_string())
})
```

Runtime parsing and the future-literal decision in core §§2.12 and 2.20 otherwise remain unchanged.

### A.4.2 Scalars

`IntoVal` is resolved in one target brand:

```rust
pub trait IntoVal<'id> {
    fn into_val(self, ctx: &Context<'id>) -> Val<'id>;
}

// Implemented for Val<'id>, &Val<'id>, i64, i32, u64, and the other approved scalars.

impl<'id, S: TupleSpec> Set<'id, S> {
    pub fn fix(
        self,
        dim: SetDim,
        pos: usize,
        value: impl IntoVal<'id>,
    ) -> Set<'id, S>;
}
```

An integer is constructed in the receiver’s context. `Val<'other>` does not implement
`IntoVal<'id>`, so arithmetic cannot silently copy a value between contexts.

### A.4.3 IDs and names

The name borrow and context brand are separate parameters:

```rust
pub enum IdArg<'id, 'a> {
    Id(Id<'id>),
    Name(Cow<'a, str>),
}

pub trait IntoIdArg<'id, 'a>: private::Sealed {
    fn into_id_arg(self) -> IdArg<'id, 'a>;
}

impl<'id> Id<'id> {
    pub fn new<'a>(ctx: &Context<'id>, name: impl IntoName<'a>) -> Id<'id>;
    pub fn anonymous(ctx: &Context<'id>) -> Id<'id>;
    pub fn with_user<'a, T: Any>(
        ctx: &Context<'id>,
        name: impl IntoName<'a>,
        user: &IdUser<T>,
    ) -> Id<'id>;
    pub fn ctx(&self) -> &Context<'id>;
}
```

Strings remain context-free and are interned in the receiver’s context. A supplied `Id` must have
the receiver’s brand; an ID from another context fails to type-check rather than panicking.
`IdUser<T>` remains unbranded, so the same payload token can intentionally create distinct IDs in
separate contexts. Exact ID identity remains `(context, name, user allocation)` as specified in core
§2.11.

### A.4.4 Tuple schemas

Tuple descriptors remain context-independent. A schema matcher is polymorphic over the context
brand:

```rust
pub trait TupleSchema: 'static {
    type Role: 'static;

    fn matches<'id>(space: &Space<'id>, tuple: SpaceTuple) -> bool;
}
```

The tuple equations, widening/refinement rules, stable-arity policy, and heterogeneous-union policy
from core §2.15 are unchanged. Context identity is represented by the separate `'id` parameter, not
by a `TupleSpec` implementation.

### A.4.5 Printing

Printers and their sealed trait share one brand:

```rust
pub struct Printer<'id, W: io::Write> {
    /* Context<'id>, W, and formatter state */
}

pub trait Printable<'id>: private::Sealed {
    #[doc(hidden)]
    fn print_to<W: io::Write>(
        &self,
        printer: &mut Printer<'id, W>,
    ) -> Result<(), PrintError<Infallible>>;

    fn write_to<W: io::Write>(
        &self,
        writer: W,
        format: Format,
    ) -> Result<(), PrintError<Infallible>>;
}

impl<'id, W: io::Write> Printer<'id, W> {
    pub fn to_writer(ctx: &Context<'id>, writer: W) -> Self;
    pub fn print<T: Printable<'id> + ?Sized>(
        &mut self,
        value: &T,
    ) -> Result<&mut Self, PrintError<Infallible>>;
}
```

A printer cannot consume an object from another context. `Display`, `Debug`, `dump`, formats,
writer ownership, and I/O error behavior remain as in core §2.12.

The dynamic stream replacement becomes `stream::Value<'id>`:

```rust
pub enum Value<'id> {
    Set(Set<'id>),
    Map(Map<'id>),
    UnionMap(UnionMap<'id>),
    Schedule(Schedule<'id>),
    // ...the complete approved set
}
```

Every variant parsed by one stream belongs to that stream’s brand.

---

## A.5 Behavioral contracts by API area

### A.5.1 Ownership, cloning, and getters

The core §2.2 ownership rule is unchanged:

- consuming transformations take `self` and return the transformed branded handle;
- queries borrow;
- `Clone` remains an O(1) reference-count increment;
- `Drop` releases the payload and its owned context handle;
- stable stored getters may borrow, while reconstructed getters return owned handles.

`ctx()` now has the exact form `fn ctx(&self) -> &Context<'id>`. Dropping the local `ctx` binding
inside the callback is harmless because objects own cloned handles. All branded objects must still
be gone, returned as context-free output, or intentionally leaked before `Context::with` returns;
safe code cannot use a leaked object afterward.

### A.5.2 Errors and runtime checks

The core §2.4 table changes in one place:

| condition | Branded surface |
|---|---|
| different contexts | compile-time brand mismatch |
| wrong tuple equation encoded by `TupleSpec` | compile-time type mismatch |
| wrong dynamic space, parameters, concrete IDs hidden by broad roles | `#[track_caller]` contract panic, unchanged |
| inapplicable kind or operation | predicate/view/typed downcast or contract panic, unchanged |
| parse/schedule/printing/callback failure | focused `Result`, unchanged |
| internal representation inconsistency | library-bug panic, unchanged |

No broad `try_intersect`/`try_union` family is added. Branding removes one contract-panic cause; it
does not turn ordinary algebra into fallible APIs.

Context-global options, the persistent abort flag, and the unresolved exact-operation-limit decision
remain as specified in current core §§2.4 and 2.20. Branding does not make context option mutation
local to an object: all values with one brand still observe the same context state. Applications
requiring isolation should use a fresh context scope per job or explicitly save/restore options.

### A.5.3 Equality across brands

Pure comparison does not combine object graphs and retains the core §2.8 semantics. The applicable
traits are intentionally implemented for two brands:

```rust
impl<'left, 'right> PartialEq<Val<'right>> for Val<'left> { /* exact numeric value */ }
impl<'left, 'right> PartialOrd<Val<'right>> for Val<'left> { /* NaN => None */ }
impl<'left, 'right> PartialEq<Id<'right>> for Id<'left> { /* false across contexts */ }
impl<'left, 'right> PartialEq<Space<'right>> for Space<'left> { /* isl structural equality */ }
```

Consequently:

- equal finite `Val`s may compare equal across contexts;
- `Id`s from different contexts compare unequal;
- anonymous `Space`s may compare equal across contexts, while context-local named IDs make spaces
  unequal;
- set/map/aff mathematical equality remains a named, same-brand computation because it may execute
  ILP and is not `PartialEq`.

Arithmetic, set algebra, composition, alignment, and every other operation that constructs or
consumes context-bearing output require one brand.

### A.5.4 Standard containers and explicit witnesses

An ordinary collection is homogeneous in the brand:

```rust
fn collect_domains<'id>(maps: &[Map<'id>]) -> Vec<Set<'id>> {
    maps.iter().cloned().map(Map::domain).collect()
}
```

This is a feature: `Vec<Set<'id>>` cannot mix element contexts, and the keys of
`HashMap<Id<'id>, T>` cannot mix ID contexts. An isl dictionary operation whose values are also
context-bearing accepts `HashMap<Id<'id>, X<'id>>`, making keys and values homogeneous in one
context. The runtime validation described for inert ID dictionaries in core §§2.5 and 2.11 is
therefore unnecessary for context identity at those typed isl boundaries, though operation-specific
shape validation remains.

The explicit empty-input witness rule is unchanged:

```rust
let domains: UnionSet<'id, Role<Statement>> =
    UnionSet::from_sets(params, maps.into_iter().map(Map::domain));
```

The witness and all iterator items must share `'id`. There is still no bare `FromIterator` for a
context-bearing semantic union when an empty iterator cannot determine context/parameter space.

A collection containing independently branded live contexts cannot be represented directly. The
approved patterns are in §A.7.

### A.5.5 Iterators and cancellation scopes

Structural iterators carry the object brand and an ordinary owner borrow:

```rust
impl<'id, S: TupleSpec> Set<'id, S> {
    pub fn basic_sets(
        &self,
    ) -> impl ExactSizeIterator<Item = BasicSet<'id, S>> + '_;

    pub fn points<'iter, 'scope>(
        &'iter self,
        scope: &'scope CancelScope<'id, 'scope>,
    ) -> PointIter<'id, 'iter, 'scope, S>;
}
```

Cancellation scopes are context-specific:

```rust
pub struct CancelScope<'id, 'scope> {
    /* invariant in both lifetimes; not user-constructible */
}

impl<'id> Context<'id> {
    #[cfg(panic = "unwind")]
    pub fn with_cancellation<T>(
        &self,
        token: &CancelToken,
        f: impl for<'scope> FnOnce(&'scope CancelScope<'id, 'scope>) -> T,
    ) -> Result<T, Cancelled>;
}
```

A lazy iterator cannot use a cancellation scope from another context and cannot escape either the
cancellation scope or the context scope. `CancelToken` remains unbranded and `Send + Sync`; it is an
external sticky signal, not an isl object.

### A.5.6 Computation-scoped callbacks

Callback sidecars gain the context brand in addition to their capture lifetime:

```rust
pub struct AstBuildCallbacks<'id, 'cb, E = Infallible> {
    /* boxed FnMut callbacks over AstNode<'id>/AstBuild<'id> + 'cb */
}

impl<'id, 'cb, E> AstBuildCallbacks<'id, 'cb, E> {
    pub fn try_at_each_domain(
        self,
        f: impl FnMut(
                AstNode<'id>,
                &AstBuild<'id>,
            ) -> Result<AstNode<'id>, E>
            + 'cb,
    ) -> Self;
}

impl<'id> AstBuild<'id> {
    pub fn try_node_from_schedule_with<S: TupleSpec, E>(
        &self,
        schedule: Schedule<'id, S>,
        callbacks: &mut AstBuildCallbacks<'id, '_, E>,
    ) -> Result<AstNode<'id>, CallbackError<E>>;
}
```

`AstPrintCallbacks<'id, 'cb, E>` follows the same rule. Its borrowed node views use an additional
higher-ranked `'view`:

```rust
f: impl for<'view> FnMut(
        ForNodeRef<'id, 'view>,
        &AstPrintOptions<'id>,
    ) -> Result<Option<String>, E>
    + 'cb
```

A sidecar may capture stack state and same-context handles. It may be retained and reused for
multiple computations **within the same context scope**. Unlike the unbranded statement in core
§2.10, even a sidecar with `'cb = 'static` cannot be reused across fresh context brands because its
callback types mention `'id`. A context-polymorphic callback factory may cheaply build one sidecar
per context; no second HRTB sidecar type is added in v1.

Callbacks remain explicit at the computation call, not embedded in core handles. Fallible callback
behavior, panic propagation, and `&mut` non-reentrancy remain unchanged.

### A.5.7 Dynamic kind views

Owned refinements carry `'id`; borrowed views carry `'id` plus `'view`:

```rust
pub enum ScheduleNodeView<'id, 'view, S = Dyn> {
    Band(BandNodeRef<'id, 'view, S>),
    Context(ContextNodeRef<'id, 'view, S>),
    // ...all kinds
}

pub enum ScheduleNodeOwned<'id, S = Dyn> {
    Band(BandNode<'id, S>),
    Context(ContextNode<'id, S>),
    // ...all kinds
}

impl<'id, S> ScheduleNode<'id, S> {
    pub fn view(&self) -> ScheduleNodeView<'id, '_, S>;
    pub fn into_kind(self) -> ScheduleNodeOwned<'id, S>;
}
```

The same applies to AST node/expression views. Borrowed-versus-owned transformation semantics from
core §2.13 are unchanged.

### A.5.8 Subsystem builders

Every pipeline in core §2.14 is naturally homogeneous in `'id`:

```rust
fn schedule<'id>(
    reads: UnionMap<'id, Role<Statement>, Role<Array>>,
    writes: UnionMap<'id, Role<Statement>, Role<Array>>,
    initial: UnionMap<'id, Role<Statement>, Role<ScheduleTime>>,
    domain: UnionSet<'id, Role<Statement>>,
) -> Result<Schedule<'id, Role<Statement>>, ScheduleError> {
    let dep = UnionAccessInfo::from_sink(reads)
        .set_must_source(writes)
        .set_schedule_map(initial)
        .compute_flow()
        .must_dependence();

    ScheduleConstraints::on_domain(domain)
        .set_validity(dep.clone())
        .set_proximity(dep)
        .compute_schedule()
}
```

Flow, schedule, schedule-node, AST, polynomial, printer, stream, and low-level APIs do not need
runtime context-dispatch branches. Tuple equations continue to catch domain/range mistakes
independently of the brand.

---

## A.6 Application architecture

### A.6.1 One scope does not mean one function body

Only context creation is higher-ranked. All real work remains modular:

```rust
fn build<'id>(ctx: &Context<'id>, input: &Input) -> Result<Model<'id>, BuildError>;
fn analyze<'id>(model: &mut Model<'id>) -> Result<(), AnalysisError>;
fn optimize<'id>(model: &mut Model<'id>) -> Result<(), ScheduleError>;
fn lower<'id>(model: Model<'id>) -> Result<Artifact, LowerError>;

fn compile(input: &Input) -> Result<Artifact, CompileError> {
    Context::with(|ctx| {
        let mut model = build(&ctx, input)?;
        analyze(&mut model)?;
        optimize(&mut model)?;
        Ok(lower(model)?)
    })
}
```

The brand is inferred at the call site. Most local variables need no explicit lifetime annotation.
User-defined types and public helper signatures expose `'id`, which is the intentional cost of
compile-time context identity.

### A.6.2 Program/module owner pattern

A greenfield compiler should place mutually related objects under an application owner rather than
use context identity as program identity:

```rust
struct Program<'id> {
    ctx: Context<'id>,
    computations: Vec<Computation<'id>>,
    buffers: Vec<Buffer>,
    dependences: Option<UnionMap<'id>>,
    schedule: Option<Schedule<'id>>,
    ast: Option<AstNode<'id>>,
}

impl<'id> Program<'id> {
    fn new(ctx: &Context<'id>) -> Self { /* ... */ }
    fn add_computation(&mut self, spec: ComputationSpec) -> ComputationId { /* ... */ }
    fn lower(self) -> Result<Artifact, LowerError> { /* ... */ }
}
```

`ComputationId` is an application/arena identity, not a substitute context brand. If one context
contains several programs or functions, the brand permits their isl values to interact because they
really do share a context; program-level APIs must still validate or type their own ownership
relationships.

### A.6.3 Per-job transaction

Independent compiler jobs can use fresh contexts sequentially:

```rust
let artifacts: Result<Vec<_>, CompileError> = inputs
    .iter()
    .map(|input| Context::with(|ctx| compile_one(&ctx, input)))
    .collect();
```

Only context-free artifacts are collected. This gives each job independent options, abort state,
intern tables, allocation caches, and operation accounting.

A per-region/SCoP compiler can use the same pattern inside one outer IR pass. Detect candidates as
context-free descriptions, open a fresh context for each transaction, analyze/transform/lower it,
and retain only diagnostics or mutations in the external IR.

### A.6.4 One long-lived context

A scope may encompass an entire synchronous application or worker loop:

```rust
Context::with(|ctx| {
    let mut workspace = Workspace::new(&ctx);
    run_event_loop(&mut workspace)
})
```

The generative closure is a lexical boundary, not a short-duration requirement. Dynamic numbers of
models can be created, stored, and removed inside `Workspace<'id>` because they all share one brand.
Use application IDs to keep those models distinct.

This pattern is appropriate when jobs intentionally share context options, interned IDs, caches, and
cancellation state. It is not equivalent to independently configured contexts.

### A.6.5 Statically simultaneous contexts

Distinct contexts may be nested and used simultaneously when their number is statically expressed:

```rust
Context::with(|left| {
    Context::with(|right| {
        let a: Val<'_> = Val::from_i64(&left, 4);
        let b: Val<'_> = Val::from_i64(&right, 4);

        assert!(a == b);       // pure cross-context value comparison
        // let _ = a + b;      // does not compile: arithmetic needs one brand
    })
})
```

This preserves C’s ability to have multiple contexts on one thread for direct, lexically known
uses. It deliberately does not make their objects homogeneous.

### A.6.6 Passes and plugins

Static pass pipelines are ordinary generic functions. A dynamic pass collection that lives inside
one context can parameterize the trait by the brand:

```rust
trait Pass<'id> {
    fn run(&mut self, program: &mut Program<'id>) -> Result<(), PassError>;
}

fn run_passes<'id>(
    program: &mut Program<'id>,
    passes: &mut [Box<dyn Pass<'id> + 'id>],
) -> Result<(), PassError> {
    for pass in passes {
        pass.run(program)?;
    }
    Ok(())
}
```

A trait with a method generic over every possible brand is not object-safe. Cross-context plugin
registries should therefore store context-free pass factories/descriptions and instantiate the
branded pass inside each context scope. This is an integration constraint, not a restriction on isl
algorithms.

---

## A.7 Concurrency, async, and dynamically many contexts

### A.7.1 Threading

All context-bearing handles remain `!Send + !Sync` for the reasons in core §§1.2–1.3 and 2.16:
`Rc`, context-global mutation, and interior memo caches are still present. The brand proves identity;
it does not add synchronization.

Create a fresh context inside each worker thread:

```rust
std::thread::spawn(move || {
    Context::with(|ctx| compile_one(&ctx, &input))
})
```

Only context-free inputs and outputs cross the thread boundary. `CancelToken` remains `Send + Sync`
and may be triggered from another thread.

### A.7.2 Async and local executors

A future capturing `Program<'id>` cannot be returned from `Context::with` or submitted to an API
requiring `'static`. It may be created and fully driven inside the scope:

```rust
Context::with(|ctx| {
    local_executor.run_until(async move {
        let mut workspace = Workspace::new(&ctx);
        serve(&mut workspace).await
    })
})
```

A scoped local executor is compatible; an unscoped `'static` task registry is not. Compiler workers
that must outlive a request should own their context scope and communicate through context-free
messages.

### A.7.3 Dynamically many independent contexts

The core branded API intentionally cannot express:

```rust,ignore
struct OwnedSession { /* hidden fresh brand + directly usable isl values */ }
let sessions: Vec<OwnedSession> = dynamically_create_many();
```

while also exposing each session’s concrete branded handles through ordinary Rust types. A fresh
brand is existential information, and ordinary homogeneous collections cannot name a different
existential lifetime per element.

Use one of four explicit architectures instead:

1. **One shared context:** store all models in `Workspace<'id>` and separate them with application
   IDs.
2. **Sequential transactions:** fully process each independent context and retain context-free
   output.
3. **Nested scopes:** use a statically known number of simultaneously live contexts.
4. **Actors/workers:** each worker owns a long-running context scope; communication is serialized or
   otherwise context-free.

A future brand-erasing owner could offer callback-only access, but it would be a separate integration
layer, not a core handle or compatibility alias. Direct runtime-checked brand erasure would restore
the very mixed-context failure branding is intended to remove.

### A.7.4 Cross-context transport

Text remains the only general transport:

```rust
Context::with(|source| {
    let set: Set<'_> = source.parse("{ S[i] : 0 <= i < 10 }").unwrap();
    let text = set.to_string();

    Context::with(|target| {
        let copied: Set<'_> = target.parse(&text).unwrap();
        use_in_target(copied);
    });
});
```

There is no `rebrand`, `clone_into`, or hidden pointer-preserving transfer. Specialized
context-free extraction is allowed only where the underlying value is genuinely independent of isl
context state.

---

## A.8 Performance and implementation requirements

Branding must preserve and, where possible, improve core §2.17:

1. **Zero runtime brand representation.** `PhantomData` occupies no storage. Rust lifetimes are
   erased and do not generate one machine-code copy per context invocation.
2. **No additional allocation.** Context and payload allocations are exactly those required by the
   owned/COW design. Creating a brand performs no heap allocation beyond creating the context itself.
3. **O(1) `Clone`.** Cloning any opaque handle bumps the same payload/context reference counts as the
   unbranded design.
4. **Unique-owner mutation remains in place.** Consuming chains still expose the `Rc::make_mut`
   fast path.
5. **Interior memoization remains available.** Branding neither adds locks nor promises `Sync`.
6. **Normal binary operations need no release-mode context-pointer branch.** Same-brand safe values
   are guaranteed to share one `CtxInner`. Private debug assertions may verify this invariant.
7. **No hidden serialization.** A brand mismatch is never repaired by printing/reparsing or copying
   into another context.
8. **No brand-driven dynamic dispatch.** Existing monomorphized concrete type and iterator contracts
   remain. Callback sidecars remain the explicit boxed-dispatch exception.
9. **No context-wide lifetime leak through safe output.** `Context::with` prevents live handles from
   escaping, allowing deterministic reclamation at the session boundary. `mem::forget` may leak as
   anywhere in Rust but cannot make the leaked value usable after its brand becomes inaccessible.
10. **Opaque representation remains mandatory.** The illustrative marker layout is not a public ABI
    commitment.

The implementation may centralize the brand marker in `Context<'id>`; object invariance then follows
from owning that context. Duplicating phantom fields in every payload is unnecessary.

---

## A.9 Mechanical migration from the core design

### A.9.1 Signature rules

Apply these rules before the core §3.2 mapping rules:

1. Add a leading invariant `'id` parameter to every context-bearing public type.
2. Add `'id` to each impl block and preserve it through owned returns.
3. A leading C `isl_ctx *` becomes `&Context<'id>` and determines the returned object’s brand.
4. A receiver determines `'id` for scalar/name conversion traits and all returned handles.
5. Every context-bearing argument to one operation must use the receiver/constructor’s same `'id`.
6. Iterators and borrowed views add their ordinary borrow lifetime after `'id`.
7. Callback sidecars add `'id` before `'cb`; cancellation scopes add `'id` before `'scope`.
8. Cross-brand `PartialEq`/`PartialOrd` is implemented only for the pure comparison cases named in
   §A.5.3. Do not generalize this to algebra or computational set/map equality.
9. Standard containers are homogeneous in `'id`; remove runtime context validation made redundant by
   that fact.
10. Constructors that formerly called `Context::new` must either accept `&Context<'id>` or move the
    entire operation under `Context::with` and return context-free output.
11. Never add an unbranded alias, erased fallback, `unsafe` rebrand, or runtime mixed-context twin.

The remaining ownership, dimensions, error, tuple-equation, callback, and deprecation rules from
core §3.2 then apply unchanged.

### A.9.2 Concept mapping delta

| Core unbranded concept | Branded replacement |
|---|---|
| `Context::new() -> Context` | `Context::with(for<'id> FnOnce(Context<'id>) -> R) -> R` |
| `Context` | `Context<'id>`; cloneable only within the brand |
| `Set<S>` | `Set<'id, S>` and analogously for every context-bearing object |
| runtime mixed-context panic | compile-time invariant-brand mismatch |
| `fn load() -> Analysis` with a hidden fresh context | `fn load<'id>(&Context<'id>) -> Analysis<'id>` or `fn compile() -> Artifact` enclosing `Context::with` |
| `HashMap<Id, X>` checked for mixed contexts when consumed by isl | `HashMap<Id<'id>, X<'id>>` homogeneous at the typed isl boundary |
| `CancelScope<'scope>` | `CancelScope<'id, 'scope>` |
| `AstBuildCallbacks<'cb, E>` | `AstBuildCallbacks<'id, 'cb, E>` |
| `ScheduleNodeView<'view>` | `ScheduleNodeView<'id, 'view, S>` |
| `Printer<W>` / `Printable` | `Printer<'id, W>` / `Printable<'id>` |
| `stream::Value` | `stream::Value<'id>` |
| textual context transfer | unchanged and still explicit |

### A.9.3 Worked branded codegen pipeline

This is the branded form of core §3.4:

```rust
struct Statement;
struct Array;
struct ScheduleTime;

fn generate(input: &Input, state: &mut State) -> Result<String, GenerateError> {
    Context::with(|ctx| {
        let reads: UnionMap<'_, Role<Statement>, Role<Array>> =
            ctx.parse::<UnionMap<'_, Dyn, Dyn>>(input.reads())?
                .assume_roles::<Statement, Array>();
        let writes: UnionMap<'_, Role<Statement>, Role<Array>> =
            ctx.parse::<UnionMap<'_, Dyn, Dyn>>(input.writes())?
                .assume_roles::<Statement, Array>();
        let initial: UnionMap<'_, Role<Statement>, Role<ScheduleTime>> =
            load_initial_schedule(&ctx, input)?;
        let domain: UnionSet<'_, Role<Statement>> = load_domain(&ctx, input)?;
        let params: Set<'_> = load_parameter_context(&ctx, input)?;

        let dep: UnionMap<'_, Role<Statement>, Role<Statement>> =
            UnionAccessInfo::from_sink(reads)
                .set_must_source(writes)
                .set_schedule_map(initial)
                .compute_flow()
                .must_dependence();

        let schedule: Schedule<'_, Role<Statement>> =
            ScheduleConstraints::on_domain(domain)
                .set_validity(dep.clone())
                .set_proximity(dep)
                .compute_schedule()?;

        let mut callbacks = AstBuildCallbacks::fallible()
            .try_at_each_domain(|node, build| annotate(node, build, state));

        let tree = AstBuild::from_context(params)
            .try_node_from_schedule_with(schedule, &mut callbacks)?;

        let mut printer = Printer::to_string(&ctx).format(Format::C);
        printer.print(&tree)?;
        let generated = printer.finish()?;
        Ok(generated) // String is context-free; tree/schedule/context drop before return.
    })
}
```

The consuming algebra, tuple-role checks, focused errors, and callback borrowing are unchanged. The
new static fact is that every parsed relation, flow object, schedule, builder, callback argument, and
AST node belongs to the one context introduced by this invocation.

---

## A.10 Validation and acceptance criteria

Adoption is complete only when all of the following hold.

### A.10.1 Compile-pass coverage

1. A full parse → flow → schedule → AST → print pipeline runs under one `Context::with`.
2. Higher-level movable structs can own `Context<'id>` and arbitrary graphs of same-brand objects
   without pinning or self-reference workarounds.
3. Same-brand objects work in `Vec`, `HashMap`, iterators, callback sidecars, printers, and dynamic
   `Value<'id>` enums.
4. Two nested contexts may coexist, serialize between one another, and perform the approved pure
   cross-brand comparisons.
5. A long-lived synchronous workspace and a local async executor can keep one scope open for their
   full lifetime.

### A.10.2 Compile-fail coverage

UI/compile-fail tests must prove that safe Rust rejects:

1. returning any context-bearing handle from `Context::with`;
2. returning an iterator, view, callback sidecar, future, closure, or error retaining the brand;
3. intersecting, composing, aligning, or otherwise consuming values from nested distinct contexts;
4. passing an `Id<'other>` through `IntoIdArg<'id>`;
5. passing a `Val<'other>` through `IntoVal<'id>`;
6. using `CancelScope<'other, '_>` with a value from `'id`;
7. using an AST callback sidecar with a build/schedule from another context;
8. collecting independently branded objects into one homogeneous standard collection;
9. constructing or coercing a safe `Context<'static>`;
10. shortening two invariant brands to a common lifetime.

### A.10.3 Runtime and performance coverage

1. The core design’s textual differential tests and CLI compatibility strategy remain unchanged.
2. Same-brand results retain C isl semantics for every operation; brands do not alter output.
3. O(1) clone and unique-owner mutation benchmarks remain within the core §2.17 contract.
4. Release builds perform no mixed-context pointer check on safe same-brand algebra.
5. Debug builds assert the private same-brand/same-`CtxInner` invariant at representative binary
   boundaries.
6. Context options, abort behavior, cancellation, interning, and teardown remain behaviorally
   compatible with the approved core decisions.

### A.10.4 Ledger and documentation closure

The core design’s Gate A ledgers currently freeze unbranded signatures. Adoption requires a
mechanical update of every affected definition and target signature:

- add `'id` to context-bearing exports and their impls;
- add local lifetimes after `'id` on views, iterators, scopes, and sidecars;
- replace `Context::new` with `Context::with` at construction boundaries;
- remove mixed-context runtime-panic wording and checks from safe public operations;
- update examples and migration tables to place complete computations inside a context scope.

Module ownership, operation inventory, tuple equations, fallibility, feature gates, and exclusions do
not change merely because a signature gains a brand.

---

## A.11 Settled decisions of this proposal

1. Context identity is represented by one fresh invariant lifetime brand per `Context::with` call.
2. `Context::with` is the only safe context constructor; `Context::new` is removed.
3. Every isl context-bearing public type carries `'id` as its first generic parameter.
4. Handles own an `Rc` context handle; they do not borrow a stack `Context`.
5. Cloned `Context<'id>` values share the same inner context; safe code cannot create a second inner
   context with the same brand.
6. Same-context algebra is enforced by type unification and has no public runtime context-mismatch
   path.
7. Pure `Val`, `Id`, and `Space` comparison preserves the core design’s cross-context semantics via
   two-brand `PartialEq`/`PartialOrd` implementations.
8. Tuple specifications remain an independent type axis and are unchanged except for appearing after
   `'id`.
9. Callback sidecars, cancellation scopes, views, iterators, printers, and dynamic stream values all
   propagate the brand; their existing local lifetimes remain distinct.
10. All context-bearing handles remain `!Send + !Sync`; `CancelToken` remains `Send + Sync` and
    unbranded.
11. Text is the only general cross-context transport. No safe rebrand or erased core handle exists.
12. A context scope may be arbitrarily long and internally modular, but only context-free values may
    leave it.
13. Dynamically many independently branded live sessions require shared-context, sequential,
    nested-scope, or actor architectures; an ordinary direct-access heterogeneous session collection
    is deliberately outside the core API.
14. Context branding proves only isl context identity. Program, module, SCoP, function, arena, and
    analysis-generation identity remain application concerns.
15. Every unrelated decision in `rust-port-api-design.md` remains authoritative.

---

*End of addendum.*
