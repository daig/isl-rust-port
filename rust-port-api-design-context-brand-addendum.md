# isl → Rust API design addendum: generative context brands and context-bound construction

**Status:** Accepted and implemented for the v3 persistent data model. This is the sole normative
architecture for context creation, context identity, context-rooted construction, and context
inference. Rules for excluded parser, printer, stream, callback, and algorithm surfaces remain
forward constraints until those surfaces are separately activated.

**Supersedes:**
[`rust-port-api-design-branded-addendum.md`](./rust-port-api-design-branded-addendum.md) and
[`rust-port-api-design-context-addendum.md`](./rust-port-api-design-context-addendum.md). Those
files remain design-history records, not implementation authorities.

**Amends:** [`rust-port-api-design.md`](./rust-port-api-design.md), the **core design**. The core
design remains authoritative for the curated operation inventory, ownership mapping, error
classification, concrete type lattice, tuple specifications, operators, callbacks, subsystem
behavior, naming, feature gates, performance requirements, and migration rules except where this
addendum explicitly supersedes it. Exact signatures still belong in the Gate A API ledgers after
this proposal is accepted.

**Unified decision:** Each live context universe receives a fresh invariant generative brand. Every
context-bearing public type carries that brand. `Context::with` is the only safe context constructor
and the only generative boundary. Within that boundary, constructors whose only contextual witness
is the context are canonical `Context<'id>` methods; operations and richer-witness constructors
derive context and brand from their receivers or operands. Context-bearing values cannot leave the
generative boundary.

---

## U.0 Normative relationship and conflict map

This document combines two previously separate directions:

1. **Generative branding:** context identity becomes a compile-time invariant rather than a runtime
   pointer check.
2. **Context-bound construction:** the context is named once at a logical root, context-only
   constructors live on it, and existing values supply context for subsequent operations.

These directions reinforce one another. A `Context<'id>` factory does not merely select an allocator;
it constructs a result whose brand is statically tied to the receiver. Existing operands then carry
that proof through the rest of the computation.

### U.0.1 Core-design supersession map

| Core section | Unified effect |
|---|---|
| Gate A executable surface freeze | Authorizes one coordinated ledger update for brand parameters, factory receiver moves, and the generative `Context::with`. No intermediate unbranded or duplicate public surface is approved. |
| §2.0 design principles | Adds compile-time context identity, canonical context factories, redundant-context elimination, and a context-free session output boundary. |
| §2.1 crate layout | Modules and exported type names remain. Context-bearing definitions gain a leading `'id`; canonical root factory methods are owned by `Context<'id>`. |
| §2.2 handles | Handles remain owned O(1)-clone/COW values. They directly or transitively own a strong context path and are invariant in `'id`; they do not borrow a stack field. |
| §2.3 `Context` | Fully superseded. `Context::new` is removed. `Context::with` creates one fresh context and brand. Mixed-context algebra is rejected by types. Context-only roots become `Context<'id>` factories. |
| §2.4 errors | “Mixed contexts” is removed from public contract panics. `CancelScope` gains `'id`. Other error and cancellation classifications remain. |
| §§2.5–2.8 lattice/scalars/operators | Every context-bearing type and conversion trait gains `'id`. Existing-value operations infer it. Pure cross-context `Val`/`Id`/`Space` comparison remains where required. |
| §§2.9–2.10 iteration/callbacks | Iterators preserve `'id`; cancellation scopes and callback sidecars carry `'id` plus their local lifetime. Context-only AST roots move to `Context<'id>`. |
| §§2.11–2.12 IDs/parsing/printing | IDs, parsers, printers, and dynamic stream values are branded. `ctx.id*`, `ctx.parse*`, and `ctx.printer_*` are the canonical roots. |
| §§2.13–2.14 kinds/subsystems | Views, owned refinements, and subsystem builders propagate one brand. Context-only subsystem roots become context factories. |
| §2.15 tuple specifications | Tuple equations are unchanged and remain orthogonal to `'id`. Rich space witnesses continue to own shape construction. The sentence excluding context identity from types is superseded only for the brand parameter. |
| §2.16 concurrency | Superseded by §U.10. Branding does not make objects `Send` or `Sync`. |
| §2.17 performance | Extended by §U.11: brands are zero-sized, factories add no redundant ownership, composite objects need no duplicate context field, and safe same-brand algebra needs no release-mode context-pointer check. |
| §2.18 naming | Static constructor names remain except context-only roots, whose canonical names live on `Context<'id>` and are frozen explicitly in the ledgers. |
| §§2.19–2.20 | Unrelated exclusions and decisions remain. This addendum resolves branding and factory placement only; it does not resolve the separately pending operation-limit or `basic_map_get_div` dispositions. |
| Part III migration reference | Retains all ownership and idiom rules, preceded by the final brand/factory rules in §U.12. |

No compatibility alias, unbranded twin, borrowed-`with` twin, runtime-checked fallback, or feature-gated
parallel surface is introduced. Adoption is a clean cutover.

---

## U.1 Settled architectural rules

1. `Context::with` creates one context universe and one fresh invariant brand.
2. `Context::new` does not exist in the safe public API.
3. Every context-bearing public type carries `'id` as its first generic parameter.
4. The brand is an identity proof, not a borrow of the local `ctx` variable.
5. Objects directly or transitively retain strong context ownership and may move freely inside the
   generative scope.
6. No context-bearing value, view, iterator, callback sidecar, future, closure, or error may leave
   that scope.
7. A constructor with no context-bearing input is canonically a `Context<'id>` factory.
8. A constructor or operation with a context-bearing receiver, operand, `Space`, or richer witness
   omits a redundant context argument and preserves that input's brand.
9. Moved context factories have no public type-associated twins.
10. Safe operations combining objects require one shared `'id`; mixed contexts are compile-time
    errors.
11. Runtime checks remain for dynamic spaces, parameters, tuple IDs hidden by broad roles,
    applicability, ranges, and every fact not encoded by `'id` or `TupleSpec`.
12. Context options, abort state, interning, allocation caches, and cancellation remain visible
    context state; there is no ambient current context.
13. All context-bearing handles remain `!Send + !Sync`; `CancelToken` remains unbranded and
    `Send + Sync`.
14. Text remains the only general cross-context and cross-thread transport.
15. Context branding proves only isl context identity. Program, function, SCoP, arena, and
    analysis-generation identity remain application concerns.

---

## U.2 Generative `Context`

### U.2.1 Public construction boundary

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

`'fresh` is selected inside `Context::with` and cannot be named by the caller. `R` is selected
outside the higher-ranked binder, so it cannot contain `'fresh`. `Result<T, E>`, `Option<T>`, and
standard collections may leave only when every contained value is context-free.

There is no safely constructible `Context<'static>`. `Context<'id>: Clone`, but every clone retains
the same brand and points to the same inner context.

### U.2.2 `with` is load-bearing, not lexical sugar

There is no instance method with the old transparent shape:

```rust,compile_fail
ctx.with(|same_ctx| /* values may escape */);
```

`Context::with` is the context constructor and non-escape boundary. It does not install global,
thread-local, task-local, or macro-rewritten ambient state. It does not snapshot or restore options,
catch ordinary panics, or provide cancellation recovery. `with_cancellation` remains a distinct
operation on the created context.

A local block or ordinary helper function provides grouping inside the scope:

```rust
fn load<'id>(ctx: &Context<'id>, input: &Input) -> Result<Model<'id>, BuildError> {
    /* modular context-bound work */
}

Context::with(|ctx| {
    let model = load(&ctx, input)?;
    lower(model)
})
```

Only the outer generative boundary forbids branded output. Helpers inside it may freely return
`T<'id>`.

### U.2.3 Scope output

Approved context-free outputs include:

- strings, bytes, numbers, statistics, diagnostics, and application IDs;
- generated source, independently owned external IR, object files, and serialized plans;
- context-free transformation descriptions and parser syntax trees;
- errors that retain no branded object.

The scope rejects:

- any isl handle;
- an iterator or borrowed/owned kind view containing `'id`;
- a callback sidecar or cancellation scope containing `'id`;
- a closure or future capturing branded state;
- a downcast or user error retaining a branded original value.

This boundary is compiler-enforced, not a teardown convention.

---

## U.3 Brand invariants and context ownership

### U.3.1 Representative private representation

```rust
use std::cell::Cell;
use std::marker::PhantomData;
use std::rc::Rc;

pub struct Context<'id> {
    inner: Rc<CtxInner>,
    brand: PhantomData<Cell<&'id ()>>, // invariant in 'id
}

pub struct RootObject<'id> {
    payload: Rc<RootData>,
    ctx: Context<'id>,
}

pub struct Composite<'id> {
    // Space<'id> already owns or derives the strong context path.
    space: Space<'id>,
    payload: Rc<CompositeData>,
}
```

The exact representation is private. These invariants are mandatory:

1. Each `Context::with` invocation creates one new `CtxInner` and one fresh brand.
2. Safe code obtains another `Context<'id>` only by cloning the context from that invocation or
   borrowing/cloning the context path of an object from the same invocation.
3. Every context-bearing object directly or transitively owns an unambiguous strong path to that
   `CtxInner`.
4. Every context-bearing object is invariant in `'id`. A type that does not inherit invariance from
   a stored component adds only a zero-sized invariant marker.
5. `ctx() -> &Context<'id>` follows a stable owned path; a composite does not gain a duplicate direct
   context field solely to support this getter or factory inference.
6. No safe API erases, substitutes, shortens, widens, fabricates, or reuses a brand for a second
   inner context.
7. A safe operation combining objects uses one shared `'id`.

Invariance prevents two distinct brands from being shortened to a common ordinary lifetime. A
covariant `Set<'ctx>` would not prove context identity and remains rejected.

### U.3.2 Owned, not stack-borrowed

A `Set<'id>` does not contain `&'id Context<'id>` and does not borrow the stack address of the local
`ctx` binding. It owns or transitively owns an O(1)-clone strong context handle. Higher-level graphs
are ordinary movable Rust values:

```rust
struct Analysis<'id> {
    // Needed even when the collections are empty.
    ctx: Context<'id>,
    domains: Vec<Set<'id, Role<Statement>>>,
    dependences: Vec<Map<'id, Role<Statement>, Role<Statement>>>,
}

fn build_analysis<'id>(
    ctx: &Context<'id>,
    input: &Input,
) -> Result<Analysis<'id>, AnalysisError> {
    let domains = load_domains(ctx, input)?;
    let dependences = compute_dependences(&domains)?;
    Ok(Analysis { ctx: ctx.clone(), domains, dependences })
}
```

`Analysis<'id>` may move, enter `Vec`/`HashMap`, and contain shared or cyclic application graphs
inside the outer scope. It is not self-referential because none of its isl values borrow its `ctx`
field.

### U.3.3 Same-brand operations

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

Nested distinct contexts cannot unify:

```rust,compile_fail
Context::with(|left_ctx| {
    let left: Set<'_> = left_ctx.parse("{ [i] }").unwrap();

    Context::with(|right_ctx| {
        let right: Set<'_> = right_ctx.parse("{ [i] }").unwrap();
        let _ = left.intersect(right);
    });
});
```

Safe same-brand operations have no public context-mismatch branch. A private debug assertion may
check that same-brand operands reach the same `CtxInner`; failure is an internal library bug.

---

## U.4 Public type propagation

### U.4.1 Generic parameter order

`'id` is first; existing tuple parameters retain their order and defaults:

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

The rule applies to every context-bearing family in core §2.1, including polynomial, printer,
stream, and low-level feature types. It does not introduce public `Pw<T>`/`Multi<T>`/`Union<T>`
generic families; the concrete irregular lattice in core §2.5 remains.

### U.4.2 Context-free types

Types remain unbranded when they do not own, borrow, return, or index context-bound data. This
includes:

- `Dyn`, `Role`, `Fixed`, `Exact`, `Pair`, `Anonymous`, and `TupleSpec`;
- dimension, tuple-side, dynamic-kind, format, YAML-style, and control-flow enums;
- context-free focused errors such as `ParseError`, `ScheduleError`, and `UnsupportedError`;
- `IdToken`, whose opaque identity may be reused in distinct contexts;
- `CancelToken`;
- context-free application artifacts and transformation descriptions.

A generic error that stores a branded original is branded indirectly. For example,
`KindDowncastError<ScheduleNode<'id, S>, ScheduleNodeKind>` cannot leave the scope.

### U.4.3 Lifetime naming

Public lifetime order is:

1. `'id` — invariant context brand;
2. `'view`, `'iter`, `'scope`, or `'cb` — ordinary local lifetime.

Representative forms:

```rust
ScheduleNodeView<'id, 'view, S>
BandNodeRef<'id, 'view, S>
PointIter<'id, 'iter, 'scope, S>
CancelScope<'id, 'scope>
AstBuildCallbacks<'id, 'cb, E>
AstPrintCallbacks<'id, 'cb, E>
```

### U.4.4 Conversions preserve brands

Every structural conversion preserves `'id`:

```rust
impl<'id, S> From<BasicSet<'id, S>> for Set<'id, S> { /* ... */ }
impl<'id, S> From<Set<'id, S>> for UnionSet<'id, S> { /* ... */ }
impl<'id, D, R> From<BasicMap<'id, D, R>> for Map<'id, D, R> { /* ... */ }
```

No conversion reparses, clones into another context, or erases a brand.

---

## U.5 Canonical context factories

### U.5.1 Final mapping rule

The leading-`isl_ctx *` rule in core §3.2 is replaced with:

> For a supported constructor, parser, printer, or subsystem root whose only contextual witness is
> a leading `isl_ctx *`, expose one canonical method on `Context<'id>` with `&self`; its result carries
> `'id`. If a required receiver, operand, `Space<'id>`, or richer witness already supplies the
> context, omit the explicit context parameter and preserve that input's brand. Context control APIs
> remain ordinary `Context<'id>` methods.

The result type and remaining arguments determine the factory name. Exact names are frozen in the
API ledgers; generators must not blindly concatenate C tokens. The exhaustive review must resolve
collisions in the larger `Context` namespace and cover low-level roots.

### U.5.2 Representative canonical spellings

| Removed public spelling | Canonical branded spelling |
|---|---|
| `Val::from_i64(&ctx, value)` | `ctx.val(value) -> Val<'id>` |
| `Val::zero(&ctx)` / `Val::one(&ctx)` | `ctx.val(0)` / `ctx.val(1)` |
| `Val::nan(&ctx)` | `ctx.val_nan()` |
| `Val::infty(&ctx)` | `ctx.val_infty()` |
| `Id::new(&ctx, name)` | `ctx.id(name) -> Id<'id>` |
| `Id::anonymous(&ctx)` | `ctx.anonymous_id()` |
| `Id::with_user(&ctx, name, user)` | removed; use `ctx.id_with_token(name, token)` and an owner registry |
| context-rooted parameter/set/map spaces | `ctx.params_space(...)`, `ctx.set_space(...)`, `ctx.map_space(...)` |
| `AstBuild::new(&ctx)` | `ctx.ast_build()` |
| context-rooted AST print options | `ctx.ast_print_options()` |
| `Printer::to_writer(&ctx, writer)` | `ctx.printer_to_writer(writer)` |
| `Printer::to_string(&ctx)` | `ctx.printer_to_string()` |
| `Map::parse(&ctx, text)` | `ctx.parse::<Map<'_>>(text)` |
| `X::parse_prefix(&ctx, text)` | `ctx.parse_prefix::<X<'_>>(text)` |

These examples establish placement and naming style, not unsupported uniformity. Only types and roots
approved by the curated ledgers receive factories.

### U.5.3 No duplicate public families

A moved context factory is canonical, not a convenience twin. The corresponding
`Type::constructor(&Context<'id>, ...)` form is absent. Crate-private helpers may use any shape that
serves the implementation.

Result-type Rustdoc must link to the canonical context factories. Users should be able to discover
`ctx.id`, `ctx.val`, or `ctx.ast_build` from `Id`, `Val`, or `AstBuild` documentation without
retaining duplicate methods.

### U.5.4 Rich-witness constructors remain associated

A witness carrying context plus stronger shape information continues to own construction:

```rust
Set::empty(set_space: SetSpace<'id, S>) -> Set<'id, S>
Set::universe(set_space: SetSpace<'id, S>) -> Set<'id, S>

AstBuild::from_context(
    parameter_set: Set<'id>,
) -> AstBuild<'id>

Map::from_domain_and_range(
    domain: Set<'id, D>,
    range: Set<'id, R>,
) -> Map<'id, D, R>
```

Moving these to `Context` would duplicate a real witness and obscure tuple/space information.

### U.5.5 Context inference from existing values

A public operation does not accept a redundant `&Context<'id>` when a required receiver or argument
already determines it:

- a method uses `self.ctx()` internally;
- a receiverless constructor uses its first semantically owning context-bearing input;
- every additional context-bearing input has the same `'id` by type;
- `IntoVal<'id>` and `IntoIdArg<'id, '_>` receive the derived context internally;
- empty-input construction retains its explicit `Context`, `Space`, or parameter-space witness;
- mathematical operands named “context,” such as gist or schedule-context sets, remain ordinary isl
  values and are unaffected by this rule.

```rust
let result = left
    .intersect(right)
    .fix(SetDim::Set, 0, 0)
    .coalesce();
```

`left` establishes `'id`; `right` must unify; `0` becomes `Val<'id>` without a caller-supplied
context.

---

## U.6 Context-aware traits and roots

### U.6.1 Parsing

`Context` methods are the sole user-facing parse spellings. `Parse<'id>` is a public sealed marker
for generic bounds; its callable implementation hooks remain private, so it does not recreate a
type-associated constructor family:

```rust
pub trait Parse<'id>: private::ParseImpl<'id> + Sized {}

mod private {
    pub trait ParseImpl<'id>: Sealed + Sized {
        fn parse_in(
            ctx: &Context<'id>,
            text: &str,
        ) -> Result<Self, ParseError>;

        fn parse_prefix_in(
            ctx: &Context<'id>,
            text: &str,
        ) -> Result<Self, ParseError>;
    }
}

impl<'id> Context<'id> {
    pub fn parse<T: Parse<'id>>(&self, text: &str) -> Result<T, ParseError>;
    pub fn parse_prefix<T: Parse<'id>>(&self, text: &str) -> Result<T, ParseError>;
}
```

`parse` requires complete input; `parse_prefix` preserves C's one-object prefix contract. Runtime
parsing remains the only v1 literal interface.

### U.6.2 Scalars

```rust
pub trait IntoVal<'id>: private::Sealed {
    #[doc(hidden)]
    fn into_val(self, ctx: &Context<'id>) -> Val<'id>;
}

impl<'id> Context<'id> {
    pub fn val(&self, value: impl IntoVal<'id>) -> Val<'id>;
    pub fn val_nan(&self) -> Val<'id>;
    pub fn val_infty(&self) -> Val<'id>;
}

impl<'id, S: TupleSpec> Set<'id, S> {
    pub fn fix(
        self,
        dim: SetDim,
        pos: usize,
        value: impl IntoVal<'id>,
    ) -> Set<'id, S>;
}
```

Approved scalar primitives construct directly in the target context. `Val<'id>` and `&Val<'id>`
are supported according to core §2.7. `Val<'other>` cannot satisfy `IntoVal<'id>`.

### U.6.3 IDs and names

```rust
pub enum IdArg<'id, 'a> {
    Id(Id<'id>),
    Name(Cow<'a, str>),
}

pub trait IntoIdArg<'id, 'a>: private::Sealed {
    #[doc(hidden)]
    fn into_id_arg(self) -> IdArg<'id, 'a>;
}

impl<'id> Context<'id> {
    pub fn id<'a>(&self, name: impl IntoName<'a>) -> Id<'id>;
    pub fn anonymous_id(&self) -> Id<'id>;
    pub fn id_with_token<'a>(
        &self,
        name: impl IntoName<'a>,
        token: IdToken,
    ) -> Id<'id>;
    pub fn anonymous_id_with_token(&self, token: IdToken) -> Id<'id>;
}
```

A string is interned in the receiver context. A supplied `Id` must have the operation's brand.
`IdToken` is `Copy + Send + Sync` and unbranded; one token may intentionally create distinct IDs
in distinct contexts. Identity remains interned allocation identity, with weak keys of `name`,
`(name, token)`, or anonymous `token` as specified in core §2.11. Application data remains in an
owner-scoped registry keyed by `IdToken`.

### U.6.4 Tuple schemas and spaces

Tuple descriptors remain context-free. Schema matching is context-polymorphic:

```rust
pub trait TupleSchema: 'static {
    type Role: 'static;

    fn matches<'id>(space: &Space<'id>, tuple: SpaceTuple) -> bool;
}
```

Context-rooted space allocation lives on `Context<'id>`. Checked `SetSpace<'id, S>` and
`MapSpace<'id, D, R>` witnesses continue to carry exact/dynamic tuple facts into `Set::empty`,
`Map::universe`, and related constructors. No context factory guesses tuple shape, parameter space,
or arity from empty input.

### U.6.5 Printing

```rust
pub struct Printer<'id, W: io::Write> {
    /* context path, W, and formatter state */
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

impl<'id> Context<'id> {
    pub fn printer_to_writer<W: io::Write>(
        &self,
        writer: W,
    ) -> Printer<'id, W>;

    pub fn printer_to_string(&self) -> Printer<'id, StringTarget>;
}

impl<'id, W: io::Write> Printer<'id, W> {
    pub fn print<T: Printable<'id> + ?Sized>(
        &mut self,
        value: &T,
    ) -> Result<&mut Self, PrintError<Infallible>>;
}
```

A printer cannot consume an object from another brand. `Display`, `Debug`, `dump`, formats, writer
ownership, callbacks, and I/O errors retain core §2.12 behavior. Object-derived
`value.write_to(writer, format)` remains because the receiver supplies context; it is not a duplicate
context-rooted factory.

The dynamic stream replacement is branded:

```rust
pub enum Value<'id> {
    Set(Set<'id>),
    Map(Map<'id>),
    UnionMap(UnionMap<'id>),
    Schedule(Schedule<'id>),
    // ...the complete approved variants
}
```

`ctx.parse::<Value<'_>>(text)` assigns every parsed variant to the receiver brand.

---

## U.7 Errors, equality, and containers

### U.7.1 Error boundary

| condition | Unified Rust surface |
|---|---|
| different context universes | compile-time brand mismatch |
| wrong tuple equation encoded by `TupleSpec` | compile-time type mismatch |
| wrong dynamic space, parameters, concrete IDs hidden by broad roles | `#[track_caller]` contract panic |
| invalid range or inapplicable operation | predicate/view/typed downcast or contract panic, as frozen in the ledger |
| parse/schedule/printing/callback failure | focused `Result` |
| persistent abort | `Context::abort` / `Context::is_aborted` |
| token cancellation | branded lexical cancellation scope returning `Cancelled` |
| internal representation inconsistency | library-bug panic |

Branding removes one panic cause; it does not add broad `try_intersect`/`try_union` twins or make
plain algebra fallible.

The unresolved exact `isl_ctx_set_max_operations` disposition in current core §2.20 remains
unresolved by this addendum. No differently counted public quota API is inferred from branding.

### U.7.2 Pure equality across brands

Pure comparison retains core §2.8 semantics and may accept two brands:

```rust
impl<'left, 'right> PartialEq<Val<'right>> for Val<'left> { /* exact numeric value */ }
impl<'left, 'right> PartialOrd<Val<'right>> for Val<'left> { /* NaN => None */ }
impl<'left, 'right> PartialEq<Id<'right>> for Id<'left> { /* false across contexts */ }
impl<'left, 'right> PartialEq<Space<'right>> for Space<'left> { /* structural equality */ }
```

Therefore:

- equal finite `Val`s may compare equal across contexts;
- `Id`s from different contexts compare unequal;
- anonymous `Space`s may compare equal across contexts, while named context-local IDs prevent it;
- set/map/aff mathematical equality remains a named same-brand computation, not `PartialEq`.

All arithmetic, set algebra, alignment, composition, and operations producing context-bearing output
require one brand.

### U.7.3 Standard containers

```rust
fn collect_domains<'id>(maps: &[Map<'id>]) -> Vec<Set<'id>> {
    maps.iter().cloned().map(Map::domain).collect()
}
```

`Vec<Set<'id>>` cannot mix element contexts. `HashMap<Id<'id>, T>` has one key context. A typed isl
dictionary whose values are context-bearing accepts `HashMap<Id<'id>, X<'id>>`, making key and value
contexts homogeneous without a runtime context scan. Operation-specific shape validation remains.

Semantic unions still require an explicit witness for possibly empty input:

```rust
let domains: UnionSet<'id, Role<Statement>> =
    UnionSet::from_sets(params, maps.into_iter().map(Map::domain));
```

The witness and all items share `'id`. There is no bare `FromIterator` that guesses context or
parameter space from a nonexistent first element.

---

## U.8 Options, cancellation, iteration, and callbacks

### U.8.1 Context state

Options remain typed `Context<'id>` methods. Every object with one brand observes the same mutable
context state. `Context::with` does not snapshot or restore options. Applications needing isolated
options, abort state, intern tables, caches, or operation accounting use a fresh context scope per
job.

`Context::abort` and `Context::is_aborted` retain the core contract.

### U.8.2 Cancellation scopes

`CancelToken` remains unbranded and `Send + Sync`; it is an external sticky signal. The lexical
scope is branded:

```rust
pub struct CancelScope<'id, 'scope> {
    /* invariant in both lifetimes; not user-constructible */
}

impl<'id> Context<'id> {
    pub fn cancel_token(&self) -> CancelToken;

    #[cfg(panic = "unwind")]
    pub fn with_cancellation<T>(
        &self,
        token: &CancelToken,
        f: impl for<'scope> FnOnce(&'scope CancelScope<'id, 'scope>) -> T,
    ) -> Result<T, Cancelled>;

    #[cfg(panic = "unwind")]
    pub fn try_with_cancellation<T, E>(
        &self,
        token: &CancelToken,
        f: impl for<'scope> FnOnce(
            &'scope CancelScope<'id, 'scope>,
        ) -> Result<T, E>,
    ) -> Result<T, ScopeError<E>>;
}
```

A lazy iterator cannot use a cancellation scope from another context and cannot escape either the
cancellation scope or the outer context scope.

### U.8.3 Iterators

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

Already-materialized iterators yield O(1)-clone handles carrying `'id`; ordinary borrow lifetimes
remain independent. Immediate traversal and `ControlFlow`/`Result` behavior remains as in core §2.9.

### U.8.4 AST callback sidecars

```rust
pub struct AstBuildCallbacks<'id, 'cb, E = Infallible> {
    /* boxed FnMut callbacks over branded AST/build values + 'cb */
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

`AstPrintCallbacks<'id, 'cb, E>` follows the same rule. Its borrowed node views add a higher-ranked
`'view`:

```rust
f: impl for<'view> FnMut(
        ForNodeRef<'id, 'view>,
        &AstPrintOptions<'id>,
    ) -> Result<Option<String>, E>
    + 'cb
```

A sidecar may capture stack state and same-context objects and may be reused within one context
scope. Even with `'cb = 'static`, it cannot cross fresh brands. A context-polymorphic factory may
construct one sidecar per context; no parallel unbranded sidecar type is added.

Callbacks remain explicit at the computation call. Fallible callback results, panic behavior, and
`&mut` non-reentrancy are unchanged.

---

## U.9 Dynamic views and subsystem pipelines

### U.9.1 Dynamic kinds

Owned refinements carry `'id`; borrowed views carry `'id` plus `'view`:

```rust
pub enum ScheduleNodeView<'id, 'view, S = Dyn> {
    Band(BandNodeRef<'id, 'view, S>),
    Context(ContextNodeRef<'id, 'view, S>),
    // ...all approved kinds
}

pub enum ScheduleNodeOwned<'id, S = Dyn> {
    Band(BandNode<'id, S>),
    Context(ContextNode<'id, S>),
    // ...all approved kinds
}

impl<'id, S> ScheduleNode<'id, S> {
    pub fn view(&self) -> ScheduleNodeView<'id, '_, S>;
    pub fn into_kind(self) -> ScheduleNodeOwned<'id, S>;
}
```

The same applies to AST nodes/expressions. Borrowed inspection, consuming transformation, and
non-lossy failed downcasts retain core §2.13 behavior.

### U.9.2 Subsystems

Flow, schedule, schedule-node, AST, polynomial, printer, stream, and low-level pipelines are
homogeneous in one brand:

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

Context-only subsystem roots live on `Context<'id>`; operand-rooted builders remain on their result
or input types. Tuple equations catch domain/range mistakes independently of branding.

---

## U.10 Application architecture and concurrency

### U.10.1 Modular compilation session

One generative scope does not mean one function body:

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

Most local uses infer `'id`; higher-level structs and helper signatures expose it deliberately.

### U.10.2 Program/module owner

```rust
struct Program<'id> {
    ctx: Context<'id>,
    computations: Vec<Computation<'id>>,
    buffers: Vec<Buffer>,
    dependences: Option<UnionMap<'id>>,
    schedule: Option<Schedule<'id>>,
    ast: Option<AstNode<'id>>,
}
```

Application IDs separate programs/functions inside a shared context. A shared brand permits isl
operations because the values truly inhabit one context; it does not prove program ownership.

### U.10.3 Per-job and long-lived patterns

Independent jobs may use fresh scopes sequentially:

```rust
let artifacts: Result<Vec<_>, CompileError> = inputs
    .iter()
    .map(|input| Context::with(|ctx| compile_one(&ctx, input)))
    .collect();
```

A scope may also encompass an entire synchronous worker or event loop:

```rust
Context::with(|ctx| {
    let mut workspace = Workspace::new(&ctx);
    run_event_loop(&mut workspace)
})
```

A dynamic number of models may live in `Workspace<'id>` because they share one context. Use
application IDs for their semantic separation.

### U.10.4 Multiple contexts

Statically simultaneous contexts are nested:

```rust
Context::with(|left| {
    Context::with(|right| {
        let a = left.val(4);
        let b = right.val(4);

        assert!(a == b);       // approved pure cross-brand comparison
        // let _ = a + b;      // compile error
    })
})
```

An ordinary homogeneous collection cannot expose direct isl access to elements each hiding a
different fresh brand. Use one of:

1. one shared context plus application IDs;
2. sequential fresh-context transactions returning context-free results;
3. a statically known nesting of contexts;
4. actors/workers owning long-running context scopes and exchanging context-free messages.

A future callback-only brand-erasing owner would be a separate integration layer, not a core handle
or compatibility alias.

### U.10.5 Threads and async

All context-bearing values remain `!Send + !Sync`. Create a fresh context inside each worker:

```rust
std::thread::spawn(move || {
    Context::with(|ctx| compile_one(&ctx, &input))
})
```

Only context-free input/output crosses the thread boundary. `CancelToken` may cross to request
cancellation.

A future capturing branded state cannot enter an unscoped `'static` task. It may be fully driven by
a local/scoped executor inside `Context::with`:

```rust
Context::with(|ctx| {
    local_executor.run_until(async move {
        let mut workspace = Workspace::new(&ctx);
        serve(&mut workspace).await
    })
})
```

### U.10.6 Dynamic passes/plugins

Static pass pipelines are ordinary generic functions. A dynamic pass collection inside one context
may parameterize its trait:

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

Cross-context plugin registries store context-free factories or descriptions and instantiate
branded passes inside each scope.

### U.10.7 Cross-context transport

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

There is no `rebrand`, `clone_into`, hidden pointer transfer, or automatic conversion.

---

## U.11 Performance and implementation contract

1. **One context allocation.** `Context::with` performs exactly the allocation and initialization
   required for one context, then invokes a monomorphized closure. It adds no second context
   allocation, TLS lookup, ambient-stack guard, boxing, or dynamic dispatch.
2. **Zero-sized brand.** Invariant markers occupy no storage. Lifetimes are erased and do not create
   one machine-code copy per context invocation.
3. **No redundant factory ownership.** A context factory retains exactly the strong ownership needed
   by its result. Receiver syntax does not add another persistent handle.
4. **No duplicate composite context field.** A composite deriving context through a stable owned
   component does not gain a direct field solely for `ctx()` or factories.
5. **O(1) clone and COW remain.** Opaque handle clone is a refcount increment; consuming chains retain
   unique-owner in-place mutation.
6. **Interior memoization remains lock-free.** Branding adds no `Sync` promise or locks.
7. **No release-mode mixed-context branch.** Safe same-brand algebra requires no context pointer
   comparison. Private debug assertions may defend the representation invariant.
8. **No hidden serialization.** A brand mismatch is never repaired by printing/reparsing.
9. **No brand-driven dynamic dispatch.** Existing concrete family, iterator, and callback sidecar
   decisions remain.
10. **No implicit simplification.** Normalization, coalescing, and sorting costs remain explicit as in
    core §2.17.
11. **Deterministic scope reclamation.** Safe branded values cannot escape. `mem::forget` may leak as
    anywhere in Rust but cannot make the forgotten value usable after the brand disappears.
12. **Opaque representation.** The illustrative layouts are not ABI commitments.

Implementations may bind a derived `ctx()` once internally to avoid repeated pointer traversal.
Direct-context caching beyond the required ownership path is a measured private optimization, never
an API promise.

---

## U.12 Mechanical migration and implementation order

### U.12.1 Final signature-mapping rules

Apply these before core §3.2:

1. Add leading invariant `'id` to every context-bearing public type and preserve it through returns.
2. A leading C `isl_ctx *` with no context-bearing input becomes `&self` on a canonical
   `Context<'id>` factory returning `T<'id>`.
3. If a receiver, operand, `Space<'id>`, or richer witness supplies context, omit the C context
   parameter and preserve that input's brand.
4. Every additional context-bearing operand uses the same `'id`.
5. Context control APIs remain methods on `Context<'id>`.
6. `IntoVal`, `IntoIdArg`, `Parse`, and `Printable` are branded; their implementation hooks do not
   create duplicate user-facing constructor families.
7. Iterators and views add local lifetimes after `'id`; sidecars and cancellation scopes add `'id`
   before their local lifetime.
8. Structural conversions preserve `'id`; no safe brand erasure or transfer exists.
9. Cross-brand `PartialEq`/`PartialOrd` exists only for the pure cases in §U.7.2.
10. Standard typed isl containers are homogeneous in `'id`; remove redundant context validation but
    retain shape checks.
11. Empty construction retains every explicit context/space/parameter witness required to define an
    empty result.
12. Remove public `Type::constructor(&Context<'id>, ...)` twins for moved factories.
13. Never add an unbranded alias, borrowed-`with` twin, runtime-checked algebra twin, or feature-gated
    compatibility surface.

Then apply the core ownership, dimension, fallibility, tuple-equation, callback, and deprecation
rules unchanged.

### U.12.2 Concept delta

| Core/unified predecessor | Final surface |
|---|---|
| `Context::new() -> Context` | `Context::with(for<'id> FnOnce(Context<'id>) -> R) -> R` |
| borrowed `ctx.with(FnOnce(&Context) -> R)` | absent |
| `Context` | `Context<'id>` |
| `Set<S>` | `Set<'id, S>` and analogously for all context-bearing types |
| runtime mixed-context panic | compile-time invariant-brand mismatch |
| `Type::root(&ctx, ...)` | `ctx.root(...) -> Type<'id>` |
| receiver/operand plus redundant `&ctx` | receiver/operand only; context derived internally |
| `HashMap<Id, X>` checked when consumed by isl | `HashMap<Id<'id>, X<'id>>` at typed isl boundaries |
| `CancelScope<'scope>` | `CancelScope<'id, 'scope>` |
| `AstBuildCallbacks<'cb, E>` | `AstBuildCallbacks<'id, 'cb, E>` |
| `ScheduleNodeView<'view>` | `ScheduleNodeView<'id, 'view, S>` |
| `Printer<W>` / `Printable` | `Printer<'id, W>` / `Printable<'id>` |
| `stream::Value` | `stream::Value<'id>` |
| textual context transport | unchanged and explicit |

### U.12.3 Ledger closure

The Gate A ledgers must receive brand and factory changes in one pass. For each affected row:

```text
unbranded Type::constructor(&Context, ...)
    ↓ final coordinated mapping
Context<'id>::factory(...) -> Type<'id>
```

Do not freeze or implement the intermediate branded associated spelling
`Type<'id>::constructor(&Context<'id>, ...)` when the final factory belongs on `Context<'id>`.

The update must preserve each row's:

- ownership and consuming/borrowing receiver;
- focused fallibility;
- tuple equation;
- feature gate and module disposition;
- low-level/high-level classification;
- exclusion or replacement rationale.

Rustdoc on moved result types links to their context factories.

### U.12.4 Implementation sequence

The architecture is one public feature but may be implemented in ordered work packets:

1. **Foundation:** generative context, invariant marker, direct/transitive context ownership, and
   no-escape compile checks.
2. **Type propagation:** add `'id` through foundational handles, tuple families, traits, views,
   iterators, and containers.
3. **Canonical roots:** implement final `Context<'id>` factories directly; use crate-private helpers
   rather than temporary public associated constructors.
4. **Existing-value operations:** propagate receiver-derived context and remove redundant context
   arguments/checks.
5. **Subsystems:** finish printer, stream, callbacks, cancellation, flow, schedule, AST, polynomial,
   and low-level branded surfaces.
6. **Closure:** regenerate ledgers/docs once, add compile-pass/fail coverage, and run semantic and
   differential validation.

Every completed public checkpoint targets the final unified surface. No separately supported
“branding feature” and “factory feature” exist.

---

## U.13 Worked end-to-end pipeline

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

        let zero = ctx.val(0);
        let statement_id = ctx.id("statement");
        prepare_metadata(&statement_id, zero);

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

        let mut printer = ctx.printer_to_string().format(Format::C);
        printer.print(&tree)?;
        printer.finish()
    })
}
```

The context is explicit at the computation root. Parsing, scalar/ID creation, and printer creation
are context factories. Builders with richer operands derive the same brand. Algebra remains a
consuming chain. Tuple roles remain independent static checks. Only a context-free `String` leaves
the scope.

---

## U.14 Validation and acceptance criteria

### U.14.1 Compile-pass coverage

1. A complete parse → flow → schedule → AST → print pipeline runs under one `Context::with`.
2. Higher-level movable structs directly or transitively own context and same-brand graphs without
   pinning or self-reference workarounds.
3. Same-brand objects work in standard containers, iterators, sidecars, printers, and
   `stream::Value<'id>`.
4. Canonical `ctx.val`, `ctx.id`, `ctx.parse`, space/AST roots, and `ctx.printer_*` return the receiver
   brand.
5. Rich-witness constructors preserve brand and tuple facts without redundant context arguments.
6. Two nested contexts coexist and support approved pure cross-brand comparison and textual transfer.
7. Long-lived synchronous workspaces and scoped local async executors retain one context scope.

### U.14.2 Compile-fail coverage

Safe Rust must reject:

1. returning a context, handle, iterator, view, sidecar, future, closure, or branded error from
   `Context::with`;
2. combining values from nested distinct contexts;
3. passing `Id<'other>` through `IntoIdArg<'id, '_>`;
4. passing `Val<'other>` through `IntoVal<'id>`;
5. using `CancelScope<'other, '_>` with an `'id` object;
6. using an AST sidecar with a build/schedule from another context;
7. collecting independently branded values into one homogeneous collection;
8. constructing/coercing `Context<'static>` or shortening invariant brands to a common lifetime;
9. calling removed `Context::new`, borrowed `ctx.with`, or moved
   `Type::constructor(&Context<'id>, ...)` public forms.

### U.14.3 Runtime and performance coverage

1. Core textual differential tests and CLI compatibility remain unchanged.
2. Brands and factory placement do not alter mathematical output.
3. O(1) clone, unique-owner mutation, memoization, and no-implicit-simplification guarantees hold.
4. Context factories add no allocation/handle beyond their result's required ownership.
5. Composite context derivation adds no duplicate direct handle.
6. Release same-brand algebra performs no mixed-context pointer check; debug builds validate the
   private same-brand/same-inner invariant at representative boundaries.
7. Options, abort, cancellation, interning, and teardown retain approved core behavior.

### U.14.4 Surface closure

1. Every supported context-only root has exactly one canonical `Context<'id>` factory ledger row.
2. No public operation accepts redundant `&Context<'id>` when a required input supplies it.
3. No moved factory has a public associated twin.
4. Empty construction retains every required context/space/parameter witness.
5. Every context-bearing signature carries and preserves `'id` according to this document.
6. Result-type Rustdoc links to moved factories.
7. The two superseded proposal files point to this document and are not used as implementation
   authorities.

---

## U.15 Final decisions

1. The public API has one context architecture, not separately shippable branded and factory
   features.
2. `Context::with` is the sole safe context constructor and creates a fresh invariant brand.
3. Context-only roots are canonical `Context<'id>` factories; richer-witness and operand-rooted
   constructors remain with their witnesses/types.
4. Moved factories have no duplicate public type-associated spelling.
5. Context-bearing values are owned/movable inside the scope but cannot leave it.
6. Context ownership may be direct or transitively derived; invariance and a stable `ctx()` path are
   mandatory, duplicate refcounted fields are not.
7. Same-context algebra is compile-time; dynamic shape/applicability remains runtime.
8. Pure cross-context `Val`/`Id`/`Space` comparison preserves core semantics.
9. Tuple typing remains orthogonal to branding.
10. Iterators, views, callbacks, cancellation scopes, printers, streams, and subsystems propagate
    `'id` plus their local lifetimes.
11. Handles remain `!Send + !Sync`; `CancelToken` remains unbranded and `Send + Sync`.
12. Text is the only general cross-context transport; no rebrand or erased core fallback exists.
13. Dynamically many independent sessions use shared-context, sequential, nested, or actor patterns.
14. Ledgers freeze only the final combined signatures; implementation may be phased internally but
    exposes no intermediate public API.
15. Every unrelated decision in `rust-port-api-design.md` remains authoritative.

---

*End of unified addendum.*
