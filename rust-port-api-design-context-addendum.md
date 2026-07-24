# isl → Rust API design addendum: context-bound construction

**Status:** Superseded design-history record.

**Superseded by:** [`rust-port-api-design-context-brand-addendum.md`](./rust-port-api-design-context-brand-addendum.md).
This file is non-normative and retained only as rationale for the receiver-oriented factory portion
of the unified design. The historical proposal begins below.

## 1. Decision

The public Rust API should make a context explicit once at the root of a logical isl computation,
then derive it from receivers and operands for the rest of that computation.

The resulting rules are:

1. A constructor with no context-bearing input is exposed canonically as a `Context` method.
2. A constructor or operation with a context-bearing receiver or argument derives the context from
   that value and has no separate `&Context` parameter.
3. `Context::with` provides an optional lexical form for grouping work under one borrowed context.
4. There is no global, thread-local, task-local, or otherwise ambient current context.
5. Objects retain the existing owned/derived `Context` handle and may freely outlive a `with`
   closure.

This is a receiver-oriented factory API, not dynamic context injection. Code inside `with` still
names the borrowed context capability, so dependencies remain visible and multiple contexts remain
usable on one thread.

## 2. Why this fits isl

The core design already establishes the relevant semantics:

- Every object belongs to one context universe, and context-consuming algebra/composition
  operations reject operands from different universes (§§1.2, 2.3, and 2.8).
- Parsing is the dominant root-construction path (§1.6), and `Context::parse` is already the primary
  spelling (§§2.3 and 2.12).
- Existing-object operations already infer context in important cases. For example, `IntoVal` uses
  the receiving set's context (§2.7), name arguments are interned in the receiver's context
  (§§2.6 and 2.11), and binary operations validate their operands rather than asking for a third
  context argument (§§2.2 and 2.8).
- Empty collections and other context-free roots still need an explicit context or richer space
  witness (§§2.5 and 2.9).
- Multiple contexts on one thread remain valid, while values cannot cross between them (§2.16).

A connected isl computation therefore has one natural context. Repeating `&ctx` at every root
constructor adds syntax but no information. Conversely, hiding the choice in ambient state would
erase real context identity, option, cancellation, and lifecycle boundaries. A borrowed receiver
makes the common case concise without weakening those boundaries.

## 3. Canonical context factories

### 3.1 Mapping rule

The first mechanical mapping rule in §3.2 currently says that a leading `isl_ctx *` becomes an
`&Context` parameter on an associated function. This addendum replaces that part of the rule:

> For a context-rooted constructor, parser, or printer, a leading `isl_ctx *` becomes the `&self`
> receiver of a `Context` factory when no other argument already supplies the context. Context
> control APIs remain ordinary `Context` methods. If an object argument already supplies the
> context, omit the context parameter and derive it from that value.

The factory's result type and remaining arguments determine its name. The names remain explicit in
the API ledger; generators must not blindly concatenate C tokens. Prefer short, type-bearing names
that remain unambiguous in the larger `Context` namespace.

Representative canonical spellings are:

| Core-design spelling | Addendum spelling | Core-design reference |
|---|---|---|
| `Val::from_i64(&ctx, value)` | `ctx.val(value)` | §2.7 |
| `Val::zero(&ctx)` / `Val::one(&ctx)` | `ctx.val(0)` / `ctx.val(1)` | §2.7 |
| `Val::nan(&ctx)` | `ctx.val_nan()` | §2.7 |
| `Val::infty(&ctx)` | `ctx.val_infty()` | §2.7 |
| `Id::new(&ctx, name)` | `ctx.id(name)` | §2.11 |
| `Id::anonymous(&ctx)` | `ctx.anonymous_id()` | §2.11 |
| `Id::with_user(&ctx, name, user)` | `ctx.id_with_user(name, user)` | §2.11 |
| context-rooted parameter/set/map spaces | `ctx.params_space(...)`, `ctx.set_space(...)`, `ctx.map_space(...)` | §§1.6 and 2.15 |
| `AstBuild::new(&ctx)` | `ctx.ast_build()` | §2.10 |
| context-rooted AST print options | `ctx.ast_print_options()` | §§2.10 and 2.12 |
| `Printer::to_writer(&ctx, writer)` | `ctx.printer_to_writer(writer)` | §2.12 |
| `Printer::to_string(&ctx)` | `ctx.printer_to_string()` | §2.12 |
| `Map::parse(&ctx, text)` | `ctx.parse::<Map>(text)` | §2.12 |
| `X::parse_prefix(&ctx, text)` | `ctx.parse_prefix::<X>(text)` with the same prefix-parse contract | §§2.18 and 3.1 |

The exhaustive ledger update must apply this rule to every context-rooted constructor, including
low-level types, while resolving name collisions explicitly. This addendum does not infer an API
from the examples above or add uniform constructors that isl's object lattice does not support.

### 3.2 No duplicate public constructor families

The Context-receiver spelling is canonical, not a convenience twin. The corresponding public
`Type::constructor(&ctx, ...)` form is removed rather than retained as an alias. Crate-private
helpers may keep whatever shape best serves implementation.

This extends §2.2's “uniform rule, no exceptions” principle: users should not have to learn two
public spellings for each context-rooted constructor. Type documentation should link to its
`Context` factories so discoverability does not depend on knowing the result type's old associated
function.

Constructors with a richer witness remain on the result or witness type. They do not move to
`Context` merely because that witness contains a context. Examples include:

```rust
Set::empty(set_space)
Set::universe(set_space)
AstBuild::from_context(parameter_set)
Map::from_domain_and_range(domain, range)
```

Those signatures already prevent an ambiguous context choice and often allow an existing handle to
be moved into the result.

## 4. Context inference from values

A public operation must not accept a redundant `&Context` when any required receiver or argument
already determines it.

The rules are:

- A method uses `self.ctx()`.
- A receiverless constructor uses its first semantically owning context-bearing input; it validates
  all other context-bearing inputs against it.
- A binary operation derives the target context from its receiver and retains the existing
  constant-time mixed-context check from §2.3.
- Context-aware conversions such as `IntoVal` and `IntoIdArg` receive the derived context
  internally; callers do not pass it again.
- Empty-input collection construction still requires a `Context`, `Space`, or parameter-space
  witness. The scope does not invent shape or parameter information.
- Operations whose domain term is also named “context,” such as gist or schedule-context sets, keep
  that mathematical operand. It is not an `isl_ctx` and is not affected by this proposal.

For example:

```rust
let result = left
    .intersect(right)       // context from `left`; `right` is checked
    .fix(SetDim::Set, 0, 0) // `0` becomes a Val in the set's context
    .coalesce();
```

This rule is mostly an explicit generalization of the core design's existing receiver behavior,
not a new representation model.

## 5. Lexical `Context::with`

`Context::with` is optional zero-cost lexical sugar:

```rust
impl Context {
    pub fn with<R>(&self, f: impl FnOnce(&Context) -> R) -> R {
        f(self)
    }
}
```

Typical use:

```rust
let ctx = Context::new();

let result = ctx.with(|isl| -> Result<Set, ParseError> {
    let left: Set = isl.parse("{ A[i] : 0 <= i < 10 }")?;
    let right: Set = isl.parse("{ A[i] : i >= 5 }")?;
    let zero = isl.val(0);

    Ok(left.intersect(right).fix(SetDim::Set, 0, zero))
})?;
```

The closure parameter is `&Context`, not an owned clone and not a new public scope type. Factory
methods live on `Context` itself, so one-off and lexical use share one surface:

```rust
let value = ctx.val(42);
let value = ctx.with(|isl| isl.val(42));
```

`with` has deliberately transparent semantics:

- It may return any type, including `Result`, an isl object, or a user structure containing isl
  objects.
- Objects created inside it may escape because they retain the same strong context ownership
  specified by §2.3.
- It may be nested, including with a different context. Mixing resulting objects is still rejected
  by normal operation checks.
- It does not install a current context, mutate a context stack, scope options, catch panics, or
  restore state.
- It is distinct from `with_cancellation` in §2.4. Cancellation scopes retain their existing
  lifetime and unwind semantics.
- It performs no boxing or dynamic dispatch; `FnOnce` is monomorphized under §2.17's existing
  performance rule.

Unqualified calls such as `Val::zero()` do not become valid inside the closure. Supporting those
would require ambient state or macro rewriting and is outside this design.

## 6. Storage and performance contract

This proposal requires no additional persistent handles.

The core design already requires every object to own or unambiguously derive a strong `Context`
handle (§§2.2 and 2.3). Context inference reuses that path:

```text
root object ──> stored Context
composite object ──> Space / LocalSpace / component ──> Context
```

Implementations must follow these rules:

1. `Context::with` borrows `self`; entering the closure performs no `Context::clone`, allocation,
   TLS lookup, guard push, or heap dispatch.
2. A Context factory retains exactly the context ownership the corresponding original constructor
   retained. The receiver syntax does not add another handle.
3. A transforming operation should move or reuse an input's context-bearing component whenever its
   consuming signature permits, preserving the unique-owner COW path from §§2.2 and 2.17.
4. Composite types that already derive context through a stable component must not gain a duplicate
   direct `Context` field solely to support this API.
5. Implementations may bind `let ctx = self.ctx();` once inside an operation when repeated access
   would otherwise repeat pointer traversal.
6. Same-context validation remains mandatory. A lexical `with` call does not prove that every value
   used inside came from that context.
7. Factory and `with` forwarding should remain eligible for ordinary cross-crate inlining; no
   `dyn Fn`, boxed factory, virtual constructor table, or `#[inline(always)]` policy is required.

Deriving context from a composite may require a small number of pointer loads compared with having
an explicit `&Context` already in a register. That does not justify a larger object layout or extra
refcount traffic. Any direct-context cache is a representation optimization requiring workload
measurements, not an API requirement.

This extends §2.17 with one guarantee:

> Context-bound factory and lexical APIs add no allocation, dynamic dispatch, ambient lookup, or
> persistent context handle beyond the ownership already required by the constructed values.

## 7. Multiple contexts, options, and concurrency

The rejection of a global/thread-local implicit context in §2.3 remains fully in force. In that
section, “implicit ctx” should be read as **ambient dynamically selected context**, not a borrowed
receiver named at the call site.

Multiple contexts on one thread remain valid (§2.16):

```rust
let a = Context::new();
let b = Context::new();

let left: Set = a.with(|isl| isl.parse(LEFT))?;
let right: Set = b.with(|isl| isl.parse(RIGHT))?;

// `left.intersect(right)` remains a mixed-context contract panic.
```

Options remain visible `Context` methods. `with` neither snapshots nor restores them. The
single-thread restriction and `!Send + !Sync` decision are unchanged. Cross-thread transport remains
textual, and `CancelToken` remains the only `Send + Sync` context-related handle.

## 8. Changes to the core design

The following table is the normative conflict map. Unlisted core-design decisions remain unchanged.

| Core section | Addendum effect |
|---|---|
| Gate A executable surface freeze | Authorizes ledger changes for the factory receiver moves and the new `Context::with`; no unrelated surface expansion. |
| §2.2 Handles | `ctx()` remains a borrow. The no-convenience-twins rule now also prevents duplicate `Context` and type-associated constructor spellings. |
| §2.3 `Context` | Adds canonical root factories and `with`. Clarifies that rejected implicit context means ambient global/TLS state; the rejection itself remains. |
| §2.4 Error model | Unchanged. `with` transparently returns `Result` and has none of `with_cancellation`'s recovery semantics. |
| §2.7 Scalars | Replaces public `Val::*(&Context, ...)` roots with `Context` factories; receiver-derived `IntoVal` behavior is unchanged. |
| §2.10 Computation-scoped callbacks | Replaces `AstBuild::new(&Context)` and equivalent context-only roots with `Context` factories. Callback sidecars are unchanged. |
| §2.11 IDs | Replaces explicit-context `Id` roots with `ctx.id*` factories. Receiver-based `IntoIdArg` resolution is unchanged. |
| §2.12 Parsing and printing | Makes `ctx.parse` the sole strict-parse spelling, moves prefix parsing and context-rooted printers to `Context`, and removes equivalent public associated twins. Formatting contracts are unchanged. |
| §2.15 Tuple specifications | Unchanged. Context factories do not infer tuple specifications, arity, or empty collection shape. Rich `SetSpace`/`MapSpace` witnesses remain. |
| §2.16 Concurrency | Unchanged. `with` is lexical borrowing, not thread-local state or cross-thread permission. |
| §2.17 Performance | Adds the no-allocation/no-extra-handle guarantee in §6 above. |
| §2.18 Naming | The “static constructors keep their names” rule gains an exception for context-only roots, whose canonical names live on `Context` and are frozen explicitly in the ledger. |
| §2.20 Resolved decisions | Adds context factories plus lexical `with` as a resolved API direction if this proposal is accepted. Literal-macro deferral remains unchanged. |
| §3.1 Cheat-sheet | `X::parse_prefix(&ctx, s)` becomes `ctx.parse_prefix::<X>(s)`; explicit-context root constructors likewise become `ctx.*` factories. `x.ctx()` remains unchanged. |
| §3.2 Mapping rules | Replaces the leading-`isl_ctx *` associated-function rule with §3.1 of this addendum. |
| §3.3 Migration examples | ID and explicit-printer examples use `ctx.id*` and `ctx.printer_*`; operations on existing values remain unchanged. |

## 9. Acceptance criteria

The proposal is complete when the API specification satisfies all of the following:

1. Every supported constructor, parser, or printer whose only contextual witness is a leading
   `isl_ctx *` has one canonical `Context` factory name in the exhaustive ledger.
2. No public operation accepts `&Context` when a required receiver or argument already supplies it.
3. No moved constructor remains publicly duplicated as `Type::constructor(&Context, ...)`.
4. `Context::with` accepts a monomorphized `FnOnce(&Context) -> R`, adds no scope type, and permits
   owned results to escape.
5. Context factories preserve each original constructor's ownership, fallibility, tuple equation,
   feature gate, and low-level/high-level module disposition.
6. Empty-input and empty-shape construction retains every required `Context`, `Space`, or parameter
   witness.
7. Mixed-context validation, options, cancellation, callback, and concurrency semantics remain as
   specified in the core design.
8. The implementation adds no persistent context field solely for factory or `with` support.
9. Rustdoc for each affected result type points to its canonical `Context` factories.
10. Core examples and migration tables are updated to the canonical spelling when the addendum is
    incorporated.

## 10. Non-goals

This proposal does not introduce:

- an ambient current context;
- TLS or task-local state;
- macros that rewrite unqualified constructors;
- lifetime-branded core objects;
- a context arena that prevents objects from escaping a closure;
- changes to mixed-context panic policy;
- automatic context conversion or object migration;
- inferred tuple/parameter shape for empty inputs;
- duplicate convenience aliases for the moved constructors; or
- any change to cancellation scopes, context options, or the single-thread-per-context model.
