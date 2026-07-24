# ISL Rust v3: context-brand data-model migration completion criteria

**Status:** Implemented and verified on 2026-07-24. This remains the normative completion contract;
§20.1 records the final implementation evidence.

**Architecture authorities:**

- [`data-model-design.md`](./data-model-design.md)
- [`data-model-design-context-brand-addendum.md`](./data-model-design-context-brand-addendum.md)
- [`../rust-port-api-design-context-brand-addendum.md`](../rust-port-api-design-context-brand-addendum.md)

**Existing milestone contract:**
[`data-model-acceptance-criteria.md`](./data-model-acceptance-criteria.md), except where this document
explicitly replaces its unbranded-context criteria.

**Purpose:** Define the conditions under which the team may truthfully say “the context-brand
addendum has been applied to the ported Rust data model.” This is a completion boundary, not an
implementation sequence. It is deliberately exhaustive because an unbranded alias, one omitted
wrapper, one surviving runtime context check, or one constructor that bypasses the generative
boundary would make the migration partial.

---

## 1. Normative language and completion rule

The terms **MUST**, **MUST NOT**, **SHOULD**, and **MAY** have their RFC 2119 meanings.

Every unchecked criterion in this document is mandatory unless marked feature-conditional or
explicitly out of scope. The migration is complete only when all of the following are true together:

1. every currently implemented context-bearing public type and every context-bearing private edge
   carries one invariant generative brand;
2. safe code can create a context only through the higher-ranked generative boundary;
3. every persistent value owns or reaches its context without borrowing a stack-local context and
   without retaining a convenience-only duplicate context field;
4. all same-context composition is enforced by one shared brand rather than release-mode pointer
   checks;
5. all context-only roots use their canonical `Context<'id>` factories, with no old constructor,
   alias, or redundant `&Context<'id>` spelling left behind;
6. cross-brand comparison, ID interning, cancellation, COW, tuple typing, empty witnesses, and all
   pre-migration semantic behavior retain their specified contracts;
7. compile-pass, compile-fail, runtime, lifecycle, feature, quality, and public-surface evidence pass
   in one clean checkout;
8. no mandatory item is represented by a stub, ignored test, source-text-only assertion, proposed
   follow-up, compatibility shim, or undocumented exception.

A crate that builds after adding `'id` to some headline types is not complete. A migration that
retains `Context::new`, hides unbranded handles behind aliases, or continues to test mixed-context
panics is not complete. “Most families,” “foundation,” and “remaining mechanical propagation” are
partial-migration statements.

---

## 2. Authority and conflict resolution

### 2.1 Governing precedence

- [x] **CB-AUTH-001 — Branded architecture.** The API context-brand addendum governs context
  creation, brand identity, non-escape, constructor placement, same-context composition, callbacks,
  cancellation branding, and dynamic-session limitations.
- [x] **CB-AUTH-002 — Data-model mapping.** The data-model context-brand addendum governs how those
  decisions map to persistent representation, direct/transitive context ownership, tuple-parameter
  ordering, caches, empty witnesses, and the migrated module set.
- [x] **CB-AUTH-003 — Retained model semantics.** The base data-model architecture and acceptance
  contract remain authoritative for COW, space metadata, coefficients, local divisions, sentinels,
  expression-family irregularity, unions, schedules, ASTs, and subsystem state where branding does
  not amend them.
- [x] **CB-AUTH-004 — No convenience resolution.** A conflict is resolved by these authorities and
  this explicit delta, never by keeping the easiest current signature or representation.
- [x] **CB-AUTH-005 — Current code is inventory, not authority.** Existing `rust-v3/src` names,
  context fields, pointer checks, tests, and constructors identify migration work; their existence
  does not grandfather them into the final API.

### 2.2 Explicit replacements in the existing acceptance contract

The following existing criteria cannot remain unchanged. Completion evidence MUST use these
replacements:

| Existing criterion | Branded replacement |
|---|---|
| `CTX-001` cheap unbranded context | `Context<'id>` remains an O(1)-clone `Rc` handle, but only a generative closure may create it. |
| `CTX-002` object ownership | Retained with invariant `'id` and the direct-or-transitive ownership/no-duplicate-field rule. |
| `CTX-003` runtime identity check | Replaced by compile-time same-brand signatures for safe algebra; pointer identity is private-boundary/debug evidence only. |
| `CTX-004` runtime mixed-context rejection | Replaced by compile-fail mixed-brand evidence. No mutation or runtime panic path is reached. |
| `CTX-005` prohibition on branding | Reversed in full: every context-bearing type carries invariant `'id`. |
| `CTX-007`–`CTX-012` public budget assumptions | Cancellation remains required; quota/budget APIs are not retained merely because the initial model implemented them. See §13. |
| `CTX-014` `CancelScope<'scope>` | Becomes `CancelScope<'id, 'scope>` and is bounded by both context and operation scope. |
| `ID-002` type-associated interning | The behavior remains, but the public root is `ctx.id(...)`. |
| `ID-004` fresh payload ID per call | Replaced by `IdUser<T>` token identity: reuse of one token and the same factory arguments interns; distinct tokens remain distinct. |
| `ID-009` runtime foreign-ID rejection | `IdArg<'id, ...>`/`IntoIdArg<'id, ...>` make an existing foreign ID unrepresentable in the safe call. |
| `VER-008` invalid-context strong failure | Mixed context becomes compile-fail; runtime strong-failure evidence remains for space, shape, range, and other dynamic contracts. |
| `VER-010` runtime context matrix | Replaced by generativity, mixed-brand compile-fail, cross-brand comparison, ownership, and teardown matrices. |
| `FIX-003` two independently returned contexts | Rewritten with nested generative scopes so two brands are simultaneously live where cross-brand observation is tested. |
| `FIX-018` budget/cancellation fixture | Cancellation remains mandatory; the quota portion is gated on an explicit final API decision rather than the old implementation. |

- [x] **CB-AUTH-006 — Stale tests removed.** No test or Rustdoc still asserts the superseded
  unbranded criteria, especially `Context::new`, mixed-context panic behavior, payload-freshness per
  call, or the absence of a context brand.
- [x] **CB-AUTH-007 — Retained criteria still pass.** Replacing the rows above does not waive any
  unrelated item in `data-model-acceptance-criteria.md`.

---

## 3. Exact migration boundary

### 3.1 In scope

This migration covers:

- every context-bearing public type currently re-exported by `rust-v3/src/lib.rs`;
- every public borrowed view, owned refinement, iterator, builder, result, conversion trait, and
  error wrapper that directly or transitively retains one of those types;
- every private representation, cache, union entry, schedule-tree edge, AST edge, helper signature,
  macro expansion, and constructor participating in those public types;
- every unit, integration, property, differential, compile-pass, compile-fail, doctest, and example
  using the migrated model;
- the optional polynomial family with `polynomial` enabled;
- crate-root exports and public documentation needed to expose only the final branded surface.

The inventory in §6 is the minimum known surface. Any additional context-bearing declaration found
while implementing the migration is automatically in scope and MUST be added to the evidence
inventory before completion.

### 3.2 Work not activated by this migration

Applying branding to the implemented persistent model MUST NOT be used to pull unrelated deferred
features into the milestone:

- polyhedral algorithms, solvers, scheduling, flow computation, AST generation, derived-set
  computation, and lazy computational scans remain excluded;
- the partitioned parser/default-display/text-interchange milestone remains separate;
- full `Printer`, stream, dynamic textual `Value`, and callback sidecars remain excluded when no
  implementation currently exists;
- no C product dependency or prior-Rust-port dependency is introduced.

The parse/print, printer, stream, and callback rules in the addendum are forward compatibility
constraints. If one of those surfaces exists when this migration closes, it MUST be branded and
canonical. Their absence does not authorize a stub and does not block this persistent-model
migration. Actual text feature completion remains governed by
`parse-print-acceptance-criteria.md`.

- [x] **CB-SCOPE-001 — No scope inflation.** Every change is required to propagate the brand,
  preserve an existing model invariant, or supply completion evidence.
- [x] **CB-SCOPE-002 — No hidden narrowing.** Every currently implemented persistent family,
  including feature-gated polynomial types and all generated view/refinement wrappers, is migrated.
- [x] **CB-SCOPE-003 — No placeholder future surface.** Excluded parse, printer, stream, callback,
  or algorithm APIs are absent rather than present as branded stubs.

---

## 4. Generative context boundary

- [x] **CB-CTX-001 — Branded handle shape.** The public type is `Context<'id>`. Its inner allocation
  remains private and O(1)-clone; its brand is zero-sized and invariant.
- [x] **CB-CTX-002 — Sole safe constructor.** `Context::with` is the only safe way to create a new
  context universe and has a higher-ranked closure equivalent to:

  ```rust
  pub fn with<R>(
      f: impl for<'fresh> FnOnce(Context<'fresh>) -> R,
  ) -> R;
  ```

- [x] **CB-CTX-003 — Configured generativity.** Any configured constructor, such as
  `Context::with_options`, is equally generative. It does not return an independently owned
  `Context` and does not weaken the closure rank.
- [x] **CB-CTX-004 — One allocation per invocation.** One `with` invocation creates exactly one
  initialized `CtxInner`; cloning contexts or creating objects inside the closure does not create
  another context allocation.
- [x] **CB-CTX-005 — Freshness.** Nested or sequential `Context::with` calls produce brands that safe
  Rust cannot unify, even when their options and runtime contents are identical.
- [x] **CB-CTX-006 — No escape.** Neither `Context<'id>` nor any value retaining `'id` can be returned,
  stored in an outer variable, installed in ordinary `'static` state, or otherwise leave the
  higher-ranked invocation through safe code.
- [x] **CB-CTX-007 — Context-free result escape.** The closure can return context-free output such as
  numbers, booleans, owned strings, diagnostics without handles, and application results that do
  not retain `'id`.
- [x] **CB-CTX-008 — No public bypass.** `Context::new`, `Default for Context`, public
  `Context::from_inner`, public inner fields, public brand constructors, public rebranding, and any
  `'static` context constructor are absent.
- [x] **CB-CTX-009 — No ambient context.** No global, thread-local, task-local, lazy static, hidden
  singleton, or default context participates in production object construction.
- [x] **CB-CTX-010 — Inner is lifetime-free.** `CtxInner` does not store `'id` or form a
  self-reference. The brand proves identity at the handle/type layer.
- [x] **CB-CTX-011 — Not a stack borrow.** Objects own or transitively own `Context<'id>` handles;
  they do not store `&'id Context<'id>` and do not force self-referential owner/object containers.
- [x] **CB-CTX-012 — Ordinary unwind.** Unrelated panics unwind normally through `Context::with`;
  context construction does not catch or relabel them.

### 4.1 Invariance proof

- [x] **CB-CTX-013 — Invariant marker.** The implementation uses a sound invariant construction,
  such as `PhantomData<Cell<&'id ()>>`, or an equivalently reviewed representation. Covariant or
  contravariant `'id` is insufficient.
- [x] **CB-CTX-014 — No lifetime coercion.** Compile-fail evidence shows that a context or object
  cannot be shortened, widened, substituted, or coerced to another brand by helper functions,
  tuple erasure, `From`/`Into`, or type inference.
- [x] **CB-CTX-015 — No erased owner workaround.** There is no public `OwnedContext`, `AnyContext`,
  existential-brand box, callback-access owner, or runtime-checked unbranded family added to bypass
  non-escape.
- [x] **CB-CTX-016 — Lifetime-safe branded sidecars.** A lifetime-free `CtxInner` does not store a
  branded weak handle by fabricating `'static`, using `Any` to erase `'id`, or relying on unsafe
  casts. An ID intern table or other context-global structure that needs branded entries uses a
  safe branded sidecar shared by `Context<'id>` or lifetime-free intern data wrapped by the branded
  handle. The chosen design still provides stable `ctx()` borrows and cycle-free teardown.

---

## 5. Context ownership and representation closure

### 5.1 Universal ownership invariant

For every persistent context-bearing object:

- [x] **CB-OWN-001 — Strong path.** At least one mandatory stored path strongly reaches the one
  `CtxInner` represented by `'id`; a phantom brand alone is never accepted.
- [x] **CB-OWN-002 — One target context.** Every context-bearing component in a finalized object has
  the same `'id` and reaches the same inner context.
- [x] **CB-OWN-003 — Stable context borrow.** `ctx(&self) -> &Context<'id>` returns a stable borrow
  from the direct or transitive ownership path without reconstructing or allocating a context.
- [x] **CB-OWN-004 — Empty-state ownership.** Empty relations, unions, blocks, piecewise values,
  multis, schedules, and other zero-child states retain an explicit branded witness and never infer
  a context from a missing first element.
- [x] **CB-OWN-005 — Transform preservation.** COW forks, cloning, tuple retyping, erasure,
  refinement, wrapping, unwrapping, conversion, navigation, and persistent mutation retain the same
  brand and inner context.
- [x] **CB-OWN-006 — No convenience duplicate.** A finalized object does not add a direct
  `Context<'id>` solely to avoid delegating through a stable mandatory component.
- [x] **CB-OWN-007 — Necessary direct roots.** A representation with a valid state containing no
  mandatory branded child stores a direct context path. This includes root scalar/identity/storage
  objects and any empty variant that otherwise lacks a witness.
- [x] **CB-OWN-008 — Hybrid variants are explicit.** If only some variants need a direct context
  path, the enum/inner design records that path deliberately; it does not depend on an impossible
  child or duplicate it across variants without justification.

### 5.2 Expected ownership classifications

The final implementation MUST contain a reviewed per-type ownership matrix. At minimum, it accounts
for these current shapes:

| Classification | Expected examples |
|---|---|
| Direct root | `Context<'id>`, `Val<'id>`, `Id<'id>`, `Space<'id>`, `IntVec<'id>`, `IntMat<'id>`, context-only option/printer-model roots such as `AstPrintOptions<'id>` |
| Space/local-space derived | checked spaces, `LocalSpace`, `Constraint`, relations, points, affine and polynomial values |
| Parameter/full-space derived | empty unions, zero-piece values, zero-result multis, explicit-domain multis |
| Child/domain derived | schedules, schedule nodes, access/flow objects, derived set results, `AstBuild` |
| Variant-dependent | AST nodes or other enums with a valid empty variant but child-bearing nonempty variants |
| Borrowed owner derived | schedule/AST borrowed views and parent-backed vertex/cell views |

- [x] **CB-OWN-009 — AST expression cleanup.** A representation such as the current `AstExprInner`
  does not retain a direct context when every valid variant already contains a `Val`, `Id`, or
  nonempty same-brand argument list.
- [x] **CB-OWN-010 — AST empty-block honesty.** An empty AST block has an explicit direct or
  otherwise mandatory context path; nonempty children are not used as an unreliable inferred
  witness.
- [x] **CB-OWN-011 — Composite cleanup.** `AstBuild`, schedules, schedule constraints, unions,
  derived results, and flow objects derive context through their mandatory model fields rather than
  acquiring a second direct field.
- [x] **CB-OWN-012 — Space root honesty.** `Space<'id>` retains a direct context because a fully
  anonymous or parameter-only space can contain no ID/nested child.

### 5.3 Lifecycle evidence

- [x] **CB-OWN-013 — Local handle drop.** Inside one generative invocation, dropping the local
  `Context<'id>` clone while a direct-root object remains does not tear down `CtxInner`.
- [x] **CB-OWN-014 — Transitive handle drop.** The same property is proved through at least one
  relation/space path, one empty union/full-space path, one schedule/AST path, and the polynomial
  feature.
- [x] **CB-OWN-015 — Final teardown.** In an acyclic object graph, dropping all branded handles
  releases the inner context exactly once.
- [x] **CB-OWN-016 — No new cycles.** ID tables, schedule trees/cursors, AST graphs, union caches,
  and parent-backed vertex/cell views do not create strong context/object cycles.
- [x] **CB-OWN-017 — Refcount intent.** Private lifecycle tests or an equivalent observable harness
  distinguish required semantic component references from convenience-only direct context clones.

---

## 6. Exhaustive branded type inventory

Every type below is mandatory because it is present in the implemented data-model surface. The
brand is the first generic parameter. Existing tuple defaults remain after it; `'id` has no default.

### 6.1 Foundation, identity, storage, and spaces

- [x] **CB-TYPE-001 — Foundation.** `Context<'id>`, `Val<'id>`, `Id<'id>`, and every owned ID/value
  argument form are branded.
- [x] **CB-TYPE-002 — Conversion traits.** `IntoVal<'id>`, `IdArg<'id, 'a>`, and
  `IntoIdArg<'id, 'a>` preserve the target brand. Primitive/name implementations create values in
  that brand; existing-value implementations accept only the same brand without a runtime check.
- [x] **CB-TYPE-003 — User token.** `IdUser<T>` is added as the context-free typed payload-identity
  token used by branded ID factories.
- [x] **CB-TYPE-004 — Low-level handles.** Public context-bearing `IntVec<'id>` and `IntMat<'id>` are
  branded. Private raw `Int`, `DenseRows`, coefficient categories, row layouts, and handle-free
  numeric buffers remain unbranded.
- [x] **CB-TYPE-005 — Spaces.** `Space<'id>`, `SetSpace<'id, S>`, `MapSpace<'id, D, R>`,
  `LocalSpace<'id, S>`, nested tuple representations, and private `Reordering<'id>` are branded.

### 6.2 Relations, affine values, expressions, and derived results

- [x] **CB-TYPE-006 — Relations.** `Constraint<'id>`, `BasicSet<'id, S>`, `Set<'id, S>`,
  `BasicMap<'id, D, R>`, `Map<'id, D, R>`, and `Point<'id, S>` are branded.
- [x] **CB-TYPE-007 — Affine core.** `Aff<'id, D>`, `MultiAff<'id, D, R>`,
  `MultiVal<'id, R>`, and `MultiId<'id, R>` are branded.
- [x] **CB-TYPE-008 — Piecewise/union lattice.** `PwAff`, `PwMultiAff`, `MultiPwAff`, `UnionSet`,
  `UnionMap`, `UnionPwAff`, `UnionPwMultiAff`, and `MultiUnionPwAff` all receive leading `'id` while
  retaining their distinct tuple parameter lists and storage policies.
- [x] **CB-TYPE-009 — Derived results.** `FixedBox`, `StrideInfo`, `Vertices`, `Vertex`, `Cell`, and
  `ExternalVertex` receive leading `'id`; parent-backed view/result relationships preserve it.
- [x] **CB-TYPE-010 — Private edges.** Pieces, groups, union entries, explicit domains, cached views,
  relation memos containing handles, and every `Vec`/`Option`/`Rc` edge retaining a public handle use
  the enclosing `'id`.

### 6.3 Polynomial feature

When `polynomial` is enabled:

- [x] **CB-TYPE-011 — Polynomial family.** `QPolynomial<'id, D>`, `Term<'id, D>`,
  `QPolynomialFold<'id, D>`, `PwQPolynomial<'id, D>`, `PwQPolynomialFold<'id, D>`,
  `UnionPwQPolynomial<'id>`, and `UnionPwQPolynomialFold<'id>` are branded.
- [x] **CB-TYPE-012 — Polynomial internals.** Context-bearing coefficient nodes, pieces, folds,
  unions, caches, and iterators preserve `'id`; purely numeric recursive coefficient storage remains
  unbranded where it retains no handle.
- [x] **CB-TYPE-013 — Feature closure.** No polynomial-only compile path retains unbranded `Val`,
  `Id`, `Space`, `LocalSpace`, set, affine, or union types.

### 6.4 Flow and schedule model

- [x] **CB-TYPE-014 — Dependence state.** `ExecutionOrder<'id, S>`,
  `UnionAccessInfo<'id, S, A>`, and `UnionFlow<'id, S, A>` are branded, including every execution
  order variant and result field.
- [x] **CB-TYPE-015 — Schedule roots.** `Schedule<'id, S>`, `ScheduleNode<'id, S>`, and
  `ScheduleConstraints<'id, S>` are branded.
- [x] **CB-TYPE-016 — Schedule owned refinements.** `BandNode`, `ContextNode`, `DomainNode`,
  `ExpansionNode`, `ExtensionNode`, `FilterNode`, `LeafNode`, `GuardNode`, `MarkNode`,
  `SequenceNode`, and `SetNode` all receive leading `'id`.
- [x] **CB-TYPE-017 — Schedule borrowed refinements.** The corresponding eleven `*NodeRef` types
  use `<'id, 'view, ...>` in that order, and `ScheduleNodeView<'id, 'view, S>` covers all variants.
- [x] **CB-TYPE-018 — Schedule owned sum.** `ScheduleNodeOwned<'id, S>` and every conversion,
  downcast error, cursor/path operation, tree payload, and macro-generated method retain the brand.

### 6.5 AST model

- [x] **CB-TYPE-019 — AST roots.** `AstExpr<'id>`, `AstNode<'id>`, `AstBuild<'id>`, and
  `AstPrintOptions<'id>` are branded.
- [x] **CB-TYPE-020 — AST expression refinements.** `AstIntegerRef`, `AstIdentifierRef`,
  `AstOperationRef`, `AstExprView`, `AstIntegerOwned`, `AstIdentifierOwned`, `AstOperationOwned`, and
  `AstExprOwned` all retain `'id`; borrowed forms put ordinary view lifetime after it.
- [x] **CB-TYPE-021 — AST node refinements.** `AstBlockRef`, `AstIfRef`, `AstForRef`, `AstUserRef`,
  `AstMarkRef`, `AstNodeView`, all corresponding owned wrappers, and `AstNodeOwned` retain `'id`.
- [x] **CB-TYPE-022 — AST internal closure.** Integer/ID/operator arguments, block children,
  conditions, loop fields, marks, annotations, build options, iterators, and optional schedule nodes
  all use exactly the enclosing brand.

### 6.6 Types that remain context-free

- [x] **CB-TYPE-023 — Tuple descriptors.** `Dyn`, `Role`, `Fixed`, `Exact`, `Pair`, `Anonymous`,
  `TupleSpec`, `TupleSchema`, and context-free tuple diagnostics do not acquire `'id`.
- [x] **CB-TYPE-024 — Pure selectors and kinds.** Dimension selectors, tuple-position selectors,
  `ConstraintKind`, `FoldKind`, polynomial node kinds, AST operation/kind enums, schedule node kinds,
  loop policy, and other pure tags remain context-free.
- [x] **CB-TYPE-025 — Cancellation signal.** `CancelToken` remains unbranded and `Send + Sync` so it
  can be triggered from another thread.
- [x] **CB-TYPE-026 — Generic wrappers.** A generic standard/error wrapper such as
  `KindDowncastError<T>` need not repeat `'id` when it is not intrinsically context-bearing and its
  retained `T` already carries the brand. It MUST NOT erase or substitute `T`'s brand.
- [x] **CB-TYPE-027 — No over-branding.** Private `Int`, matrices/rows without handles, index paths,
  fact flags, and isolated scratch values stay context-free. Adding `'id` everywhere is not accepted
  as a substitute for ownership analysis.
- [x] **CB-TYPE-028 — Scoped control.** `CancelScope<'id, 'scope>` carries the context brand first
  and the lexical operation lifetime second.
- [x] **CB-TYPE-029 — Context-free control values.** `ContextOptions`, `CancelKind`, `Cancelled`,
  and generic control errors remain context-free unless they actually retain a branded value; a
  generic error preserves any brand already present in its payload type.

---

## 7. Module-by-module migration closure

Completion evidence MUST account for every module, not only crate-root signatures.

| Module | Required closure |
|---|---|
| `context.rs` | Generative construction, invariant marker, no `new`/`Default`, branded scope, options/cancellation disposition, lifecycle instrumentation. |
| `id.rs` | `Id<'id>`, `IdUser<T>`, weak token-aware interning, branded ID arguments/conversions, cross-brand identity equality. |
| `val.rs` | `Val<'id>`, context factories, same-brand arithmetic, cross-brand numeric comparison, branded `IntoVal`. |
| `storage.rs` | Branded public `IntVec`/`IntMat` roots; unbranded raw numeric kernels; canonical context-rooted construction. |
| `space.rs` | Branded IDs/nesting/checked wrappers/reordering; cross-brand pure equality; tuple refinement preserving `'id`. |
| `local_space.rs` | Branded space/local divisions and coefficient operations; no redundant direct context. |
| `relation.rs` | Branded relation cores, public wrappers, points, caches, COW, empty spaces, and removal of mixed-context checks. |
| `aff.rs` | Branded constraint/affine/multi families, stable element borrows, branded conversion inputs, retained shape checks. |
| `derived.rs` | Branded boxes/strides/vertices/cells and parent-backed ownership without duplicate contexts. |
| `expression.rs` | Branded pieces, unions, groups, explicit domains, iterators, cached typed views, and empty parameter witnesses. |
| `polynomial.rs` | Full feature-gated propagation with no unbranded feature-only path. |
| `flow_model.rs` | Same-brand execution order, access inputs, results, setters, and parameter validation. |
| `schedule.rs` | Branded persistent tree/cursor, every macro-generated ref/owned wrapper, constraints, setters, and kind conversions. |
| `ast_model.rs` | Branded AST data and all refinements; direct/transitive field cleanup; same-brand setters and annotations. |
| `cow.rs` | Brand-preserving allocation/fork helpers and unchanged allocation-count behavior. |
| `tuple.rs` | Tuple descriptors remain context-free; every signature/example using object types supplies and preserves `'id`. |
| `error.rs` | Errors retaining branded originals preserve their exact type/brand; context-free errors remain context-free. |
| `lib.rs` | Only final branded re-exports; `IdUser` and configured context surface exported as designed; no old aliases. |

- [x] **CB-MOD-001 — Every row closed.** Each module row has implementation and executable evidence
  or a documented proof that it contains no context-bearing edge.
- [x] **CB-MOD-002 — Macro expansion closed.** Generated schedule/AST wrappers are assessed from
  their expanded public behavior; updating only the macro call site's headline type is insufficient.
- [x] **CB-MOD-003 — Test helpers closed.** Internal fixtures and helper constructors use generic
  `'id` correctly and do not regain an unbranded context through `cfg(test)` APIs.

---

## 8. Canonical construction surface

### 8.1 Complete context-parameter audit

Before completion, every production public function that currently accepts `&Context` or constructs
a context-bearing root MUST appear in a reviewed constructor-placement inventory.

- [x] **CB-API-001 — Old context constructors removed.** `Context::new` and `Default for Context`
  have no public, private-test, example, or alias-based replacement that creates an escapable
  context.
- [x] **CB-API-002 — Scalar roots moved.** Public `Val::zero/one/nan/pos_infinity/neg_infinity`,
  `Val::from_i64/from_u64/from_fraction`, and equivalent context-only forms are replaced by the
  canonical `ctx.val(...)`, `ctx.val_nan()`, `ctx.val_infty()`, or other ledger-approved context
  methods. Type-associated public twins are absent.
- [x] **CB-API-003 — ID roots moved.** `Id::new`, `Id::anonymous`, `Id::with_user`, and
  `Id::anonymous_with_user` are replaced by canonical `Context<'id>` factories using `IdUser<T>`.
- [x] **CB-API-004 — Space roots moved.** Parameter, set, and map space roots use the canonical
  `Context<'id>` factory family. `Space::params/set/map(&ctx, ...)` public twins are absent.
- [x] **CB-API-005 — Low-level roots classified.** `IntVec::zero/from_i64`,
  `IntMat::zero/from_i64_rows`, and every other context-only low-level root use their approved
  `Context<'id>` factories. Their private raw-storage helpers may remain type-associated.
- [x] **CB-API-006 — Empty AST root classified.** The empty-capable AST block constructor obtains its
  brand through the canonical context-rooted spelling or another approved explicit witness; it does
  not retain the old `AstNode::block(&ctx, ...)` duplicate form.
- [x] **CB-API-007 — AST option root moved.** `AstPrintOptions::new(&ctx)` is replaced by the
  canonical context factory. `AstBuild::from_context(set)` remains witness-rooted and accepts no
  redundant context.
- [x] **CB-API-008 — Future roots constrained.** If parse/printer/stream roots exist, they are exposed
  only through the canonical branded context surface described by the addendum.

### 8.2 Receiver and witness inference

- [x] **CB-API-009 — Receiver inference.** Methods on an existing branded object derive context from
  `self`; no such method also accepts `&Context<'id>`.
- [x] **CB-API-010 — Operand inference.** Constructors and operations with a mandatory branded
  operand derive `'id` from that operand.
- [x] **CB-API-011 — Rich-witness placement.** `Space`, `SetSpace`, `MapSpace`, `LocalSpace`,
  domain/range pairs, schedules, and other richer witnesses remain the semantic constructor inputs;
  they are not replaced by context-only factories.
- [x] **CB-API-012 — Empty witnesses retained.** `Set::empty/universe`, `Map::empty/universe`, union
  empties, zero-piece expressions, multis, and explicit-domain forms retain every required branded
  space/parameter/domain witness.
- [x] **CB-API-013 — No duplicate spellings.** No deprecated alias, extension trait, free function,
  hidden re-export, compatibility feature, or test-only public method preserves the old
  type-associated context-only spelling.
- [x] **CB-API-014 — Private helper boundary.** Private type-oriented constructors may exist only
  when callers already hold the correct `'id`; they cannot create a context or accept an arbitrary
  inner/brand pair.

---

## 9. Same-brand composition and removal of runtime mixing

- [x] **CB-MIX-001 — Signature unification.** Every safe constructor, setter, algebra operation,
  insertion, replacement, and conversion combining context-bearing values uses one shared `'id` in
  its signature.
- [x] **CB-MIX-002 — No safe mixed-context branch.** Ordinary safe operations contain no
  `Context::assert_same`, `same_context`, `Rc::ptr_eq` preflight, identity-number comparison, or
  equivalent mixed-context panic/error path.
- [x] **CB-MIX-003 — Old panic documentation removed.** Public docs no longer claim panic behavior
  for “different contexts” where the type system makes the call unrepresentable.
- [x] **CB-MIX-004 — Old panic tests replaced.** `catch_unwind` tests that deliberately combine
  objects from `Context::new()` instances are replaced by compile-fail tests using nested
  generative contexts.
- [x] **CB-MIX-005 — Dynamic validation retained.** Space shape, parameter identity/order, tuple
  compatibility, dimensions, arity, ranges, known divisions, AST kind, schedule applicability, and
  other runtime facts are still validated in the original order required for strong failure.
- [x] **CB-MIX-006 — Internal boundary checks are narrow.** Pointer assertions may remain only at an
  unsafe/FFI/deserialization/brand-erased private boundary or as debug assertions proving a private
  invariant. Each remaining site has a written justification and is not reached by ordinary
  same-brand dispatch.
- [x] **CB-MIX-007 — Cancellation exception explicit.** A runtime association check for an
  unbranded cross-thread `CancelToken`, if retained by the final cancellation contract, is not
  confused with object-algebra context mixing.
- [x] **CB-MIX-008 — No measurable same-brand check.** Release-mode same-brand algebra performs no
  context-identity load/compare/branch before its actual semantic validation or work.

### 9.1 Required compile-fail mixing classes

Compile-fail evidence covers at least:

- [x] **CB-MIX-009:** `Val` arithmetic across nested brands;
- [x] **CB-MIX-010:** ID-bearing space construction or replacement across brands;
- [x] **CB-MIX-011:** set/map/basic-relation composition and constraint insertion across brands;
- [x] **CB-MIX-012:** affine/multi/piecewise/union insertion across brands;
- [x] **CB-MIX-013:** schedule node replacement/mark/filter/options across brands;
- [x] **CB-MIX-014:** AST operation, node, annotation, build option, and iterator assembly across
  brands;
- [x] **CB-MIX-015:** flow/access state assembly across brands;
- [x] **CB-MIX-016:** polynomial coefficient/piece/fold/union assembly across brands when enabled;
- [x] **CB-MIX-017:** low-level vector/matrix use with a relation/affine object of another brand.

A single `Set::intersect` compile-fail case is not adequate evidence for the independent storage and
macro-generated paths above.

---

## 10. Identifier and user-token completion

- [x] **CB-ID-001 — Weak table.** Every intern table entry that can point to ID data reachable from
  a context-owning `Id<'id>` is weak; the table alone keeps neither ID nor payload alive.
- [x] **CB-ID-002 — Plain named interning.** Repeated `ctx.id(name)` with the same context and name
  returns the same live ID allocation.
- [x] **CB-ID-003 — Context locality.** The same spelling in two nested generative contexts produces
  unequal IDs.
- [x] **CB-ID-004 — Token reuse.** Reusing one `IdUser<T>` with the same factory arguments in one
  context returns the same ID allocation.
- [x] **CB-ID-005 — Token distinction.** Distinct tokens produce distinct IDs even when their payload
  values, names, and types compare equal.
- [x] **CB-ID-006 — Cross-context token use.** One context-free token may be used in two live
  contexts, but the resulting differently branded IDs are unequal and cannot be composed into one
  branded object.
- [x] **CB-ID-007 — Clone/drop.** ID clones and the originating `IdUser<T>` share one payload
  allocation; `T` drops exactly once after its final token/ID owner, and dead weak entries are
  safely replaced or swept.
- [x] **CB-ID-008 — Typed payload access.** Exact-type `Any` downcast and stable optional name borrows
  retain their existing contracts.
- [x] **CB-ID-009 — Allocation equality/hash.** Cross-brand `PartialEq`, same-brand `Eq`, and `Hash`
  remain consistent with allocation identity. Spelling is never identity.
- [x] **CB-ID-010 — Branded ID arguments.** A name resolves in the receiver's `'id`; an existing ID
  input has exactly that `'id`. No runtime foreign-ID arm remains in safe conversion.
- [x] **CB-ID-011 — Token is not payload equality.** Intern keys use stable token allocation identity,
  not `T: Eq`, a temporary reference address, string spelling alone, or a strong table-owned token
  that recreates a cycle.
- [x] **CB-ID-012 — Lifetime-safe table representation.** The weak table satisfies
  `CB-CTX-016`: it neither makes `CtxInner` generic/self-referential nor erases a branded
  `IdInner<'id>` to `'static`. Its sidecar/data representation remains safe Rust and cannot pair one
  brand with another context inner.

---

## 11. Cross-brand pure comparison

- [x] **CB-EQ-001 — `Val` comparison.** `PartialEq<Val<'right>> for Val<'left>` and cross-brand
  `PartialOrd` preserve exact finite values, infinities, and NaN behavior.
- [x] **CB-EQ-002 — `Id` comparison.** Cross-brand ID equality is legal as observation and returns
  false for allocations from different contexts.
- [x] **CB-EQ-003 — `Space` comparison.** Cross-brand `Space` comparison preserves structural isl
  semantics: compatible anonymous spaces may compare equal; context-local IDs keep named spaces
  unequal.
- [x] **CB-EQ-004 — Hash laws.** `Id`, `Space`/checked wrappers where hash is exposed, and private
  union keys satisfy `a == b => hash(a) == hash(b)` for same and cross-brand cases admitted by their
  equality relation.
- [x] **CB-EQ-005 — No brand manufacture.** A successful cross-brand comparison does not yield a
  cast, common context, erased wrapper, or any value usable for same-brand algebra.
- [x] **CB-EQ-006 — Named algebra unchanged.** Sets, maps, affine values, and other types without
  `PartialEq` retain named semantic/syntactic equality operations and same-brand requirements.
- [x] **CB-EQ-007 — Nested-context fixture.** Cross-brand comparison tests keep both contexts live by
  nesting `Context::with`; they do not serialize, leak, or fabricate a brand.

---

## 12. Tuple typing, views, iterators, and errors

- [x] **CB-LIFE-001 — Parameter order.** `'id` is first, followed by ordinary borrow/scope lifetimes,
  followed by tuple/type parameters according to Rust syntax and the addendum's public convention.
- [x] **CB-LIFE-002 — Tuple orthogonality.** `erase`, exact/role/arity refinement, side-specific
  weakening, wrap/unwrap, reverse, product, and composition preserve `'id` while changing only tuple
  descriptors.
- [x] **CB-LIFE-003 — No `Dyn` brand erasure.** `Dyn` remains a tuple descriptor, never a wildcard
  context or brand-erasure route.
- [x] **CB-LIFE-004 — Borrowed views.** Schedule/AST refs and view enums carry both `'id` and their
  owner borrow lifetime; they can escape neither one.
- [x] **CB-LIFE-005 — Owned refinements.** Owned kind wrappers retain the original brand and same
  allocation through success, failed downcast recovery, and conversion back to the outer handle.
- [x] **CB-LIFE-006 — Iterators.** Every iterator yielding or borrowing a context-bearing value
  propagates `'id`; cached view vectors and exact-size/fused iterator implementations do not erase
  it.
- [x] **CB-LIFE-007 — Scoped types.** `CancelScope<'id, 'scope>` and any later callback sidecar use
  distinct brand and scope/borrow lifetimes.
- [x] **CB-LIFE-008 — Errors retaining objects.** Failed kind-downcast and other errors returning an
  original object preserve its complete branded type. Context-free errors do not gain a fake brand.
- [x] **CB-LIFE-009 — Tuple UI suite migrated.** Existing tuple compile-pass/fail fixtures are
  rewritten around a generative `'id` without weakening their tuple equations or relying on
  unbranded `PhantomData<Map<D, R>>` forms.

---

## 13. Options, cancellation, operation accounting, and thread traits

### 13.1 Context options

- [x] **CB-CTL-001 — Typed options.** Context options retain typed fields/defaults and are installed
  before or manipulated inside the generative scope through the approved API.
- [x] **CB-CTL-002 — Configured boundary.** A public `with_options` signature does not expose a
  private type, create two contexts, or allow the configured context to escape.
- [x] **CB-CTL-003 — No default context via options.** `Default` may apply to a context-free options
  value; it MUST NOT recreate `Default for Context`.

### 13.2 Cancellation

- [x] **CB-CTL-004 — Token traits.** `CancelToken` remains cloneable, sticky, and statically
  `Send + Sync`; cancellation by one clone is observed by every clone.
- [x] **CB-CTL-005 — Branded scope.** `CancelScope<'id, 'scope>` is privately constructed, tied to
  one active context and lexical operation, and cannot escape either lifetime.
- [x] **CB-CTL-006 — Context objects stay local.** `Context<'id>` and every context-bearing object
  remain statically `!Send + !Sync` under default and all-feature builds.
- [x] **CB-CTL-007 — Restoration.** Active cancellation state restores correctly after success,
  user error, cancellation recovery, and unrelated panic unwinding where `panic = "unwind"`.
- [x] **CB-CTL-008 — Abort behavior retained.** Any persistent abort flag and exact original
  cancellation semantics remain honest; branding does not silently suppress checkpoints.

### 13.3 Quota/operation-limit disposition

The initial implementation currently exposes operation-budget APIs, but the context-brand data-model
addendum does not treat that public quota surface as settled.

- [x] **CB-CTL-009 — No accidental grandfathering.** `with_max_operations`,
  `try_with_max_operations`, `CancelKind::QuotaExceeded`, and budget-specific public errors remain
  only if a later explicit governing API decision authorizes their exact signatures and semantics.
  Their presence in the pre-migration code is not authorization.
- [x] **CB-CTL-010 — Neutral private hook.** Allocation/pivot observation remains centralized and
  sufficiently neutral for later exact operation-counter semantics; it does not force every algebra
  method into `Result` or bake an abandoned quota contract into persistent representations.
- [x] **CB-CTL-011 — No semantic regression by deletion.** Removing an unapproved public quota API
  does not remove required abort/cancellation observation or scatter accounting across allocation
  sites.

---

## 14. COW, allocation, cache, and performance preservation

- [x] **CB-PERF-001 — O(1) clone.** Every branded opaque handle, including feature-gated and
  refinement types, still clones by refcount increment rather than deep payload clone.
- [x] **CB-PERF-002 — Unique mutation.** A consuming mutation of an unshared branded payload uses the
  existing allocation and keeps the same context/brand.
- [x] **CB-PERF-003 — Shared mutation.** First mutation of a shared payload performs only the
  object-specific COW fork, preserving/invalidating caches exactly as before.
- [x] **CB-PERF-004 — Zero-sized proof.** Adding the brand does not add a runtime identity field,
  allocation, context lookup, TLS access, or dispatch cost.
- [x] **CB-PERF-005 — No pointer preflight.** Same-brand safe algebra performs no context-pointer
  compare in release mode.
- [x] **CB-PERF-006 — No duplicate refcount traffic.** Composite representations do not clone/store a
  direct context in addition to mandatory branded components solely for convenience.
- [x] **CB-PERF-007 — Raw storage remains raw.** Per-coefficient values, dense rows, fact flags,
  cursor index paths, and other context-free kernels do not acquire `Rc` or brand-related work.
- [x] **CB-PERF-008 — Cache brand closure.** A cache containing a derived handle carries the owner's
  `'id`; context-free cache flags/samples remain unbranded where semantically valid.
- [x] **CB-PERF-009 — Existing allocation evidence retained.** Outer-allocation tests still prove
  clone, view, retype, unique mutation, and shared mutation behavior after signature migration.

---

## 15. Semantic regression closure

Branding changes context identity enforcement, not mathematical content. All existing accepted model
behavior MUST survive.

- [x] **CB-REG-001 — Space semantics.** Parameter order/IDs, tuple IDs, ordinary dimension IDs,
  nesting, equality relations, alignment, and dimension surgery remain exact.
- [x] **CB-REG-002 — Coefficients/locals.** Dense layouts, rational mode, known/unknown divisions,
  reordering, normalization, and mutation invalidation remain exact.
- [x] **CB-REG-003 — Relations.** Empty/universe state, constraints, disjunct order, COW, caches,
  points, and set/map public distinctions remain exact.
- [x] **CB-REG-004 — Empty witnesses.** Empty unions, zero-piece expressions, zero-result multis,
  and explicit-domain zero-result families retain context and complete runtime shape.
- [x] **CB-REG-005 — Irregular expression lattice.** No public generic `Pw<T>`, `Multi<T>`, or
  `Union<T>` is introduced to simplify brand propagation.
- [x] **CB-REG-006 — Semantic unions.** Parameter alignment, tuple-key relations, same-key merge,
  empty-member omission, and non-semantic iteration order remain exact.
- [x] **CB-REG-007 — Sentinels/equality.** NaN, infinities, void points, unknown divisions, exactness
  flags, and named equality operations retain their existing behavior.
- [x] **CB-REG-008 — Schedule/AST.** Every kind, implicit leaf, cursor path, borrowed/owned
  refinement, failed downcast, annotation, degenerate loop, and COW property remains covered.
- [x] **CB-REG-009 — Builders/results.** Access, flow, schedule-constraint, AST-build, and derived
  result invariants remain always-valid and reconstructable.
- [x] **CB-REG-010 — Differential/property evidence.** Existing same-source C structural
  differential and property tests are migrated rather than deleted, narrowed, or replaced by brand
  tests.
- [x] **CB-REG-011 — Strong dynamic failure.** Invalid runtime shape/range/space cases still fail
  before observable mutation; only impossible mixed-context runtime cases leave that matrix.

---

## 16. Compile-time acceptance suite

A permanent `trybuild` or equivalent UI suite MUST test the actual crate API. Suggested organization
is `tests/ui/context_brand/pass` and `tests/ui/context_brand/fail`; exact paths may follow project
convention.

### 16.1 Compile-pass cases

- [x] **CB-UI-P01:** a single `Context::with` scope constructs representative direct-root,
  space-derived, union/empty, expression, schedule, AST, flow, and low-level objects;
- [x] **CB-UI-P02:** helpers generic over `'id` accept and return same-brand objects inside the
  scope;
- [x] **CB-UI-P03:** same-brand values move through `Vec`, `Option`, `Result`, `Rc`, iterators, owned
  refinements, and application structs inside the scope;
- [x] **CB-UI-P04:** tuple erase/refine/reverse/product/compose operations preserve `'id` and their
  original tuple equations;
- [x] **CB-UI-P05:** an outer-brand object remains usable while a nested context exists;
- [x] **CB-UI-P06:** nested contexts permit cross-brand `Val`, `Id`, and `Space` observation;
- [x] **CB-UI-P07:** context-free results leave `Context::with`;
- [x] **CB-UI-P08:** `CancelToken` crosses a thread while branded objects do not;
- [x] **CB-UI-P09:** polynomial representative paths compile with `polynomial` enabled.

### 16.2 Compile-fail cases

- [x] **CB-UI-F01:** returning `Context<'id>` from `Context::with`;
- [x] **CB-UI-F02:** returning direct-root `Val`/`Id`/`Space`/`IntVec` values;
- [x] **CB-UI-F03:** returning transitive and empty-state relations/unions/expressions;
- [x] **CB-UI-F04:** returning schedules, schedule refinements/views, ASTs/refinements/views, and
  builders/results;
- [x] **CB-UI-F05:** returning a polynomial value with its feature enabled;
- [x] **CB-UI-F06:** mixing nested-context operands for every class in §9.1;
- [x] **CB-UI-F07:** storing a branded value in `'static` state or a `'static` callback/future;
- [x] **CB-UI-F08:** coercing, shortening, widening, or substituting a brand through safe generic
  code;
- [x] **CB-UI-F09:** using tuple erasure, `Dyn`, `From`/`Into`, owned refinements, or errors to erase
  the brand;
- [x] **CB-UI-F10:** sending `Context` or a branded object to another thread;
- [x] **CB-UI-F11:** retaining `CancelScope` beyond its operation/context scope;
- [x] **CB-UI-F12:** calling removed `Context::new`, `Context::default`, or old context-taking root
  constructors;
- [x] **CB-UI-F13:** passing `Id<'other>` or `Val<'other>` through an `IntoIdArg<'id>` or
  `IntoVal<'id>` conversion;
- [x] **CB-UI-F14:** constructing an unbranded alias or omitting the required leading brand from a
  public context-bearing type.

### 16.3 UI-test quality

- [x] **CB-UI-Q01 — Intended diagnostic.** Every compile-fail baseline fails for the branded contract
  it names, not an unrelated missing import, private method, or inference error.
- [x] **CB-UI-Q02 — Checked diagnostics.** Expected diagnostics are committed/checked according to
  the selected UI framework; tests do not pass merely because compilation failed somehow.
- [x] **CB-UI-Q03 — No source-text substitute.** Searching for lifetime spellings or removed method
  names is not accepted instead of compiling representative callers.
- [x] **CB-UI-Q04 — Feature coverage.** Feature-gated compile tests run in a configuration that
  actually compiles the gated public surface.

---

## 17. Runtime acceptance suite

- [x] **CB-RUN-001 — Context allocation count.** Instrumented tests prove one context allocation per
  generative invocation and no context allocation during clone/COW/retype operations.
- [x] **CB-RUN-002 — Ownership matrix.** Direct-root, transitive, empty, schedule/AST, view-backed,
  and polynomial objects keep the context alive through their documented path.
- [x] **CB-RUN-003 — Teardown matrix.** Context, ID/token, union/cache, schedule/cursor, AST, and
  vertex/cell graphs tear down without cycles.
- [x] **CB-RUN-004 — ID matrix.** Plain interning, token reuse, token distinction, cross-context
  locality, payload downcast/drop, and weak-entry replacement all pass.
- [x] **CB-RUN-005 — Equality matrix.** Cross-brand `Val`, `Id`, and `Space` comparison semantics
  pass inside nested scopes.
- [x] **CB-RUN-006 — Cancellation matrix.** Sticky cross-thread token behavior, branded scope
  lifetime behavior, nested scope restoration, and unrelated panic resumption pass for the retained
  cancellation API.
- [x] **CB-RUN-007 — COW matrix.** Existing allocation-count and sibling-isolation tests pass across
  representative relation, expression, schedule, AST, and polynomial handles.
- [x] **CB-RUN-008 — Empty matrix.** Every empty/zero-arity representation retains its branded
  witness and complete runtime shape.
- [x] **CB-RUN-009 — Constructor matrix.** Every canonical context factory and richer-witness
  constructor creates a valid object; removed spellings have no runtime compatibility route.
- [x] **CB-RUN-010 — Dynamic error matrix.** Tests continue to cover wrong shapes, ranges, arities,
  tuple applicability, unknown divisions, and invalid kinds without trying to recreate mixed-brand
  calls at runtime.

---

## 18. Public-surface and repository closure

- [x] **CB-SURF-001 — Crate-root exports.** Every context-bearing re-export exposes leading `'id`;
  context-free enums/descriptors remain clean; `IdUser` and configured context entry points are
  discoverable as designed.
- [x] **CB-SURF-002 — No aliases/shims.** No type alias, compatibility module, feature, trait,
  extension method, free function, macro, prelude, or deprecated item exposes an unbranded handle or
  old constructor.
- [x] **CB-SURF-003 — No accidental public erasure.** Trait objects, `Any`, boxed closures, generic
  owner wrappers, serialization hooks, and error types do not erase a live brand.
- [x] **CB-SURF-004 — Rustdoc signatures.** Public documentation consistently shows `'id` first,
  explains generativity/non-escape, distinguishes it from borrow lifetimes, and contains no stale
  mixed-context panic text.
- [x] **CB-SURF-005 — Examples compile.** Every doctest/example uses `Context::with` and canonical
  factories; examples neither return branded values nor imply they can be stored globally.
- [x] **CB-SURF-006 — No stale test API.** Unit/integration/property/differential/UI tests contain no
  `Context::new`, `Default` context, old root constructor, or runtime foreign-context fixture except
  a compile-fail source intentionally demonstrating rejection.
- [x] **CB-SURF-007 — No hidden test bypass.** `cfg(test)` constructors cannot fabricate a context,
  pair an arbitrary inner with `'id`, or create mixed-brand objects that safe production code could
  not express.
- [x] **CB-SURF-008 — No unsafe shortcut.** The crate remains `unsafe_code = "deny"` unless a separate
  reviewed design explicitly introduces unsafe branding machinery with dedicated soundness proof
  and Miri-capable tests. Safe generativity is preferred.
- [x] **CB-SURF-009 — Dependency closure.** No branding crate, macro, prior port, C library, or new
  runtime dependency is introduced without an explicit architectural need and audit.
- [x] **CB-SURF-010 — Authority documents aligned.** The existing data-model acceptance contract
  links to this branded delta or marks its contradictory unbranded context rows as superseded. No
  simultaneously normative project document still instructs implementers to omit `'id`, keep
  `Context::new`, or enforce mixed contexts at runtime.

---

## 19. Build and quality gates

Completion evidence includes all applicable commands from the repository root:

```text
cargo fmt --manifest-path rust-v3/Cargo.toml --check
cargo check --manifest-path rust-v3/Cargo.toml --no-default-features --all-targets
cargo test --manifest-path rust-v3/Cargo.toml --all-targets
cargo test --manifest-path rust-v3/Cargo.toml --all-targets --all-features
cargo test --manifest-path rust-v3/Cargo.toml --doc --all-features
cargo clippy --manifest-path rust-v3/Cargo.toml --all-targets --all-features -- -D warnings
RUSTDOCFLAGS="-D warnings" cargo doc --manifest-path rust-v3/Cargo.toml --no-deps --all-features
```

- [x] **CB-BLD-001 — Clean matrix.** Every command exits successfully without ignored failures,
  narrowed test-name filters, warning allowances, or feature omissions.
- [x] **CB-BLD-002 — Declared MSRV.** The crate and non-oracle tests build on the declared Rust 1.88
  baseline; the branding pattern does not rely on a newer compiler or nightly feature.
- [x] **CB-BLD-003 — UI suite included.** Normal test commands execute the complete branded
  compile-pass/compile-fail suite, including the polynomial-gated cases.
- [x] **CB-BLD-004 — Static thread traits.** Compile-time assertions prove `!Send + !Sync` for
  representative types from every ownership class and `Send + Sync` for `CancelToken`.
- [x] **CB-BLD-005 — No ignored evidence.** Mandatory tests are not `#[ignore]`, platform-skipped on
  the supported workstation, or hidden behind an undeclared feature.
- [x] **CB-BLD-006 — Determinism.** Tests require no network, timing threshold, hash iteration order,
  pointer value, or mutable external state.
- [x] **CB-BLD-007 — Existing oracle health.** Same-source C structural differential tests continue
  to pass where already part of the data-model contract; product code remains independent of C.

---

## 20. Traceability and review evidence

Before declaring completion, the implementation report MUST provide:

- [x] **CB-EVID-001 — Type ledger.** One row for every public context-bearing type in §6, giving its
  final generic parameters, direct/transitive context source, and representative compile/runtime
  evidence.
- [x] **CB-EVID-002 — Constructor ledger.** One row for every former public context parameter or
  root constructor, showing its canonical final spelling or justified removal.
- [x] **CB-EVID-003 — Runtime-check ledger.** One row for every removed `assert_same`/equivalent site,
  identifying the branded signature that made it impossible; every retained dynamic identity check
  has a narrow boundary justification.
- [x] **CB-EVID-004 — UI ledger.** Every non-escape, invariance, mixed-family, conversion, view,
  thread, cancellation, and feature case maps to a permanent compile test.
- [x] **CB-EVID-005 — Ownership ledger.** Every representation family records its strong context
  path and whether any direct context field is semantically required.
- [x] **CB-EVID-006 — Regression ledger.** Existing acceptance groups and fixtures map to migrated
  executable tests; deleted mixed-context tests map to their compile-fail replacements.
- [x] **CB-EVID-007 — Command transcript.** The exact clean build/test/doc command matrix and results
  are recorded from the final tree.
- [x] **CB-EVID-008 — Exception ledger empty or explicit.** There is no informal “remaining” list.
  Any genuine architectural blocker was resolved in the governing documents before completion,
  not waived in the report.

Traceability may live in the implementation handoff/report rather than production source, but it
must be available when completion is asserted.

### 20.1 Final implementation report — 2026-07-24

The implemented persistent model satisfies this contract. Parsing, printing, streams, computational
callbacks, and excluded algorithms remain absent under §3.2; that partition is not an implementation
exception. There are no in-scope waivers, compatibility shims, or deferred mandatory items.

Evidence abbreviations used below:

- **LIFE:** `context::tests::every_ownership_class_keeps_one_context_path_and_releases_it` and
  `generative_context_allocates_one_inner_and_tears_down_normally`;
- **CORE:** `tests/core_model.rs`;
- **EXPR:** `tests/expression_model.rs`;
- **SUBSYS:** `tests/subsystem_fixtures.rs`;
- **POLY:** polynomial unit tests plus the all-feature matrix;
- **UI:** `tests/ui/context_brand` through `tests/context_brand_compile.rs`;
- **TUPLE:** `tests/ui/tuple` through `tests/tuple_compile.rs`.

#### Public type and ownership ledger

Every context-bearing crate-root export is listed. “Owner” means the mandatory persistent component
from which `ctx()` derives; refs/views retain or borrow that same owner.

| Public type | Final parameters | Strong context source | Representative evidence |
|---|---|---|---|
| `Context` | `<'id>` | direct `Rc<ContextState<'id>>` with invariant marker | LIFE, UI escape/context |
| `CancelScope` | `<'id, 'scope>` | lexical borrow of `Context<'id>` | CORE, UI escape/cancel |
| `Val` | `<'id>` | direct stored `Context<'id>` | LIFE, CORE, UI direct-root/mix |
| `IntoVal` | `<'id>` | target `Context<'id>`; existing input must be `Val<'id>` | UI foreign-value |
| `Id` | `<'id>` | direct stored `Context<'id>`; context table is weak | ID unit tests, CORE, UI |
| `IdArg` | `<'id, 'name>` | existing `Id<'id>` or context-free name | UI foreign-ID |
| `IntoIdArg` | `<'id, 'name>` | preserves the target `IdArg<'id, 'name>` | UI foreign-ID |
| `IntVec` | `<'id>` | direct stored `Context<'id>` | CORE, UI direct-root |
| `IntMat` | `<'id>` | direct stored `Context<'id>` | CORE, UI representative roots |
| `Space` | `<'id>` | direct stored `Context<'id>` | LIFE, CORE, UI direct-root |
| `SetSpace` | `<'id, S = Dyn>` | owned `Space<'id>` | CORE, TUPLE, UI tuple |
| `MapSpace` | `<'id, D = Dyn, R = Dyn>` | owned `Space<'id>` | CORE, TUPLE, UI tuple |
| `LocalSpace` | `<'id, S = Dyn>` | owned `Space<'id>` | CORE, UI affine/low-level |
| `Constraint` | `<'id>` | owned `LocalSpace<'id>` | CORE, UI basic-relation/low-level |
| `Aff` | `<'id, D = Dyn>` | owned `LocalSpace<'id>` | CORE, EXPR, UI affine |
| `MultiAff` | `<'id, D = Dyn, R = Dyn>` | full `Space<'id>` | EXPR, UI affine |
| `MultiVal` | `<'id, R = Dyn>` | full `Space<'id>` | EXPR, UI representative roots |
| `MultiId` | `<'id, R = Dyn>` | full `Space<'id>` | EXPR, UI representative roots |
| `BasicSet` | `<'id, S = Dyn>` | `LocalSpace<'id>`/its space | LIFE, CORE, UI basic-relation |
| `BasicMap` | `<'id, D = Dyn, R = Dyn>` | `LocalSpace<'id>`/its space | CORE, differential tests |
| `Set` | `<'id, S = Dyn>` | full `Space<'id>` | LIFE, CORE, UI relation |
| `Map` | `<'id, D = Dyn, R = Dyn>` | full `Space<'id>` | CORE, TUPLE |
| `Point` | `<'id, S = Dyn>` | full `Space<'id>` | EXPR, property/differential tests |
| `PwAff` | `<'id, D = Dyn>` | domain `Space<'id>` | EXPR, UI expression |
| `PwMultiAff` | `<'id, D = Dyn, R = Dyn>` | full expression `Space<'id>` | EXPR, UI representative roots |
| `MultiPwAff` | `<'id, D = Dyn, R = Dyn>` | full expression `Space<'id>` | EXPR |
| `UnionSet` | `<'id, S = Dyn>` | parameter `Space<'id>` even when empty | LIFE, EXPR, UI transitive/mix |
| `UnionMap` | `<'id, D = Dyn, R = Dyn>` | parameter `Space<'id>` even when empty | EXPR, SUBSYS, UI flow |
| `UnionPwAff` | `<'id, S = Dyn>` | parameter `Space<'id>` | EXPR |
| `UnionPwMultiAff` | `<'id, D = Dyn, R = Dyn>` | parameter `Space<'id>` | EXPR |
| `MultiUnionPwAff` | `<'id, D = Dyn, R = Dyn>` | full result `Space<'id>` | EXPR |
| `FixedBox` | `<'id, D = Dyn, R = Dyn>` | mandatory offset `Aff<'id, D>` | derived unit tests, UI roots |
| `StrideInfo` | `<'id, D = Dyn>` | mandatory stride/offset handles | derived unit tests |
| `Vertices` | `<'id, S = Dyn>` | source `BasicSet<'id, S>` | derived unit tests |
| `Vertex` | `<'id, S = Dyn>` | parent `Rc<VerticesInner<'id, S>>` | derived unit tests |
| `Cell` | `<'id, S = Dyn>` | parent `Rc<VerticesInner<'id, S>>` | derived unit tests |
| `ExternalVertex` | `<'id, S = Dyn>` | wrapped `Vertex<'id, S>` | derived unit tests |
| `ExecutionOrder` | `<'id, S = Dyn>` | schedule or schedule-map variant | SUBSYS, UI flow |
| `UnionAccessInfo` | `<'id, S = Dyn, A = Dyn>` | mandatory sink `UnionMap<'id, S, A>` | SUBSYS, UI flow |
| `UnionFlow` | `<'id, S = Dyn, A = Dyn>` | mandatory dependence `UnionMap` | SUBSYS |
| `Schedule` | `<'id, S = Dyn>` | mandatory domain `UnionSet<'id, S>` | LIFE, SUBSYS, UI schedule |
| `ScheduleNode` | `<'id, S = Dyn>` | owned `Schedule<'id, S>` | LIFE, SUBSYS, UI schedule |
| `ScheduleConstraints` | `<'id, S = Dyn>` | mandatory domain `UnionSet<'id, S>` | SUBSYS |
| `ScheduleNodeView` | `<'id, 'a, S = Dyn>` | borrow of `ScheduleNode<'id, S>` | SUBSYS, UI view |
| `ScheduleNodeOwned` | `<'id, S = Dyn>` | owned `ScheduleNode<'id, S>` | LIFE, SUBSYS, UI refinement |
| `BandNode` | `<'id, S = Dyn>` | owned `ScheduleNode<'id, S>` | SUBSYS |
| `ContextNode` | `<'id, S = Dyn>` | owned `ScheduleNode<'id, S>` | SUBSYS |
| `DomainNode` | `<'id, S = Dyn>` | owned `ScheduleNode<'id, S>` | SUBSYS |
| `ExpansionNode` | `<'id, S = Dyn>` | owned `ScheduleNode<'id, S>` | SUBSYS |
| `ExtensionNode` | `<'id, S = Dyn>` | owned `ScheduleNode<'id, S>` | SUBSYS |
| `FilterNode` | `<'id, S = Dyn>` | owned `ScheduleNode<'id, S>` | SUBSYS |
| `LeafNode` | `<'id, S = Dyn>` | owned `ScheduleNode<'id, S>` | SUBSYS |
| `GuardNode` | `<'id, S = Dyn>` | owned `ScheduleNode<'id, S>` | SUBSYS |
| `MarkNode` | `<'id, S = Dyn>` | owned `ScheduleNode<'id, S>` | SUBSYS |
| `SequenceNode` | `<'id, S = Dyn>` | owned `ScheduleNode<'id, S>` | SUBSYS |
| `SetNode` | `<'id, S = Dyn>` | owned `ScheduleNode<'id, S>` | SUBSYS |
| `BandNodeRef` | `<'id, 'a, S = Dyn>` | borrow of `ScheduleNode<'id, S>` | SUBSYS, UI view |
| `ContextNodeRef` | `<'id, 'a, S = Dyn>` | borrow of `ScheduleNode<'id, S>` | SUBSYS |
| `DomainNodeRef` | `<'id, 'a, S = Dyn>` | borrow of `ScheduleNode<'id, S>` | SUBSYS |
| `ExpansionNodeRef` | `<'id, 'a, S = Dyn>` | borrow of `ScheduleNode<'id, S>` | SUBSYS |
| `ExtensionNodeRef` | `<'id, 'a, S = Dyn>` | borrow of `ScheduleNode<'id, S>` | SUBSYS |
| `FilterNodeRef` | `<'id, 'a, S = Dyn>` | borrow of `ScheduleNode<'id, S>` | SUBSYS |
| `LeafNodeRef` | `<'id, 'a, S = Dyn>` | borrow of `ScheduleNode<'id, S>` | SUBSYS |
| `GuardNodeRef` | `<'id, 'a, S = Dyn>` | borrow of `ScheduleNode<'id, S>` | SUBSYS |
| `MarkNodeRef` | `<'id, 'a, S = Dyn>` | borrow of `ScheduleNode<'id, S>` | SUBSYS |
| `SequenceNodeRef` | `<'id, 'a, S = Dyn>` | borrow of `ScheduleNode<'id, S>` | SUBSYS |
| `SetNodeRef` | `<'id, 'a, S = Dyn>` | borrow of `ScheduleNode<'id, S>` | SUBSYS |
| `AstExpr` | `<'id>` | `Val`, `Id`, or nonempty same-brand arguments | SUBSYS, UI AST |
| `AstIntegerRef` | `<'id, 'a>` | borrow of `AstExpr<'id>` | SUBSYS, UI view |
| `AstIdentifierRef` | `<'id, 'a>` | borrow of `AstExpr<'id>` | SUBSYS |
| `AstOperationRef` | `<'id, 'a>` | borrow of `AstExpr<'id>` | SUBSYS |
| `AstExprView` | `<'id, 'a>` | borrow of `AstExpr<'id>` | SUBSYS, UI view |
| `AstIntegerOwned` | `<'id>` | owned `AstExpr<'id>` | SUBSYS, UI refinement |
| `AstIdentifierOwned` | `<'id>` | owned `AstExpr<'id>` | SUBSYS |
| `AstOperationOwned` | `<'id>` | owned `AstExpr<'id>` | SUBSYS |
| `AstExprOwned` | `<'id>` | owned expression refinement | SUBSYS, UI refinement |
| `AstNode` | `<'id>` | empty block stores context; other variants own branded children | LIFE, SUBSYS, UI AST |
| `AstBlockRef` | `<'id, 'a>` | borrow of `AstNode<'id>` | SUBSYS, UI view |
| `AstIfRef` | `<'id, 'a>` | borrow of `AstNode<'id>` | SUBSYS |
| `AstForRef` | `<'id, 'a>` | borrow of `AstNode<'id>` | SUBSYS |
| `AstUserRef` | `<'id, 'a>` | borrow of `AstNode<'id>` | SUBSYS |
| `AstMarkRef` | `<'id, 'a>` | borrow of `AstNode<'id>` | SUBSYS |
| `AstNodeView` | `<'id, 'a>` | borrow of `AstNode<'id>` | SUBSYS, UI view |
| `AstBlockOwned` | `<'id>` | owned `AstNode<'id>` | SUBSYS |
| `AstIfOwned` | `<'id>` | owned `AstNode<'id>` | SUBSYS |
| `AstForOwned` | `<'id>` | owned `AstNode<'id>` | SUBSYS |
| `AstUserOwned` | `<'id>` | owned `AstNode<'id>` | SUBSYS |
| `AstMarkOwned` | `<'id>` | owned `AstNode<'id>` | SUBSYS |
| `AstNodeOwned` | `<'id>` | owned node refinement | SUBSYS, UI branded error |
| `AstBuild` | `<'id>` | mandatory context set and same-brand options | SUBSYS, UI builder escape |
| `AstPrintOptions` | `<'id>` | direct stored `Context<'id>` | SUBSYS, UI roots |
| `QPolynomial` | `<'id, D = Dyn>` | `LocalSpace<'id>` | LIFE, POLY, polynomial UI |
| `Term` | `<'id, D = Dyn>` | `LocalSpace<'id>` | POLY |
| `QPolynomialFold` | `<'id, D = Dyn>` | domain `Space<'id>` | POLY |
| `PwQPolynomial` | `<'id, D = Dyn>` | domain `Space<'id>` | POLY |
| `PwQPolynomialFold` | `<'id, D = Dyn>` | domain `Space<'id>` | POLY |
| `UnionPwQPolynomial` | `<'id>` | parameter `Space<'id>` | POLY |
| `UnionPwQPolynomialFold` | `<'id>` | parameter `Space<'id>` | POLY |

Context-free exports remain intentionally unbranded: tuple descriptors/schemas, pure kind and
dimension enums, `IdUser<T>`, `ContextOptions`, `CancelToken`, cancellation result values,
`TupleMismatch`, and generic `KindDowncastError<T, K>`/`ScopeError<E>`. Generic wrappers preserve a
brand through their payload type rather than duplicating `'id`.

#### Constructor ledger

| Former/bypassing spelling | Final disposition |
|---|---|
| `Context::new`, `Context::default`, public inner/brand constructors | removed; `Context::with` is the sole default boundary |
| configured owned-context constructors | `Context::with_options(options, closure)` |
| `Val::zero/one/from_i64/from_u64/from_fraction` | `ctx.val(...)` or `ctx.val_fraction(...)` |
| `Val::nan/pos_infinity/neg_infinity` | `ctx.val_nan()`, `ctx.val_infty()`, `ctx.val_neg_infty()` |
| `Id::new/anonymous/with_user/anonymous_with_user` | `ctx.id`, `ctx.anonymous_id`, `ctx.id_with_user`, `ctx.anonymous_id_with_user` |
| `Space::params/set/map(&ctx, ...)` | `ctx.params_space`, `ctx.set_space`, `ctx.map_space` |
| `IntVec::zero/from_i64` | `ctx.int_vec_zero`, `ctx.int_vec` |
| `IntMat::zero/from_i64_rows` | `ctx.int_mat_zero`, `ctx.int_mat` |
| `AstNode::block(&ctx, children)` | `ctx.ast_block(children)` |
| `AstPrintOptions::new(&ctx)` | `ctx.ast_print_options()` |
| context-only `AstBuild` root | absent; `AstBuild::from_context(set)` remains witness-rooted |
| relation/affine/expression/schedule/flow/polynomial constructors | remain on result types and infer `'id` from mandatory space/domain/operand witnesses |
| parse/printer/stream roots | absent under the partitioned text milestone; any future surface is constrained to `Context<'id>` |

`removed_context_constructor.rs`, `removed_context_default.rs`, and
`removed_root_constructor.rs` compile-fail against the old spellings.

#### Runtime-check ledger

| Area | Removed safe-path check | Static replacement / retained exception |
|---|---|---|
| values and low-level storage | mixed-context arithmetic/input preflight | operands and `IntoVal<'id>` use one `'id` |
| IDs and spaces | foreign-ID/context preflight | `Id<'id>`, `IntoIdArg<'id, _>`, nested IDs, and checked spaces share `'id` |
| relations and affine families | context-pointer checks before composition/insertion | all operands, local spaces, vectors, and constraints share `'id` |
| expression and semantic unions | entry/member context scan | parameter witness and every inserted member share `'id` |
| polynomial feature | coefficient/piece/fold context checks | local/domain spaces and operands share `'id` |
| flow/access model | sink/source/order context checks | state and all setters share `'id` |
| schedule tree and constraints | node/payload/option context checks | schedule, tree, cursor, and payload types share `'id` |
| AST model/build/options | expression/node/annotation/build context checks | every child and setter shares `'id` |
| cancellation token association | not removed | `CancelToken` is intentionally unbranded and cross-thread; attaching it validates its private context ID |

The final source audit finds no `assert_same`, `same_context`, mixed-context branch, or identity
preflight in ordinary algebra. Remaining `Rc::ptr_eq` uses are ID/object equality fast paths or
test-only COW identity evidence. `Context::same` is `cfg(test)` only. Runtime space, parameter,
shape, arity, range, division, AST-kind, and schedule-applicability checks remain.

#### UI ledger

| Contract | Permanent fixtures |
|---|---|
| representative construction, configured contexts, helpers, containers | `pass/representative_roots.rs`, `configured_context.rs`, `helpers_and_containers.rs` |
| tuple preservation and refinement/view use | `pass/tuple_preservation.rs`, `refinements_and_views.rs`, plus TUPLE |
| nested cross-brand observation and context-free escape | `pass/nested_comparisons.rs`, `context_free_escape.rs` |
| direct-root non-escape | `escape_context.rs`, `escape_direct_root.rs`, `escape_id.rs`, `escape_space.rs`, `escape_int_vec.rs` |
| transitive/relation/expression non-escape | `escape_transitive_root.rs`, `escape_relation.rs`, `escape_expression.rs` |
| schedule/AST/builder/view/refinement/error non-escape | `escape_schedule_refinement.rs`, `escape_schedule_view.rs`, `escape_ast_builder.rs`, `escape_ast_view.rs`, `escape_ast_refinement.rs`, `escape_downcast_error.rs` |
| invariance, tuple erasure, static storage | `invariance_coercion.rs`, `tuple_erasure_cannot_rebrand.rs`, `unbranded_alias.rs`, `static_storage.rs` |
| mixed value, ID, relation, affine, union, schedule, AST, flow, low-level operands | every `mix_*.rs` in `fail/` |
| conversion-brand preservation | `foreign_id_conversion.rs`, `foreign_val_conversion.rs` |
| thread traits and cancellation scope | `send_context.rs`, `send_branded_object.rs`, `escape_cancel_scope.rs` |
| removed APIs | `removed_context_constructor.rs`, `removed_context_default.rs`, `removed_root_constructor.rs` |
| polynomial feature closure | `polynomial/pass/polynomial_paths.rs`, `polynomial/fail/escape_polynomial.rs`, `mix_polynomial.rs` |

Every fail source has a checked `.stderr` baseline and was audited for its intended brand diagnostic.
The feature-gated harness runs polynomial cases only while `polynomial` is enabled.

#### Regression and performance ledger

| Contract group | Executable evidence |
|---|---|
| scalar, ID, storage, spaces, tuples, coefficients, relations, cancellation | `tests/core_model.rs` and module unit tests |
| expression lattice, semantic unions, empty witnesses, points | `tests/expression_model.rs` |
| randomized structural invariants | `tests/model_properties.rs` |
| same-source C structural oracle | `tests/c_structural_differential.rs` |
| schedule, AST, flow, refinements, COW | `tests/subsystem_fixtures.rs` and module unit tests |
| tuple equations | `tests/tuple_compile.rs` |
| context brand and non-escape | `tests/context_brand_compile.rs` |
| context allocation/teardown and direct/transitive ownership | LIFE |
| ID weak interning, token locality, payload drop | `id::tests` and CORE |
| O(1) clone, unique mutation, shared fork, retype/view allocation behavior | `cow::tests` plus release-mode COW run |
| public documentation | six passing Rustdoc tests and warning-free all-feature docs |

#### Final command transcript

All commands ran from `rust-v3/` against the final source:

| Command | Observed result |
|---|---|
| `cargo fmt --all --check` | exit 0 |
| `cargo check --no-default-features --all-targets` | exit 0, no warnings |
| `cargo test --all-targets` | 62 passed across 8 suites |
| `cargo test --all-targets --all-features` | 65 passed across 8 suites |
| `cargo test --doc --all-features` | 6 passed across 2 doctest suites |
| `cargo test --all-features --test context_brand_compile` | 2 harness tests passed; all pass/fail fixtures matched |
| `cargo test --test tuple_compile` | 1 harness test passed; all tuple fixtures matched |
| `cargo clippy --all-targets --all-features -- -D warnings` | exit 0 |
| `RUSTDOCFLAGS="-D warnings" cargo doc --no-deps --all-features` | exit 0; docs generated |
| `cargo +1.88.0 check --all-targets --all-features` | exit 0 on the declared MSRV |
| `cargo test --release --all-features --lib cow::tests` | 3 passed |
| `cargo test --release --all-features --lib context::tests` | 2 passed |

The explicit `clippy::elidable_lifetime_names` configuration preserves normative, readable `'id`
names in implementation signatures; all other configured Clippy `all` and `pedantic` warnings are
denied by the command above. The product has no C dependency; the matrix used no network access,
ignored evidence, unsafe code, or environmental mutable state.

---

## 21. Non-completion conditions

The migration MUST be reported as partial if any of the following is true:

1. `Context::new`, `Default for Context`, or another safe escapable constructor remains.
2. Any implemented context-bearing public type, view, iterator, builder, result, refinement, or
   feature-gated family lacks leading invariant `'id`.
3. Any unbranded alias, compatibility feature, erased owner, `'static` brand, or runtime-checked
   parallel object family remains.
4. A public context-only root still lives on its result type or has both old and canonical spellings.
5. A receiver/witness-rooted operation still accepts a redundant context argument.
6. Ordinary same-brand algebra still executes a context-pointer check or documents a mixed-context
   panic.
7. Mixed-context behavior is tested only at runtime rather than as a compile failure.
8. Any context-bearing value can escape `Context::with` or can be placed in ordinary `'static`
   application state through safe code.
9. A phantom brand exists without a strong context path, or a composite stores a convenience-only
   duplicate context field.
10. Tuple erasure/refinement or an owned/view/error conversion can erase or substitute the brand.
11. Cross-brand `Val`, `Id`, or `Space` observation no longer follows the specified semantics.
12. Payload IDs retain the old “fresh payload per call” behavior instead of `IdUser` token identity,
    or the intern table forms a strong cycle.
13. `CancelScope` lacks the context brand, `CancelToken` loses `Send + Sync`, or branded objects gain
    `Send`/`Sync`.
14. The old quota API is retained solely because it already existed, without an explicit governing
    decision.
15. Existing COW, space, coefficient, local-division, empty-witness, expression, schedule, AST,
    flow, polynomial, property, or differential coverage was deleted or narrowed to make migration
    easier.
16. Polynomial branding compiles only when the feature is disabled.
17. Compile-fail tests fail for unrelated reasons, rely on unchecked diagnostics, or omit an
    independent representation class.
18. Only selected tests or only default features pass.
19. Rustdoc/examples advertise the old unbranded surface.
20. The completion report cannot map every type, constructor, removed runtime check, and criterion
    group to final evidence.

Any one item is sufficient to block the completion claim.

---

## 22. Final completion statement

The migration may be declared complete only with this substantive claim, backed by the evidence in
§20:

> The complete implemented v3 persistent data-model surface has been cleanly cut over to one
> invariant generative `Context<'id>` architecture. Every context-bearing handle and transitive edge
> carries the brand and owns or reaches exactly its context; no branded value can escape its
> generating scope; same-context composition is enforced by Rust types rather than runtime pointer
> checks; context-only roots use one canonical `Context<'id>` factory surface; ID token interning,
> cross-brand observation, cancellation, COW, tuple equations, empty witnesses, and all existing
> mathematical representations retain their contracts; all default, feature-gated, compile-pass,
> compile-fail, lifecycle, regression, documentation, and quality gates pass; and no unbranded shim,
> stale constructor, placeholder, or deferred mandatory migration work remains.

Anything weaker is a partial migration and MUST be described as such.

---

*End of context-brand migration completion criteria.*
