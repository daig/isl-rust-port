# rust-v3 follow-ups

## Schedule / tree construction API

Cursor chaining is the right low-level substrate (`Schedule::from_domain`, `ScheduleNode::{root,child,parent,insert_*}`). For human-facing init and targeted edits, consider additive layers later — do not replace the zipper.

### Options (not mutually exclusive)

1. **Path navigation sugar**  
   `schedule.at([0, 1])` (or `Path`) instead of `root().child(0).child(1)`.  
   Best for: patches and “modifier at a known place.”  
   Caveat: integer paths are fragile under inserts; document order or prefer stable anchors (marks/ids) for batch edits.

2. **Path-addressed edit batch**  
   Something like `apply_edits([([0], Insert::Filter(...)), ...])`.  
   Best for: tooling / scripted transforms.  
   Caveat: specify apply-order semantics when inserts shift indices.

3. **Declarative tree value (`from_decl` / node enum / optional macro)**  
   Build a full schedule from a typed tree description (domain + nested band/filter/sequence/…), lowering into the same persistent tree the cursor uses.  
   Best for: fresh initialization, fixtures, readable tests.  
   Closer long-term to ISL schedule YAML/text once parse lands.  
   Needs: child-arity / placement validation at lower time (same contracts as cursor ops).

### Layering to preserve

```text
from_decl / path sugar          optional, human-facing
        │
        ▼
Schedule + ScheduleNode zipper  foundation (algorithms keep this)
```

### Non-goals for that work

- Making path/`from_decl` the only API (analysis still wants relative cursor walks).
- Treating Decl/apply field bags as the model for tree-shaped values (bands are cursor-born, not free-standing config structs).

### Related “keep thin init + setters” cases (not bag ctors)

- `BandNode`: insert partial schedule, then tweak flags.
- AST nodes: structural `if_node` / `for_node` / `mark` / `ast_block`.
- Relations / unions / pw: `from_constraints`, `empty` + `add_*`.
- `Space`: arity ctor + label chain or `*SpaceDecl`.

---

## Simpler viable full constructors (field bags)

These mirror a fixed Inner and today use witness ctor + immediate setters. Prefer public `new(full logical state)` (+ keep minimal sugar), not Decl-as-init:

1. **`UnionAccessInfo::new(sink, must, may, kill, order)`**  
   - `order: ExecutionOrder` (not separate schedule + schedule_map slots).  
   - `from_sink` ≡ defaults (empty sources/kill, `ScheduleMap(empty)`).  
   - `set_schedule` / `set_schedule_map` stay as convenience that assign `order`.

2. **`ScheduleConstraints::new(domain, context, validity, …)`**  
   - Keep `on_domain` as defaulting sugar.

3. **`AstBuild::new(context, options, iterators, …)`**  
   - Keep `from_context` as defaulting sugar.

4. Optional symmetry: **`AstPrintOptions` / `ContextOptions`** (already small).

Decl/`.apply` for these is optional batch-update sugar only; not required once `new` exists.

### Explicitly out of scope for bag `new`

Tree/cursor types, growing collections, spaces (already have declare path), values with complete `new`/`from_*` already.

---

## Static typing layers (phantoms)

rust-v3 keeps one shipped phantom axis, plus a deferred second:

```text
Context brand 'id     — shipped; generative; prevents cross-context mix/escape
Tuple claim S/D/R     — REMOVED (2026-07-25); runtime Space only
Param universe P      — NOT shipped; proposed later augmentation
```

Runtime `Space` metadata remains authoritative for fine identity (param ids, tuple
ids, nesting, dim names). Phantoms never replace coefficient/polyhedral work.

---

## Static tuple types — removed

The sealed `TupleSpec` vocabulary (`Dyn` / `Role` / `Fixed` / `Exact` / `Anonymous` /
`Pair`), `tuple.rs`, claim transition APIs (`erase` / `try_refine` / `assume_role` /
`try_exact` / `try_fix_arity` / `widen_roles`), and `tests/ui/tuple/**` are gone.

Public handles are now brand-only: `Set<'id>`, `Map<'id>`, `Aff<'id>`, `SetSpace<'id>`,
`MapSpace<'id>`, `Schedule<'id>`, unions, polynomials, etc. Shape is still checked at
runtime via `Space` (`try_from_space`, `domains_match`, `parameters_match`, dim surgery).

Context-only types remain un-tupled as before: `Val`, `Id`, `Space`, `IntVec`/`IntMat`,
most AST nodes.

---

## Deferred: static parameter universe `P` (augmentation pass)

**Status:** design only — implement after the library is functionally complete. Do not block algebra/parse/print/schedule on this.

### Problem

Almost every binary ISL op starts with `has_equal_params` and/or `align_params`. Align is a **rewrite** (reorder/extend param dims + every coefficient row), not a boolean check. Tuple phantoms do not model params.

### Intent

Add an optional param-universe claim so a whole pass can share one `P` and push align to boundaries:

```text
Map<'id, P, D, R>   // P = param universe; D/R = existing tuple claims
// same-P ops: no align; may skip has_equal_params if P is trusted
// cross-P: explicit align_to::<P_target>(model) only
```

Defaults stay erased (`DynParams`) so today’s behavior remains.

### Proposed encoding (structural names)

Prefer **stable** encodings for anything default-on:

1. **Type-level list (stable, recommended if shipping on stable)**  
   `Nil` / `Cons<const C: char, Tail>` (or unit types per name: `n`, `m`, `tile_size`).  
   Arbitrary arity; push/pop without const-generic drama.

2. **Fixed-length char array const param (nightly experiment only)**  
   Requires `#![feature(adt_const_params)]` (incomplete).  
   Works: `struct Params<const A: [char; 2]>` / `Params<{['n','m']}>` — order-sensitive type equality.  
   Still blocked even on nightly: dependent `const A: [char; N]` (E0770 — const param type must not depend on another generic).  
   So no single `Params<N, [char; N]>` for all arities; need per-K types or macros.  
   **Do not** take a hard dependency on `generic_const_exprs` for align: align-to-explicit-target needs no GCE. GCE would only matter for type-level auto-lub like `Params<{merge(A,B)}>` — avoid that API.

3. **Opaque brand** `Params<U>` — weaker (session tag only); fine as generative `with_param_universe` token.

Multi-char names: unit types or (nightly) `unsized_const_params` `&'static str` — latter is poorer production bet than unit types.

### Align API shape (when built)

- Hot path: same `P` on both sides (types enforce).  
- Bridge: `align_params` / `align_to::<P_target>(model)` — **runtime rewrite**, result typed as target `P`.  
- Do not design around type-level `P1 ∪ P2` inference.

### Soundness rule

`P` only allows skipping runtime param checks if construction is trusted (generative brand or one-time admit against runtime names). A forgeable nominal tag without admit = documentation only; keep checks.

### Non-goals for the deferred pass

- Speeding up polyhedral kernels  
- Replacing tuple claims or context brands  
- Nightly-only default API

---

## Assessment: ripping out static tuple types — DONE

**Decision:** drop `S`/`D`/`R` / `TupleSpec` and keep only context `'id` (plus runtime `Space`).
Completed 2026-07-25 as a single cutover (no dual API).

### What landed

- Signatures are `Set<'id>`, `Map<'id>`, `Aff<'id>`, `SetSpace<'id>`, `MapSpace<'id>`, …
- Deleted: `src/tuple.rs`, claim transition APIs, `Weakened` return types, tuple UI tests,
  `TupleSpec` re-exports from `lib.rs`
- Dim surgery returns `Self`; no phantom rebrand
- `intersect_domain`-class ops (when present) use runtime `domains_match` only
- Context-brand UI tests retained and updated; `cargo test` green

### Re-introduce later only if needed

- Compile-time endpoint hygiene for `compose` / `apply` / `intersect_*` equations
- Or coordinated with deferred param universe `P`

Restore from git/design notes rather than leaving stubs in-tree.

### Keep regardless

- Context `'id` brand + `Context::with` non-escape  
- Runtime `Space` equality / `domains_match` / `parameters_match` / `align_params`  
- Deferred `P` write-up above for a future pass


---

## Parallelism (deferred; foundation notes)

**Status:** design only — do not block algebra/parse/print/engines. Default object
graph stays `!Send + !Sync` (`Rc` + `Cell` memos + generative `'id`). That matches
reference ISL (`one isl_ctx` per thread, no object migrate API) and the frozen cost
model (non-atomic COW). `CancelToken` remains the sole cross-thread control handle.

### Goal

Unlock **algorithm-boundary** parallelism later without making live handles `Send`.
Wins are partition → expensive kernel per piece → deterministic join — not shared
mutable `Set`s across threads, and not `Arc` on the default path.

### What already works (no model change)

- Many threads, each in its own `Context::with` (multi-SCoP / multi-file).
- Cancel in-flight owner-thread work via `CancelToken` from another thread.

### Architecture to aim for (when engines exist)

```text
Public API (default)              Rc + brands + Cell memos     !Send + !Sync
        │ freeze / export_pieces
        ▼
Compute IR (private → maybe pub)  frozen basics/matrices/keys  Send + Sync
        │ rayon / join on pieces
        ▼
Owner-thread absorb               intern ids, rebuild handles, memos
```

Optional later: public frozen snapshots; optional `Arc` universe feature for exotic
shared-live-graph clients. Neither is the default.

### Low-regret foundation seams (do when touching storage anyway)

1. **Context-free / freezable math cores** — coefficients, div rows, disjunct vecs,
   structural space fingerprints separable from live `CtxInner` (no `RefCell` on
   intern/options in worker data).
2. **Memos on handles or freeze-cleared** — do not bury `Cell` in leaves you may
   `Arc` for snapshots.
3. **Private freeze/thaw (or export_pieces/absorb)** — unique-or-clone-once seal;
   re-home only on the owner thread.
4. **Deterministic join** — preserve input/SCC order; no hashmap walk as contract;
   single-threaded ID intern on absorb.
5. **Quota/cancel external** — workers poll atomics; only owner updates operation
   accounting.
6. **Thread-local scratch** for bigint/row buffers — do not revive a locked global
   block cache for workers.

### Reference ISL algorithms: who benefits

Ranked by realistic speedup (compilers / multi-statement SCoPs), not LOC.

**Tier 1 — clear splits (implement parallel orchestration first)**

| Area | Reference | Parallel unit |
|---|---|---|
| Dependence / flow | `isl_flow.c` | per scheduled sink (code already thinks this way); often per sink-space / source group |
| Scheduler components | `isl_scheduler*.c` | WCCs first; independent SCCs when the dep DAG allows; not one shared band LP |
| Union memberwise ops | `isl_union_*` + callers | per-space / per-member coalesce, simplify, divs, gist, … |
| AST set-children | `isl_ast_codegen.c` | independent children under set nodes (frozen build snapshot); sequence emit order still serial |

**Tier 2 — disjunct / basic maps**

- Simplify / equalities / affine hull / sample / emptiness — per `basic_*`.
- Union/piecewise lexopt or ILP — per disjunct/piece, then combine.
- Bernstein/bounds — per cell/piece where domains partition.
- **Coalesce** (`isl_coalesce.c`) — pairwise, order-sensitive: medium only via
  disjoint pair rounds or parallel “cannot merge” probes + serial apply.

**Tier 3 — expensive but poor thread ROI**

- Tableau pivot loop (`isl_tab.c`) — tiny dims, tight dependence.
- PIP search (`isl_tab_pip.c`) — needs immutable search nodes to matter; research.
- Transitive closure outer iteration — serial; may only reuse Tier 1–2 inside steps.
- Single-basic ILP/sample — no partition.

**Not worth it:** atomics on every COW clone/drop; locking `CtxInner` to “get Send”;
parallelizing tiny binary algebra; parallel pretty-print of one object.

### Priority when engines land

1. Union memberwise transforms  
2. Flow per sink  
3. Scheduler per WCC (then ready SCCs)  
4. Disjunct-parallel simplify/hull/sample/lexopt-combine  
5. AST set-children with frozen `AstBuild`  
6. Coalesce pair rounds / PIP tree only if profiles demand  

### Non-goals

- Default handles `Send`/`Sync` or `Arc` COW  
- Dropping generative `'id` (brands ≠ threads; keep both)  
- Public parallel APIs before sequential engines match reference semantics  
- Dual long-lived object lattices (“parallel Set” vs normal `Set`)

### Keep regardless

- Job-level isolation via `Context::with`  
- `CancelToken: Send + Sync`  
- Honest `!Send + !Sync` on branded graphs until an explicit freeze/snapshot layer exists


---

## Id payloads: drop `dyn Any`, split identity from data

**Status:** design proposal — not started. Replaces the C-shaped “`void *user` on every
`isl_id`” model currently spelled as `IdUser<T>` + `IdInner.payload: Option<Rc<dyn Any>>`.
Pure-Rust library (no FFI obligation) does not need type erasure on the universal `Id`.

### Problem with today

C `isl_id = (name?, user?)` makes **one pointer do three jobs**: identity salt, ambient
back-reference (`isl_id_get_user`), and optional ownership (`free_user`). Rust inherited
that bundle:

- `IdUser<T>` = reusable identity token **and** `Rc<T>` payload
- `IdInner.token` = allocation identity (`usize` from `Rc` ptr)
- `IdInner.payload` = `Option<Rc<dyn Any>>` so `id.user::<T>()` can downcast
- `Id` stays monomorphic; every payload-bearing id pays fat-Rc layout; name-only ids still
  carry an empty fat optional slot in the struct

That matches ISL/bindings, but for in-process Rust consumers the erasure is optional sugar
paid at the root of the type system.

### What reference consumers actually put in `user`

Inside ISL itself, almost all `isl_id_alloc` pass `user = NULL` (names only). Non-null uses:

| Kind | Example | Owned by id? |
|---|---|---|
| Borrowed IR back-pointer | pet: `ValueDecl*`; Polly: `ScopStmt*` / `ScopArrayInfo*` / `SCEV*` on domain/array/param ids | no |
| Owned annotation bag | Polly `IslAstUserPayload*` on AST for-node annotation; PPCG `ppcg_kernel_stmt*` / kernel on annotation/mark | yes (`free_user`) |
| Dummy uniqueness | scheduler `static char dummy` | n/a (unread) |
| Binding value | C++ `std::any*`; Python `PyObject*` | yes |

Tiramisu is mostly name-only. Data never is “polyhedral math”; it is host IR or codegen
metadata.

### Recovery shapes in Polly / pet / PPCG (usage check)

1. **Have the AST/schedule node already → annotation** (Polly `getNodePayload`, PPCG
   annotation/mark). Cursor is the node. **Proposal: field on the node** — no map, better
   than id-as-bag.
2. **Domain/tuple/param id → host object** (Polly `createUser`: AST user call id →
   `ScopStmt*`; schedule domain sets → stmt; param id → `SCEV*`; array id → `SAI*`; pet
   `pet_id_get_decl`). True ambient id→host join after ISL round-trips the id through
   schedule/AST. **Proposal: owner-local registry** (`Scop` / pet extractor / `prog`).
3. **Name-only marks** (`"SIMD"`, `"thread"`, …). Unchanged.

Call sites for (2) already run with the owner in hand (`IslNodeBuilder` has `Scop &`,
PPCG has `prog`, pet has the extractor). Polly also already keeps side tables
(`IDToValue`, `ParameterIds`). PPCG has `find_stmt(prog, id)` alongside `get_user`.

These joins are **codegen/analysis frequency** (per AST stmt leaf / param / array), not
inner solver traffic. Solver paths treat ids as names/identity with `user == NULL`.

### Proposal (original / preferred — not the “Context typemap” middle ground)

**Split identity from data. `Id` stores no `T`.**

```text
IdInner { ctx, name, token: Option<IdToken> }   // no payload, no Any
IdToken                          // context-free identity salt only
App owner (Scop / extractor):    Id or IdToken → Rc/host object   // rare join
AST / schedule node:             ann: Payload                     // hot annotation path
```

Sketch:

```rust
/// Context-free identity salt. No payload.
#[derive(Clone, Eq, PartialEq, Hash)]
pub struct IdToken(/* NonZeroU64 counter preferred; or Rc<()> */);

// factories
ctx.id("S")
ctx.id_with_token("S", &token)
ctx.anonymous_id_with_token(&token)
// gone: IdUser<T>, id.user::<T>(), IdInner.payload
```

Token representation preference:

- **`NonZeroU64` / packed counter** (best density; `Option` niches; zero token heap)
- `Rc<()>` acceptable but extra small alloc per distinct token

### Where data lives instead

| C / today | Proposal |
|---|---|
| AST annotation id + `free_user` payload | `AstFor { ann: Payload }` (or enum slot on the node) |
| Domain id `user = ScopStmt*` | `ScopStmt` owned by `Scop`; `Scop` reverse index `Id → &ScopStmt` (or store `Id` on stmt and join only when needed) |
| Param id `user = SCEV*` | `Scop` param registry (forward already exists) |
| Array id `user = SAI*` | same, on `Scop` |
| pet `user = ValueDecl*` | extractor map / wrapper; Clang/ARCs outlive ids as today |
| PPCG kernel stmt on annotation | node annotation field; kernel on mark field |

**Design rule:** Id = identity (+ name). Hot association = structural field on the object
you already traverse. Side map = rare join only, scoped to the owner that understands `T`.

### Data / performance implications

**Monomorphism**

- Core `Id` / `Space` / `Set` / `Map`: still monomorphic (same as today).
- Recovery becomes statically typed (`map.get`, field load) — no `Any` downcast.
- Optional extra mono only if annotations are generic `AstNode<A>` with many `A`; prefer
  concrete payload types on nodes.

**Bytes / object count**

- Name-only majority: **win** — drop fat `Option<Rc<dyn Any>>` from every `IdInner`
  (~16–24B class savings per id + denser tables). Today the empty payload slot still
  widens the struct.
- Distinct tokens: counter token ≈ free; `Rc<()>` ≈ small header per token.
- Owned AST annotations: **win** if moved onto the node (delete annotation-id object +
  free_user chain).
- IR back-refs via `HashMap<Id, T>` only: slight **loss** vs embedded pointer (map
  overhead); prefer inverse structure (host owns `Id`) or a tight owner-local map.
- Embedding never gave payload cache locality: `T` was already out-of-line (`void*` /
  separate `RcBox<T>`).

**Indirection / locality**

| Path | Today | Proposal |
|---|---|---|
| Id clone / `==` / hash | Rc ptr identity | unchanged |
| Space/map dim naming walks | larger `IdInner` | tighter inners; slight win |
| AST annotation walk | node → id → payload | node → field (**best**) |
| id → stmt/SCEV/SAI at codegen | load user ptr | owner map probe (**slightly more**; O(stmts/params), IR emit dominates) |
| Intern miss with payload | install fat Rc | token only; less work |

**Not the pathological case:** cold `HashMap` inside coalesce/tableau. Usage check says
consumer `get_user` is outer codegen/analysis. Mild probes next to an existing `Scop` are
acceptable.

### API / semantics changes

Break / remove:

- `IdUser<T>`, `ctx.id_with_user` / `anonymous_id_with_user`
- `Id::user::<T>()`
- `IdInner.payload` and any Display/dump that prints C `@pointer` payload identity as if
  it were a heap user pointer (revisit dump parity: token identity may need a stable
  printable salt, or dump stays name-only)

Add:

- `IdToken` (+ factories above)
- Annotation fields on AST (and schedule marks if they carry host data)
- Documented pattern: owner-local reverse index for domain/param/array round-trips

Keep:

- Per-context weak interning of name-only ids
- Intern by `(name?, token?)` for salted ids
- Pointer/allocation identity for `Id` `Eq`/`Hash` (interned object identity)
- Same name + different token ⇒ distinct ids; token reuse + same name ⇒ same interned id
- Context brand on `Id<'id>`; `IdToken` context-free
- `isl_space_reset_user`-shaped ops become “strip tokens / re-bind names only” (re-spec)

### Tradeoffs (honest)

| Give up | Gain |
|---|---|
| Ambient `id.user::<T>()` with only an `Id` in hand | No `dyn Any` on the universal handle |
| Exact C annotation-as-id shape | Data on the type that needs it; clearer ownership |
| One-call attach identity+payload | Explicit token mint + owner insert (harder to forget? or easier to misuse if insert skipped) |
| `free_user` lifetime coupling on ids | RAII on node fields / `Rc` on host IR |

Library-as-opaque-middleware that must round-trip **unknown** client `T` through pure `Id`
with no owner registry would still need erasure *somewhere*. Pure-Rust apps driven by a
`Scop`/frontend should not need that on every id. Opt-in Context typemap is a possible
later escape hatch — **not** part of this proposal’s default.

### Implementation sketch (when scheduled)

1. Introduce `IdToken`; wire intern keys to token identity; stop storing payload.
2. Migrate factories; delete `IdUser` / `user::<T>` / `Any` imports from `id.rs`.
3. Shrink `IdInner`; update dump/debug/tests (`core_model`, id cost tests, UI foreign id).
4. AST: replace annotation-id pattern with typed node fields as AST lands/hardens.
5. Document owner-registry pattern for stmt/param/array in design notes / examples.
6. Ledger/API rows: retarget `isl_id_alloc` user and `isl_id_get_user` /
   `isl_id_set_free_user` dispositions (supported-via-token+registry / excluded-as-C-shape).
7. Single dirty cut — no long dual API (`IdUser` + `IdToken` together).

### Non-goals

- `Id<'id, T>` infecting `Space`/`Set`/`Map`
- Global `HashMap` as the primary home for all payloads
- Keeping `dyn Any` “just for C dump parity”
- Blocking algebra/parse on this; can land as its own id-subsystem pass

### Keep regardless

- Context-branded `Id<'id>` and weak per-context intern tables
- Name-only intern path as the common case
- Explicit identity salt when two ids must differ without relying on string inequality
- Owner-scoped associations for host IR (not a type-erased blob on every identifier)
