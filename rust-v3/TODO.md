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

### Foundation change (what “do now” actually means)

**Not** “delete `ctx` from public objects” and **not** “make `Set: Send`.”

**Yes** — split layers so heavy kernels don’t need a live universe:

```text
Public handles (unchanged contract)
  Set/Map/Space/Val/Id/…  branded 'id, reach Context, !Send
  ctx() / intern / options / empty anchors stay here

Internal math (extract while writing engines)
  rows, divs, disjunct lists, SpaceData (names/arities as data)
  no Context, no IdTable, no Cell memos
  unit-testable without Context::with

(Later) freeze/export pieces → optional Send IR → owner absorb
```

Public methods stay thin wrappers: export/strip → pure kernel → import/rebuild on
the same `Space`/`Context`. Job-level parallelism needs nothing else; algorithm
parallelism later is `par_map` at that boundary only.

Low-regret seams (even fully sequential):

1. Context-free numeric/row kernels (`DenseRows` / `BasicMath`, not `IntVec` hot path).
2. Memos/facts on the outer handle (or cleared on edit) — not on shareable math leaves.
3. Private `export_math` / `import_*` (or freeze/thaw) choke points per family.
4. Space as data vs handle: align/keys on `SpaceData`; `Space<'id>` still owns `ctx`.
5. Capture options/cancel at engine entry; pass plain flags into kernels.
6. Thread-local / stack scratch for bigint rows — no locked ctx block cache.

---

## Work budgeting (deferred to the first Phase-4 solver)

**Status:** API direction fixed; implementation deliberately absent from the
substrate. `CancelToken` remains the independent cross-thread cancellation
mechanism. C's persistent `isl_ctx_set_max_operations` counter is not a Rust API.

The first unbounded solver, pivot loop, normalization loop, or recursive search
introduced in Phase 4 must introduce the private semantic fuel meter in the same
change. Every unbounded control-flow path must charge fuel from its first
implementation; bounded structural loops continue to use cancellation
checkpoints only.

The eventual public boundary is a lexical `WorkBudget` attached to one active
operation scope:

- deterministic, documented Rust work units tied to semantic solver events such
  as a tableau pivot, PIP node expansion, or normalization pass;
- no promise that a Rust fuel value equals, approximates, or scales with a C isl
  `max_operations` value;
- a typed outer `Result` that distinguishes `WorkBudgetExceeded`, token
  cancellation, and the caller's own error;
- nested scopes charge parent and child budgets as specified by the operation
  scope, with the first exhausted scope winning deterministically;
- an invariant lexical capability prevents budgeted lazy work from escaping;
- an RAII frame restores meter state on success, caller error, budget exhaustion,
  token cancellation, and unrelated panic;
- private unwinding may carry the stop signal in unwind builds, but the scope
  catches only its own typed payload and resumes unrelated panics;
- fuel accounting stays inside solver kernels. Public code sees the scope and
  typed outcome, not counters, checkpoints, or backend-specific meter state.

Do not pre-seed `Context`, `CancelKind`, or ordinary algebra signatures with
budget fields before that solver exists. The meter and its first real consumer
land together so units are calibrated against actual algorithmic events rather
than container allocations.

---

## When it is safe to omit a `Context` field

`ctx` on a value pays for: universe identity, **liveness** (strong path to
`CtxInner`), interning, options/abort/cancellation at edges, `ctx()` API, and **empty
anchors**. Brands (`'id`) prove same-universe mixing only — they do **not** keep
memory alive or replace intern/options.

### Safe to omit storage when

1. **Redundant field** — node always owns a ctx-bearing child (`LocalSpace` →
   `Space` → ctx); implement `ctx()` by delegation; no empty-child state without
   another anchor.
2. **Private pure math / scratch** — `DenseRows`, tableau, `BasicMath`, temp
   `Vec<Int>`; never a long-lived public handle without re-wrap.
3. **Export piece IR inside a sealed protocol** — `export` → kernels →
   `import(&Context, Space, pieces)`; names as data (or re-intern on absorb);
   pieces are not fake `Set`s.
4. **Moving memos off math leaves** — not removing context; removes `Cell` from
   shareable cores.

### Not safe

- Public/persistent value with **no** remaining strong path to `CtxInner`.
- **Empty witnesses** with zero children and no stored `Space`/`Context`
  (empty union, empty AST block, bare `Val`/`Id` roots).
- “Brand is enough” (zero-sized; no liveness).
- Intern / `checkpoint` / live options inside ctx-free kernels.
- Stripping ctx to claim `Send` while `Rc`/`RefCell` memos remain.
- Long-lived stripped nodes treated as full universe members without absorb.

### Checklist before deleting a `ctx` field on `T`

1. Strong path: owned `T` still reaches `ContextState`?
2. Empty cases: can `T` exist with zero ctx-bearing children? If yes, keep anchor.
3. `T::ctx()` still correct and cheap?
4. Drop/lifecycle + intern weak tables still sound?
5. Alloc/intern only at edges that have `&Context` / parent handle?
6. Public story still “isl value in a universe,” not a context-free lie?

---

## Safe function skeletons (engine layering)

Illustrative private shapes — adjust names to modules; public API stays branded.

### Types

```text
BasicMath / RelationMath     coeffs + layout (+ SpaceData); no Context, no memos
SpaceData                    arities + name atoms as data; no Context
Space<'id> / Set<'id>        handles; strong path to Context; memos on handle/core edge
```

### Pure kernel — no ctx

```rust
fn remove_redundant_inequalities(b: BasicMath) -> BasicMath { /* rows only */ }
fn basic_is_empty_math(b: &BasicMath) -> bool { /* local tableau scratch */ }
fn intersect_basic_math(a: &BasicMath, b: &BasicMath) -> BasicMath { /* … */ }
```

### Public op — ctx via `self` path only

```rust
impl Set {
    fn detect_equalities(self) -> Self {
        let space = self.space().clone();          // holds ctx
        let pieces = self.export_math()
            .into_iter()
            .map(detect_equalities_math)
            .collect();
        rebuild_set(space, pieces)                 // clear memos on rebuild
    }
    fn ctx(&self) -> &Context { self.space().ctx() } // derived OK if path always exists
}
```

### Binary op — same `'id`, ctx from receiver

```rust
fn intersect(self, other: Set<'id, S>) -> Set<'id, S> {
    let space = align_set_spaces(self.space().clone(), other.space().clone());
    // cartesian/pairwise math on export_math(); rebuild_set(space, out)
}
```

### Export / import boundary

```rust
fn export_math(&self) -> Vec<BasicMath> { /* strip */ }

fn import_set<'id, S>(
    ctx: &Context<'id>,
    space: Space<'id>,
    pieces: Vec<BasicMath>,
) -> Set<'id, S> {
    debug_assert!(/* space.ctx same allocation as ctx */);
    ctx.checkpoint();              // accounting at boundary, not per pivot
    rebuild_set(space, pieces)
}

// later: pieces.par_iter().map(kernel).collect() only if BasicMath is Send
```

### Options / cancel — capture at edge

```rust
fn opts_from_ctx(ctx: &Context<'_>) -> SimplifyOpts { /* read once */ }
fn simplify_basic_math(b: BasicMath, opts: SimplifyOpts) -> BasicMath { /* no ctx */ }

fn coalesce(self) -> Self {
    let opts = opts_from_ctx(self.ctx());
    let space = self.space().clone();
    let pieces = self.export_math()
        .into_iter()
        .map(|b| simplify_basic_math(b, opts))
        .collect();
    rebuild_set(space, pieces)
}
```

### Empty witness — keep anchor

```rust
fn empty(space: SetSpace<'id, S>) -> Set<'id, S> {
    rebuild_set(space.into_space(), Vec::new())  // space carries ctx
}
// never: empty with neither space nor ctx
```

### Redundant field drop (only if child always anchors)

```text
// before: AffInner { ctx, local_space, repr }
// after:  AffInner { local_space, repr }   with ctx() -> local_space.ctx()
```

### Tier‑1 orchestration (flow sketch)

```rust
fn compute_flow_for_sink_math(sink, sources, sched, opts) -> FlowPieceMath { /* no ctx */ }

fn compute_flow(self) -> UnionFlow {
    let ctx = self.ctx().clone();
    let opts = FlowOpts::from_ctx(&ctx);
    let pieces = self.export_sink_math().iter()
        .map(|s| compute_flow_for_sink_math(s, &sources, &sched, opts))
        .collect(); // par_iter later over sinks
    UnionFlow::import(&ctx, pieces)
}
```

### Anti-patterns

- Pure kernel calling `ctx.id` / `checkpoint` / options.
- Public `fn simplify(rows) -> Set<'static>` (no universe).
- Empty handle with no `Space`/`Context`.
- `unsafe impl Send` after deleting only the `ctx` field.
- Second long-lived public lattice of “ctx-free Sets.”

### Skeleton cheat sheet

| Shape | Ctx? |
|---|---|
| `fn kernel(math) -> math` | none |
| `fn opts_from_ctx(ctx) -> Opts` | read once |
| `fn export(&Handle) -> Math` | none on result |
| `fn import(ctx, space, Math) -> Handle` | explicit |
| `fn Handle::op(self, …)` | via space/children |
| `fn empty(space)` | via `space` |
| `fn Context::factory` | `self` |



---

## Id payloads: drop `dyn Any`, split identity from data

**Status:** complete — implementation, behavioral coverage, generated ledgers, and authorities verified.

Core `Id` now contains identity and name data only:

```text
IdInner { ctx, name, token: Option<IdToken> }
IdToken                                      // opaque context-free identity salt
application owner                           // HashMap<IdToken, T>
AST annotation / schedule mark              // stores Id unchanged
```

`IdToken` is a `Copy + Send + Sync` private `NonZeroU64` minted by a non-wrapping process-global
atomic counter. Plain IDs weak-intern by name, named token IDs by `(name, token)`, anonymous token
IDs by token, and plain anonymous IDs remain fresh. `Id` equality and hashing remain allocation
identity.

Payload ownership is explicit and owner-scoped:

```rust
let token = IdToken::fresh();
payloads.insert(token, payload);
let annotation = ctx.id_with_token("loop metadata", token);
let payload = annotation.token().and_then(|key| payloads.get(&key));
```

The registry value can be `T`, `Rc<T>`, or a host borrow such as `&'host T`; core introduces no
`'static` bound. Dropping a registry entry drops its value without invalidating the ID or token.
AST annotations and schedule marks remain monomorphic `Id` fields and recover typed data through
the registry. Core has no global registry or context typemap.

Removed in the clean cutover: `IdUser<T>`, `id_with_user`, `anonymous_id_with_user`,
`Id::user::<T>()`, `IdInner.payload`, and ID-owned `dyn Any`. There are no compatibility aliases.
C `free_user`, raw pointer hash, pointer dump/string parsing, and all `reset_user` operations are
excluded rather than emulated or reinterpreted as token stripping.
