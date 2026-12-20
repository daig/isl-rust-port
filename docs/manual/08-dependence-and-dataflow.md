# Chapter 08 — Dependence & Dataflow Analysis

> **Scope:** High-level multi-statement dataflow (`UnionAccessInfo`, `UnionAccessInfoData`, `ExecutionOrder`, `UnionFlow`, `UnionMap::compute_flow`) and low-level single-sink/single-array generic dataflow (`AccessInfo<T>`, `Flow<T>`, `AccessRestriction`).
> **Signature lookup:** [api-ledger.md](../api-ledger.md#7-dependence--dataflow-analysis).

---

## 1. High-Level Dataflow (`UnionAccessInfo` → `UnionFlow`)

Given memory accesses and an execution order, computes **exact last-write dependences** (for every sink access, finds the lexicographically latest preceding source access touching the same memory element, respecting kills!).

### Inputs
- **`sink: UnionMap`** — Statement instances to accessed array elements (`{ Read[i] -> A[i - 1] }`).
- **`must_source: UnionMap`** — Definite writes (`{ Write[i] -> A[i] }`); earlier writes are shadowed by later must-writes.
- **`may_source: UnionMap`** — Conditional/approximate writes; do **not** shadow earlier writes (both may-writes and earlier must-writes remain possible sources).
- **`kill: UnionMap`** — Definite overwrites/kills that block earlier sources without themselves producing dependence edges.
- **`order: ExecutionOrder`** — Mutually exclusive execution order:
  - `ExecutionOrder::Schedule(Schedule)` (via `.set_schedule(&schedule)`) — preferred when you already have a schedule tree.
  - `ExecutionOrder::ScheduleMap(UnionMap)` (via `.set_schedule_map(&map)`) — flat schedule map `{ S[i] -> [i] }`.

Construct via builder (`UnionAccessInfo::from_sink(&sink).set_must_source(...).set_schedule(...)`) or struct-update syntax (`UnionAccessInfo::new(UnionAccessInfoData { sink, ..UnionAccessInfoData::from_sink(&sink) })`), then call `.compute_flow()? -> UnionFlow` (`LimitResult<UnionFlow>`).

### Outputs on `UnionFlow` (Know the `full_*` vs Default Distinction!)

| Getter | Relation Space | Semantics |
|---|---|---|
| `must_dependence()` | `{ Source[...] -> Sink[...] }` | Exact definite dependences (array element projected out). |
| `may_dependence()` | `{ Source[...] -> Sink[...] }` | **Inclusive** may dependences (includes `must_dependence()`!). |
| `full_must_dependence()` | `{ [Source[...] -> Array[...]] -> Sink[...] }` | Retains the accessed array element wrapped in the domain! |
| `full_may_dependence()` | `{ [Source[...] -> Array[...]] -> Sink[...] }` | Inclusive may dependences with wrapped array element. |
| `full_non_must_dependence()` | `{ [Source[...] -> Array[...]] -> Sink[...] }` | Strictly non-must (may-only) dependences with wrapped array element. |
| `must_no_source()` | `{ Sink[...] -> Array[...] }` | Sink accesses guaranteed to have **no** preceding must- or may-source (live-in reads!). |
| `may_no_source()` | `{ Sink[...] -> Array[...] }` | Sink accesses that *might* have no preceding source (includes `must_no_source()`!). |
| `non_must_no_source()` | `{ Sink[...] -> Array[...] }` | Sink accesses with no must-source that *do* have a possible may-source. |

> **Shortcut for simple cases:** `sink.compute_flow(must_source, may_source, schedule_map)? -> UnionFlow` on `UnionMap` runs directly without building `UnionAccessInfo`.

```rust
use isl::{Context, IslResult, UnionAccessInfo};

let ctx = Context::new();
let reads = ctx.read_union_map("[N] -> { S[i] -> A[i - 1] : 0 <= i < N }")?;
let writes = ctx.read_union_map("[N] -> { S[i] -> A[i] : 0 <= i < N }")?;
let order = ctx.read_union_map("[N] -> { S[i] -> [i] }")?;

let flow = UnionAccessInfo::from_sink(&reads)
    .set_must_source(&writes)
    .set_schedule_map(&order)
    .compute_flow()?;

// RAW flow dependence: S[i] writes A[i], read by S[i + 1]:
assert!(flow
    .must_dependence()
    .is_equal(ctx.read_union_map("[N] -> { S[i] -> S[i + 1] : 0 <= i < N - 1 }")?)?);

// Live-in read at i = 0 (reads A[-1] with no prior write):
assert!(flow
    .must_no_source()
    .is_equal(ctx.read_union_map("[N] -> { S[0] -> A[-1] : N >= 1 }")?)?);
# Ok::<(), isl::IslError>(())
```

### Computing All Classical Dependences (RAW, WAW, WAR)
- **RAW (Flow):** `sink = reads`, `must_source = must_writes`, `may_source = may_writes`.
- **WAW (Output):** `sink = all_writes`, `must_source = must_writes`, `may_source = may_writes`.
- **WAR (Anti):** `sink = all_writes`, `may_source = reads`, `kill = must_writes` (using `reads` as `may_source` ensures *every* intermediate read since the previous write creates a WAR edge, while `kill = must_writes` stops older reads across an intervening overwrite!).

---

## 2. Low-Level Typed Dataflow (`AccessInfo<T>` → `Flow<T>`)

For single-array / single-sink dependence analysis with custom lexical loop-level comparison (`isl_access_info` equivalent), Rust replaces C's `void *sink_user`/`void *source_user` with a generic payload `T`:

- **`AccessInfo::new(sink: Map, payload: T, level_before)`**
  - `level_before: impl Fn(&T, &T) -> usize + 'static`: returns **`2 * shared_depth + 1`** if `first` textually precedes `second` at their innermost shared loop depth `shared_depth`, or **`2 * shared_depth`** otherwise!
  - Precondition: all sources added via `.add_source(&map, must, payload)` **must share the same array range space as `sink`** (panics otherwise).
  - Optional callbacks: `.set_coscheduled(|a, b| ...)` and `.set_restrict(|src_map, sink_set, src_payload, must| -> LimitResult<AccessRestriction>)`.
- **`AccessRestriction`:**
  - `AccessRestriction::None` / `Empty`
  - `AccessRestriction::Input(source_set, sink_set)` — restricts candidates/sinks *before* lexicographic max optimization.
  - `AccessRestriction::Output(source_set)` — filters selected last sources *after* optimization.
- **`Flow<T>` outputs:**
  - `for (dep_map, is_must, payload) in &flow` (`IntoIterator` / `flow.iter()`) or `flow.foreach(...)`.
  - `flow.no_source(must: bool)? -> Map`.

```rust
use isl::{AccessInfo, Context, IslResult};

let ctx = Context::new();
let sink = ctx.read_map("{ R[i] -> A[i] : 0 <= i < 4 }")?;
let src = ctx.read_map("{ W[i] -> A[i] : 0 <= i < 4 }")?;

// Shared loop depth = 1; "W" textually precedes "R" => 2*1 + 1 = 3:
let flow = AccessInfo::new(sink, "R", |a, b| if *a == "W" && *b == "R" { 3 } else { 2 })
    .add_source(&src, true, "W")
    .compute_flow()?;

let deps: Vec<_> = flow.iter().collect();
assert_eq!(deps.len(), 1);
assert!(deps[0].1); // must dependence
assert_eq!(*deps[0].2, "W");
assert!(deps[0].0.is_equal(ctx.read_map("{ W[i] -> R[i] : 0 <= i < 4 }")?)?);
# Ok::<(), isl::IslError>(())
```
