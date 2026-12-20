# Chapter 10 — Dependence & Dataflow Analysis

Before a compiler can reorder, fuse, or parallelize loops, it must know **which iterations depend on which**. `isl`'s exact dataflow engine solves this precisely: for every read (sink), it finds the *exact* last write (source) that touched the same memory location—accounting for overwriting (`kill`s) and uncertain accesses (`may_source`).

---

## 1. High-Level Dataflow: `UnionAccessInfo` → `UnionFlow`

You describe a dataflow query with four relations and an execution order:

```text
  sink (e.g. reads)   ──┐
  must_source (writes) ──┼──► UnionAccessInfo::compute_flow()? ──► UnionFlow
  may_source (cond.)   ──┤                                          ├─ must_dependence()
  kill (overwrites)    ──┤                                          ├─ may_dependence()
  schedule / map       ──┘                                          ├─ full_*_dependence()
                                                                    └─ *_no_source()
```

- **`must_source`** represents definite writes: a later must-write **shadows** earlier writes to the same element.
- **`may_source`** represents conditional or approximate writes: they do **not** shadow earlier writes.
- **`kill`** represents definite overwrites that block earlier sources without producing dependence edges themselves.
- **Execution order** is either `.set_schedule(&schedule)` (preferred when you already have a `Schedule` tree) or `.set_schedule_map(&map)` (for a flat schedule map `{ S[i] -> [i] }`).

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

// RAW flow dependence: S[i] writes A[i], read by S[i + 1]
assert!(flow
    .must_dependence()
    .is_equal(ctx.read_union_map("[N] -> { S[i] -> S[i + 1] : 0 <= i < N - 1 }")?)?);

// Live-in read: S[0] reads A[-1], which was never written in the loop nest
assert!(flow
    .must_no_source()
    .is_equal(ctx.read_union_map("[N] -> { S[0] -> A[-1] : N >= 1 }")?)?);
# Ok::<(), isl::IslError>(())
```

---

## 2. Computing RAW, WAW, and WAR Dependences

All three classical dependence kinds come from calling `UnionAccessInfo` with different roles:

| Dependence Kind | `sink` | `must_source` | `may_source` | `kill` |
|---|---|---|---|---|
| **RAW (Flow)** | `reads` | `must_writes` | `may_writes` | *(optional)* |
| **WAW (Output)** | `all_writes` | `must_writes` | `may_writes` | *(optional)* |
| **WAR (Anti)** | `all_writes` | *(empty)* | `reads` | `must_writes` |

*(For WAR, putting `reads` in `may_source` ensures **every** intermediate read since the last write produces an edge, while `kill = must_writes` stops older reads across an intervening overwrite.)*

---

## 3. Default vs. `full_*` Getters on `UnionFlow`

| Getter | Shape | Meaning |
|---|---|---|
| `must_dependence()` | `{ Source -> Sink }` | Exact definite dependences (array element stripped) |
| `may_dependence()` | `{ Source -> Sink }` | **Inclusive** may dependences (includes `must_dependence()`) |
| `full_must_dependence()` | `{ [Source -> Array] -> Sink }` | Keeps the wrapped array element in the domain |
| `full_may_dependence()` | `{ [Source -> Array] -> Sink }` | Inclusive may dependences with wrapped array element |
| `full_non_must_dependence()` | `{ [Source -> Array] -> Sink }` | Strictly may-only dependences with wrapped array element |
| `must_no_source()` | `{ Sink -> Array }` | Guaranteed live-in reads (no prior must- or may-source) |
| `may_no_source()` | `{ Sink -> Array }` | Possibly live-in reads (includes `must_no_source()`) |

Use **`full_*_dependence()`** whenever you need per-array-element precision or tagged conditional validity in the scheduler ([Chapter 11](11-schedules-and-scheduler.md)).

---

## 4. Low-Level Typed Dataflow: `AccessInfo<T>` → `Flow<T>`

> **For C `isl` Users:** `AccessInfo<T>` replaces C's `isl_access_info` and its untyped `void *id` payloads with a generic Rust type `T`.

Use `AccessInfo<T>` for single-array / single-sink queries where you provide a custom `level_before(&a, &b) -> usize` callback:

- Return **`2 * shared_depth + 1`** if `a` textually precedes `b` at their innermost shared loop depth `shared_depth`.
- Return **`2 * shared_depth`** otherwise.

All sources added with `.add_source(&map, must, payload)` must share the same array range space as `sink`.

```rust
use isl::{AccessInfo, Context, IslResult};

let ctx = Context::new();
let sink = ctx.read_map("{ R[i] -> A[i] : 0 <= i < 4 }")?;
let src = ctx.read_map("{ W[i] -> A[i] : 0 <= i < 4 }")?;

// Shared loop depth = 1; "W" textually precedes "R" => 2 * 1 + 1 = 3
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
