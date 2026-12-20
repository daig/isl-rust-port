# Chapter 11 — Schedule Trees & the Polyhedral Scheduler

Once you know the dependences between statement instances, the **scheduler** computes a legal, cache-friendly execution order—represented as an immutable **schedule tree** (`Schedule`). You can also build schedule trees declaratively with **`ScheduleSpec`**, navigate them with **`.at(path)`**, and transform them (for example, by **tiling** a loop band).

---

## 1. Anatomy of a Schedule Tree

A `Schedule` is a persistent tree whose root is almost always a **`Domain`** node and whose leaves are **`Leaf`** nodes:

```mermaid
flowchart TD
    D["Domain: { A[i]; B[i] }\npath: []"] --> Seq["Sequence\npath: [0]"]
    Seq --> FA["Filter: { A[i] }\npath: [0, 0]"]
    Seq --> FB["Filter: { B[i] }\npath: [0, 1]"]
    FA --> BA["Band: [{ A[i] -> [i] }]\npath: [0, 0, 0]"]
    FB --> BB["Band: [{ B[i] -> [i] }]\npath: [0, 1, 0]"]
    BA --> LA["Leaf"]
    BB --> LB["Leaf"]
```

> **Common Pitfall (The `Filter`-Child Invariant):**
> Children of `Sequence` and `Set` nodes are **always `Filter` nodes**. That means inside a `Sequence` at `[0]`, the second branch's filter is at `[0, 1]`, and the first `Band` *inside* that branch is at **`[0, 1, 0]`**!

---

## 2. Computing a Schedule Automatically (`ScheduleConstraints`)

Feed your domain and constraints into `ScheduleConstraints`:

| Setter | Role |
|---|---|
| `on_domain(&dom)` | Statement instances to schedule |
| `set_context(&ctx_set)` | Known parameter constraints |
| `set_validity(&dep)` | **Hard legality:** every `(x -> y)` must satisfy `sched(x) ≺ sched(y)` |
| `set_proximity(&prox)` | **Soft locality:** minimize distance `sched(y) - sched(x)` |
| `set_coincidence(&coinc)` | **Parallelism:** marks band members coincident when all active edges have distance `0` |
| `set_conditional_validity_pair(&cond, &val)` | **Tagged conditional validity** (wrapped `[stmt -> tag]` relations) |

Choose between the two scheduling algorithms via `ctx.set_schedule_algorithm(...)`:
- **`ScheduleAlgorithm::Isl`** *(default)* — Pluto-style, prioritizes permutable bands and locality (great for tiling).
- **`ScheduleAlgorithm::Feautrier`** — greedy minimum-latency schedule (good for exposing outer parallelism).

```rust
use isl::{Context, IslResult, ScheduleConstraints, ScheduleNodeKind};

let ctx = Context::new();
let domain = ctx.read_union_set("[N] -> { S[i, j] : 0 <= i < N and 0 <= j < N }")?;
let validity = ctx.read_union_map(
    "[N] -> { S[i, j] -> S[i + 1, j] : 0 <= i < N - 1 and 0 <= j < N; \
              S[i, j] -> S[i, j + 1] : 0 <= i < N and 0 <= j < N - 1 }",
)?;

let sched = ScheduleConstraints::on_domain(&domain)
    .set_validity(&validity)
    .set_proximity(&validity)
    .compute_schedule()?;

let band = sched.at([0]);
assert_eq!(band.kind(), ScheduleNodeKind::Band);
assert_eq!(band.band_n_member(), 2);
assert!(band.band_is_permutable());
# Ok::<(), isl::IslError>(())
```

If validity dependences form an unbreakable cycle (or exceed `schedule_max_coefficient`), `compute_schedule()` returns **`Err(ScheduleError::CannotCarryDependences)`**.

---

## 3. Building Schedule Trees Declaratively (`ScheduleSpec`)

When you already know the loop structure you want—or when you're building tests and transformations—**`Schedule::from_spec`** is far cleaner and safer than imperative cursor insertions. `ScheduleSpec::sequence` and `ScheduleSpec::set` **enforce the `Filter`-child invariant by construction**:

```rust
use isl::{AstBuild, BandSpec, Context, IslResult, MultiUnionPwAff, Schedule, ScheduleSpec as Spec};

let ctx = Context::new();
let domain = ctx.read_union_set("{ A[i] : 0 <= i < 4; B[i] : 0 <= i < 4 }")?;
let f_a = ctx.read_union_set("{ A[i] }")?;
let f_b = ctx.read_union_set("{ B[i] }")?;
let p_a = MultiUnionPwAff::from_union_map(ctx.read_union_map("{ A[i] -> [i] }")?)?.unwrap();
let p_b = MultiUnionPwAff::from_union_map(ctx.read_union_map("{ B[i] -> [i] }")?)?.unwrap();

let sched = Schedule::from_spec(
    &domain,
    Spec::sequence([
        (
            f_a,
            Spec::band_with_options(
                &p_a,
                BandSpec {
                    permutable: true,
                    coincident: vec![true],
                    ..BandSpec::default()
                },
                Spec::leaf(),
            ),
        ),
        (f_b, Spec::band(&p_b, Spec::leaf())),
    ]),
)?;

// Path [0] = Sequence, [0, 1] = Filter(B), [0, 1, 0] = Band(B)
let b_band = sched.at([0, 1, 0]);
assert_eq!(b_band.band_n_member(), 1);

let c = AstBuild::new(&ctx).node_from_schedule(&sched)?.to_c_str()?;
assert!(c.contains("A(") && c.contains("B("));
# Ok::<(), isl::IslError>(())
```

---

## 4. Tiling a Permutable Band (`band_tile`)

One of the classic polyhedral optimizations is **loop tiling** (blocking iteration space into cache-sized chunks):

```text
  Original 8x8 loop            2x2 tiled loop (4x4 tiles of 2x2 points)
  j                            j
  7 | . . . . . . . .          7 | . . | . . | . . | . .
  6 | . . . . . . . .          6 | . . | . . | . . | . .
  5 | . . . . . . . .          --+-----+-----+-----+----
  4 | . . . . . . . .          5 | . . | . . | . . | . .
  ...                          ...
```

Call **`band.band_tile(&sizes)?`** where `sizes` is a `MultiVal` living in **`band.band_partial_schedule().set_space()`**:

- Returns a cursor at the **outer tile band** (the inner point band is at `.first_child()`).
- Controlled by two `ContextOptions`:
  - `tile_scale_tile_loops` *(default `true`)* — tile loop steps by tile size.
  - `tile_shift_point_loops` *(default `true`)* — point loop starts at `0` (`0 <= p < size`).

```rust
use isl::{AstBuild, Context, IslResult, MultiVal, Schedule, ScheduleSpec};

let ctx = Context::new();
let domain = ctx.read_union_set("{ S[i, j] : 0 <= i < 8 and 0 <= j < 8 }")?;
let band = ctx.read_multi_union_pw_aff("[{ S[i, j] -> [(i)] }, { S[i, j] -> [(j)] }]")?;
let sched = Schedule::from_spec(&domain, ScheduleSpec::band(band, ScheduleSpec::leaf()))?;

let node = sched.at([0]);
let sizes = MultiVal::from_iter(
    node.band_partial_schedule().set_space(),
    [ctx.val(4), ctx.val(4)],
);
let tiled = node.band_tile(&sizes)?.schedule().clone();
assert_eq!(tiled.at([0]).band_n_member(), 2);     // outer tile band
assert_eq!(tiled.at([0, 0]).band_n_member(), 2);  // inner point band

let c = AstBuild::new(&ctx).node_from_schedule(&tiled)?.to_c_str()?;
assert!(c.contains("c0 += 4"));
assert!(c.contains("c2 <= 3"));
# Ok::<(), isl::IslError>(())
```

---

## 5. Inspecting & Walking Schedule Trees

- **Zero-copy pattern matching:** `match node.view()` gives `ScheduleNodeView<'_>` (`Band`, `Context`, `Domain`, `Expansion`, `Extension`, `Filter`, `Guard`, `Leaf`, `Mark`, `Sequence`, `Set`).
- **Top-down traversal with pruning:** `schedule.walk_top_down(|node| ControlFlow::Continue(Walk::Descend | Walk::SkipChildren) | ControlFlow::Break(val))` (or `try_walk_top_down` for fallible closures).
- **Bottom-up rewriting:** `node.map_descendant_bottom_up(|n| Ok(n))`.
- **Other common transforms:** `band_split(pos)`, `band_scale`, `band_shift`, `band_sink`, `band_gist`, `group(id)`, `graft_before` / `graft_after`, `order_before` / `order_after`, `delete()`, `cut()`.
