# Chapter 09 — Schedules, Schedule Trees, Scheduler & Transforms

> **Scope:** `ScheduleConstraints` (validity, proximity, coincidence, tagged conditional validity, Pluto vs Feautrier), `Schedule`, declarative `ScheduleSpec` / `BandSpec`, `ScheduleNode` zipper & `ScheduleNodeView`, `.at(path)`, band transforms (`band_tile`, `band_split`, `band_scale*`, `band_shift`, `band_sink`), tree transforms (`group`, `graft_*`, `order_*`, `sequence_splice*`, `pullback_*`, `strip_id_tokens`), `walk_top_down`, and `ScheduleError`.
> **Signature lookup:** [api-ledger.md](../api-ledger.md#8-schedules-scheduler--tree-transforms).

---

## 1. Computing Schedules (`ScheduleConstraints` → `Schedule`)

`ScheduleConstraints` encodes a polyhedral scheduling problem on a `domain: UnionSet`:

| Field / Setter | Meaning |
|---|---|
| `domain` (`on_domain(&dom)`) | Statement instances to schedule. |
| `context` (`set_context(&ctx_set)`) | Parameter constraints (`Set` in parameter space) assumed true. |
| `validity` (`set_validity(&dep)`) | **Hard legality constraints:** for every `(x -> y)` in `validity`, `schedule(x) ≺ schedule(y)` (or `≼` inside a band before being carried). |
| `proximity` (`set_proximity(&prox)`) | **Soft locality objective:** minimize `schedule(y) - schedule(x)` (Pluto-style communication/reuse minimization). |
| `coincidence` (`set_coincidence(&coinc)`) | **Parallelism constraints:** band member `k` is marked coincident (`band_member_is_coincident(k) == true`) iff every pair in `coincidence` active at that band has distance `0` on member `k` (and outer members). |
| `condition` + `conditional_validity` (`set_conditional_validity_pair(&cond, &val)`) | **Tagged conditional validity protocol (below).** |

### Tagged Conditional Validity Protocol (Mini-DSL)
Conditional validity models dependences that only need to be respected *if* another condition is violated (used for live-range reordering / expansion):
- Both `condition` and `conditional_validity` are **tagged relations** of shape `{ [S[i] -> tag_s[]] -> [T[j] -> tag_t[]] }` (wrapped domain and range tuples!).
- If the schedule violates a tagged edge in `condition`, it **must** respect all edges in `conditional_validity` sharing the same tags.
- `constraints.apply(&mapping)?` transforms `domain` and both endpoints of all relations while **preserving tags** on `condition` and `conditional_validity`!

### Scheduler Execution & Error Handling
- `constraints.compute_schedule() -> ScheduleResult<Schedule>` (shortcut: `domain.compute_schedule(&validity, &proximity)`).
- Returns **`Err(ScheduleError::CannotCarryDependences)`** if validity dependences form an unbreakable cycle or no affine schedule exists under current bounds (`schedule_max_coefficient`, `schedule_algorithm`), or **`Err(ScheduleError::Limit(_))`** on quota/cancellation.
- **Key `ContextOptions`:** `schedule_algorithm` (`Isl` vs `Feautrier`), `schedule_outer_coincidence`, `schedule_maximize_coincidence`, `schedule_maximize_band_depth`, `schedule_serialize_sccs`, `schedule_whole_component`, `schedule_max_coefficient`, `schedule_max_constant_term`.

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

---

## 2. Schedule Tree Structural Invariants (Read Carefully!)

Every `Schedule` is a persistent immutable tree navigated via a consuming zipper cursor `ScheduleNode`:

- **Root:** Almost always `ScheduleNodeKind::Domain` (or `Extension` for grafted subtrees). Depth `0` is the root.
- **Children of `Sequence` and `Set` are ALWAYS `Filter` nodes!**
  - This is the #1 indexing trap in ISL: if root (`Domain`, depth 0) has a `Sequence` child (depth 1), branch `k`'s filter is at `[0, k]` (depth 2), and the first node *inside* branch `k` (e.g. a `Band`) is at **`[0, k, 0]`** (depth 3)!
- **Leaves:** Every branch terminates in a `ScheduleNodeKind::Leaf` node.
- **Exhaustive borrowed inspection:** `match node.view()` yields `ScheduleNodeView<'_>` (`Band { partial_schedule, permutable, coincident, ast_loop_types, isolate_ast_loop_types, ast_build_options }`, `Context`, `Domain`, `Expansion`, `Extension`, `Filter`, `Guard`, `Leaf`, `Mark`, `Sequence`, `Set`).
- **Navigation:**
  - Consuming moves (`self -> Self`): `first_child()`, `child(i)`, `grandchild(i, j)`, `parent()`, `grandparent()`, `ancestor(n)`, `root()`, `next_sibling()`, `previous_sibling()`, `at(path)`.
  - Non-consuming: `schedule.root()`, `schedule.at([0, 1, 0])`, `node.child_at(i)`, `node.ancestors()` (double-ended iterator from root down to parent), `node.schedule() -> &Schedule`.
- **Tree traversal with pruning & early exit:**
  - `schedule.walk_top_down(|node| ControlFlow::Continue(Walk::Descend | Walk::SkipChildren) | ControlFlow::Break(val))` (and `try_walk_top_down` for fallible/limit-checked closures).
  - `node.map_descendant_bottom_up(|n| Ok(n))` / `schedule.map_schedule_node_bottom_up(...)` for persistent tree rewrites.

---

## 3. Declarative Schedule Construction (`ScheduleSpec` & `BandSpec`)

Instead of chaining imperative cursor insertions, construct full schedule trees declaratively with `ScheduleSpec` and `Schedule::from_spec(&domain, spec)?`:

- `ScheduleSpec::sequence([(filter1, subtree1), (filter2, subtree2)])` and `ScheduleSpec::set(...)` **enforce the `Filter`-child invariant by type**!
- `ScheduleSpec::band(&partial, child)` or `ScheduleSpec::band_with_options(&partial, BandSpec { permutable: true, coincident: vec![true], .. }, child)`.
- Also `context`, `guard`, `filter`, `mark`, `expansion`, `extension`, `leaf`.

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
                BandSpec { permutable: true, coincident: vec![true], ..BandSpec::default() },
                Spec::leaf(),
            ),
        ),
        (f_b, Spec::band(&p_b, Spec::leaf())),
    ]),
)?;

// Path [0] = Sequence, [0, 1] = Filter(B), [0, 1, 0] = Band(B):
let b_band = sched.at([0, 1, 0]);
assert_eq!(b_band.band_n_member(), 1);
let c = AstBuild::new(&ctx).node_from_schedule(&sched)?.to_c_str()?;
assert!(c.contains("A(") && c.contains("B("));
# Ok::<(), isl::IslError>(())
```

---

## 4. Band & Tree Transformations

### Band Transformations (on a `Band` `ScheduleNode`)
- **`band_tile(&sizes: &MultiVal)?`** — Splits a `d`-dimensional band into an outer tile band + inner point band!
  - `sizes` must be a `MultiVal` in **`band.band_partial_schedule().set_space()`** with positive integer entries.
  - Controlled by `ctx.tile_scale_tile_loops()` (default `true`: tile iterator steps by `size`) and `ctx.tile_shift_point_loops()` (default `true`: point iterator runs `0 <= p < size`).
  - Returns cursor positioned at the **outer tile band** (point band is at `.first_child()`).
- **`band_split(pos)?`** — Splits a band of width `n` into outer `[0..pos]` and inner `[pos..n]`.
- **`band_scale(&factors)?`**, **`band_scale_down(&factors)?`**, **`band_mod(&factors)?`**, **`band_shift(&shift)?`**.
- **`band_sink()?`** — Sinks a band past an immediate `Sequence`/`Set` child (distributing it into each branch).
- **`band_gist(&context)?`** — Simplifies the band's partial schedule using `context`.
- **Loop generation attributes (Tier 1 infallible):**
  - `band_set_permutable(bool)`, `band_member_set_coincident(i, bool)`
  - `band_member_set_ast_loop_type(i, AstLoopType::{Default, Atomic, Unroll, Separate})`
  - `band_member_set_isolate_ast_loop_type(i, AstLoopType)`
  - `band_set_ast_build_options(&union_set)` (e.g. `{ isolate[[] -> [i]] : ... }`).

### Tree Transformations & Queries
- **Insertions (before current node):** `insert_partial_schedule`, `insert_context`, `insert_guard`, `insert_filter`, `insert_mark`, `insert_sequence`, `insert_set`, `insert_expansion`, `insert_extension`.
- **Structural edits:** `delete()`, `cut()`, `group(id)` (introduces an `Expansion` grouping a subtree into a macro-statement!), `graft_before(&other)`, `graft_after(&other)`, `order_before(&filter)`, `order_after(&filter)`, `sequence_splice_child(pos)`, `sequence_splice_children()`, `pullback_union_pw_multi_aff(&pma)`, `expand(&contraction, &expansion)`, `strip_id_tokens()` (strips `IdToken`s across tuple/param IDs while keeping names).
- **Schedule queries:**
  - `schedule.map()? -> UnionMap` — flattens the full schedule tree into a `UnionMap` (errors with `ScheduleError::ExtensionSubtreeSchedule` if the tree contains `Extension` nodes).
  - `node.domain()? -> UnionSet` — active domain reaching `node`.
  - `node.prefix_schedule_union_map()?` / `prefix_schedule_multi_union_pw_aff()?` / `prefix_schedule_union_pw_multi_aff()?` / `prefix_schedule_relation()?` — schedule of all ancestor bands above `node`.
  - `node.subtree_schedule_union_map()?` — schedule below `node`.
  - `node.shared_ancestor(&other)?` — lowest common ancestor of two cursors in the same schedule.
- **Anchored subtree errors (`ScheduleError`):** Deleting/inserting/transforming a band above an `Extension` or `Expansion` node anchored to outer schedule dimensions returns `ScheduleError::AnchoredBandDelete` / `AnchoredBandInsert` / `AnchoredBandTransform` / `AnchoredDomainGraft`.
