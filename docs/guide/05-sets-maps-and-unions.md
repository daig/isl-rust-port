# Chapter 5 — Sets, Maps & Unions

Sets and maps are the workhorses of `isl`. This chapter helps you pick the right disjunction level, master relational composition without inverting directions, understand `project_out` vs. `eliminate`, and avoid the subtle trap of `plain_*` predicates.

---

## 1. Which Relation Type Should I Use?

`isl` organizes sets and maps into a **three-level disjunction hierarchy**:

```mermaid
flowchart TD
    Q1{"Single convex conjunction\n(no 'or' branches)?"}
    Q1 -- Yes --> B["BasicSet / BasicMap\n(fastest, single polytope)"]
    Q1 -- No --> Q2{"All pieces live in the\nsame tuple space (e.g. S[i,j])?"}
    Q2 -- Yes --> S["Set / Map\n(finite union in 1 space)"]
    Q2 -- No --> U["UnionSet / UnionMap\n(multiple statements / arrays)"]
```

| Level | Set | Map | Intuition |
|---|---|---|---|
| **Single convex** | `BasicSet` | `BasicMap` | One loop nest, no branches, e.g. `{ [i, j] : 0 <= i, j < 4 }`. |
| **Single-space union** | `Set` | `Map` | One statement whose iteration domain has a gap or `or`, e.g. `{ S[i] : 0 <= i < 3 or 5 <= i < 8 }`. |
| **Multi-space union** | `UnionSet` | `UnionMap` | An entire program with many statements `S`, `T` and arrays `A`, `B`. |

Visually, the difference between a `BasicSet` and a `Set` is convexity:

```text
  BasicSet (convex triangle)        Set (union of two disjoint boxes)
  j                                 j
  3 | *                             3 |           * *
  2 | * *                           2 |           * *
  1 | * * *                         1 | * *
  0 | * * * *                       0 | * *
    +----------- i                    +--------------- i
      0 1 2 3                           0 1 2 3 4 5
```

- **Up-convert** cheaply with `Set::from_basic_set`, `UnionSet::from_set`, `UnionMap::from_map`, etc.
- **Down-convert** with `union_set.extract_set(space)` (returns empty if absent) or `union_set.as_set()?` (panics if more than one space is present—check `isa_set()` first).
- **Iterate** natively with `for bset in &set`, `for bmap in &map`, `for s in &union_set`, and `for m in &union_map`.

---

## 2. Boolean & Relational Algebra

All core Presburger operations are **Tier 2 (`LimitResult<T>`)** and accept `impl Borrow<T>` on secondary arguments.

### Boolean Operations
- `a.intersect(&b)?` — $A \cap B$
- `a.union(&b)?` — $A \cup B$ *(use `union_disjoint` when you already know they don't overlap!)*
- `a.subtract(&b)?` — $A \setminus B$
- `a.complement()?` — $\mathbb{Z}^n \setminus A$
- `a.intersect_params(&params)?` — restrict parameter values

### Composition Direction (Read Once, Remember Forever)

The most common directional mistake in polyhedral code is composing maps backwards. In `isl`, **`apply_range` composes left-to-right**:

```text
  m1:  x ──► y
  m2:         y ──► z
  ───────────────────────
  m1.apply_range(&m2):  x ──► z    (first m1, then m2 — i.e., m2 ∘ m1)
```

- `set.apply(&map)?` — forward image: $\{ y \mid \exists x \in S: (x, y) \in M \}$.
- `m1.apply_range(&m2)?` — forward composition: apply `m1`, then `m2`.
- `m1.apply_domain(&m2)?` — transforms the *domain* keys of `m1` through `m2`: $\{ z \to y \mid \exists x: (x, z) \in M_2 \land (x, y) \in M_1 \}$ (same as `m2.reverse().apply_range(&m1)`).
- `map.reverse()` — swaps domain and range ($R^{-1}$, **Tier 1 infallible**!).
- `map.domain()?` / `map.range()?` — projects out range or domain dimensions.

```rust
use isl::{Context, IslResult};

let ctx = Context::new();
let domain = ctx.read_set("{ S[i] : 0 <= i < 8 }")?;
let shift = ctx.read_map("{ S[i] -> S[i + 1] }")?;
let read_a = ctx.read_map("{ S[i] -> A[2*i] }")?;

// Image of domain under shift:
let shifted = domain.apply(&shift)?;
assert!(shifted.is_equal(ctx.read_set("{ S[i] : 1 <= i < 9 }")?)?);

// Left-to-right: shift first, then read_a => S[i] -> A[2*(i+1)]
let composed = shift.clone().apply_range(&read_a)?;
assert!(composed.is_equal(ctx.read_map("{ S[i] -> A[2*i + 2] }")?)?);

// Transform the domain keys of read_a through shift:
let reindexed = read_a.apply_domain(&shift)?;
assert!(reindexed.is_equal(ctx.read_map("{ S[i] -> A[2*(i - 1)] }")?)?);
# Ok::<(), isl::IslError>(())
```

---

## 3. Deltas (Dependence Distances) & Lexicographic Order

Two operations appear constantly in dependence analysis and scheduling:

- **`map.deltas()?`** computes **distance vectors** $\{ y - x \mid (x, y) \in M \}$ for a map whose domain and range share the same space.
  > **Common Pitfall:** `deltas()` **preserves the shared tuple name**! For `{ S[i, j] -> S[i + 1, j - 1] }`, `.deltas()?` returns **`{ S[1, -1] }`**, not anonymous `{ [1, -1] }`.
- **Lexicographic order relations** compare tuples left-to-right (`(0, 5) < (1, 0)`):
  - `Map::lex_lt(&set_space)?` (and `lex_le`, `lex_gt`, `lex_ge`) builds `{ x -> y : x << y }`.
  - `union_map.lex_lt_at_multi_union_pw_aff(&schedule)?` filters pairs `(x -> y)` where `schedule(x) << schedule(y)`—a fast way to check whether a schedule carries a dependence!

```rust
use isl::{Context, IslResult};

let ctx = Context::new();
let dep = ctx.read_map("{ S[i, j] -> S[i + 1, j - 1] : 0 <= i < 10 and 1 <= j < 10 }")?;
let dist = dep.deltas()?;
assert!(dist.is_equal(ctx.read_set("{ S[1, -1] }")?)?);

let sched = ctx.read_multi_union_pw_aff("[{ S[i] -> [i] }]")?;
let pairs = ctx.read_union_map("{ S[i] -> S[j] : 0 <= i, j < 4 }")?;
let forward = pairs.lex_lt_at_multi_union_pw_aff(&sched)?;
assert!(forward.is_equal(ctx.read_union_map("{ S[i] -> S[j] : 0 <= i < j < 4 }")?)?);
# Ok::<(), isl::IslError>(())
```

---

## 4. `project_out` vs. `eliminate`

Both operations existentially quantify out a range of dimensions, so they are easy to confuse:

| Method | Space Arity After Call | Result on `{ [i, j] : 0 <= i < 10 and i <= j < 10 }` (dim 1) |
|---|---|---|
| `project_out(SetDim::Set, 1, 1)?` | **Shrinks** (2D → 1D) | `{ [i] : 0 <= i < 10 }` |
| `eliminate(SetDim::Set, 1, 1)?` | **Unchanged** (stays 2D) | `{ [i, j] : 0 <= i < 10 }` (`j` is now unconstrained!) |

Use `project_out` when you want a lower-dimensional set (e.g., projecting a loop nest onto its outer loop). Use `eliminate` when you must keep the same space so you can intersect or union with other objects in that space.

To restrict a single dimension without removing it, use `fix_si`, `fix_val`, `lower_bound_si`, `upper_bound_si`, or `equate`.

---

## 5. Exact Predicates vs. `plain_*` Fast Paths

`isl` offers two families of boolean queries:

1. **`plain_*` methods** (`plain_is_empty`, `plain_is_universe`, `plain_is_equal`, `plain_is_single_valued`, `plain_is_injective`): **O(1) syntactic checks**. They are **sound one-sided approximations**—if `plain_is_empty()` returns `true`, the set is definitely empty; if it returns `false`, it means *"I don't know without calling the solver."*
2. **Exact methods** (`is_empty()?`, `is_equal(&b)?`, `is_subset(&b)?`, `is_disjoint_from(&b)?`, `is_bijective()?`, `is_translation()?`, `contains_point(&pt)?`): invoke exact Presburger decision procedures and return **`LimitResult<bool>`**.

> **Common Pitfall (`Set::is_disjoint` vs `is_disjoint_from`):**
> On `Set` and `Map`, **`set.is_disjoint()` takes zero arguments** and checks whether the set's internal `BasicSet` disjuncts are pairwise disjoint!
> For **binary disjointness** ($A \cap B = \emptyset$), always call **`a.is_disjoint_from(&b)?`** (available on all 6 relation types).

```rust
use isl::{Context, IslResult};

let ctx = Context::new();
// Empty over the integers, even though it has rational solutions (i = 0.75):
let empty_int = ctx.read_set("{ [i] : 2*i > 1 and 2*i < 2 }")?;
assert!(empty_int.is_empty()?);

let a = ctx.read_set("{ [i] : 0 <= i < 5 }")?;
let b = ctx.read_set("{ [i] : 5 <= i < 10 }")?;
assert!(a.is_disjoint_from(&b)?);

let bijective = ctx.read_map("{ [i] -> [i + 5] : 0 <= i < 10 }")?;
assert!(bijective.is_bijective()?);
assert!(bijective.is_translation()?);
# Ok::<(), isl::IslError>(())
```
