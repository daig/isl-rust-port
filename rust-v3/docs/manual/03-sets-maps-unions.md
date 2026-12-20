# Chapter 03 — Sets, Maps & Unions (Core Relation Algebra)

> **Scope:** `BasicSet`, `BasicMap`, `Set`, `Map`, `UnionSet`, `UnionMap`: constructors, boolean & relational algebra, dimension projections/slicing, products, deltas, lexicographic relations, exact vs `plain_*` predicates, and `IntoIterator`.
> **Signature lookup:** [api-ledger.md](../api-ledger.md#4-sets-maps-unions-points--derived-geometry).

---

## 1. The Disjunction Hierarchy

| Level | Set Type | Map Type | Representation | Space Rule |
|---|---|---|---|---|
| Single convex polyhedron (with existentials) | `BasicSet` | `BasicMap` | Conjunction of linear equalities + inequalities + local divs | Single `SetSpace` / `MapSpace` |
| Finite union in one space | `Set` | `Map` | List of `BasicSet` / `BasicMap` disjuncts | Single `SetSpace` / `MapSpace` |
| Multi-space collection | `UnionSet` | `UnionMap` | Space-keyed map of non-empty `Set` / `Map` members | Shared parameter `Space`; members may live in different tuple spaces |

- **Up-conversions:** `Set::from_basic_set`, `Map::from_basic_map`, `UnionSet::from_basic_set`, `UnionSet::from_set`, `UnionMap::from_basic_map`, `UnionMap::from_map`.
- **Down-conversions:** `UnionSet::as_set()` / `UnionMap::as_map()` (returns `LimitResult`; panics if the union holds members in more than one space—check `isa_set()` / `isa_map()` first!), `UnionSet::extract_set(space: SetSpace) -> Set`, `UnionMap::extract_map(space: MapSpace) -> Map` (returns empty set/map if absent).
- **Iteration (`IntoIterator`):**
  - `for bset in &set` (`set.basic_sets()`), `for bmap in &map` (`map.basic_maps()`)
  - `for s in &union_set` (`union_set.entries()`), `for m in &union_map` (`union_map.entries()`)
  - `UnionSet` implements `Extend<Set>`; `UnionMap` implements `Extend<Map>`.

---

## 2. Core Boolean & Relational Algebra (Tier 2 — `LimitResult<T>`)

All secondary operands accept `impl Borrow<Target>` (pass either `b` or `&b`). Compatible spaces align named parameters automatically; **incompatible tuple spaces or unnamed parameter mismatches panic (`#[track_caller]`)**.

### Boolean Operations
- `a.intersect(&b)?` — set/map intersection ($A \cap B$).
- `a.intersect_params(&params)?` — restrict parameter space ($A \cap (P \times \text{universe})$).
- `a.union(&b)?` — union ($A \cup B$). *(Note: `BasicSet::union` returns `Set` directly; `Set::union_disjoint` / `Map::union_disjoint` is O(1) when caller guarantees disjointness.)*
- `a.subtract(&b)?` — exact difference ($A \setminus B$, invokes PIP/simplex subtraction; on `BasicSet` returns `LimitResult<Set>`).
- `a.complement()?` — complement ($\mathbb{Z}^n \setminus A$).

### Map Domain, Range, Composition & Inversion
- `map.domain()? -> Set` / `map.range()? -> Set` — projects out range or domain dims (Fourier-Motzkin / Gauss).
- `map.params()? -> Set` — projects out all tuple dims, keeping parameter constraints.
- `map.reverse() -> Map` — swaps domain and range ($R^{-1}$, Tier 1 infallible!). Also `domain_reverse()` / `range_reverse()` on wrapped tuples.
- `map.intersect_domain(&dom)?`, `map.intersect_range(&ran)?`, `map.subtract_domain(&dom)?`, `map.subtract_range(&ran)?`.
- `union_map.intersect_domain_space(&space)?`, `union_map.intersect_range_space(&space)?` — keeps only members matching that tuple space.
- **Composition direction (crucial!):**
  - `set.apply(&map)?` — image $M(S) = \{ y \mid \exists x \in S: (x, y) \in M \}$.
  - `m1.apply_range(&m2)?` — forward composition $M_2 \circ M_1 = \{ x \to z \mid \exists y: (x, y) \in M_1 \land (y, z) \in M_2 \}$.
  - `m1.apply_domain(&m2)?` — transforms the domain of `m1` by `m2`: $\{ z \to y \mid \exists x: (x, z) \in M_2 \land (x, y) \in M_1 \}$ (equivalent to `m2.reverse().apply_range(&m1)`).
- `union_set.identity()? -> UnionMap` — builds $\{ S[x] \to S[x] \mid S[x] \in U \}$.
- `Map::from_domain(&set)`, `Map::from_range(set)`, `Map::from_domain_and_range(&dom, &ran)?` ($D \times R$).

```rust
use isl::{Context, IslResult};

fn relation_composition(ctx: &Context) -> IslResult<()> {
    let domain = ctx.read_set("{ S[i] : 0 <= i < 8 }")?;
    let shift = ctx.read_map("{ S[i] -> S[i + 1] }")?;
    let read_a = ctx.read_map("{ S[i] -> A[2*i] }")?;

    // Forward image of a set:
    let shifted = domain.clone().apply(&shift)?;
    assert!(shifted.is_equal(ctx.read_set("{ S[i] : 1 <= i < 9 }")?)?);

    // Forward composition: shift then read_a => S[i] -> A[2*(i+1)]
    let composed = shift.clone().apply_range(&read_a)?;
    assert!(composed.is_equal(ctx.read_map("{ S[i] -> A[2*i + 2] }")?)?);

    // Domain transformation: apply_domain transforms keys of read_a via shift
    let reindexed = read_a.apply_domain(&shift)?;
    assert!(reindexed.is_equal(ctx.read_map("{ S[i] -> A[2*(i - 1)] }")?)?);
    Ok(())
}
relation_composition(&Context::new()).unwrap();
```

---

## 3. Products, Nesting, Deltas & Lexicographic Relations

- **Products:**
  - `s1.product(&s2)?` (`[A, B]` nested) vs `s1.flat_product(&s2)?` (`[a..., b...]` flat unnamed).
  - `m1.domain_product(&m2)?` / `flat_domain_product`, `m1.range_product(&m2)?` / `flat_range_product`, `m1.product(&m2)?` / `flat_product`.
- **Wrapping & factors:** `map.wrap() -> Set`, `set.unwrap() -> Map`, `domain_map()`, `range_map()`, `factor_domain()`, `factor_range()`, `domain_factor_domain()`, `domain_factor_range()`, `range_factor_domain()`, `range_factor_range()`, `intersect_factor_domain()`, `intersect_factor_range()`, `intersect_domain_wrapped_domain()`, `intersect_range_wrapped_domain()`.
- **Deltas (dependence distance vectors):**
  - `map.deltas()? -> Set` (or `UnionMap::deltas()? -> UnionSet`): $\{ y - x \mid (x, y) \in M \}$ for same-space domain/range!
  - `map.deltas_map()? -> Map`: maps wrapped pair `[x -> y]` to `y - x`.
- **Sum (Minkowski sum):** `a.sum(&b)?` computes $\{ x + y \mid x \in A, y \in B \}$ (for maps: same domain input, summed range outputs).
- **Lexicographic order relations:**
  - `Map::lex_lt(&set_space)?`, `lex_le`, `lex_gt`, `lex_ge` — builds $\{ x \to y \mid x \prec y \}$.
  - `Map::lex_lt_first(&map_space, n)?` — compares only the first `n` dimensions.
  - `set1.lex_lt_set(&set2)? -> Map` (and `lex_le_set`, `lex_gt_set`, `lex_ge_set`; likewise `Map::lex_*_map`, `UnionSet::lex_*_union_set`, `UnionMap::lex_*_union_map`).
  - `union_map.lex_lt_at_multi_union_pw_aff(&schedule)?` (and `lex_le_at_*`, `lex_gt_at_*`, `lex_ge_at_*`, `eq_at_*`) — filters pairs `(x -> y)` in `union_map` by comparing `schedule(x)` vs `schedule(y)` lexicographically!

```rust
use isl::{Context, IslResult};

let ctx = Context::new();
let dep = ctx.read_map("{ S[i, j] -> S[i + 1, j - 1] : 0 <= i < 10 and 1 <= j < 10 }")?;
// deltas() preserves the shared tuple name S:
let dist = dep.deltas()?;
assert!(dist.is_equal(ctx.read_set("{ S[1, -1] }")?)?);

let sched = ctx.read_multi_union_pw_aff("[{ S[i] -> [i] }]")?;
let pairs = ctx.read_union_map("{ S[i] -> S[j] : 0 <= i, j < 4 }")?;
let forward = pairs.lex_lt_at_multi_union_pw_aff(&sched)?;
assert!(forward.is_equal(ctx.read_union_map("{ S[i] -> S[j] : 0 <= i < j < 4 }")?)?);
# Ok::<(), isl::IslError>(())
```

---

## 4. Dimension Projection, Slicing & Constraint Surgery

- **Projection (`project_out` vs `eliminate` vs `remove_dims`):**
  - `project_out(dim, first, count)?` — existentially projects out `count` dimensions AND removes them from the space (reduces space arity!).
  - `eliminate(dim, first, count)?` — existentially projects out constraints involving those dimensions while **keeping** the dimensions in the space (now unconstrained).
  - `remove_dims(dim, first, count)?` — projects out AND removes dims (like `project_out` + drops constraints cleanly).
  - `remove_params(range)` / `remove_set_dims(range)` / `remove_domain_dims(range)` / `remove_range_dims(range)` (Tier 1 structural) — directly drops unconstrained columns; panics if any dropped dimension is still referenced!
  - `project_onto(dim, first, count)?` — projects out everything *except* `[first..first+count]`.
- **Fixing & bounding:**
  - `fix_si(dim, pos, val)?` / `fix_val(dim, pos, val)?` — adds $x_{\text{pos}} = \text{val}$.
  - `lower_bound_si` / `lower_bound_val` / `upper_bound_si` / `upper_bound_val`, plus `Set::lower_bound_multi_val`, `lower_bound_multi_pw_aff`, `upper_bound_multi_val`, `upper_bound_multi_pw_aff`.
  - `equate(d1, p1, d2, p2)?` ($x = y$), `oppose(d1, p1, d2, p2)?` ($x = -y$), `order_lt`/`order_le`/`order_gt`/`order_ge`.
- **Structural dim edits (Tier 1 infallible):** `add_params`, `insert_params`, `add_set_dims`, `insert_set_dims`, `add_domain_dims`, `add_range_dims`, `move_dims`, `neg()`.

---

## 5. Exact Semantic Predicates vs. `plain_*` Fast Paths

> **CRITICAL DISTINCTION:**
> - **`plain_*` methods** (`plain_is_empty`, `plain_is_universe`, `plain_is_equal`, `plain_is_fixed`, `plain_val_if_fixed`, `plain_is_single_valued`, `plain_is_injective`) are **O(1) / syntactic** checks (mostly Tier 1 infallible). They **may return `false` even when the mathematical property holds!** Use them only as fast-path guards.
> - **Exact methods** (`is_empty()?`, `is_universe()?`, `is_equal(&other)?`, `is_subset(&other)?`, `is_strict_subset(&other)?`, `is_disjoint(&other)?` / `is_disjoint_from(&other)?`, `is_singleton()?`, `is_bounded()?`, `is_box()?`, `is_single_valued()?`, `is_injective()?`, `is_bijective()?`, `is_identity()?`, `is_translation()?`, `image_is_bounded()?`, `contains_point(&pt)?`) invoke exact Presburger decision procedures and return **`LimitResult<bool>`**.
> - Note: `Set::is_disjoint(&self) -> bool` (0 args) checks the internal `disjoint` flag on its disjuncts; `Set::is_disjoint_from(&self, other) -> LimitResult<bool>` checks $A \cap B = \emptyset$! (`UnionSet::is_disjoint(&other)` and `BasicSet::is_disjoint(&other)` take `other`.)

```rust
use isl::{Context, IslResult};

let ctx = Context::new();
// Empty over integers (no integer i satisfies 1 < 2*i < 2), though constraints exist:
let empty_int = ctx.read_set("{ [i] : 2*i > 1 and 2*i < 2 }")?;
assert!(empty_int.is_empty()?);

let bijective = ctx.read_map("{ [i] -> [i + 5] : 0 <= i < 10 }")?;
assert!(bijective.is_bijective()?);
assert!(bijective.is_translation()?);
# Ok::<(), isl::IslError>(())
```
