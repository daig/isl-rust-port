# Chapter 04 — Simplification, Hulls, Closures & Derived Geometry

> **Scope:** Simplification (`detect_equalities`, `remove_redundancies`, `coalesce`, `gist`, `compute_divs`, `make_disjoint`), hulls (`simple_hull`, `unshifted_simple_hull`, `bounded_simple_hull`, `affine_hull`, `polyhedral_hull`, `convex_hull`, `lineality_space`), Farkas duals (`coefficients`/`solutions`), `StrideInfo`, `FixedBox`, `Vertices`/`Vertex`/`Cell`, lazy `Points` / `count_val`, and `transitive_closure` / `power` / `fixed_power` / `reaching_path_lengths`.
> **Signature lookup:** [api-ledger.md](../api-ledger.md#4-sets-maps-unions-points--derived-geometry).

---

## 1. Simplification & Normalization Operations

All return `LimitResult<Self>` unless noted:

| Operation | What it does | When to use |
|---|---|---|
| `detect_equalities()` | Makes all implied equalities explicit (uses dual simplex). | Before extracting affine functions, checking dimensionality, or simplifying redundant inequalities. |
| `remove_redundancies()` | Drops redundant inequalities and empty disjuncts. | After intersecting or projecting constraints. |
| `coalesce()` | Merges pairs of disjuncts whose union is convex (or wrap-mergeable). Controlled by `coalesce_bounded_wrapping` and `coalesce_preserve_locals`. | After `union` / `subtract` / `project_out` to prevent disjunct blowup. |
| `gist(&context)` | Simplifies `self` assuming every point also satisfies `context`: returns `R` such that $R \cap \text{context} = \text{self} \cap \text{context}$ with minimal constraints. Also `gist_params(&params)`, `gist_domain`, `gist_range`, `plain_gist`. | Simplifying loop guards, schedule conditions, or AST expressions under a known outer context. |
| `compute_divs()` | Replaces unknown existential divisions with explicit floor-division definitions (splitting into multiple disjuncts if needed). | Required before scanning, printing, or evaluating when unknown divs exist (`!set.divs_known()`). |
| `make_disjoint()` | Rewrites a `Set` / `Map` so all constituent `BasicSet` / `BasicMap` disjuncts are pairwise disjoint (`set.is_disjoint() == true`). | Required before counting, scanning, or building piecewise functions. |
| `align_divs()` / `align_known_divs()` | Aligns local division order across disjuncts. | Internal/low-level constraint alignment. |

```rust
use isl::{Context, IslResult};

let ctx = Context::new();
let s = ctx.read_set("{ [i] : 0 <= i <= 5 or 3 <= i <= 10 }")?;
let coalesced = s.coalesce()?;
assert_eq!(coalesced.n_basic_set(), 1);
assert!(coalesced.is_equal(ctx.read_set("{ [i] : 0 <= i <= 10 }")?)?);

// gist simplifies assuming the context holds:
let region = ctx.read_set("[N] -> { [i] : 0 <= i < N and N >= 10 }")?;
let context = ctx.read_set("[N] -> { [i] : i >= 0 and N >= 10 }")?;
let simplified = region.gist(&context)?;
assert!(simplified.is_equal(ctx.read_set("[N] -> { [i] : i < N }")?)?);
# Ok::<(), isl::IslError>(())
```

---

## 2. Polyhedral Hulls, Lineality & Farkas Duals

| Method | Return | Mathematical meaning |
|---|---|---|
| `affine_hull()` | `BasicSet` / `BasicMap` | Smallest affine subspace (equalities only) containing `self`. |
| `simple_hull()` | `BasicSet` / `BasicMap` | Fast over-approximation using shifted facets of input disjuncts; exact on single convex sets. |
| `unshifted_simple_hull()` | `BasicSet` / `BasicMap` | Over-approximation using only unshifted constraints from input disjuncts. |
| `bounded_simple_hull()` | `BasicSet` | Simple hull restricted to bounded directions. |
| `polyhedral_hull()` | `BasicSet` / `BasicMap` | Smallest rational polyhedron without local divisions containing `self`. |
| `convex_hull()` | `BasicSet` / `BasicMap` | Exact integer convex hull (controlled by `ctx.convex_hull()`: `ConvexHullAlgorithm::Wrap` vs `FourierMotzkin`). |
| `lineality_space()` / `combined_lineality_space()` | `BasicSet` / `BasicMap` | Linear subspace of unbounded directions where both $+d$ and $-d$ lie in the recession cone. |
| `recession_cone()` (`BasicSet`) | `BasicSet` | Cone of rays $d$ such that $x + \lambda d \in S$ for all $\lambda \ge 0$ (requires no local divisions). |
| `coefficients()` / `solutions()` | `BasicSet` / `UnionSet` | **Farkas dual:** `coefficients()` returns the **rational** (`is_rational() == true`) dual cone of all nonnegative affine functions $c_0 + c \cdot x \ge 0$ valid on `self`; `solutions()` is the inverse dual mapping back to the **rational** primal polyhedron! Used internally by the Pluto/Feautrier scheduler. |

```rust
use isl::{Context, IslResult};

let ctx = Context::new();
let non_convex = ctx.read_set("{ [0, 0]; [2, 0]; [0, 2] }")?;
let hull = non_convex.convex_hull()?;
assert!(hull.is_equal(ctx.read_basic_set("{ [x, y] : x >= 0 and y >= 0 and x + y <= 2 }")?)?);

// Farkas dual round-trip returns a rational BasicSet ({ rat: ... }):
let dual = hull.clone().coefficients()?;
assert!(dual.is_rational());
let primal = dual.solutions()?;
assert!(primal.is_rational());
assert!(primal.is_equal(&hull.set_rational(true))?);
# Ok::<(), isl::IslError>(())
```

---

## 3. Strides, Fixed Boxes & Parametric Vertices

### Stride Info (`StrideInfo`)
- `set.stride_info(pos)? -> StrideInfo`, `set.stride(pos)? -> Val`, `map.range_stride_info(pos)? -> StrideInfo`.
- `info.stride() -> Val` and `info.offset() -> &Aff` satisfy $x_{\text{pos}} \equiv \text{offset}(x_{\ne \text{pos}}) \pmod{\text{stride}}$.
- `set.dim_residue_class(pos)? -> (Val, Val)` returns `(modulus, residue)` directly.

### Fixed Box (`FixedBox`)
- `set.simple_fixed_box_hull()? -> FixedBox`, `map.range_simple_fixed_box_hull()? -> FixedBox`, `set.lattice_tile()? -> FixedBox`, `map.range_lattice_tile()? -> FixedBox`.
- Finds a constant-size bounding box (`offset(params) <= x < offset(params) + size`).
- **Check `box_hull.is_valid()`** before reading `box_hull.offset() -> &MultiAff` and `box_hull.size() -> &MultiVal` (returns invalid when the set/range has no constant-size upper bound).

### Parametric Vertices & Chamber Decomposition (`Vertices`, `Vertex`, `Cell`)
- `basic_set.compute_vertices()? -> Vertices` computes the chamber decomposition of a parametric polytope.
- Inspect via `vertices.n_vertex()`, `vertices.n_cell()`, `vertices.vertices()` (iterator of `Vertex`), `vertices.cells()` (iterator of `Cell`), or `foreach_vertex` / `foreach_cell` / `foreach_disjoint_cell`.
- Each `Vertex` gives `vertex.expr()? -> MultiAff` (parametric vertex coordinates) and `vertex.domain()? -> BasicSet` (activity domain); each `Cell` gives `cell.domain() -> &BasicSet` (parameter chamber), `cell.vertex_ids() -> &[usize]`, and `cell.foreach_simplex(...)` (triangulation into simplices).

```rust
use isl::{Context, IslResult};

let ctx = Context::new();
let strided = ctx.read_set("{ [i] : exists k : i = 4*k + 1 and 0 <= i < 20 }")?;
let info = strided.stride_info(0)?;
assert_eq!(info.stride(), ctx.val(4));

let parametric_box = ctx.read_set("[N] -> { [i] : N <= i < N + 8 }")?;
let fbox = parametric_box.simple_fixed_box_hull()?;
assert!(fbox.is_valid());
assert_eq!(fbox.size().at(0), ctx.val(8));
# Ok::<(), isl::IslError>(())
```

---

## 4. Lazy Integer Point Enumeration & Counting (`Points`, `ScanError`)

- `set.points() -> Result<Points, ScanError>` and `basic_set.points() -> Result<Points, ScanError>`:
  - Checks boundedness of **every** disjunct up front; returns **`Err(ScanError::Unbounded)`** if any component is unbounded.
  - Yields `LimitResult<Point>` **lazily** via a resumable GBR tableau stack—`set.points()?.take(5)` on a $10^{10}$-point box computes only 5 points!
- `set.count_val() -> Result<Val, ScanError>` / `basic_set.count_val()` / `union_set.count_val()`: exact integer cardinality (counts leaf intervals in O(1) without enumerating points one by one).
- `set.count_upto(max)` / `basic_set.count_upto(max)`: stops once count reaches `max` (`0` = unlimited; panics if `max` is negative or non-integer).

```rust
use isl::{Context, IslResult, ScanError};

let ctx = Context::new();
let huge = ctx.read_set("{ [i, j] : 0 <= i < 100000 and 0 <= j < 100000 }")?;
let first_three = huge.points()?.take(3).collect::<Result<Vec<_>, _>>()?;
assert_eq!(first_three.len(), 3);

let small = ctx.read_set("{ [i] : 0 <= i < 5 }")?;
assert_eq!(small.count_val()?, ctx.val(5));

let unbounded = ctx.read_set("{ [i] : i >= 0 }")?;
assert!(matches!(unbounded.points(), Err(ScanError::Unbounded)));
# Ok::<(), isl::IslError>(())
```

---

## 5. Transitive Closure & Powers (`transitive_closure`, `power`, `fixed_power`)

- **`map.transitive_closure()? -> (Map, bool)`** and **`union_map.transitive_closure()? -> (UnionMap, bool)`**:
  - Computes $R^+ = \bigcup_{k \ge 1} R^k$.
  - **CRITICAL:** Presburger transitive closure is undecidable in general! The returned `bool` is **`exact`**:
    - `exact == true`: result equals $R^+$ exactly.
    - `exact == false`: result is a **sound over-approximation** ($\supseteq R^+$)! Always check `exact` if exactness is required.
  - Controlled by `ctx.closure()` (`ClosureAlgorithm::Isl` vs `ClosureAlgorithm::Box`).
- **`map.power()? -> (Map, bool)`** / **`union_map.power()?`**: returns parametric $k$-th power $\{ [k] \to [x \to y] \mid k \ge 1 \land (x, y) \in R^k \}$ plus `exact` flag.
- **`map.fixed_power(exp)?`** / **`union_map.fixed_power(exp)?`**: exact $R^{\text{exp}}$ for any nonzero integer `exp` (negative `exp` inverts $R$ first; panics on `exp == 0` or non-integer `exp`).
- **`map.reaching_path_lengths()? -> (Map, bool)`**: maps each reachable point to the set of path lengths reaching it from source states.
- **`map.is_transitively_closed()? -> bool`**: checks $R \circ R \subseteq R$.

```rust
use isl::{Context, IslResult};

let ctx = Context::new();
let step = ctx.read_map("{ [i] -> [i + 1] : 0 <= i < 10 }")?;
let (tc, exact) = step.clone().transitive_closure()?;
assert!(exact);
assert!(tc.is_equal(ctx.read_map("{ [i] -> [j] : 0 <= i < j <= 10 }")?)?);

let step3 = step.fixed_power(3)?;
assert!(step3.is_equal(ctx.read_map("{ [i] -> [i + 3] : 0 <= i < 8 }")?)?);
# Ok::<(), isl::IslError>(())
```
