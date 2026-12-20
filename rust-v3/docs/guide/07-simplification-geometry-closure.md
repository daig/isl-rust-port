# Chapter 7 — Simplification, Hulls, Geometry & Transitive Closure

After composing maps, taking unions, or subtracting sets, your polyhedra often accumulate redundant inequalities, overlapping disjuncts, or implicit integer divisions. This chapter covers the tools `isl` provides to **simplify** representations, **approximate** them with hulls and boxes, **scan** integer points lazily, and compute **reachability** via transitive closure.

---

## 1. Keeping Polyhedra Clean: Simplification

| Operation | What It Does | When to Reach for It |
|---|---|---|
| `coalesce()` | Merges pairs of disjuncts whose union is convex (or wrap-mergeable). | After `union`, `subtract`, or `project_out` to prevent disjunct blowup. |
| `gist(&context)` | Simplifies `self` assuming `context` already holds ($R \cap C = S \cap C$). | Removing redundant loop guards or parameter checks under known outer bounds. |
| `detect_equalities()` | Makes implied equalities explicit (e.g., `x >= 0 and x <= 0` → `x = 0`). | Before extracting affine functions or simplifying dimensions. |
| `remove_redundancies()` | Drops redundant inequalities and empty disjuncts. | After intersecting or projecting constraints. |
| `compute_divs()` | Replaces unknown existential variables with explicit floor divisions. | Before scanning, evaluating, or passing a set to `AstBuild::from_context`. |
| `make_disjoint()` | Splits overlapping disjuncts into pairwise disjoint `BasicSet`s. | Before counting or building piecewise expressions. |

```rust
use isl::{Context, IslResult};

let ctx = Context::new();
let overlapped = ctx.read_set("{ [i] : 0 <= i <= 5 or 3 <= i <= 10 }")?;
let coalesced = overlapped.coalesce()?;
assert_eq!(coalesced.n_basic_set(), 1);
assert!(coalesced.is_equal(ctx.read_set("{ [i] : 0 <= i <= 10 }")?)?);

// gist strips constraints already implied by the context:
let region = ctx.read_set("[N] -> { [i] : 0 <= i < N and N >= 10 }")?;
let context = ctx.read_set("[N] -> { [i] : i >= 0 and N >= 10 }")?;
let simplified = region.gist(&context)?;
assert!(simplified.is_equal(ctx.read_set("[N] -> { [i] : i < N }")?)?);
# Ok::<(), isl::IslError>(())
```

---

## 2. Polyhedral Hulls & Farkas Duals

Sometimes a non-convex `Set` is too expensive to keep in full detail, and you want a single convex **`BasicSet`** (or `BasicMap`) that over-approximates it:

```text
  Input Set (3 points)          convex_hull()
  y                             y
  2 | *                         2 | *
  1 |                           1 | * *
  0 | *   *                     0 | * * *
    +------- x                    +------- x
      0 1 2                         0 1 2
```

| Hull Method | Tightness | Cost / Use Case |
|---|---|---|
| `simple_hull()` | Loose (shifted input facets) | Very fast; exact on single convex sets. |
| `unshifted_simple_hull()` | Looser (only unshifted input facets) | Fastest over-approximation. |
| `bounded_simple_hull()` | Like `simple_hull`, bounded dirs only | Useful when computing footprints. |
| `polyhedral_hull()` | Smallest rational polyhedron without divs | Good balance when dropping local divisions. |
| `convex_hull()` | Tightest exact integer convex hull | Controlled by `ctx.convex_hull()` (`Wrap` vs `FourierMotzkin`). |
| `affine_hull()` | Smallest affine subspace (equalities only) | Detecting linear dependencies and rank. |

For scheduler internals and invariant synthesis, `isl` also exposes the **Farkas dual**:

- `coefficients()` returns the **rational** cone of all nonnegative affine functions $c_0 + c \cdot x \ge 0$ valid on `self`.
- `solutions()` maps that dual cone back to the **rational** primal polyhedron.

> **Common Pitfall (Rational Hulls):** Both `coefficients()` and `solutions()` return **rational** `BasicSet`s (`is_rational() == true`). When comparing a Farkas round-trip against an integer hull, call `hull.set_rational(true)`.

```rust
use isl::{Context, IslResult};

let ctx = Context::new();
let points = ctx.read_set("{ [0, 0]; [2, 0]; [0, 2] }")?;
let hull = points.convex_hull()?;
assert!(hull.is_equal(ctx.read_basic_set("{ [x, y] : x >= 0 and y >= 0 and x + y <= 2 }")?)?);

let dual = hull.clone().coefficients()?;
assert!(dual.is_rational());
let primal = dual.solutions()?;
assert!(primal.is_rational());
assert!(primal.is_equal(&hull.set_rational(true))?);
# Ok::<(), isl::IslError>(())
```

---

## 3. Strides, Fixed Boxes & Parametric Vertices

Beyond hulls, `isl` can extract structured geometric summaries useful for vectorization, scratchpad sizing, and memory-layout analysis:

- **Strides (`StrideInfo`):** `set.stride_info(pos)?` gives `stride()` and `offset()` satisfying $x_{\text{pos}} \equiv \text{offset}(x_{\ne \text{pos}}) \pmod{\text{stride}}$.
- **Constant-Size Bounding Boxes (`FixedBox`):** `set.simple_fixed_box_hull()?` (and `map.range_simple_fixed_box_hull()?`) finds a box of the form `offset(params) <= x < offset(params) + size` with **constant** `size`. Always check **`box_hull.is_valid()`** before reading `.offset()` or `.size()`.
- **Parametric Vertices (`Vertices`, `Vertex`, `Cell`):** `basic_set.compute_vertices()?` computes the chamber decomposition of a parametric polytope. Iterate with `.vertices()` and `.cells()`; each `Cell` can be triangulated via `foreach_simplex`.

```rust
use isl::{Context, IslResult};

let ctx = Context::new();
let strided = ctx.read_set("{ [i] : exists k : i = 4*k + 1 and 0 <= i < 20 }")?;
assert_eq!(strided.stride_info(0)?.stride(), ctx.val(4));

let window = ctx.read_set("[N] -> { [i] : N <= i < N + 8 }")?;
let fbox = window.simple_fixed_box_hull()?;
assert!(fbox.is_valid());
assert_eq!(fbox.size().at(0), ctx.val(8));
# Ok::<(), isl::IslError>(())
```

---

## 4. Lazy Integer Point Enumeration & Counting

To inspect individual integer points inside a set, use **`set.points()?`**:

- Checks boundedness of every disjunct up front; returns **`Err(ScanError::Unbounded)`** if any part is infinite.
- Yields `LimitResult<Point>` **lazily**—taking 3 points from a $10^{10}$-point box only computes 3 points!
- For exact cardinality without enumerating points, call **`set.count_val()?`** (or `count_upto(max)` to cap the work).

```rust
use isl::{Context, IslResult, ScanError};

let ctx = Context::new();
let huge = ctx.read_set("{ [i, j] : 0 <= i < 100000 and 0 <= j < 100000 }")?;
let first_three = huge.points()?.take(3).collect::<Result<Vec<_>, _>>()?;
assert_eq!(first_three.len(), 3);

let small = ctx.read_set("{ [i] : 0 <= i < 5 }")?;
assert_eq!(small.count_val()?, ctx.val(5));

let infinite = ctx.read_set("{ [i] : i >= 0 }")?;
assert!(matches!(infinite.points(), Err(ScanError::Unbounded)));
# Ok::<(), isl::IslError>(())
```

---

## 5. Transitive Closure & Powers

Given a relation $R$, its **transitive closure** is $R^+ = \bigcup_{k \ge 1} R^k$—every pair `(x -> y)` reachable in one or more steps:

- **`map.transitive_closure()? -> (Map, bool)`** (also on `UnionMap`).
- **Always check the `exact: bool` flag!** Exact Presburger transitive closure is undecidable in general. When `exact == false`, the result is a **sound over-approximation** ($\supseteq R^+$).
- For a specific nonzero integer step count `k`, `map.fixed_power(k)?` is always exact (negative `k` inverts $R$ first).
- Use `map.power()?` for parametric powers `{ [k] -> [x -> y] : ... }`, and `map.is_transitively_closed()?` to test $R \circ R \subseteq R$.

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
