# Chapter 06 — Optimization: Rational LP, Scalar ILP, Parametric PIP & Sampling

> **Scope:** Rational LP (`solve_lp`, `solve_lp_rounded`, `min_lp_val`, `max_lp_val`, `LpResult`), scalar ILP (`min_val`, `max_val`, `dim_min_val`, `dim_max_val`, `PwAff::min_val`/`max_val`, `UnionSet::min_multi_union_pw_aff`), parametric lexicographic optimization (`lexmin`, `lexmax`, `partial_lexmin`, `lexmin_pw_multi_aff`, `dim_min`, `LexOptError`), and integer sampling (`sample`, `sample_point -> LimitResult<Option<Point>>`, `Point::void`).
> **Signature lookup:** [api-ledger.md](../api-ledger.md#4-sets-maps-unions-points--derived-geometry).

---

## 1. Rational Linear Programming (`LpResult`)

Optimizes a linear objective over the **rational relaxation** of a `BasicSet`, `Set`, `BasicMap`, or `Map` using dual simplex:

- **`solve_lp(&self, maximize: bool, objective: &IntVec, denominator: impl IntoVal) -> LimitResult<LpResult>`**
  - `objective` is a packed row `[const, param..., in..., out/set..., (optional local divs for Basic*)]`.
  - Returns `LpResult`:
    - `LpResult::Empty` — rational relaxation is empty.
    - `LpResult::Unbounded` — objective is unbounded in the requested direction.
    - `LpResult::Optimal { value: Val, witness: IntVec }` — exact rational optimum `value`, plus homogeneous rational witness point `[den, x_0, x_1, ...]` where coordinate `k` is `witness[k+1] / witness[0]`.
- **`solve_lp_rounded(...)`** — rounds the optimal rational value inward to an integer (ceiling for min, floor for max).
- **`min_lp_val(&self, objective: &Aff)` / `max_lp_val(&self, objective: &Aff)`** (on `BasicSet`, `Set`): takes an `Aff` directly and returns `LimitResult<Val>` (`Val::nan()` if empty, `±∞` if unbounded).

> **Note (Automatic GCD Tightening):** For integer sets, ISL automatically divides any constraint whose variable coefficients share a GCD $> 1$ (e.g., `2*x + 2*y <= 3` is immediately tightened on parse to `x + y <= 1`). Only irreducible constraints (like `2*x + y <= 2 and x + 2*y <= 2`) exhibit a gap between rational LP relaxation and integer ILP.

```rust
use isl::{Context, IslResult, LpResult};

let ctx = Context::new();
let poly = ctx.read_basic_set("{ [x, y] : x >= 0 and y >= 0 and 2*x + y <= 2 and x + 2*y <= 2 }")?;
// Objective: 0 + 1*x + 1*y, denominator 1 => rational max is 4/3 at (2/3, 2/3) (integer max is 1)
let res = poly.solve_lp(true, &ctx.int_vec([0, 1, 1]), 1)?;
match res {
    LpResult::Optimal { value, .. } => assert_eq!(value, ctx.val_fraction(4, 3)),
    other => panic!("unexpected LP result: {other:?}"),
}
# Ok::<(), isl::IslError>(())
```

---

## 2. Exact Scalar Integer Optimization (ILP)

Optimizes over **integer points** (branch-and-bound / GBR + dual simplex):

- **`BasicSet` / `Set`:**
  - `set.min_val(&aff)? -> Val` / `set.max_val(&aff)? -> Val` — requires an **integer-valued** `Aff` (denominator `1`; panics on fractional `Aff` or mismatched space!). Returns `Val::nan()` on empty set and `±∞` if unbounded.
  - `set.dim_min_val(pos)? -> Val` / `set.dim_max_val(pos)? -> Val` — optimizes coordinate `pos` directly.
- **On expressions & unions:**
  - `pw_aff.min_val()?` / `pw_aff.max_val()?`, `union_pw_aff.min_val()?` / `max_val()?`
  - `pw_multi_aff.min_multi_val()?` / `max_multi_val()?`, `multi_pw_aff.min_multi_val()?` / `max_multi_val()?`, `multi_union_pw_aff.min_multi_val()?` / `max_multi_val()?`
  - `union_set.min_multi_union_pw_aff(&mupa)?` / `max_multi_union_pw_aff(&mupa)? -> MultiVal`.

```rust
use isl::{Aff, Context, IslResult, LocalSpace, SetDim};

let ctx = Context::new();
let poly = ctx.read_set("{ [x, y] : x >= 0 and y >= 0 and 2*x + y <= 2 and x + 2*y <= 2 }")?;
let ls = LocalSpace::from(poly.set_space());
let x = Aff::var_on_domain(ls.clone(), SetDim::Set, 0);
let y = Aff::var_on_domain(ls, SetDim::Set, 1);

// Over integers, max(x + y) is 1 (whereas rational LP relaxation is 4/3):
assert_eq!(poly.max_val(&(&x + &y))?, ctx.val(1));
assert_eq!(poly.max_lp_val(&(&x + &y))?, ctx.val_fraction(4, 3));
# Ok::<(), isl::IslError>(())
```

---

## 3. Parametric Lexicographic Optimization (PIP — `LexOptError`)

Finds the **lexicographically smallest or largest** tuple in a set (as a function of parameters) or in the range of a map (as a function of parameters and domain coordinates):

- **Return type:** `Result<..., LexOptError>` where `LexOptError` is `Copy`:
  - `LexOptError::Unbounded` — for some parameter/domain values, no finite lexicographic optimum exists (e.g., `{ [i] : i <= 0 }.lexmin()`).
  - `LexOptError::Limit(LimitError)` — quota exceeded or cancelled.
- **Forms:**
  - `lexmin()` / `lexmax()` → `Result<Set | Map | UnionSet | UnionMap, LexOptError>` (returns the relation restricted to optimal points).
  - `lexmin_pw_multi_aff()` / `lexmax_pw_multi_aff()` → `Result<PwMultiAff, LexOptError>` (returns the optimum directly as a piecewise multi-affine function of parameters / domain!).
  - `partial_lexmin(&domain)` / `partial_lexmax(&domain)` and `partial_lexmin_pw_multi_aff(&domain)` / `partial_lexmax_pw_multi_aff(&domain)` → returns `(optimum, empty_domain)` where `empty_domain: Set` is the subset of `domain` on which the original set/map had **no** points (critical in dataflow analysis to compute `no_source`!).
  - `dim_min(pos)` / `dim_max(pos)` → `Result<PwAff, LexOptError>` (parametric bound of a single dimension).
- **Options:** `ctx.set_pip_context(PipContext::Gbr | PipContext::Lexmin)` and `ctx.set_pip_symmetry(bool)`.

```rust
use isl::{Context, IslResult, LexOptError};

let ctx = Context::new();
let rel = ctx.read_map("[N] -> { [i] -> [j] : 0 <= i < N and i <= j < N }")?;
let pma = rel.clone().lexmax_pw_multi_aff()?;
assert!(pma.is_equal(ctx.read_pw_multi_aff("[N] -> { [i] -> [(N - 1)] : 0 <= i < N }")?)?);

// Unbounded optimum is reported cleanly via LexOptError::Unbounded:
let unbounded = ctx.read_set("{ [i] : i <= 10 }")?;
assert_eq!(unbounded.lexmin().unwrap_err(), LexOptError::Unbounded);
# Ok::<(), isl::IslError>(())
```

---

## 4. Integer Sampling (`sample_point`, `sample`, & `Point::void`)

- **`basic_set.sample_point()? -> Option<Point>`**, **`set.sample_point()? -> Option<Point>`**, **`union_set.sample_point()? -> Option<Point>`**:
  - Returns `Ok(None)` when the set has no integer points, and `Ok(Some(point))` (guaranteed `!point.is_void()`) when non-empty.
- **`basic_set.sample()? -> BasicSet`** / **`set.sample()? -> BasicSet`** / **`map.sample()? -> BasicMap`**: returns a singleton basic set/map containing one integer point, or an empty basic set/map.
- **`Point` notes:**
  - Read coordinates via `point.coordinate(SetDim::Set, pos) -> Val` or `point.coordinates() -> MultiVal`.
  - `Point::void(space)` exists for ISL `{ [void] }` text round-tripping and algebraic evaluation (`PwAff::eval(&void_pt) == Val::nan()`); calling `coordinate(...)` on a void point panics. Always prefer `sample_point()? -> Option<Point>` over constructing void points manually.

```rust
use isl::{Context, IslResult, SetDim};

let ctx = Context::new();
let nonempty = ctx.read_set("{ [x, y] : 2*x + 3*y = 7 and x >= 0 and y >= 0 }")?;
let pt = nonempty.sample_point()?.expect("feasible");
assert!(!pt.is_void());
let x = pt.coordinate(SetDim::Set, 0);
let y = pt.coordinate(SetDim::Set, 1);
assert_eq!(2 * x + 3 * y, ctx.val(7));

assert!(ctx.read_set("{ [i] : 2*i = 1 }")?.sample_point()?.is_none());
# Ok::<(), isl::IslError>(())
```
