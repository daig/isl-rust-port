# Chapter 8 — Linear, Integer & Parametric Optimization (LP, ILP, PIP)

Many compiler questions boil down to optimization: *"What is the earliest iteration that writes `A[i]`?"*, *"Is this polyhedron non-empty over the integers?"*, or *"What is the minimum buffer size as a function of `N`?"* `isl` provides three exact optimization engines plus integer point sampling.

---

## Which Optimizer Should I Use?

| Problem | Method | Solution Type | Error Type |
|---|---|---|---|
| Rational linear program (relaxation) | `solve_lp`, `min_lp_val`, `max_lp_val` | `LpResult` / rational `Val` | `LimitError` |
| Scalar integer optimum | `min_val`, `max_val`, `dim_min_val`, `dim_max_val` | Exact integer `Val` | `LimitError` |
| Parametric lexicographic optimum (PIP) | `lexmin`, `lexmax`, `lexmin_pw_multi_aff`, `partial_lexmin` | `Set`/`Map`/`PwMultiAff` | `LexOptError` |
| Just one feasible integer point | `sample_point` | `Option<Point>` | `LimitError` |

---

## 1. Rational LP vs. Exact Integer ILP

Consider the triangle bounded by $x \ge 0$, $y \ge 0$, $2x + y \le 2$, and $x + 2y \le 2$. Maximizing $x + y$ gives two *different* answers depending on whether we allow fractions:

```text
  y
  2 |
    |\
  1 | *  (0,1)
    | |\   o  <-- rational optimum (2/3, 2/3): x + y = 4/3
  0 | *-*---*
    +---------- x
      0   1   2

  Integer points (*): (0,0), (1,0), (0,1)  =>  ILP max(x + y) = 1
  Rational relaxation:                       =>   LP max(x + y) = 4/3
```

> **Tip:** Remember from [Chapter 3](03-notation-and-io.md) that ISL automatically GCD-tightens constraints like `2*x + 2*y <= 3` → `x + y <= 1` on parse. Use irreducible constraints like `2*x + y <= 2 and x + 2*y <= 2` when testing LP-vs-ILP integrality gaps.

### Rational LP (`LpResult`)

`solve_lp(maximize, objective, denominator)` returns `LpResult::{Empty, Unbounded, Optimal { value, witness }}`. `min_lp_val(&aff)` and `max_lp_val(&aff)` offer a higher-level interface returning `Val` (`NaN` if empty, `±∞` if unbounded).

### Scalar ILP (`min_val` / `max_val`)

`set.min_val(&aff)?` and `set.max_val(&aff)?` solve the exact integer problem (note: `aff` must have denominator `1`).

```rust
use isl::{Aff, Context, IslResult, LocalSpace, LpResult, SetDim};

let ctx = Context::new();
let poly = ctx.read_set("{ [x, y] : x >= 0 and y >= 0 and 2*x + y <= 2 and x + 2*y <= 2 }")?;
let ls = LocalSpace::from(poly.set_space());
let x = Aff::var_on_domain(ls.clone(), SetDim::Set, 0);
let y = Aff::var_on_domain(ls, SetDim::Set, 1);
let obj = &x + &y;

// Rational LP relaxation: 4/3
let lp = poly.solve_lp(true, &ctx.int_vec([0, 1, 1]), 1)?;
assert!(matches!(lp, LpResult::Optimal { value, .. } if value == ctx.val_fraction(4, 3)));
assert_eq!(poly.max_lp_val(&obj)?, ctx.val_fraction(4, 3));

// Exact integer optimum (ILP): 1
assert_eq!(poly.max_val(&obj)?, ctx.val(1));
# Ok::<(), isl::IslError>(())
```

---

## 2. Parametric Integer Programming (PIP)

While LP and ILP return a single number, **PIP** finds the **lexicographically smallest or largest integer tuple** *symbolically* as a piecewise affine function of parameters (or map domain variables).

This is the engine behind exact dataflow analysis (`UnionAccessInfo`): to find the last write to `A[i]` before iteration `t`, ISL computes `lexmax` of all writes preceding `t`!

- **`lexmin()` / `lexmax()`** — returns the relation restricted to optimal points.
- **`lexmin_pw_multi_aff()` / `lexmax_pw_multi_aff()`** — returns the optimum directly as a `PwMultiAff`.
- **`partial_lexmin(&domain)` / `partial_lexmax(&domain)`** — returns `(optimum, empty_domain)`, where `empty_domain` is the exact subset of `domain` with no feasible points (used to compute `no_source` in dataflow!).
- **`dim_min(pos)` / `dim_max(pos)`** — returns a `PwAff` bounding a single dimension.
- **Unboundedness:** Returns **`Err(LexOptError::Unbounded)`** if no finite lexicographic optimum exists for some parameter/domain values.

```rust
use isl::{Context, IslResult, LexOptError};

let ctx = Context::new();
let rel = ctx.read_map("[N] -> { [i] -> [j] : 0 <= i < N and i <= j < N }")?;
let pma = rel.lexmax_pw_multi_aff()?;
assert!(pma.is_equal(ctx.read_pw_multi_aff("[N] -> { [i] -> [(N - 1)] : 0 <= i < N }")?)?);

let unbounded = ctx.read_set("{ [i] : i <= 10 }")?;
assert_eq!(unbounded.lexmin().unwrap_err(), LexOptError::Unbounded);
# Ok::<(), isl::IslError>(())
```

---

## 3. Sampling an Integer Point

When you only need *any* witness point to prove feasibility or construct a test case, call **`sample_point()? -> Option<Point>`**:

- Returns `Ok(None)` when the set is empty over the integers.
- Returns `Ok(Some(pt))` guaranteed non-void (`!pt.is_void()`).

```rust
use isl::{Context, IslResult, SetDim};

let ctx = Context::new();
let nonempty = ctx.read_set("{ [x, y] : 2*x + 3*y = 7 and x >= 0 and y >= 0 }")?;
let pt = nonempty.sample_point()?.expect("feasible");
let x = pt.coordinate(SetDim::Set, 0);
let y = pt.coordinate(SetDim::Set, 1);
assert_eq!(2 * x + 3 * y, ctx.val(7));

// No integer solution to 2*i = 1:
assert!(ctx.read_set("{ [i] : 2*i = 1 }")?.sample_point()?.is_none());
# Ok::<(), isl::IslError>(())
```
