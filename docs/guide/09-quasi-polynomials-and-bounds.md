# Chapter 9 — Quasi-Polynomials & Parametric Bounds

> **Feature Gate:** This chapter requires **`feature = "polynomial"`** (enabled in default features, excluded under `--no-default-features`).

Linear expressions cover loop bounds and array subscripts, but **cost models**—such as counting iterations of a triangular loop ($\sum_{i=0}^{N} i = \frac{N(N+1)}{2}$) or bounding cache footprints—require **polynomials**. In `isl`, these are **quasi-polynomials**: multivariate polynomials over parameters, set variables, and integer floor divisions (`LocalSpace`).

---

## 1. The Quasi-Polynomial Family

| Type | What It Represents |
|---|---|
| `Term` | A single monomial $c \cdot \prod_k v_k^{e_k}$ inside a `QPolynomial` |
| `QPolynomial` | One quasi-polynomial over a set-shaped `LocalSpace` |
| `QPolynomialFold` | A `FoldKind::{Min, Max, List}` reduction over multiple `QPolynomial`s |
| `PwQPolynomial` | Piecewise quasi-polynomial: `(Set, QPolynomial)` cells on one space |
| `PwQPolynomialFold` | Piecewise fold: `(Set, QPolynomialFold)` cells |
| `UnionPwQPolynomial` / `UnionPwQPolynomialFold` | Multi-space collections |

---

## 2. Building & Evaluating Quasi-Polynomials

> **Common Pitfall (Infix Operators & Budgets):**
> `QPolynomial` provides `+`, `-`, `*`, and unary `-` operators for convenience, **but they `.expect()` on `LimitError`**. Inside budgeted (`with_max_operations`) or cancellable code, always call the fallible methods **`.add(&b)?`**, **`.sub(&b)?`**, **`.mul(&b)?`**, **`.pow(e)?`**, and **`.neg()?`**.

```rust
use isl::{Context, FoldKind, IslResult, Point, QPolynomial, SetDim};

let ctx = Context::new();
let space = ctx.set_space(0, 1); // { [x] }
let x = QPolynomial::var_on_domain(space.clone(), SetDim::Set, 0);

// Fallible, budget-aware polynomial construction: x^2 + x
let poly = x.clone().mul(&x)?.add(&x)?;
assert_eq!(poly.degree()?, 2);
assert_eq!(poly.terms()?.len(), 2);

let pt = Point::new(space, 1, ctx.int_vec([4]));
assert_eq!(poly.eval(&pt)?, ctx.val(20));

// Parametric upper bound over 0 <= i <= N:
let pw = ctx.read_pw_qpolynomial("[N] -> { [i] -> i^2 : 0 <= i <= N }")?;
let (upper, tight) = pw.bound(FoldKind::Max)?;
assert!(tight);
assert!(upper.to_str()?.contains("N^2"));
# Ok::<(), isl::IslError>(())
```

---

## 3. Computing Parametric Bounds (`bound`)

Given a piecewise quasi-polynomial defined over a parametric polytope, **`bound(kind: FoldKind)`** eliminates the set variables and returns a **`(PwQPolynomialFold, bool)`** as a function of the parameters alone:

- **`FoldKind::Max`** computes an upper bound; **`FoldKind::Min`** computes a lower bound.
- **`tight: bool`** is `true` when the bound is guaranteed to be attained somewhere on the domain, and `false` when it is a sound conservative bound.
- Tune the engine via `ContextOptions`:
  - **`bound_algorithm`:** `BoundAlgorithm::Bernstein` *(default, tighter)* vs. `BoundAlgorithm::Range` *(interval arithmetic, faster)*.
  - **`bernstein_recurse`:** `None`, `Factors` *(default)*, `Intervals`, or `Full`.
  - **`bernstein_triangulate`:** `bool` *(default `true`)* — triangulates non-simplex domains before Bernstein expansion.

Note that `FoldKind::List` folds represent an unordered collection rather than an extremum; calling `.eval(&pt)` on a `List` fold panics.
