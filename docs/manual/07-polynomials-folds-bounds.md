# Chapter 07 — Quasi-Polynomials, Folds & Bounds (`feature = "polynomial"`)

> **Scope:** `Term`, `QPolynomial`, `FoldKind`, `QPolynomialFold`, `PwQPolynomial`, `PwQPolynomialFold`, `UnionPwQPolynomial`, `UnionPwQPolynomialFold`: polynomial algebra, Bernstein & interval range bounds, fold covers, and feature gating.
> **Feature:** Enabled by default (`default = ["polynomial", "stream"]`); excluded under `--no-default-features`.
> **Signature lookup:** [api-ledger.md](../api-ledger.md#6-quasi-polynomials-folds--bounds-feature-polynomial).

---

## 1. The Quasi-Polynomial Type Lattice

A **quasi-polynomial** is a multivariate polynomial over parameters, set variables, and integer floor divisions (`LocalSpace`).

| Type | Meaning | Iteration (`IntoIterator`) |
|---|---|---|
| `Term` | Single monomial $c \cdot \prod_k v_k^{e_k}$ over a `LocalSpace` (`coefficient()`, `exponent(dim, pos)`, `exponents()`) | — |
| `QPolynomial` | Single quasi-polynomial (DAG-shared representation) over a set-shaped `LocalSpace` | `qp.terms()?` (`LimitResult<ExactSizeIterator<Item = Term>>`) |
| `QPolynomialFold` | `FoldKind::{Min, Max, List}` reduction over a set of `QPolynomial`s | `for qp in &fold` (`fold.iter()`) |
| `PwQPolynomial` | Piecewise quasi-polynomial: `(Set, QPolynomial)` cells on a single space | `for (dom, qp) in &pwqp` (`pwqp.pieces()`) |
| `PwQPolynomialFold` | Piecewise fold: `(Set, QPolynomialFold)` cells | `for (dom, f) in &pwf` (`pwf.pieces()`) |
| `UnionPwQPolynomial` | Multi-space collection of `PwQPolynomial`s (`Extend<PwQPolynomial>`, `add_piece`) | `for pw in &upwqp` (`upwqp.entries()`) |
| `UnionPwQPolynomialFold` | Multi-space collection of `PwQPolynomialFold`s (`Extend<PwQPolynomialFold>`) | `for pwf in &upwf` (`upwf.entries()`) |

> **Important Quota Caveat on `QPolynomial` Operators:**
> `QPolynomial` implements owned `+`, `-`, `*`, and unary `-` convenience operators that panic if interrupted. Inside `ctx.with_max_operations(...)` or cancellable passes, always use the checked methods `qp.add(&other)?`, `qp.sub(&other)?`, `qp.mul(&other)?`, `qp.pow(e)?`, `qp.neg()?` returning `LimitResult<QPolynomial>`.
> Note also that `UnionPwQPolynomial` deliberately does **not** implement `+` for piece insertion—use `add_piece` / `add_pw_qpolynomial` or `extend(...)`.

---

## 2. Construction, Arithmetic & Evaluation

- **Tier 1 structural constructors:**
  - `QPolynomial::{zero_on_domain, one_on_domain, val_on_domain, constant, nan_on_domain, infty_on_domain, neginfty_on_domain, var_on_domain, from_aff, from_constraint, from_term}`
  - `PwQPolynomial::{empty, zero, from_qpolynomial, from_piece, from_pw_aff}`
  - `QPolynomialFold::{empty, from_qpolynomial}`, `PwQPolynomialFold::{empty, zero, from_qpolynomial_fold, from_pw_qpolynomial, from_piece}`
  - `UnionPwQPolynomial::{empty, zero, from_pw_qpolynomial}`, `UnionPwQPolynomialFold::{empty, zero, from_pw_qpolynomial_fold}`
- **Checked algebra (`LimitResult`):** `add`, `sub`, `mul`, `pow`, `neg`, `scale_val`, `scale_down_val`, `substitute`, `substitute_equalities`, `eval(&point)`, `coalesce`, `gist`, `gist_params`, `intersect_domain`, `subtract_domain`, `to_polynomial(sign)`, `split_periods(max_periods)`.
- **Evaluating a `FoldKind::List` fold at a point panics** (`eval` is only defined on `Min` and `Max` folds).

```rust
use isl::{Context, FoldKind, IslResult, Point, QPolynomial, SetDim};

let ctx = Context::new();
let space = ctx.set_space(0, 1); // { [x] }
let x = QPolynomial::var_on_domain(space.clone(), SetDim::Set, 0);
let poly = x.clone().mul(&x)?.add(&x)?; // x^2 + x
assert_eq!(poly.degree()?, 2);
assert_eq!(poly.terms()?.len(), 2);

let pt = Point::new(space, 1, ctx.int_vec([4]));
assert_eq!(poly.eval(&pt)?, ctx.val(20));

let pw = ctx.read_pw_qpolynomial("[N] -> { [i] -> i^2 : 0 <= i <= N }")?;
let (upper, tight) = pw.bound(FoldKind::Max)?;
assert!(tight);
assert!(upper.to_str()?.contains("N^2"));
# Ok::<(), isl::IslError>(())
```

---

## 3. Range Bounds & Bernstein Expansion (`bound`)

Computes parametric upper (`FoldKind::Max`) or lower (`FoldKind::Min`) bounds over the set dimensions, leaving a parametric `PwQPolynomialFold` (or `UnionPwQPolynomialFold`) as a function of parameters alone:

- **`pwqp.bound(kind: FoldKind) -> LimitResult<(PwQPolynomialFold, bool)>`**
- **`upwqp.bound(kind: FoldKind) -> LimitResult<(UnionPwQPolynomialFold, bool)>`**
- **`pwf.bound() -> LimitResult<(PwQPolynomialFold, bool)>`**
- **Return flag `tight: bool`:** `true` when the bound is guaranteed tight (attained on the domain); `false` when it is a sound conservative bound.
- **Scalar extrema:** `pwqp.min()? -> Val`, `pwqp.max()? -> Val` (and likewise on `PwQPolynomialFold`).
- **Context tuning options:**
  - `ctx.set_bound_algorithm(BoundAlgorithm::Bernstein | BoundAlgorithm::Range)` (default `Bernstein`)
  - `ctx.set_bernstein_recurse(BernsteinRecurse::{None, Factors, Intervals, Full})` (default `Factors`)
  - `ctx.set_bernstein_triangulate(bool)` (default `true`)
- **Relation application to folds:** `set.apply_pw_qpolynomial_fold(&fold)?`, `map.apply_pw_qpolynomial_fold(&fold)?`, `union_set.apply_union_pw_qpolynomial_fold(&fold)?`, `union_map.apply_union_pw_qpolynomial_fold(&fold)?` return `(result_fold, tight)`.
- **Coverage predicate:** `fold1.covers(&fold2)? -> bool` checks whether `fold1` dominates `fold2` everywhere on `fold2`'s domain.
