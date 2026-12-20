# Chapter 05 — Affine, Piecewise & Multi-Valued Expressions

> **Scope:** `Aff`, `MultiAff`, `MultiVal`, `MultiId`, `PwAff`, `PwMultiAff`, `MultiPwAff`, `UnionPwAff`, `UnionPwMultiAff`, `MultiUnionPwAff`: Tier 1 linear operators vs Tier 2 piecewise algebra, `pullback` vs `preimage`, `substitute`, `cond`, and cross-lattice conversions (`from_map -> Option<PwMultiAff>`).
> **Signature lookup:** [api-ledger.md](../api-ledger.md#5-affine-piecewise--multi-valued-expressions).

---

## 1. The Expression Type Lattice

| Type | Domain | Output | Tier / Error Model |
|---|---|---|---|
| `Aff` | Single `LocalSpace` (set-shaped) | 1 rational affine expr (or `NaN`) | **Tier 1 infallible** for linear arithmetic + operators (`+ - * / % unary -`); **Tier 2 `LimitResult`** for `gist` & locus sets (`eq_basic_set`, `ge_set`, …) |
| `MultiAff` | Single `Space` (map or param-set) | Tuple of `Aff`s (`at(i) -> &Aff`) | **Tier 1 infallible** for linear arithmetic + operators (`+ - * / unary -`); **Tier 2** for `gist`, `from_basic_map`, `lex_*_set` |
| `MultiVal` | Set or map `Space` | Tuple of `Val`s (`at(i) -> Val`) | **Tier 1 infallible** (`+ - unary -`, `scale`, `min`, `max`) |
| `MultiId` | Set or map `Space` | Tuple of `Id`s (`at(i) -> Id`) | **Tier 1 infallible** |
| `PwAff` | Partition of a `Set` space | 1 `Aff` per cell | **Tier 2 `LimitResult`** for algebra/comparisons; `for (dom, aff) in &pw` (`IntoIterator`) |
| `PwMultiAff` | Partition of a `Set` space | 1 `MultiAff` per cell | **Tier 2 `LimitResult`**; `for (dom, maff) in &pma` (`IntoIterator`) |
| `MultiPwAff` | Shared `Space` | Tuple of independent `PwAff`s | **Tier 2 `LimitResult`**; `for pa in &mpa` (`IntoIterator`) |
| `UnionPwAff` | Multi-space (`UnionSet` domain) | 1 `PwAff` per space | **Tier 2 `LimitResult`**; `for pa in &upa` (`IntoIterator`) |
| `UnionPwMultiAff` | Multi-space (`UnionSet` domain) | 1 `PwMultiAff` per space | **Tier 2 `LimitResult`**; `for pma in &upma` (`IntoIterator`) |
| `MultiUnionPwAff` | Multi-space domain → **single** `SetSpace` range | Tuple of `UnionPwAff`s | **Tier 2 `LimitResult`**; `for upa in &mupa` (`IntoIterator`); **used as schedule band partial schedules!** |

### Subtle Distinction: `PwMultiAff` vs `MultiPwAff`
- **`PwMultiAff`** partitions the domain once and gives an entire `MultiAff` tuple on each cell (better when all output coordinates share pieces, e.g., `lexmin_pw_multi_aff`).
- **`MultiPwAff`** stores a separate `PwAff` per output coordinate (avoids Cartesian piece explosion when coordinates partition the domain independently).
- **`explicit_domain()`:** Zero-output expressions (`dim(Out) == 0`, e.g. `{ S[i] -> [] : 0 <= i < N }`) store an explicit domain because there are no coordinate `PwAff`s to carry the domain!

---

## 2. Tier 1 Linear Arithmetic on `Aff` and `MultiAff`

`Aff` and `MultiAff` single-row operations are strictly O(dim) and **infallible** (recording ops via `record_op` and panicking with `#[track_caller]` on domain mismatch, division by zero, negative modulus, or out-of-range index):

- **Constructors:** `Aff::zero_on_domain(ls)`, `Aff::nan_on_domain(ls)`, `Aff::val_on_domain(ls, v)`, `Aff::var_on_domain(ls, SetDim::Set | SetDim::Param, pos)`, `Aff::from_coefficients(ls, denom, coeffs)`, `MultiAff::identity(map_space)`, `MultiAff::identity_on_domain(set_space)`, `MultiAff::from_aff(aff)`.
- **`Aff` infix operators (owned and `&Aff`):**
  - `&a + &b`, `&a - &b`, `-&a`
  - `&a + 3`, `3 + &a`, `&a - 1`, `1 - &a` (order preserved!)
  - `&a * 2`, `2 * &a` (`scale_val`), `&a / 2i64` (`scale_down_val` — rational division, **NOT** floor division! Call `(&a / 2i64).floor()` for integer floor division), `&a % 4` (`mod_val` — positive integer modulus).
  - **Rust type-inference tip:** Because `Add`/`Sub`/`Mul`/`Div`/`Rem` on `Aff` and `MultiAff` are generic over `T: IntoVal`, untyped integer literals on the RHS (like `expr - 1` or `&expr / 2`) defer `Output` inference until `{integer}` defaults — add a concrete type suffix (e.g. `1i64`, `2i64`) or `let expr: Aff = ...` before chaining methods like `.floor()`.
- **Locus sets (Tier 2 `LimitResult`):** `a.zero_basic_set()?`, `nonneg_basic_set()?`, `pos_basic_set()?`, `neg_basic_set()?`, `a.eq_basic_set(&b)?`, `le_basic_set`, `lt_basic_set`, `ge_basic_set`, `gt_basic_set`, `eq_set`, `ne_set`, `le_set`, `lt_set`, `ge_set`, `gt_set`.

```rust
use isl::{Aff, Context, IslResult, LocalSpace, MultiAff, Point, SetDim};

let ctx = Context::new();
let space = ctx.set_space(1, 1); // [N] -> { [i] }
let ls = LocalSpace::from(space.clone());
let n = Aff::var_on_domain(ls.clone(), SetDim::Param, 0);
let i = Aff::var_on_domain(ls, SetDim::Set, 0);

// Pure Tier 1 infix math — zero `?`, zero `.clone()` noise:
let expr: Aff = 2 * &i + &n - 1i64;
let half_floor = (&expr / 2i64).floor();
let rem = &expr % 4i64;

let pt = Point::new(space.clone(), 1, ctx.int_vec([5, 3])); // N=5, i=3 => expr=10
assert_eq!(expr.eval(&pt), ctx.val(10));
assert_eq!(half_floor.eval(&pt), ctx.val(5));
assert_eq!(rem.eval(&pt), ctx.val(2));

// Tier 2 locus construction:
let set = expr.ge_basic_set(&(3 * &i))?; // 2i + N - 1 >= 3i <=> i <= N - 1
assert!(set.contains_point(&pt)?);

let id = MultiAff::identity_on_domain(space);
assert!(((&id + &id) / 2i64).plain_is_equal(&id));
# Ok::<(), isl::IslError>(())
```

---

## 3. Piecewise Algebra, `cond`, `add` vs `union_add`, & `substitute`

### Domain Semantics of Binary Piecewise Ops (Common Gotcha!)
- **`a.add(&b)?` / `sub` / `min` / `max`** operate on the **intersection** of domains ($\text{dom}(a) \cap \text{dom}(b)$)! Points defined in only one operand are **dropped**.
- **`a.union_add(&b)?` / `union_min` / `union_max` / `PwMultiAff::union_lexmin` / `union_lexmax`** operate on the **union** of domains: where only one operand is defined, its value is kept; where both are defined, the operation combines them.
- **`a.add_disjoint(&b)?`** combines two piecewise expressions on disjoint domains.
- **`cond.cond(on_true, on_false)?`** on `PwAff`: evaluates to `on_true` where `cond != 0` and `on_false` where `cond == 0`!
- **`set.indicator_function()? -> PwAff`**: returns `1` on `set` and `0` on its complement.
- **`pma.substitute(pos, &pw_aff)?`**: substitutes input dimension `pos` with `pw_aff` on the intersected domain (supports local floor divisions seamlessly).

```rust
use isl::{Context, IslResult};

let ctx = Context::new();
let f = ctx.read_pw_aff("{ [i] -> [i] : 0 <= i < 5 }")?;
let g = ctx.read_pw_aff("{ [i] -> [10] : 3 <= i < 8 }")?;

// `add` intersects domains ([3, 5)):
assert!(f.clone().add(&g)?.domain()?.is_equal(ctx.read_set("{ [i] : 3 <= i < 5 }")?)?);
// `union_add` unions domains ([0, 8)):
assert!(f.union_add(&g)?.domain()?.is_equal(ctx.read_set("{ [i] : 0 <= i < 8 }")?)?);

// Piecewise conditional:
let cond = ctx.read_set("{ [i] : i >= 0 }")?.indicator_function()?;
let abs_i = cond.cond(
    ctx.read_pw_aff("{ [i] -> [i] }")?,
    ctx.read_pw_aff("{ [i] -> [-i] }")?,
)?;
assert!(abs_i.is_equal(ctx.read_pw_aff("{ [i] -> [i] : i >= 0; [i] -> [-i] : i < 0 }")?)?);
# Ok::<(), isl::IslError>(())
```

---

## 4. `pullback` vs `preimage` (Directionality Rules)

- **Function composition (`f.pullback_*(g)`):** Computes $f \circ g$ (`x -> f(g(x))`)!
  - `g`'s output tuple must match `f`'s domain tuple.
  - Available across `Aff::pullback_aff` / `pullback_multi_aff`, `MultiAff::pullback_multi_aff`, `PwAff::pullback_*`, `PwMultiAff::pullback_*`, `MultiPwAff::pullback_*`, `UnionPwAff::pullback_union_pw_multi_aff`, `UnionPwMultiAff::pullback_union_pw_multi_aff`, `MultiUnionPwAff::pullback_union_pw_multi_aff`.
- **Set/Map preimage (`set.preimage_*(g)` / `map.preimage_domain_*(g)` / `map.preimage_range_*(g)`):** Computes $g^{-1}(S) = \{ x \mid g(x) \in S \}$! Often faster and cleaner than converting `g` to a `Map`, reversing, and calling `apply`.

---

## 5. Converting Between Relations and Expressions

- **Expression → Relation (always exact, Tier 2 `LimitResult`):**
  `Set::from_pw_aff` / `from_multi_aff` / `from_pw_multi_aff` / `from_multi_pw_aff`, `Map::from_aff` / `from_multi_aff` / `from_pw_aff` / `from_pw_multi_aff` / `from_multi_pw_aff`, `UnionSet::from_union_pw_multi_aff`, `UnionMap::from_union_pw_aff` / `from_union_pw_multi_aff` / `from_multi_union_pw_aff`.
- **Relation → Expression (partial — returns `LimitResult<Option<...>>`):**
  A general relation might be multi-valued (or have conflicting result spaces in a union), so these return **`Ok(None)`** rather than failing with an error:
  - `MultiAff::from_basic_map(&bmap)? -> Option<MultiAff>`
  - `PwMultiAff::from_map(&map)? -> Option<PwMultiAff>` / `map.as_pw_multi_aff()?`
  - `PwMultiAff::from_set(&set)? -> Option<PwMultiAff>` / `set.as_pw_multi_aff()?`
  - `UnionPwMultiAff::from_union_map(&umap)? -> Option<UnionPwMultiAff>` / `umap.as_union_pw_multi_aff()?`
  - `MultiUnionPwAff::from_union_map(&umap)? -> Option<MultiUnionPwAff>` / `umap.as_multi_union_pw_aff()?`
  - `UnionPwMultiAff::as_multi_union_pw_aff()? -> Option<MultiUnionPwAff>` (`None` if empty without range space or mixed output tuple spaces).

```rust
use isl::{Context, IslResult, PwMultiAff};

let ctx = Context::new();
let func_map = ctx.read_map("{ S[i] -> T[i + 1, 2*i] : 0 <= i < 8 }")?;
let pma = PwMultiAff::from_map(&func_map)?.expect("single-valued");
assert_eq!(pma.len(), 1);

let multi_valued = ctx.read_map("{ S[i] -> T[j] : 0 <= i <= j < 8 }")?;
assert!(PwMultiAff::from_map(&multi_valued)?.is_none());
# Ok::<(), isl::IslError>(())
```
