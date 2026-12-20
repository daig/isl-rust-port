# Chapter 6 — Affine & Piecewise Expressions

Sets and maps represent *relations* (which may be one-to-many). When you need to represent a **single-valued mathematical function**—such as a loop bound, an array subscript, or a schedule row—use ISL's affine and piecewise expression lattice.

---

## 1. Which Expression Type Should I Use?

Like sets and maps, expressions follow a 2D grid of **Disjunction × Output Arity**:

| Disjunction \ Output | 1 Output Value | Tuple of Outputs |
|---|---|---|
| **Single affine formula** | **`Aff`** | **`MultiAff`** |
| **Piecewise on 1 space** | **`PwAff`** | **`PwMultiAff`** / **`MultiPwAff`** |
| **Multi-space domain** | **`UnionPwAff`** | **`UnionPwMultiAff`** / **`MultiUnionPwAff`** |

*(Non-symbolic constant tuples use `MultiVal` and `MultiId`.)*

### Quick Rules of Thumb

- Building a constraint or loop subscript with arithmetic? Start with **`Aff`** (Tier 1 infallible infix math!).
- Representing a piecewise loop bound like `min(i, N - 1)`? Use **`PwAff`**.
- Returning a multi-coordinate optimum from `lexmin_pw_multi_aff()`? You get a **`PwMultiAff`** (one domain partition, one tuple per cell).
- Storing a tuple of independent piecewise expressions without Cartesian piece blowup? Use **`MultiPwAff`**.
- Describing a partial schedule across multiple statements `S`, `T` into a *shared* timestamp space? Use **`MultiUnionPwAff`** (the exact type inside `ScheduleNode` bands!).

---

## 2. Infix Math with `Aff` and `MultiAff` (Tier 1 Infallible)

On `Aff` and `MultiAff`, linear arithmetic is **O(dimensions)** and **infallible**—no `?` needed. You can write natural Rust expressions mixing owned handles, borrowed handles, and integers:

> **Common Pitfall (Rust Integer Literal Inference):** Because `Add`/`Sub`/`Mul`/`Div`/`Rem` on `Aff` and `MultiAff` are generic over `T: IntoVal`, chaining a method directly onto an operator expression with an untyped literal (like `(&expr / 2).floor()`) can stall type inference. Add a concrete suffix like **`2i64`** (or annotate `let expr: Aff = ...`)!

Also remember: **`&a / 2i64` is exact rational division**, *not* floor division. Call `(&a / 2i64).floor()` when you want $\lfloor a / 2 \rfloor$.

```rust
use isl::{Aff, Context, IslResult, LocalSpace, MultiAff, Point, SetDim};

let ctx = Context::new();
let space = ctx.set_space(1, 1); // [N] -> { [i] }
let ls = LocalSpace::from(space.clone());
let n = Aff::var_on_domain(ls.clone(), SetDim::Param, 0);
let i = Aff::var_on_domain(ls, SetDim::Set, 0);

// Pure Tier 1 infix math:
let expr: Aff = 2 * &i + &n - 1i64;
let half_floor = (&expr / 2i64).floor();
let rem = &expr % 4i64;

let pt = Point::new(space.clone(), 1, ctx.int_vec([5, 3])); // N=5, i=3 => expr=10
assert_eq!(expr.eval(&pt), ctx.val(10));
assert_eq!(half_floor.eval(&pt), ctx.val(5));
assert_eq!(rem.eval(&pt), ctx.val(2));

// Tier 2: turn an inequality between Affs into a BasicSet
let set = expr.ge_basic_set(&(3 * &i))?; // 2i + N - 1 >= 3i  <=>  i <= N - 1
assert!(set.contains_point(&pt)?);

let id = MultiAff::identity_on_domain(space);
assert!(((&id + &id) / 2i64).plain_is_equal(&id));
# Ok::<(), isl::IslError>(())
```

---

## 3. Piecewise Algebra: `add` vs. `union_add` & `cond`

Moving up to `PwAff` and friends brings **domain semantics** into every binary operation:

> **Common Pitfall (`add` vs. `union_add`):**
> - **`f.add(&g)?`** (and `sub`, `min`, `max`) **intersects** domains: points defined in only one operand are **dropped**.
> - **`f.union_add(&g)?`** (and `union_min`, `union_max`) **unions** domains: points defined in only one operand keep their value.

You can also express piecewise `if-then-else` directly with `cond.cond(on_true, on_false)?` (where `cond` is non-zero selects `on_true`, zero selects `on_false`), often paired with `set.indicator_function()?`:

```rust
use isl::{Context, IslResult};

let ctx = Context::new();
let f = ctx.read_pw_aff("{ [i] -> [i] : 0 <= i < 5 }")?;
let g = ctx.read_pw_aff("{ [i] -> [10] : 3 <= i < 8 }")?;

// `add` intersects domains -> [3, 5)
let added = f.clone().add(&g)?;
assert!(added.domain()?.is_equal(ctx.read_set("{ [i] : 3 <= i < 5 }")?)?);

// `union_add` unions domains -> [0, 8)
let union_added = f.union_add(&g)?;
assert!(union_added.domain()?.is_equal(ctx.read_set("{ [i] : 0 <= i < 8 }")?)?);

// Build |i| piecewise using indicator_function + cond:
let is_nonneg = ctx.read_set("{ [i] : i >= 0 }")?.indicator_function()?;
let abs_i = is_nonneg.cond(
    ctx.read_pw_aff("{ [i] -> [i] }")?,
    ctx.read_pw_aff("{ [i] -> [-i] }")?,
)?;
assert!(abs_i.is_equal(ctx.read_pw_aff("{ [i] -> [i] : i >= 0; [i] -> [-i] : i < 0 }")?)?);
# Ok::<(), isl::IslError>(())
```

---

## 4. `pullback` vs. `preimage`

Both operations compose backwards through a function $g$:

- **Function composition (`f.pullback_*(g)`):** Computes $f \circ g$ (`x -> f(g(x))`). `g`'s output tuple must match `f`'s domain tuple.
- **Set/Map preimage (`set.preimage_*(g)`):** Computes $g^{-1}(S) = \{ x \mid g(x) \in S \}$. This is usually much faster than turning `g` into a `Map`, reversing it, and calling `apply`.

---

## 5. Converting Between Relations and Expressions

- **Expression → Relation** is always well-defined (every function is a relation): `Set::from_pw_aff`, `Map::from_multi_aff`, `UnionMap::from_multi_union_pw_aff`, etc.
- **Relation → Expression** is **partial**, because a general relation may map one input to multiple outputs. These constructors return `LimitResult<Option<...>>`—returning `Ok(None)` when the relation is not single-valued:

```rust
use isl::{Context, IslResult, PwMultiAff};

let ctx = Context::new();
let func = ctx.read_map("{ S[i] -> T[i + 1, 2*i] : 0 <= i < 8 }")?;
let pma = PwMultiAff::from_map(&func)?.expect("single-valued");
assert_eq!(pma.len(), 1);

let multi = ctx.read_map("{ S[i] -> T[j] : 0 <= i <= j < 8 }")?;
assert!(PwMultiAff::from_map(&multi)?.is_none());
# Ok::<(), isl::IslError>(())
```
