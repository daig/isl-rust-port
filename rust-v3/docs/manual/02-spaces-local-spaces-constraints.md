# Chapter 02 — Spaces, Local Spaces & Linear Constraints

> **Scope:** `Space`, `SetSpace`, `MapSpace`, dimension enums (`SpaceDim`, `SetDim`, `MapDim`, `SpaceTuple`, `AffCoeffDim`, `LocalSpaceDim`), tuple nesting (`wrap`/`unwrap`/`curry`/`zip`), parameter alignment, `LocalSpace` (known vs unknown integer divisions), and `Constraint`.
> **Signature lookup:** [api-ledger.md](../api-ledger.md#3-spaces-local-spaces--constraints).

---

## 1. The Space Model: `Space`, `SetSpace`, and `MapSpace`

Every ISL set, map, affine expression, and polynomial lives in a **Space** consisting of:
- **Parameters** (`[p0, p1, ...]`) — symbolic integer constants shared across expressions.
- **Zero, one, or two tuples:**
  - **Parameter space** (`ctx.params_space(n_param)`): `is_params() == true`, `is_set() == true`, `is_proper_set() == false`, `is_map() == false`. Used as the parameter-space anchor for empty `UnionSet`/`UnionMap` and parameter-only sets (`[N] -> { : N >= 0 }`).
  - **Proper set space** (`ctx.set_space(n_param, n_set) -> SetSpace`): `is_set() == true`, `is_proper_set() == true`, `is_map() == false`. Represents `[p...] -> { Name[i0, ...] }`.
  - **Map space** (`ctx.map_space(n_param, n_in, n_out) -> MapSpace`): `is_map() == true`, `is_set() == false`. Represents `[p...] -> { In[i...] -> Out[o...] }`.

### Compile-Time Checked Refinements
- `ctx.set_space(p, d)` returns **`SetSpace`** directly; `ctx.map_space(p, i, o)` returns **`MapSpace`** directly.
- Conversions: `Space::from(set_space)`, `set_space.as_space()` / `as_ref()`, `set_space.into_space()`, `SetSpace::try_from(space)` / `space.try_into_set()`, `MapSpace::try_from(space)` / `space.try_into_map()`.
- Typed getters on handles: `BasicSet`/`Set`/`Point`/`MultiVal`/`MultiId`/`MultiUnionPwAff` expose `.set_space() -> SetSpace`; `BasicMap`/`Map` expose `.map_space() -> MapSpace`.
- **Dimension enum safety:**
  - `SpaceDim::{Param, Set, In, Out}` — for untyped `Space`
  - `SetDim::{Param, Set}` — for `SetSpace`, `BasicSet`, `Set`, `Aff`
  - `MapDim::{Param, In, Out}` — for `MapSpace`, `BasicMap`, `Map`
  - `LocalSpaceDim::{Param, Set, In, Out, Div}` — for `LocalSpace` and `Constraint`

---

## 2. Tuple Names, Parameter IDs & Alignment Gotcha

> **CRITICAL GOTCHA — Parameter IDs vs. Display Names:**
> `set_dim_name(SetDim::Param, 0, "N")` sets a **named parameter `Id`** on `Space` (interned via `ctx.id("N")`), which DOES allow alignment by name. However, **anonymous/unnamed parameters** (`ctx.set_space(1, 1)` with no name/id set on param 0) **CANNOT be aligned** against a space with different parameters—attempting `align_params` or binary operations between spaces with mismatched unnamed parameters **panics**! Always name or `set_param_id` every parameter that participates in unions or cross-space operations.

- **Equality (`Eq + Hash`):** `Space` equality compares parameter IDs (in order!), tuple IDs, tuple arities, and nested tuple structure—**ignoring ordinary dimension names** (like `i` vs `j`), matching C `isl_space_is_equal`.
- **`has_equal_tuples(&other)`:** Ignores parameter differences (checks only tuple structure/IDs), useful before intersecting sets whose named parameters will auto-align.
- **`align_params(&model)`:** Reorders/inserts parameter dimensions so `self` starts with `model`'s parameters in order (and appends any extra named parameters of `self`).

```rust
use isl::{Context, MapDim, SetDim, SetSpace, Space};

let ctx = Context::new();
let n = ctx.id("N");
let s_space = ctx
    .set_space(1, 2)
    .set_param_id(0, &n)
    .set_tuple_name("S")
    .set_dim_name(SetDim::Set, 0, "i")
    .set_dim_name(SetDim::Set, 1, "j");

let m_space = ctx
    .map_space(1, 2, 1)
    .set_param_id(0, &n)
    .set_domain_tuple_name("S")
    .set_range_tuple_name("A")
    .set_dim_name(MapDim::In, 0, "i")
    .set_dim_name(MapDim::Out, 0, "k");

assert_eq!(m_space.clone().domain(), s_space);
assert_eq!(m_space.n_domain(), 2);
assert_eq!(m_space.n_range(), 1);
assert_eq!(SetSpace::try_from(Space::from(s_space.clone())).unwrap(), s_space);
```

---

## 3. Nested Spaces: `wrap`, `unwrap`, `product`, `curry`, `uncurry`, `zip`

ISL represents structured relations (such as tagged dependences `[S[i] -> tag[]] -> [T[j] -> tag2[]]` or AST build options) using **nested tuples**:

| Transform | Space signature | Meaning |
|---|---|---|
| `map.wrap()` | `(A -> B)` → `[A -> B]` (`SetSpace`) | Wraps a map space into a single nested set tuple. |
| `set.unwrap()` | `[A -> B]` → `(A -> B)` (`MapSpace`) | Inverse of `wrap()` (requires `is_wrapping() == true`). |
| `s1.product(s2)` | `A`, `B` → `[A, B]` (`SetSpace`) | Nested Cartesian product of two set spaces. |
| `m1.domain_product(m2)` | `(A -> C)`, `(B -> C)` → `([A, B] -> C)` | Product on domain tuples; shared range. |
| `m1.range_product(m2)` | `(A -> B)`, `(A -> C)` → `(A -> [B, C])` | Product on range tuples; shared domain. |
| `m1.product(m2)` | `(A -> B)`, `(C -> D)` → `([A, C] -> [B, D])` | Simultaneous domain and range product. |
| `m.curry()` | `([A -> B] -> C)` → `(A -> [B -> C])` | Requires `can_curry()` (`domain_is_wrapping()`). |
| `m.uncurry()` | `(A -> [B -> C])` → `([A -> B] -> C)` | Requires `can_uncurry()` (`range_is_wrapping()`). |
| `m.zip()` | `([A -> B] -> [C -> D])` → `([A -> C] -> [B -> D])` | Requires `can_zip()`. |
| `flatten*()` | Removes tuple nesting, keeping flat dimension count. | |
| `factor_domain()` / `factor_range()` | Extracts `A -> B` or `C -> D` from `([A, C] -> [B, D])`. | |

```rust
use isl::Context;

let ctx = Context::new();
let a = ctx.set_space(0, 1).set_tuple_name("A");
let b = ctx.set_space(0, 1).set_tuple_name("B");
let c = ctx.set_space(0, 1).set_tuple_name("C");

let ab = isl::MapSpace::from_domain_and_range(a, b);
let wrapped = ab.clone().wrap();
assert!(wrapped.is_wrapping());
assert_eq!(wrapped.clone().unwrap(), ab);

let ab_to_c = isl::MapSpace::from_domain_and_range(wrapped, c);
assert!(ab_to_c.can_curry());
let curried = ab_to_c.clone().curry();
assert!(curried.can_uncurry());
assert_eq!(curried.uncurry(), ab_to_c);
```

---

## 4. `LocalSpace` & Integer Divisions

A `LocalSpace` extends a `Space` with `n_div()` **existentially quantified integer division variables** (`LocalSpaceDim::Div`):
$$e_k = \left\lfloor \frac{c_0 + \sum_p c_p p + \sum_x c_x x + \sum_{j < k} c_j e_j}{d_k} \right\rfloor, \quad d_k > 0$$

- Construct from any space via `LocalSpace::from(set_space)`, `LocalSpace::from(map_space)`, or `LocalSpace::from(space)`.
- **Known vs. unknown divisions:**
  - `ls.add_division(denom, coeffs)` adds a **known** floor division (`coeffs` has length `1 + n_param + n_in + n_out + existing_divs`, layout `[const, params..., in..., out/set..., prior_divs...]`).
  - `ls.add_unknown()` adds an **unknown existential variable** (denominator `0`).
  - **Transitive knownness:** `ls.div_is_known(k)` returns `false` if division `k` is marked unknown *or* references an earlier unknown division. `ls.divs_known()` is `true` iff every division is known.
  - **Semantic equality caveat:** `ls1.is_equal(&ls2)` returns `false` if either `LocalSpace` contains an unknown division (unknown existentials are distinct fresh variables, never equal across spaces!).
- `ls.div(k) -> Aff` returns the **unfloored rational argument** $d(x)/m$ of division `k` (matching C `isl_local_space_get_div`; call `.floor()` on it to obtain $\lfloor d(x)/m \rfloor$; panics if division `k` is unknown or `k >= n_div()`).
- `ls.lifting() -> BasicMap` maps the outer space to the lifted space with local divisions exposed as range dimensions.

```rust
use isl::{Context, LocalSpace, LocalSpaceDim};

let ctx = Context::new();
let space = ctx.set_space(0, 1); // { [i] }
// Add e0 = floor((i + 1) / 2) => coefficients [const=1, set0=1]
let ls = LocalSpace::from(space).add_division(2, ctx.int_vec([1, 1]));
assert!(ls.divs_known());
assert_eq!(ls.dim(LocalSpaceDim::Div), 1);
let div_arg = ls.div(0);
assert_eq!(div_arg.to_str().unwrap(), "{ [i0] -> [(1 + i0)/2] }");
assert_eq!(div_arg.floor().to_str().unwrap(), "{ [i0] -> [(floor((1 + i0)/2))] }");
```

---

## 5. Building `Constraint`s Programmatically (Tier 1 Infallible)

A `Constraint` represents either an **equality** ($f(x) = 0$) or a **nonnegative inequality** ($f(x) \ge 0$) with integer coefficients over a `LocalSpace`.

### Strict Integer Inequality Convention
Because ISL constraints are closed (`>= 0`) over integers:
- $a \le b \iff b - a \ge 0$
- $a < b \iff b - a - 1 \ge 0$

### Three Ways to Construct Constraints
1. **From an `Aff` expression (cleanest for sets!):**
   - `Constraint::equality_from_aff(&aff)` enforces `aff == 0` (positive denominator ignored).
   - `Constraint::inequality_from_aff(&aff)` enforces `aff >= 0`.
   - Panics if `aff.is_nan()`.
2. **Sparse typed builder (works for both sets and maps!):**
   - `Constraint::equality_zero(space_or_ls)` / `Constraint::inequality_zero(space_or_ls)`
   - Chain `.set_constant(v)` and `.set_coefficient(LocalSpaceDim::..., pos, v)` (uses COW in-place mutation when unique; panics on non-integer `Val`, invalid `LocalSpaceDim` for space shape, or out-of-bounds `pos`).
3. **Packed coefficient row:**
   - `Constraint::equality(ls, coeffs)` / `Constraint::inequality(ls, coeffs)` where `coeffs` has length `1 + n_param + n_in + n_out + n_div` in `[const, params..., in..., out/set..., divs...]` order.

Convert a single constraint directly into a basic relation with `BasicSet::from_constraint(c)` or `BasicMap::from_constraint(c)`, or pass a `Vec<Constraint>` to `BasicSet::from_constraints(&ls, vec)`.

```rust
use isl::{Aff, BasicMap, BasicSet, Constraint, Context, LocalSpace, LocalSpaceDim, SetDim};

let ctx = Context::new();

// Method 1: Aff infix arithmetic -> Constraint -> BasicSet (0 <= i < N)
let set_ls = LocalSpace::from(ctx.set_space(1, 1).set_param_name(0, "N").set_dim_name(SetDim::Set, 0, "i"));
let n = Aff::var_on_domain(set_ls.clone(), SetDim::Param, 0);
let i = Aff::var_on_domain(set_ls.clone(), SetDim::Set, 0);
let bset = BasicSet::from_constraints(
    &set_ls,
    vec![
        Constraint::inequality_from_aff(&i),          // i >= 0
        Constraint::inequality_from_aff(&n - &i - 1), // N - i - 1 >= 0  (i < N)
    ],
);
assert!(bset.is_equal(ctx.read_basic_set("[N] -> { [i] : 0 <= i < N }").unwrap()).unwrap());

// Method 2: Sparse builder on MapSpace (out0 = 2 * in0 + 1)
let map_ls = LocalSpace::from(ctx.map_space(0, 1, 1));
let eq = Constraint::equality_zero(&map_ls)
    .set_constant(1)
    .set_coefficient(LocalSpaceDim::In, 0, 2)
    .set_coefficient(LocalSpaceDim::Out, 0, -1);
let bmap = BasicMap::from_constraint(eq);
assert!(bmap.is_equal(ctx.read_basic_map("{ [i] -> [2*i + 1] }").unwrap()).unwrap());
```
