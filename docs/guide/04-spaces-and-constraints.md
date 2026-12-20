# Chapter 4 — Spaces, Local Spaces & Building Constraints

Every set, map, affine expression, and polynomial in `isl` lives inside a **Space**. Understanding spaces—and how `LocalSpace` extends them with integer divisions—is the key to building polyhedra programmatically without fighting dimension mismatches.

---

## 1. Anatomy of a Space

A space describes the *shape* of an object (how many dimensions it has and what its parameters and tuples are named), without storing any constraints.

There are three kinds of spaces:

| Kind | Constructor | ISL Syntax | Key Predicates |
|---|---|---|---|
| **Parameter space** | `ctx.params_space(n_param)` | `[N, M] -> { : ... }` | `is_params() == true`, `is_proper_set() == false` |
| **Set space** (`SetSpace`) | `ctx.set_space(n_param, n_set)` | `[N] -> { S[i, j] }` | `is_set() == true`, `is_proper_set() == true` |
| **Map space** (`MapSpace`) | `ctx.map_space(n_param, n_in, n_out)` | `[N] -> { S[i, j] -> A[k] }` | `is_map() == true`, `is_set() == false` |

### Compile-Time Dimension Safety

> **For C `isl` Users:** C uses a single `isl_dim_type` enum for every object, so passing `isl_dim_in` to a set only fails at runtime. Rust `isl` gives each family its own typed dimension enum:

- **`SpaceDim::{Param, Set, In, Out}`** — on untyped `Space`
- **`SetDim::{Param, Set}`** — on `SetSpace`, `BasicSet`, `Set`, `Aff`
- **`MapDim::{Param, In, Out}`** — on `MapSpace`, `BasicMap`, `Map`
- **`LocalSpaceDim::{Param, Set, In, Out, Div}`** — on `LocalSpace`, `Constraint`
- **`SpaceTuple::{In, Out, Set}`** — for tuple IDs and names

`SetSpace` and `MapSpace` convert freely into `Space` (`Space::from(s)` / `.as_space()`), and convert back fallibly via `SetSpace::try_from(space)` / `MapSpace::try_from(space)`.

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

## 2. Parameter Alignment & Naming

When you combine two objects whose parameter lists differ—for example, intersecting `[N] -> { S[i] : 0 <= i < N }` with `[M] -> { S[i] : i < M }`—`isl` **automatically aligns their parameters** so both live in `[N, M]`.

> **Common Pitfall (Unnamed Parameters):** Parameter alignment matches parameters by their `Id`. If you construct a space with `ctx.set_space(1, 1)` and **forget to name or attach an `Id`** to parameter 0, it *cannot* be aligned against another space with different parameters—combining them will **panic**. Always name parameters (`set_param_name` / `set_param_id`) whenever objects might be combined.

Note also how `Space` equality works:

- `PartialEq` / `Eq` / `Hash` compare **parameter IDs (in order)**, **tuple IDs**, **arities**, and **nested tuple structure**—and ignore ordinary dimension names like `i` vs `j`.
- `has_equal_tuples(&other)` ignores parameter differences altogether, checking only tuple structure.
- `align_params(&model)` explicitly reorders/inserts `model`'s parameters first.

---

## 3. Nested Spaces: `wrap`, `unwrap`, `curry`, `uncurry`, `zip`

Many compiler concepts—such as *tagged* dataflow dependences (`[S[i] -> ref[]] -> [T[j] -> ref[]]`) or AST isolation options (`isolate[[outer] -> [band]]`)—are expressed using **nested tuples**. You build and reshape these with six dual operations:

```text
   wrap / unwrap:   (A -> B)             <===>  [A -> B]
   curry / uncurry: ([A -> B] -> C)      <===>  (A -> [B -> C])
   zip:             ([A -> B] -> [C -> D]) <==> ([A -> C] -> [B -> D])
   product:         (A, B)               ====>  [A, B]
   domain_product:  (A -> C, B -> C)     ====>  ([A, B] -> C)
   range_product:   (A -> B, A -> C)     ====>  (A -> [B, C])
```

```rust
use isl::{Context, MapSpace};

let ctx = Context::new();
let a = ctx.set_space(0, 1).set_tuple_name("A");
let b = ctx.set_space(0, 1).set_tuple_name("B");
let c = ctx.set_space(0, 1).set_tuple_name("C");

let ab = MapSpace::from_domain_and_range(a, b);
let wrapped = ab.clone().wrap();
assert!(wrapped.is_wrapping());
assert_eq!(wrapped.clone().unwrap(), ab);

let ab_to_c = MapSpace::from_domain_and_range(wrapped, c);
assert!(ab_to_c.can_curry());
let curried = ab_to_c.clone().curry();
assert!(curried.can_uncurry());
assert_eq!(curried.uncurry(), ab_to_c);
```

---

## 4. `LocalSpace` & Integer Divisions

Linear inequalities alone can only describe convex polyhedra. To represent **Presburger sets** (like even numbers `{ [i] : exists k : i = 2*k }` or strided loop nests), ISL adds **local integer division variables** (`LocalSpaceDim::Div`) to a space:

$$e_k = \left\lfloor \frac{c_0 + \sum_p c_p p + \sum_x c_x x + \sum_{j < k} c_j e_j}{d_k} \right\rfloor, \quad d_k > 0$$

A division is either:
- **Known** (`ls.add_division(denom, coeffs)`): explicitly defined as a floor division of earlier variables.
- **Unknown** (`ls.add_unknown()`): an existential integer variable whose explicit formula has not been computed yet (denominator `0`). Call `set.compute_divs()?` to solve for explicit definitions.

> **Common Pitfall (`LocalSpace::div(k)`):** `ls.div(k)` returns the **unfloored rational argument** `(1 + i0)/2`, matching C `isl_local_space_get_div`. Call **`.floor()`** on the returned `Aff` when you want `floor((1 + i0)/2)`!

```rust
use isl::{Context, LocalSpace, LocalSpaceDim};

let ctx = Context::new();
let space = ctx.set_space(0, 1); // { [i] }

// Add e0 = floor((1 + i) / 2) => coefficients in [const, set0] order
let ls = LocalSpace::from(space).add_division(2, ctx.int_vec([1, 1]));
assert!(ls.divs_known());
assert_eq!(ls.dim(LocalSpaceDim::Div), 1);

let div_arg = ls.div(0);
assert_eq!(div_arg.to_str().unwrap(), "{ [i0] -> [(1 + i0)/2] }");
assert_eq!(div_arg.floor().to_str().unwrap(), "{ [i0] -> [(floor((1 + i0)/2))] }");
```

Note that `ls1.is_equal(&ls2)` returns `false` if either `LocalSpace` contains an unknown division, because two unknown existentials represent distinct fresh variables.

---

## 5. Building `Constraint`s Programmatically

A `Constraint` is always either an **equality** ($f(x) = 0$) or a **nonnegative inequality** ($f(x) \ge 0$) with integer coefficients. Because ISL operates on integers, rewrite strict bounds like this:

- $a \le b \iff b - a \ge 0$
- $a < b \iff b - a - 1 \ge 0$

There are three ways to construct constraints (all **Tier 1 infallible**):

1. **From an `Aff` expression** *(most readable for sets!)* — `Constraint::inequality_from_aff(&aff)` / `Constraint::equality_from_aff(&aff)`.
2. **Sparse typed builder** *(works cleanly for both sets and maps)* — `Constraint::equality_zero(&ls)` / `Constraint::inequality_zero(&ls)` with `.set_constant(v)` and `.set_coefficient(LocalSpaceDim::..., pos, v)`.
3. **Packed coefficient row** — `Constraint::equality(ls, coeffs)` / `Constraint::inequality(ls, coeffs)` in `[const, params..., in..., out/set..., divs...]` order.

```rust
use isl::{Aff, BasicMap, BasicSet, Constraint, Context, LocalSpace, LocalSpaceDim, SetDim};

let ctx = Context::new();

// Method 1: Aff infix arithmetic -> BasicSet for [N] -> { [i] : 0 <= i < N }
let set_ls = LocalSpace::from(
    ctx.set_space(1, 1)
        .set_param_name(0, "N")
        .set_dim_name(SetDim::Set, 0, "i"),
);
let n = Aff::var_on_domain(set_ls.clone(), SetDim::Param, 0);
let i = Aff::var_on_domain(set_ls.clone(), SetDim::Set, 0);

let bset = BasicSet::from_constraints(
    &set_ls,
    vec![
        Constraint::inequality_from_aff(&i),          // i >= 0
        Constraint::inequality_from_aff(&n - &i - 1), // N - i - 1 >= 0  (i < N)
    ],
);
assert!(bset.is_equal(ctx.read_basic_set("[N] -> { [i] : 0 <= i < N }")?)?);

// Method 2: Sparse builder -> BasicMap for { [i] -> [2*i + 1] }
let map_ls = LocalSpace::from(ctx.map_space(0, 1, 1));
let eq = Constraint::equality_zero(&map_ls)
    .set_constant(1)
    .set_coefficient(LocalSpaceDim::In, 0, 2)
    .set_coefficient(LocalSpaceDim::Out, 0, -1);
let bmap = BasicMap::from_constraint(eq);
assert!(bmap.is_equal(ctx.read_basic_map("{ [i] -> [2*i + 1] }")?)?);
# Ok::<(), isl::IslError>(())
```
