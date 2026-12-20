# Chapter 01 — Context, Options, Cancellation, Values, Identifiers, Dense Storage & Graphs

> **Scope:** `Context`, `ContextOptions` (all 40 live options), `CancelToken`, the 3-tier error hierarchy (`LimitError` … `IslError`), `Val`/`IntoVal`, `Id`/`IdToken`/`IdMap<V>`/`IdArg`, `IntVec`/`IntMat`, and Tarjan SCC helpers (`sccs_by`, `component_sccs_by`).
> **Signature lookup:** [api-ledger.md](../api-ledger.md#1-context-options-cancellation--errors) and [§2](../api-ledger.md#2-values-identifiers-dense-storage--graphs).

---

## 1. Context Ownership, Threading & Error Contract

Every ISL handle (`Set`, `Map`, `Aff`, `Val`, `Id`, `Space`, `Schedule`, `AstNode`, …) holds an `Rc` reference to its creating `Context`.

- **Owned & `'static`:** Store `Context` and handles in structs or return handles from `Context::with` / `Context::with_configured`; dropping the caller's `Context` handle keeps the internal context alive until the last object referencing it drops.
- **Thread-local (`!Send + !Sync`):** Never move or share handles across threads. Create one `Context` per worker thread for task-level parallelism. Only `ContextOptions`, `CancelToken`, `IdToken`, `IdMap<V>` (when `V: Send + Sync`), and error types are `Send + Sync`.
- **Cross-context mixing ALWAYS panics (`#[track_caller]`):** Before checking cancellation or consuming quota, binary operations assert `self.ctx().same_context(other.ctx())`.
  - **Exceptions (safe across contexts):** `Val` numeric comparisons (`PartialEq`, `PartialOrd`, `abs_eq`, `is_ne`), `Id` identity comparisons (`PartialEq`, `cmp_c`), and structural `Space`/`SetSpace`/`MapSpace` equality (`PartialEq`).
- **3-tier complexity & error model:**
  1. **Tier 1 (infallible `-> T`, records ops via `record_op` without aborting):** O(1)/O(dim) spaces, `Val`, `MultiVal`, `IntVec`, `IntMat` (except rank/inversion), `Aff`, `MultiAff`, `Constraint`, structural queries/builders. Invalid indices, wrong shapes, or cross-context args **panic**.
  2. **Tier 2 (`LimitResult<T>` = `Result<T, LimitError>`):** All super-polynomial Presburger solvers (`Set::intersect`, `is_empty`, `coalesce`, `gist`, `compute_flow`, etc.). `LimitError` is `Copy`, 16 bytes, zero-allocation (`Aborted` | `QuotaExceeded { max_operations }`). **Never swallows caller bugs**—shape/index bugs still panic with `#[track_caller]`.
  3. **Tier 3 (narrow domain errors → umbrella `IslError`):**
     - `ParseError` (`Syntax { message, offset }`, `Io`, `DisabledFeature`, `Limit`)
     - `PrintError` (`UnnamedIdentifier`, `Io`, `UnsupportedFormat`, `InvalidYamlState`, `Callback`, `Limit`)
     - `MatrixError` (`Singular`, `RankDeficient`, `NonPrimitive`, `Limit`)
     - `LexOptError` (`Unbounded`, `Limit`)
     - `ScanError` (`Unbounded`, `Limit`)
     - `ScheduleError` (`CannotCarryDependences`, `DomainRootRequired`, `AnchoredBand*`, `NonDisjointDomains`, `AnchoredDomainGraft`, `ExpansionPullback`, `ExtendedTreeGrouping`, `ExtensionSubtreeSchedule`, `Group*`, `InvalidSpec`, `Limit`)
     - `CodegenError` (`CyclicOverlappingRegions`, `Callback`, `Limit`)
     - All convert `From<...>` into `IslError` (`IslResult<T>`).

---

## 2. Operation Budgets & Cross-Thread Cancellation

- **Scoped budgets (preferred over `set_max_operations`):**
  `ctx.with_max_operations(limit, |ctx| ...)` resets the scoped counter to `0`, enforces `limit` (`0` = unlimited), restores the outer limit on drop (even on panic!), and adds the scoped count into the outer counter with saturation. Its error type is generic `E: From<LimitError>`, so closures may return `LimitResult<T>`, `ParseResult<T>`, `ScheduleResult<T>`, or `IslResult<T>`.
- **Cross-thread cancellation:**
  `let token: CancelToken = ctx.cancel_token();` targets the current context generation atomically (`Send + Sync`). Calling `token.cancel()` makes subsequent checked operations return `Err(LimitError::Aborted)` (works identically under `panic = "abort"` and `panic = "unwind"`).
- **Resuming:** `ctx.resume()` clears the abort flag and advances the generation, **invalidating all earlier `CancelToken`s** while preserving `ctx.operations()`. Call `ctx.reset_operations()` to zero the counter.

```rust
use isl::{Context, IslResult, LimitError};

fn bounded_intersection(ctx: &Context, a: &str, b: &str) -> IslResult<bool> {
    let cancel = ctx.cancel_token();
    let _worker = std::thread::spawn(move || {
        let _ = cancel.is_cancelled(); // Send + Sync handle
    });
    ctx.with_max_operations(100_000, |ctx| -> IslResult<bool> {
        let s1 = ctx.read_set(a)?;
        let s2 = ctx.read_set(b)?;
        Ok(s1.intersect(&s2)?.is_empty()?)
    })
}

let ctx = Context::new();
assert!(!bounded_intersection(&ctx, "{ [i] : 0 <= i < 10 }", "{ [i] : 5 <= i < 15 }").unwrap());

// Quota exhaustion is deterministic and recoverable without unwinding:
let err = ctx
    .with_max_operations(1, |ctx| -> isl::LimitResult<()> {
        ctx.check()?;
        ctx.check()
    })
    .unwrap_err();
assert_eq!(err, LimitError::QuotaExceeded { max_operations: 1 });
```

---

## 3. Complete `ContextOptions` Reference (40/40 Live Options)

Configure initially with `ContextOptions::default().with_<opt>(val)` → `Context::with_options(opts)`, or mutate live via `ctx.set_<opt>(val)` (shared across all clones of `Context`). All 40 options are actively read by algorithms:

### Quotas, Simplex, PIP, Hulls & Closures
| Option | Type | Default | Algorithmic effect |
|---|---|---|---|
| `max_operations` | `u64` | `0` | Initial operation quota (`0` = unlimited). |
| `gbr` | `GbrMode` | `Always` | Generalized Basis Reduction frequency (`Never`, `Once`, `Always`) in integer feasibility/sampling. |
| `gbr_only_first` | `bool` | `false` | Restrict GBR to only the first variable direction when scanning/sampling. |
| `pip_context` | `PipContext` | `Gbr` | Context tableau feasibility strategy in PIP (`Gbr` vs `Lexmin`). |
| `pip_symmetry` | `bool` | `true` | Exploit parameter/variable symmetry during PIP lexicographic optimization. |
| `coalesce_bounded_wrapping` | `bool` | `true` | Allow wrapping/merging bounded disjuncts with facet shifts in `coalesce`. |
| `coalesce_preserve_locals` | `bool` | `false` | Avoid eliminating local divisions during `coalesce` when preserving representation matters. |
| `convex_hull` | `ConvexHullAlgorithm` | `Wrap` | Algorithm for `convex_hull` (`Wrap` = gift-wrapping vs `FourierMotzkin`). |
| `closure` | `ClosureAlgorithm` | `Isl` | Algorithm for `transitive_closure` (`Isl` vs `Box` approximation). |

### Polynomials & Bounds (`feature = "polynomial"`)
| Option | Type | Default | Algorithmic effect |
|---|---|---|---|
| `bound_algorithm` | `BoundAlgorithm` | `Bernstein` | Polynomial range bound engine (`Bernstein` vs `Range` interval arithmetic). |
| `bernstein_recurse` | `BernsteinRecurse` | `Factors` | Subdivision mode (`None`, `Factors`, `Intervals`, `Full`) in Bernstein expansion. |
| `bernstein_triangulate` | `bool` | `true` | Triangulate non-simplex parametric domains before Bernstein expansion. |

### Scheduler & Band Tiling
| Option | Type | Default | Algorithmic effect |
|---|---|---|---|
| `schedule_algorithm` | `ScheduleAlgorithm` | `Isl` | `Isl` (Pluto-style min-distance bands) vs `Feautrier` (min-latency greedy carry). |
| `schedule_parametric` | `bool` | `true` | Allow parameter-dependent constant terms in schedule rows. |
| `schedule_max_coefficient` | `i32` | `-1` | Upper bound on schedule linear coefficients (`-1` = unbounded). |
| `schedule_max_constant_term` | `i32` | `-1` | Upper bound on schedule constant terms (`-1` = unbounded). |
| `schedule_outer_coincidence` | `bool` | `false` | Prioritize carrying coincidence on outer band dimensions. |
| `schedule_maximize_coincidence` | `bool` | `false` | Maximize number of coincident members per band. |
| `schedule_maximize_band_depth` | `bool` | `false` | Prefer deeper permutable bands over early SCC splitting. |
| `schedule_carry_self_first` | `bool` | `true` | Prefer carrying self-dependences before inter-statement dependences. |
| `schedule_separate_components` | `bool` | `true` | Emit a `Set` node for disconnected weakly connected components. |
| `schedule_serialize_sccs` | `bool` | `false` | Force a `Sequence` over SCCs rather than fusing across them. |
| `schedule_split_scaled` | `bool` | `true` | Split bands when one statement is scaled relative to another. |
| `schedule_treat_coalescing` | `bool` | `true` | Handle coalescing constraints during band clustering. |
| `schedule_whole_component` | `bool` | `false` | Schedule whole SCCs at once instead of clustering sub-components. |
| `tile_scale_tile_loops` | `bool` | `true` | Multiply tile loop coordinates by tile sizes in `band_tile`. |
| `tile_shift_point_loops` | `bool` | `true` | Shift point loops in `band_tile` to start at `0` (`0 <= p < tile_size`). |

### AST Codegen & C Printing
| Option | Type | Default | Algorithmic effect |
|---|---|---|---|
| `ast_build_allow_else` | `bool` | `true` | Allow `if ... else ...` branches instead of two guarded `if`s. |
| `ast_build_allow_or` | `bool` | `true` | Allow `||` disjunctions inside generated `if` conditions. |
| `ast_build_atomic_upper_bound` | `bool` | `true` | Keep loop upper bounds atomic (avoid `min(...)` when splittable). |
| `ast_build_detect_min_max` | `bool` | `false` | Factor expressions into `min`/`max` AST ops where possible. |
| `ast_build_exploit_nested_bounds` | `bool` | `true` | Simplify inner bounds using outer loop constraints. |
| `ast_build_group_coscheduled` | `bool` | `false` | Group co-scheduled statements into a single domain block. |
| `ast_build_prefer_pdiv` | `bool` | `true` | Prefer `pdiv_q`/`pdiv_r` when dividend is provably nonnegative. |
| `ast_build_scale_strides` | `bool` | `true` | Normalize strided loops (`c0 += s`) instead of multiplying iterator in body. |
| `ast_build_separation_bounds` | `SeparationBounds` | `Explicit` | Whether separation bounds use `Explicit` or `Implicit` domain bounds. |
| `ast_iterator_type` | `String` | `"int"` | C type emitted in `for (<type> c0 = ...)` declarations. |
| `ast_always_print_block` | `bool` | `false` | Always wrap loop/if bodies in `{ ... }` even for single statements. |
| `ast_print_outermost_block` | `bool` | `true` | Wrap outermost `AstNode::block` in `{ ... }` when printing C. |
| `ast_print_macro_once` | `bool` | `false` | Emit each helper macro (`floord`, `min`, `max`) at most once per `Printer`. |

---

## 4. Extended Rational Values (`Val` & `IntoVal`)

`Val` represents exact arbitrary-precision rationals (`num / den`, always reduced with `den > 0`) plus `+∞` (`ctx.val_infty()`), `-∞` (`ctx.val_neg_infty()`), and `NaN` (`ctx.val_nan()`).

- **Constructors:** `ctx.val(42)`, `ctx.val_fraction(3, 2)` (note `denominator == 0` yields `NaN` or `±∞` following ISL rules—check `is_finite`/`is_nan`), `ctx.val_infty()`, `ctx.val_neg_infty()`, `ctx.val_nan()`, `ctx.val_from_chunks(chunk_bytes, bytes)`.
- **Operators:** Full `+`, `-`, `*`, `/` and unary `-` on both owned `Val` and `&Val`, with `IntoVal` on the RHS **and** primitive integer types (`i8`..`i128`, `isize`, `u8`..`u128`, `usize`) on the LHS (`1 + &v`, `10 - &v`, `3 * &v`, `6 / &v`).
- **Equality & ordering:** `PartialEq` and `PartialOrd` follow IEEE-like NaN semantics (`NaN != NaN`, `NaN.partial_cmp(_) == None`), so `Val` intentionally does **not** implement `Eq` or `Hash`.
- **Rounding & number theory:** `floor`, `ceil`, `trunc`, `abs`, `inv`, `pow2`, `min`, `max`, `gcd`, `gcdext` (returns `(g, a, b)` with `a*x + b*y = g`), `mod_floor`, `is_divisible_by`.

```rust
use isl::Context;

let ctx = Context::new();
let v = ctx.val_fraction(3, 2);
assert_eq!(1 + &v, ctx.val_fraction(5, 2));
assert_eq!(10 - &v, ctx.val_fraction(17, 2));
assert_eq!(6 / &v, ctx.val(4));
assert_eq!(v.clone().floor(), ctx.val(1));
assert_eq!(v.ceil(), ctx.val(2));
assert_ne!(ctx.val_nan(), ctx.val_nan());

let (g, a, b) = ctx.val(12).gcdext(ctx.val(18));
assert_eq!(g, ctx.val(6));
assert_eq!(a * 12 + b * 18, g);
```

---

## 5. Identifiers & Owner-Scoped Metadata (`Id`, `IdToken`, `IdMap<V>`)

Unlike C `isl`'s `void *user` + `free_user`, `Id` stores **identity and name only**, decoupled from payloads:

- **Plain named IDs** (`ctx.id("N")`): weak-interned by name per `Context`. Two calls to `ctx.id("N")` return the **same** `Id` (`==` and identical `Hash`).
- **Plain anonymous IDs** (`ctx.anonymous_id()`): fresh unique allocation each call (`id1 != id2`).
- **Token-tagged IDs** (`IdToken::fresh()` + `ctx.id_with_token("S", token)` or `ctx.anonymous_id_with_token(token)`): interned by `(name, token)` (or `token` alone). Two IDs named `"S"` with different tokens are **distinct** (`id1 != id2`) even though they print identically!
- **`IdMap<V>`:** Ergonomic typed registry (`HashMap<IdToken, V>`) that **requires no `'static` bound**—you can bind borrowed compiler IR references `&'hir Stmt` directly.
- **Comparison:** `Id` implements `Eq + Hash` (intern identity) and `cmp_c(&other)` (deterministic C-compatible ordering).

```rust
use isl::{Context, IdMap};

let ctx = Context::new();
let stmt_a = String::from("A[i] = B[i]");
let stmt_b = String::from("B[i] = C[i]");

let mut meta: IdMap<&str> = IdMap::new();
let id1 = meta.bind(&ctx, "S", stmt_a.as_str());
let id2 = meta.bind(&ctx, "S", stmt_b.as_str());
assert_ne!(id1, id2); // Same printed name, distinct tokens!
assert_eq!(meta.get(&id1), Some(&"A[i] = B[i]"));
assert_eq!(meta.get(&id2), Some(&"B[i] = C[i]"));
assert_eq!(meta.get(&ctx.id("S")), None); // Plain name has no token
```

---

## 6. Dense Integer Vectors, Matrices & Tarjan SCC (`IntVec`, `IntMat`, `sccs_by`)

### `IntVec`
- Create with `ctx.int_vec([1, 2, 3])` or `IntVec::zero(&ctx, len)`.
- Supports `+`, `-`, unary `-` on all owned/`&` combinations (COW in-place reuse when unique), `scale`, `scale_down`, `normalize` (divide by GCD), `ceil`, `concat`, `drop(range)`, `insert_zeros`, `move_elements`, `mul_matrix`, `element(i) -> Val`, `set_element(i, v)`.

### `IntMat`
- Create with `ctx.int_mat(vec![vec![1, 2], vec![3, 4]])`, `IntMat::zero(&ctx, r, c)`, `IntMat::identity(&ctx, n)`, `IntMat::from_row(vec)`.
- **Exact integer linear algebra (Tier 1 except inversion/compression):**
  - `left_hermite(neg) -> (H, Q, U)` (`H = M * Q`, `Q * U = I`, unimodular `Q`/`U`)
  - `right_kernel() -> IntMat`, `row_basis() -> IntMat`, `row_basis_extension(basis)`, `rank() -> usize`, `has_linearly_independent_rows(&other)`
  - `product`, `mul_vector`, `transpose`, `block_diagonal`, `affine_direct_sum`, `linear_to_affine`, `affine_to_linear`
  - **Partial / quota-checked matrix ops (`Result<_, MatrixError>` / `LimitResult`):**
    - `right_inverse(&self) -> Result<IntMat, MatrixError>` (`Singular`, `RankDeficient`, `NonPrimitive`, `Limit`)
    - `solve_vector(v) -> Result<IntVec, MatrixError>`, `solve_matrix(rhs) -> Result<IntMat, MatrixError>`
    - `unimodular_complete(rows) -> Result<IntMat, MatrixError>` (extends `rows` primitive linearly independent rows to a unimodular square matrix)
    - `variable_compression(&self) -> LimitResult<(IntMat, IntMat)>`, `final_variable_compression(first)`, `parameter_compression(&d)`

```rust
use isl::{Context, MatrixError};

let ctx = Context::new();
let m = ctx.int_mat(vec![vec![1, 2], vec![0, 1]]);
let inv = m.right_inverse().unwrap();
assert!(m.product(inv).is_equal(&isl::IntMat::identity(&ctx, 2)));

let singular = ctx.int_mat(vec![vec![1, 2], vec![2, 4]]);
assert_eq!(singular.right_inverse().unwrap_err(), MatrixError::RankDeficient);

// Unimodular completion of primitive row [2, 3]:
let seed = ctx.int_mat(vec![vec![2, 3], vec![0, 0]]);
let u = seed.unimodular_complete(1).unwrap();
assert_eq!(u.rank(), 2);
```

### Tarjan SCC (`sccs_by`, `try_sccs_by`, `component_sccs_by`, `try_component_sccs_by`)
- Matches C `isl_tarjan.c` ordering deterministically.
- **Edge direction convention (easy to invert!):** `follows(a, b) == true` means **`a` depends on `b` (edge `b -> a`)**, so `b`'s component appears **before** `a`'s component in the returned `Vec<Vec<T>>`.

```rust
use isl::sccs_by;

// "step2" follows "step1" => step1 must come first
let comps = sccs_by(["step2", "step1"], |a, b| *a == "step2" && *b == "step1");
assert_eq!(comps, vec![vec!["step1"], vec!["step2"]]);
```
