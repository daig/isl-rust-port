# 11. C `isl 0.27` → Rust `isl` Migration Map & CLI Recipes

This chapter bridges C `isl 0.27` idioms, function names, and standalone CLI tools (`isl_cat`, `isl_pip`, `isl_bound`, `isl_flow`, `isl_schedule`, `isl_codegen`, `isl_closure`) directly to their idiomatic pure-Rust equivalents.

---

## 1. Fundamental Paradigm Shifts

| C `isl 0.27` Concept | Rust `isl` Equivalent | Why It Changed |
|---|---|---|
| `isl_ctx_alloc()` / `isl_ctx_free(ctx)` | `Context::new()` / `Context::with_options(opts)` (automatic `Drop`) | Reference-counted `Context` (`Rc`-backed, `!Send + !Sync`). Objects hold an internal handle; freeing order never matters. |
| `__isl_take` / `__isl_keep` / `__isl_give` | Owned `self` (COW) + `impl Borrow<T>` for secondary args + `&self` for queries | Pass `&x` to keep or `x` to move; no manual `*_copy()` / `*_free()` leaks or use-after-free bugs. |
| `NULL` / `isl_stat_error` / `isl_bool_error` + `isl_ctx_last_error` | **3-Tier Error Model:** Tier 1 infallible (`-> T`), Tier 2 budget (`LimitResult<T>`), Tier 3 domain (`LexOptError`, `ScanError`, `MatrixError`, `ParseError`, `PrintError`, `ScheduleError`, `CodegenError`) | Exhaustive `?` propagation; `IslError` unifies all tiers via `From`. |
| `isl_ctx_set_on_error(ctx, ISL_ON_ERROR_ABORT/WARN/CONTINUE)` | Removed — programmer bugs (wrong context, out-of-bounds dim, space mismatch) panic with `#[track_caller]`; algorithmic/runtime errors return `Result` | No global mutable error-mode footguns. |
| `isl_ctx_abort(ctx)` (from signal handler / another thread) | `let tok = ctx.cancel_token();` (`Send + Sync`), call `tok.cancel()` from any thread, or `ctx.abort()` / `ctx.resume()` | Thread-safe atomic cancellation without UB. |
| `isl_ctx_set_max_operations` + `reset_operations` | `ctx.with_max_operations(budget, \|c\| ...)` (or manual `set_max_operations`/`reset_operations`) | Scoped RAII budget restoration on exit/error. |
| `void *user` on `isl_id` | `IdToken` + `IdMap<V>` (`ctx.id_with_token("name", tok)`) | Type-safe, lifetime-safe, `#![forbid(unsafe_code)]`. |
| `void *id` on `isl_access_info` | Generic `AccessInfo<T>` / `Flow<T>` | Directly stores typed Rust keys (`T: Clone + Eq`). |
| `isl_*_list` (`isl_id_list`, `isl_val_list`, `isl_set_list`, ...) | Standard Rust `Vec<T>`, slices `&[T]`, `impl IntoIterator<Item = T>` | No boilerplate C list types. |
| `isl_dim_type` (one enum for every space kind) | Typed enums: `SpaceDim`, `SetDim`, `MapDim`, `LocalSpaceDim`, `AffCoeffDim`, `SpaceTuple` | Compile-time prevention of using `MapDim::In` on a `Set`. |
| `isl_bool` (`isl_bool_false`/`true`/`error`) | `bool` (Tier 1) or `LimitResult<bool>` (Tier 2) | No three-valued boolean traps. |
| `isl_set_foreach_point` / `isl_*_foreach_*` callbacks | Rust iterators: `set.points()?` (lazy `Points`), `union_set.entries()`, `set.basic_sets()`, `basic_set.constraints()`, `pw_aff.pieces()`, `node.walk_top_down(...)` | Composable with `for`, `.map()`, `.filter()`, `?`, and early `break`. |
| `isl_printer_to_file(ctx, FILE*)` | `Printer::to_writer(&ctx, writer)` for any `W: std::io::Write` | Works with `&mut Vec<u8>`, `File`, `Stdout`, etc. without `'static`. |

---

## 2. Subsystem-by-Subsystem C → Rust Translation Table

### Context, Options & Values

| C `isl 0.27` | Rust `isl` | Notes |
|---|---|---|
| `isl_ctx_alloc()` | `Context::new()` | Or `Context::with_options(ContextOptions::default().with_...)` |
| `isl_options_set_<opt>(ctx, v)` | `ctx.set_<opt>(v)` or `ContextOptions::with_<opt>(v)` | Typed enums (`ScheduleAlgorithm`, `BoundAlgorithm`, `ClosureAlgorithm`, `ConvexHullAlgorithm`, `PipContext`, `GbrMode`, `BernsteinRecurse`, `SeparationBounds`) |
| `isl_val_int_from_si(ctx, n)` | `ctx.val(n)` | Accepts any Rust integer via `IntoVal` |
| `isl_val_int_from_chunks(ctx, n, size, chunks)` | `ctx.val_from_chunks(chunk_bytes, chunks)` | Little-endian unsigned magnitude chunks |
| `isl_val_add` / `sub` / `mul` / `div` | `+`, `-`, `*`, `/` (or `.add()`, `.sub()`, `.mul()`, `.div()`) | Infix operators support `Val`, `&Val`, and Rust integer primitives on either side |
| `isl_val_get_num_si` / `get_den_si` | `val.to_i64()`, `val.numerator_i64()`, `val.denominator_i64()`, `val.to_f64()` | Returns `Option<i64>` if out of `i64` range or non-finite |
| `isl_id_alloc(ctx, name, user)` | `ctx.id(name)` / `ctx.id_with_token(name, tok)` / `ctx.anonymous_id()` | Use `IdMap<V>` keyed by `IdToken` for user payloads |
| `isl_vec` / `isl_mat` | `IntVec` / `IntMat` | Linear algebra ops (`right_inverse`, `right_kernel`, `row_basis`, `unimodular_complete`) return `Result<_, MatrixError>` |
| `isl_vertices_foreach_vertex` / `foreach_cell` | `vertices.vertices()` / `vertices.cells()` | Standard Rust iterators |

### Spaces, Local Spaces & Constraints

| C `isl 0.27` | Rust `isl` | Notes |
|---|---|---|
| `isl_space_set_alloc(ctx, p, n)` | `ctx.set_space(p, n)` / `SetSpace::anonymous(&ctx, p, n)` | Typed `SetSpace` converts to `Space` via `Into`/`as_space()` |
| `isl_space_alloc(ctx, p, i, o)` | `ctx.map_space(p, i, o)` / `MapSpace::anonymous(&ctx, p, i, o)` | Typed `MapSpace` |
| `isl_space_params_alloc(ctx, p)` | `ctx.params_space(p)` | Parameter-only `Space` |
| `isl_space_get_tuple_id(s, isl_dim_in)` | `space.tuple_id(SpaceTuple::In)` | `SpaceTuple::{In, Out, Set}` |
| `isl_space_wrap` / `unwrap` / `curry` / `uncurry` / `zip` | `space.wrap()` / `unwrap()` / `curry()` / `uncurry()` / `zip()` | Also available on `Set`/`Map`/`BasicSet`/`BasicMap` |
| `isl_local_space_from_space(s)` | `LocalSpace::from(s)` | `div(pos) -> Aff` (unfloored argument), `divs_known()`, `n_div()` |
| `isl_constraint_alloc_inequality(ls)` / `_equality(ls)` | `Constraint::inequality_zero(ls)` / `Constraint::equality_zero(ls)` | Set coefficients via `set_constant(v)`, `set_coefficient(LocalSpaceDim::..., pos, v)` (or `Constraint::inequality_from_aff(&aff)`) |

### Sets, Maps & Unions

| C `isl 0.27` | Rust `isl` | Notes |
|---|---|---|
| `isl_set_read_from_str(ctx, s)` | `ctx.read_set(s)?` or `Set::read_from_str(&ctx, s)?` | Same pattern for all types (`read_map`, `read_union_set`, `read_union_map`, ...) |
| `isl_set_is_disjoint(s1, s2)` | `s1.is_disjoint_from(&s2)?` | **Watch out:** `Set::is_disjoint(&self)` (0-arg) tests internal basic-set disjointness! Always use `is_disjoint_from(&other)` for binary disjointness |
| `isl_set_apply(s, m)` / `isl_map_apply_range(m1, m2)` | `s.apply(&m)?` / `m1.apply_range(&m2)?` | `m1.apply_range(&m2)` computes `m2 ∘ m1` (left-to-right: `x -> y` then `y -> z`) |
| `isl_set_project_out` vs `isl_set_eliminate` | `project_out(SetDim::Set, first, n)?` vs `eliminate(SetDim::Set, first, n)?` | `project_out` shrinks space dimension; `eliminate` keeps dimension unconstrained |
| `isl_set_coalesce` / `gist` / `detect_equalities` / `remove_redundancies` | Same names (`?` returns `LimitResult<Self>`) | Call `coalesce()` + `remove_redundancies()` to simplify intermediate sets |
| `isl_set_convex_hull` / `simple_hull` / `affine_hull` / `polyhedral_hull` | Same names (`LimitResult<BasicSet>`) | `unshifted_simple_hull()`, `plain_unshifted_simple_hull()` also available |
| `isl_set_sample_point(s)` | `s.sample_point()?` -> `Option<Point>` | Returns `None` if empty (no `NaN` point sentinel) |
| `isl_set_foreach_point(s, fn, user)` | `for pt in s.points()? { let pt = pt?; ... }` | Returns `Err(ScanError::Unbounded)` if infinite; lazy streaming |
| `isl_set_lexmin` / `isl_map_lexmin` / `lexmax` | `lexmin()` / `lexmax()` -> `Result<_, LexOptError>` | `LexOptError::Unbounded` on unbounded objective; also `lexmin_pw_multi_aff()` / `partial_lexmin()` |
| `isl_map_transitive_closure(m, &exact)` | `let (tc, exact) = m.transitive_closure()?;` | Returns `(Self, bool)` tuple — no `&mut isl_bool` out-parameter |
| `isl_map_power(m, &exact)` / `fixed_power_val(m, v)` | `m.power()?` -> `(Map, bool)` / `m.fixed_power_val(v)?` | Same for `UnionMap` |
| `isl_union_set_foreach_set(us, fn, user)` | `for set in us.entries() { ... }` | `ExactSizeIterator<Item = Set>`; same `entries()` on `UnionMap`, `UnionPw*` |
| `isl_union_set_compute_schedule` (legacy) | `ScheduleConstraints::on_domain(dom).set_validity(...).compute_schedule()?` | Or shorthand `domain.compute_schedule(&validity, &proximity)?` |

### Affine, Piecewise & Quasi-Polynomial Expressions

| C `isl 0.27` | Rust `isl` | Notes |
|---|---|---|
| `isl_aff_add` / `sub` / `neg` / `scale_val` | `+`, `-`, `-x`, `.scale_val(v)` | Tier 1 infallible on `Aff` and `MultiAff` |
| `isl_pw_aff_add` vs `isl_pw_aff_union_add` | `pa1.add(&pa2)?` (intersects domains) vs `pa1.union_add(&pa2)?` (unions domains) | Critical semantic distinction (see Ch. 05) |
| `isl_pw_multi_aff_from_map(m)` | `PwMultiAff::from_map(m)?` -> `Option<PwMultiAff>` | Returns `None` if map is not single-valued |
| `isl_pw_aff_cond(c, t, e)` | `cond.cond(&then_pa, &else_pa)?` | Piecewise if-then-else |
| `isl_pw_qpolynomial_bound(pwqp, type, &tight)` | `let (fold, tight) = pwqp.bound(FoldKind::Max)?;` | Requires `feature = "polynomial"` (default); returns `(PwQPolynomialFold, bool)` |

### Dependence Analysis, Schedules & AST Codegen

| C `isl 0.27` | Rust `isl` | Notes |
|---|---|---|
| `isl_union_access_info_from_sink(sinks)` | `UnionAccessInfo::from_sink(sinks)` | Chain `.set_must_source(...)`, `.set_may_source(...)`, `.set_kill(...)`, `.set_schedule(...)`, `.compute_flow()?` |
| `isl_union_flow_get_must_dependence` / `full_must_dependence` | `flow.must_dependence()` / `flow.full_must_dependence()` | `full_*` preserves tagged/array domain info |
| `isl_access_info_alloc` / `isl_flow` | `AccessInfo::<T>::new(...)` / `Flow<T>` | Generic over statement/access key `T` |
| `isl_schedule_get_root` + `isl_schedule_node_child` / `parent` | `schedule.root()` (zipper cursor) or `schedule.at([0, 1])` | Or construct trees declaratively via `Schedule::from_spec(dom, ScheduleSpec::...)` |
| `isl_schedule_node_band_tile(node, sizes)` | `node.band_tile(sizes)?` | Returns `ScheduleResult<ScheduleNode>` |
| `isl_ast_build_from_context(ctx_set)` | `AstBuild::from_context(&ctx_set)` | Or `AstBuild::new(&ctx)` |
| `isl_ast_build_node_from_schedule` | `build.node_from_schedule(&schedule)?` | Returns `CodegenResult<AstNode>` |
| `isl_ast_node_for_print` | `node.for_print(p, opts)?` | Use inside `set_print_for` callback to avoid infinite recursion |
| `isl_ast_node_to_C_str(node)` | `node.to_c_str()?` | Returns `PrintResult<String>` (`PrintError::UnnamedIdentifier` on anonymous IDs) |
| `isl_printer_to_str` / `to_file` | `Printer::to_str(&ctx)` / `Printer::to_writer(&ctx, writer)` | `&mut self` chaining; `OutputFormat::{Isl, C, Latex, Omega, Polylib, PolylibConstraints, ExtPolylib}` |
| `isl_stream_new_file` / `isl_stream_read_obj` | `Stream::new_buf_read` / `ctx.stream_str` + `stream.read_obj()?` | Requires `feature = "stream"` (default); returns `StreamObj` enum |

---

## 3. Rust Recipes for C `isl` CLI Tools

The C distribution ships small utility binaries (`isl_cat`, `isl_pip`, `isl_bound`, `isl_flow`, `isl_schedule`, `isl_codegen`, `isl_closure`). Here is the exact idiomatic Rust equivalent of each tool.

### 1. `isl_cat` — Parse Any Object and Re-Print in Another Format

```rust
use isl::{Context, OutputFormat, Printer, StreamObj};

let ctx = Context::new();
let mut stream = ctx.stream_str("[n] -> { [i] : 0 <= i < n }");
let mut printer = Printer::to_str(&ctx);
printer.set_output_format(OutputFormat::Omega);

match stream.read_obj()? {
    StreamObj::Set(set) => {
        printer.print_set(&set)?;
    }
    StreamObj::Map(map) => {
        printer.print_map(&map)?;
    }
    StreamObj::UnionSet(us) => {
        printer.print_union_set(&us)?;
    }
    StreamObj::UnionMap(um) => {
        printer.print_union_map(&um)?;
    }
    other => panic!("unexpected object: {other:?}"),
}
assert!(!printer.as_str().is_empty());
# Ok::<(), isl::IslError>(())
```

### 2. `isl_pip` — Parametric Integer Programming (`lexmin` / `lexmax`)

```rust
use isl::{Context, PipContext};

let ctx = Context::new();
ctx.set_pip_context(PipContext::Gbr);
let map = ctx.read_map("[n] -> { [i] -> [j] : 0 <= i < n and i <= j <= n }")?;
let min_fn = map.lexmin_pw_multi_aff()?;
assert_eq!(min_fn.len(), 1);
# Ok::<(), isl::IslError>(())
```

### 3. `isl_bound` — Polynomial Optimization Over Parametric Polytopes (`feature = "polynomial"`)

```rust
use isl::{BoundAlgorithm, Context, FoldKind};

let ctx = Context::new();
ctx.set_bound_algorithm(BoundAlgorithm::Bernstein);
let pwqp = ctx.read_pw_qpolynomial("[n] -> { [i] -> i^2 + 1 : 0 <= i <= n }")?;
let (upper, _tight) = pwqp.bound(FoldKind::Max)?;
assert!(!upper.is_empty());
# Ok::<(), isl::IslError>(())
```

### 4. `isl_flow` — Exact Dependence Analysis (`UnionAccessInfo` → `UnionFlow`)

```rust
use isl::{Context, UnionAccessInfo};

let ctx = Context::new();
let reads = ctx.read_union_map("{ S[i] -> A[i - 1] : 1 <= i < 8 }")?;
let writes = ctx.read_union_map("{ S[i] -> A[i] : 0 <= i < 8 }")?;
let sched = ctx.read_union_map("{ S[i] -> [i] : 0 <= i < 8 }")?;

let flow = UnionAccessInfo::from_sink(reads)
    .set_must_source(writes)
    .set_schedule_map(sched)
    .compute_flow()?;
let raw_deps = flow.must_dependence();
assert!(!raw_deps.is_empty()?);
# Ok::<(), isl::IslError>(())
```

### 5. `isl_schedule` + `isl_codegen` — Full Pluto-Style Schedule & C Code Generation

```rust
use isl::{AstBuild, Context, ScheduleConstraints};

let ctx = Context::new();
let domain = ctx.read_union_set("{ S[i, j] : 0 <= i < 8 and 0 <= j < 8 }")?;
let validity = ctx.read_union_map(
    "{ S[i, j] -> S[i + 1, j] : 0 <= i < 7 and 0 <= j < 8; \
       S[i, j] -> S[i, j + 1] : 0 <= i < 8 and 0 <= j < 7 }",
)?;

let schedule = ScheduleConstraints::on_domain(domain)
    .set_validity(&validity)
    .set_proximity(&validity)
    .compute_schedule()?;

let c_code = AstBuild::new(&ctx)
    .node_from_schedule(&schedule)?
    .to_c_str()?;
assert!(c_code.contains("for (int"));
assert!(c_code.contains("S("));
# Ok::<(), isl::IslError>(())
```

### 6. `isl_closure` — Transitive Closure (`exact` Flag Tuple)

```rust
use isl::{ClosureAlgorithm, Context};

let ctx = Context::new();
ctx.set_closure(ClosureAlgorithm::Isl);
let step = ctx.read_map("{ [i] -> [i + 2] : 0 <= i < 10 }")?;
let (closure, exact) = step.transitive_closure()?;
assert!(exact);
assert!(closure.is_equal(&ctx.read_map("{ [i] -> [j] : 0 <= i < j <= 11 and (j - i) mod 2 = 0 }")?)?);
# Ok::<(), isl::IslError>(())
```
