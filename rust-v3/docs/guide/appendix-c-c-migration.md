# Appendix C — Migrating from C `isl 0.27`

This appendix maps C `isl 0.27` concepts, function names, and CLI utilities (`isl_cat`, `isl_pip`, `isl_bound`, `isl_flow`, `isl_schedule`, `isl_codegen`, `isl_closure`) to idiomatic pure-Rust `isl`.

---

## 1. Fundamental Paradigm Shifts

| C `isl 0.27` | Rust `isl` | Why It Changed |
|---|---|---|
| `isl_ctx_alloc()` / `isl_ctx_free(ctx)` | `Context::new()` / `Context::with_options(opts)` | `Rc`-backed, automatic `Drop`; objects keep their context alive. |
| `__isl_take` / `__isl_keep` / `__isl_give` | Owned `self` (COW) + `impl Borrow<T>` + `&self` | Pass `&x` to keep or `x` to move; no manual `*_copy`/`*_free`. |
| `NULL` / `isl_stat_error` / `isl_bool_error` | 3-Tier Error Model (`T`, `LimitResult<T>`, domain errors → `IslError`) | Exhaustive `?` propagation instead of mutable global error flags. |
| `isl_ctx_set_on_error(...)` | Removed (bugs panic with `#[track_caller]`; runtime errors return `Result`) | No global error-mode footguns. |
| `isl_ctx_abort(ctx)` | `CancelToken` (`Send + Sync`) or `ctx.abort()` / `ctx.resume()` | Thread-safe atomic cancellation. |
| `isl_ctx_set_max_operations` | `ctx.with_max_operations(limit, \|c\| ...)` | Scoped RAII budget restoration. |
| `void *user` on `isl_id` | `IdToken` + `IdMap<V>` | Type-safe, lifetime-safe, `#![forbid(unsafe_code)]`. |
| `void *id` on `isl_access_info` | Generic `AccessInfo<T>` / `Flow<T>` | Direct typed Rust keys. |
| `isl_*_list` | `Vec<T>`, `&[T]`, `impl IntoIterator<Item = T>` | Idiomatic Rust collections. |
| `isl_dim_type` | `SpaceDim`, `SetDim`, `MapDim`, `LocalSpaceDim`, `AffCoeffDim`, `SpaceTuple` | Compile-time dimension checks. |
| `isl_*_foreach_*` callbacks | Iterators (`set.points()?`, `union_set.entries()`, `set.basic_sets()`, `walk_top_down`) | Composable with `for`, `.filter()`, `?`, and `break`. |
| `isl_printer_to_file(ctx, FILE*)` | `Printer::to_writer(&ctx, writer)` for any `W: std::io::Write` | Accepts borrowed writers (`&mut Vec<u8>`, etc.). |

---

## 2. Common C → Rust Name Translations

| C `isl 0.27` | Rust `isl` | Gotcha / Note |
|---|---|---|
| `isl_set_is_disjoint(s1, s2)` | `s1.is_disjoint_from(&s2)?` | `Set::is_disjoint(&self)` (0-arg) checks internal disjuncts! |
| `isl_map_apply_range(m1, m2)` | `m1.apply_range(&m2)?` | Left-to-right composition (`m2 ∘ m1`). |
| `isl_set_project_out` / `eliminate` | `project_out` / `eliminate` | `project_out` shrinks space; `eliminate` keeps dims unconstrained. |
| `isl_set_sample_point(s)` | `s.sample_point()?` → `Option<Point>` | `None` if empty. |
| `isl_set_lexmin` / `lexmax` | `lexmin()` / `lexmax()` → `Result<_, LexOptError>` | `LexOptError::Unbounded` on unbounded inputs. |
| `isl_map_transitive_closure(m, &exact)` | `let (tc, exact) = m.transitive_closure()?;` | Returns `(Self, bool)` tuple. |
| `isl_pw_aff_add` / `union_add` | `pa1.add(&pa2)?` / `pa1.union_add(&pa2)?` | `add` intersects domains; `union_add` unions them. |
| `isl_pw_multi_aff_from_map(m)` | `PwMultiAff::from_map(m)?` → `Option<PwMultiAff>` | `None` if multi-valued. |
| `isl_pw_qpolynomial_bound` | `let (fold, tight) = pwqp.bound(FoldKind::Max)?;` | Requires `feature = "polynomial"`. |
| `isl_ast_node_for_print` | `node.for_print(p, opts)?` | Call inside `set_print_for` to avoid recursion! |
| `isl_ast_node_to_C_str(node)` | `node.to_c_str()?` | `to_str()` emits YAML, not C! |
| `isl_stream_read_obj` | `stream.read_obj()?` → `StreamObj` | Requires `feature = "stream"`. |

*(For the complete 2,922-method signature catalog, see [api-ledger.md](../api-ledger.md).)*

---

## 3. Recipes for the 7 C CLI Tools

### `isl_cat` — Parse & Re-Print in Another Format
```rust
use isl::{Context, OutputFormat, Printer, StreamObj};

let ctx = Context::new();
let mut stream = ctx.stream_str("[n] -> { [i] : 0 <= i < n }");
let mut printer = Printer::to_str(&ctx);
printer.set_output_format(OutputFormat::Omega);

match stream.read_obj()? {
    StreamObj::Set(set) => { printer.print_set(&set)?; }
    StreamObj::Map(map) => { printer.print_map(&map)?; }
    StreamObj::UnionSet(us) => { printer.print_union_set(&us)?; }
    StreamObj::UnionMap(um) => { printer.print_union_map(&um)?; }
    other => panic!("unexpected object: {other:?}"),
}
assert!(!printer.as_str().is_empty());
# Ok::<(), isl::IslError>(())
```

### `isl_pip` — Parametric Integer Programming
```rust
use isl::{Context, PipContext};

let ctx = Context::new();
ctx.set_pip_context(PipContext::Gbr);
let map = ctx.read_map("[n] -> { [i] -> [j] : 0 <= i < n and i <= j <= n }")?;
let min_fn = map.lexmin_pw_multi_aff()?;
assert_eq!(min_fn.len(), 1);
# Ok::<(), isl::IslError>(())
```

### `isl_bound` — Polynomial Optimization (`feature = "polynomial"`)
```rust
use isl::{BoundAlgorithm, Context, FoldKind};

let ctx = Context::new();
ctx.set_bound_algorithm(BoundAlgorithm::Bernstein);
let pwqp = ctx.read_pw_qpolynomial("[n] -> { [i] -> i^2 + 1 : 0 <= i <= n }")?;
let (upper, _tight) = pwqp.bound(FoldKind::Max)?;
assert!(!upper.is_empty());
# Ok::<(), isl::IslError>(())
```

### `isl_flow` — Exact Dependence Analysis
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
assert!(!flow.must_dependence().is_empty()?);
# Ok::<(), isl::IslError>(())
```

### `isl_schedule` + `isl_codegen` — Schedule & Emit C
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
let c_code = AstBuild::new(&ctx).node_from_schedule(&schedule)?.to_c_str()?;
assert!(c_code.contains("for (int") && c_code.contains("S("));
# Ok::<(), isl::IslError>(())
```

### `isl_closure` — Transitive Closure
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
