# `isl` — Exact Polyhedral Compilation in Pure Rust

> **Safe, `#![forbid(unsafe_code)]`, exact-arithmetic port of the Integer Set Library (isl 0.27).**
> Model loop nests as integer polyhedra, prove exact data dependences, tile and schedule computations, and emit C code—without `__isl_take`/`__isl_free` leaks, `void *user` casts, or global error flags.

*Default features: `["polynomial", "stream"]` · Rust 2024 edition (`rust-version = "1.88"`)*

---

## Why Polyhedral Compilation? (And Why Exact Integers?)

Compilers spend a surprising amount of time answering geometric questions about loops: *Can these two loops be swapped? Which write actually produced the value this read sees? How big a scratchpad buffer does a 32×32 tile need?*

You can't answer those safely with floating-point math or a plain LP solver, because **loop indices are integers**. Consider this tiny 3-line check:

```rust
use isl::{Context, IslResult};

let ctx = Context::new();

// Non-empty over the reals (i = 0.75), EMPTY over the integers:
let gap = ctx.read_set("{ [i] : 2*i > 1 and 2*i < 2 }")?;
assert!(gap.is_empty()?);

// Over the rationals, max(x + y) is 4/3 at (2/3, 2/3). Over integers, it is 1:
let poly = ctx.read_set("{ [x, y] : x >= 0 and y >= 0 and 2*x + y <= 2 and x + 2*y <= 2 }")?;
let obj = ctx.read_aff("{ [x, y] -> [x + y] }")?;
assert_eq!(poly.max_lp_val(&obj)?, ctx.val_fraction(4, 3));
assert_eq!(poly.max_val(&obj)?, ctx.val(1));
# Ok::<(), isl::IslError>(())
```

`isl` uses **arbitrary-precision exact rational arithmetic** and **Presburger solvers** (affine constraints + integer floor divisions). There is no rounding, no silent overflow, and no approximation unless you explicitly ask for one.

---

## Example 1: From a Sequential 2D Stencil to Tiled C Code

Here is a loop every systems programmer recognizes:

```c
for (int i = 1; i < N; i++)
    for (int j = 1; j < N; j++)
        A[i][j] = A[i - 1][j] + A[i][j - 1];
```

Each iteration `(i, j)` depends on the iteration directly to its left and directly below it:

```text
  j
  4 |  o ---> o ---> o ---> o
    |  ^      ^      ^      ^
  3 |  o ---> o ---> o ---> o
    |  ^      ^      ^      ^
  2 |  o ---> o ---> o ---> o
    |  ^      ^      ^      ^
  1 |  o ---> o ---> o ---> o
    +--------------------------- i
       1      2      3      4
```

In `isl`, you describe the **iteration domain** and **memory accesses** as sets and maps, and let the library do the rest:

1. **Dataflow (`UnionAccessInfo`)** solves a parametric integer program to find every exact Read-After-Write (RAW) dependence—and automatically identifies the boundary reads that have no prior write (live-ins).
2. **Scheduling (`ScheduleConstraints`)** finds a legal, locality-friendly schedule tree with a permutable 2D band.
3. **Tiling (`band_tile`)** blocks that band into cache-sized 32×32 tiles.
4. **Codegen (`AstBuild`)** lowers the schedule tree back into a C loop nest.

```rust
use isl::{AstBuild, Context, IslResult, MultiVal, ScheduleConstraints, UnionAccessInfo};

fn main() -> IslResult<()> {
    let ctx = Context::new();

    // 1. Describe the loop nest and its memory accesses.
    let domain = ctx.read_union_set("[N] -> { S[i, j] : 1 <= i < N and 1 <= j < N }")?;
    let writes = ctx.read_union_map("[N] -> { S[i, j] -> A[i, j] : 1 <= i < N and 1 <= j < N }")?;
    let reads = ctx.read_union_map(
        "[N] -> { S[i, j] -> A[i - 1, j] : 1 <= i < N and 1 <= j < N; \
                  S[i, j] -> A[i, j - 1] : 1 <= i < N and 1 <= j < N }",
    )?;
    let order = ctx.read_union_map("[N] -> { S[i, j] -> [i, j] }")?;

    // 2. Exact Read-After-Write (RAW) dependences + live-in boundary reads.
    let flow = UnionAccessInfo::from_sink(&reads)
        .set_must_source(&writes)
        .set_schedule_map(&order)
        .compute_flow()?;
    let raw_deps = flow.must_dependence();

    // Bonus: isl automatically finds the uninitialized boundary reads at i=1 or j=1!
    let live_ins = flow.must_no_source();
    assert!(!live_ins.is_empty()?);

    // 3. Compute a legal schedule tree, then tile its outer 2D band by 32x32.
    let schedule = ScheduleConstraints::on_domain(&domain)
        .set_validity(raw_deps)
        .set_proximity(raw_deps)
        .compute_schedule()?;

    let band = schedule.at([0]);
    let tile_sizes = MultiVal::from_iter(
        band.band_partial_schedule().set_space(),
        [ctx.val(32), ctx.val(32)],
    );
    let tiled = band.band_tile(&tile_sizes)?.schedule().clone();

    // 4. Lower the tiled schedule tree to C code.
    let c_code = AstBuild::new(&ctx).node_from_schedule(&tiled)?.to_c_str()?;
    println!("{c_code}");
    Ok(())
}
```

### Generated C Output

```c
for (int c0 = 0; c0 < N; c0 += 32)
  for (int c1 = 0; c1 < N; c1 += 32)
    for (int c2 = max(0, -c0 + 1); c2 <= min(31, N - c0 - 1); c2 += 1)
      for (int c3 = max(0, -c1 + 1); c3 <= min(31, N - c1 - 1); c3 += 1)
        S(c0 + c2, c1 + c3);
```

That's the entire loop-tiling pass—legality proved, boundary bounds handled for *any* symbolic `N`, zero off-by-one bugs.

---

## Example 2: Automatic Halo & Shared-Memory Sizing (`FixedBox`)

Polyhedral analysis isn't only for rewriting loops. Every GPU or accelerator programmer has hand-computed `TILE + 2 * HALO` shared-memory buffer sizes and chased an off-by-one bug.

With **`FixedBox`**, you give `isl` the memory access pattern of a single 32×32 tile (with symbolic tile origin `[ti, tj]` and point coordinates `0 <= pi, pj < 32`), and it derives the exact bounding box automatically:

```rust
use isl::{Context, IslResult};

let ctx = Context::new();

// Accesses made by one 32x32 tile of a 5-point stencil at symbolic origin (ti, tj):
let tile_reads = ctx.read_map(
    "[ti, tj] -> { \
        S[pi, pj] -> A[ti + pi - 1, tj + pj]     : 0 <= pi < 32 and 0 <= pj < 32; \
        S[pi, pj] -> A[ti + pi + 1, tj + pj]     : 0 <= pi < 32 and 0 <= pj < 32; \
        S[pi, pj] -> A[ti + pi,     tj + pj - 1] : 0 <= pi < 32 and 0 <= pj < 32; \
        S[pi, pj] -> A[ti + pi,     tj + pj + 1] : 0 <= pi < 32 and 0 <= pj < 32 \
    }",
)?;

let footprint = tile_reads.range()?.simple_fixed_box_hull()?;
assert!(footprint.is_valid());

// Offset: [ti, tj] -> { A[(-1 + ti), (-1 + tj)] }
// Size:   { A[34, 34] }  (+2 halo in each dimension!)
assert_eq!(footprint.size().at(0), ctx.val(34));
assert_eq!(footprint.size().at(1), ctx.val(34));
println!("offset = {}", footprint.offset());
println!("size   = {}", footprint.size());
# Ok::<(), isl::IslError>(())
```

No special-case stencil logic, no manual math: `isl` works out that a 32×32 tile reading ±1 neighbors touches a **34×34** box starting at **`(ti - 1, tj - 1)`**.

---

## Example 3: Type-Safe Pragmas & Deterministic Budgets (Why Rust?)

In C `isl`, attaching custom compiler metadata to a loop node means casting a `void *user` pointer on an `isl_id` and remembering to write a `free_user` callback. In Rust `isl`, `Id` carries identity only, and your metadata lives in a typed **`IdMap<V>`** (which doesn't even require `'static`—you can store borrowed IR references directly).

Here we tag the outer loop with `#pragma omp parallel for` using `IdMap`, `AstBuild::set_before_each_for`, and `AstPrintOptions::set_print_for`:

```rust
use isl::{
    AstBuild, AstPrintOptions, Context, IdMap, IslResult, OutputFormat, Printer,
    Schedule, ScheduleSpec, SpaceDim,
};

let ctx = Context::new();
let domain = ctx.read_union_set("{ S[i, j] : 0 <= i < 8 and 0 <= j < 8 }")?;
let band = ctx.read_multi_union_pw_aff("[{ S[i, j] -> [(i)] }, { S[i, j] -> [(j)] }]")?;
let sched = Schedule::from_spec(&domain, ScheduleSpec::band(band, ScheduleSpec::leaf()))?;

// Typed registry: no `void *user`, no `unsafe`, no manual destructor.
let mut pragmas: IdMap<&'static str> = IdMap::new();
let omp_tok = pragmas.insert_token("#pragma omp parallel for");

let ast = AstBuild::new(&ctx)
    .set_before_each_for(move |b| {
        if b.schedule_space()?.dim(SpaceDim::Set) == Some(1) {
            Ok(b.ctx().id_with_token("parallel", omp_tok))
        } else {
            Ok(b.ctx().id("seq"))
        }
    })
    .node_from_schedule(&sched)?;

let opts = AstPrintOptions::new(&ctx).set_print_for(move |p, opts, node| {
    if let Some(pragma) = node.annotation().and_then(|id| pragmas.get(id)) {
        p.start_line()?.print_str(pragma)?.end_line()?;
    }
    node.for_print(p, opts)?; // for_print avoids recursing back into this callback
    Ok(())
});

let mut p = Printer::to_str(&ctx);
p.set_output_format(OutputFormat::C);
ast.print(&mut p, &opts)?;
let code = p.into_string();

assert!(code.contains("#pragma omp parallel for"));
assert!(code.contains("for (int c0 = 0; c0 <= 7; c0 += 1)"));
# Ok::<(), isl::IslError>(())
```

### Bounded & Cancellable Execution

Because Presburger solvers can occasionally blow up on pathological inputs, `isl` makes resource limits first-class—returning a zero-allocation `LimitError` instead of aborting the process:

```rust
use isl::{Context, IslResult, LimitError};

let ctx = Context::new();
let cancel = ctx.cancel_token(); // Send + Sync: safe to trigger from another thread

let result = ctx.with_max_operations(100_000, |ctx| -> IslResult<bool> {
    let a = ctx.read_set("{ [i] : 0 <= i < 10 }")?;
    let b = ctx.read_set("{ [i] : 5 <= i < 15 }")?;
    Ok(a.intersect(&b)?.is_empty()?)
});
assert_eq!(result?, false);
assert!(!cancel.is_cancelled());
# Ok::<(), isl::IslError>(())
```

---

## Coming from C `isl 0.27`?

The algorithms and math match upstream `isl 0.27`; the API is redesigned for idiomatic, safe Rust:

| C `isl 0.27` | Rust `isl` |
|---|---|
| `__isl_take` / `__isl_keep` / `__isl_give` | Owned COW handles + `impl Borrow<T>` (pass `&x` to keep, `x` to move) |
| `NULL` / `isl_bool_error` + global error mode | 3-tier errors: infallible `T`, `LimitResult<T>`, domain errors → `IslError` |
| `void *user` on `isl_id` / `isl_access_info` | `IdToken` + `IdMap<V>` / generic `AccessInfo<T>` |
| `isl_dim_type` (one enum for everything) | Typed enums: `SpaceDim`, `SetDim`, `MapDim`, `LocalSpaceDim`, `SpaceTuple` |
| `isl_*_foreach_*` callbacks | Rust iterators: `set.points()?`, `union_set.entries()`, `walk_top_down` |
| `isl_ctx_abort` | `CancelToken` (`Send + Sync`) + `ctx.with_max_operations(...)` |

---

## Where to Go Next

- **[Human-Readable Manual](docs/guide/README.md)** — progressive narrative guide from quickstart to full compiler pipeline, with diagrams and appendices.
- **[AI / Compact Reference Index](docs/AI_INDEX.md)** — mental model, type lattice matrix, 3-tier error table, and top 15 semantic gotchas.
- **[Deep Technical Chapters](docs/manual/)** — exhaustive reference notes and edge cases for every subsystem.
- **[Complete API Ledger](docs/api-ledger.md)** — machine-extracted catalog of all 120 public types and 2,922 inherent methods.
