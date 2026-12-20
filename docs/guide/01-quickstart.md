# Chapter 1 — Introduction & 10-Minute Polyhedral Quickstart

Welcome to **`isl`**, a safe, pure-Rust (`#![forbid(unsafe_code)]`) port of the **Integer Set Library (isl 0.27)** with exact arbitrary-precision arithmetic.

If you are building a loop-optimizing compiler, verifying array accesses, scheduling computations onto parallel hardware, or analyzing integer polytopes, `isl` gives you the mathematical machinery to reason about *entire loop nests symbolically*—without unrolling them and without floating-point rounding bugs.

## What Is the Polyhedral Model?

Consider a simple 2D stencil loop written in C:

```c
for (int i = 1; i < N; i++) {
    for (int j = 1; j < N; j++) {
        // Statement S
        A[i][j] = A[i - 1][j] + A[i][j - 1];
    }
}
```

Instead of thinking of this loop as syntax, the **polyhedral model** views it as three mathematical objects:

1. **Iteration domain** — the set of integer points `(i, j)` where statement `S` executes:
   ```text
   [N] -> { S[i, j] : 1 <= i < N and 1 <= j < N }
   ```
2. **Access relations** — maps from each iteration `S[i, j]` to the array elements it reads or writes:
   ```text
   writes: [N] -> { S[i, j] -> A[i, j]     : 1 <= i < N and 1 <= j < N }
   reads:  [N] -> { S[i, j] -> A[i - 1, j] : 1 <= i < N and 1 <= j < N;
                    S[i, j] -> A[i, j - 1] : 1 <= i < N and 1 <= j < N }
   ```
3. **Schedule** — a tree (or map) that assigns every iteration an execution timestamp, determining the order in which points run.

Visualized on a 2D integer lattice (for `N = 5`), every dot is an execution of `S[i, j]`, and arrows show **data dependences** (where a value written by one iteration is read by a later one):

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

Every arrow points right (`i -> i+1`) or up (`j -> j+1`). That immediately tells a compiler two things:

- The two loops are **permutable** (you can swap or tile them safely).
- Points on the same anti-diagonal (`i + j = const`) have no arrows between them and can run **in parallel**!

---

## A Complete 10-Minute Compiler Pass

In the example below, we run the entire four-stage polyhedral compiler pipeline on our 2D stencil:

```mermaid
flowchart LR
    D["1. Domain & Accesses\n(UnionSet / UnionMap)"] --> F["2. Dependence Analysis\n(UnionAccessInfo → UnionFlow)"]
    F --> S["3. Scheduling\n(ScheduleConstraints → Schedule)"]
    S --> A["4. AST Codegen\n(AstBuild → AstNode → C)"]
```

```rust
use isl::{AstBuild, Context, IslResult, ScheduleConstraints, UnionAccessInfo};

fn main() -> IslResult<()> {
    // Every ISL object belongs to a Context (owned, cheap to clone, single-threaded).
    let ctx = Context::new();

    // 1. Describe the loop nest and its memory accesses.
    let domain = ctx.read_union_set("[N] -> { S[i, j] : 1 <= i < N and 1 <= j < N }")?;
    let writes = ctx.read_union_map("[N] -> { S[i, j] -> A[i, j] : 1 <= i < N and 1 <= j < N }")?;
    let reads = ctx.read_union_map(
        "[N] -> { S[i, j] -> A[i - 1, j] : 1 <= i < N and 1 <= j < N; \
                  S[i, j] -> A[i, j - 1] : 1 <= i < N and 1 <= j < N }",
    )?;
    let original_order = ctx.read_union_map("[N] -> { S[i, j] -> [i, j] }")?;

    // 2. Compute exact Read-After-Write (RAW) dependences.
    let flow = UnionAccessInfo::from_sink(&reads)
        .set_must_source(&writes)
        .set_schedule_map(&original_order)
        .compute_flow()?;
    let raw_deps = flow.must_dependence();

    // 3. Ask the Pluto-style scheduler for a valid, locality-friendly schedule.
    let schedule = ScheduleConstraints::on_domain(&domain)
        .set_validity(raw_deps)
        .set_proximity(raw_deps)
        .compute_schedule()?;

    // 4. Lower the schedule tree to a C AST and print it.
    let ast = AstBuild::new(&ctx).node_from_schedule(&schedule)?;
    let c_code = ast.to_c_str()?;

    assert!(c_code.contains("for (int"));
    assert!(c_code.contains("S("));
    println!("{c_code}");
    Ok(())
}
```

### What Just Happened?

1. **Parsing:** `ctx.read_union_set` and `ctx.read_union_map` parsed human-readable mathematical notation into exact integer polyhedra.
2. **Exact Dataflow:** `UnionAccessInfo` solved a parametric integer program to find, for every read, the *exact* last write touching the same array element `A[i, j]`.
3. **Scheduling:** `ScheduleConstraints` formulated legality (`validity`) and locality (`proximity`) constraints and returned a `Schedule` tree.
4. **Code Generation:** `AstBuild` turned the schedule tree into an imperative `AstNode` loop nest, and `.to_c_str()` emitted clean C code.

> **Common Pitfall:** Calling `ast.to_str()` emits ISL's **YAML** representation, not C! Always use **`ast.to_c_str()?`** (or a `Printer` with `OutputFormat::C`) when you want C code.

---

## Cargo Features & Rust Version

- **Rust edition:** 2024 (`rust-version = "1.88"`).
- **Safety:** `#![forbid(unsafe_code)]`.
- **Default features:** `["polynomial", "stream"]`.
  - `polynomial` enables quasi-polynomials, folds, and Bernstein/interval range bounds ([Chapter 9](09-quasi-polynomials-and-bounds.md)).
  - `stream` enables incremental multi-object parsing and lexing via `Stream`, `StreamObj`, and `Token` ([Chapter 3](03-notation-and-io.md)).
  - Build with `--no-default-features` if you only need Presburger sets, maps, dependence analysis, scheduling, and code generation.

---

## Where to Go Next

- **New to the Rust API?** Continue to [Chapter 2 — Contexts, Ownership & the 3-Tier Error Model](02-contexts-ownership-errors.md).
- **Want to jump straight into a compiler pipeline?** Skim [Chapter 3 — Reading & Writing ISL Notation](03-notation-and-io.md), then jump to Part IV ([Chapters 10](10-dependence-and-dataflow.md)–[12](12-ast-codegen-and-printing.md)).
- **Coming from C `isl 0.27`?** Read [Appendix C — Migrating from C `isl 0.27`](appendix-c-c-migration.md) alongside Chapter 2.
