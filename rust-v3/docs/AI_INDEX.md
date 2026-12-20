# `isl` (Rust Port) — AI Reference Index

> **Start here before reading `rust-v3/src/`.**
> Pure-Rust (`#![forbid(unsafe_code)]`), exact-arithmetic port of **isl 0.27** (`rust-v3/`).
> Default Cargo features: `["polynomial", "stream"]`.
>
> **3-Layer Docs Architecture:**
> - **Layer 1 (this file):** Mental model, type lattice, 3-tier error table, top 15 gotchas, task router.
> - **Layer 2 (`docs/manual/01-*.md` … `11-*.md`):** Deep mathematical semantics, implicit mini-DSLs, and runnable doctested recipes (all compiled by `cargo test --doc`).
> - **Layer 3 (`docs/api-ledger.md`):** Complete machine-extracted public API catalog (120 items, 2,922 macro-expanded methods), drift-checked against `rustdoc` by `tests/api_ledger.rs`.

---

## 1. Core Mental Model

- **Owned COW handles:** Every ISL object holds an `Rc` handle to its `Context` and its data. Cloning is `O(1)`. Objects are `'static`, `!Send + !Sync` (stay on one thread; `CancelToken`, `ContextOptions`, `IdToken`, `Token`, `IoWriter` are `Send + Sync`).
- **Flexible ownership:** Consuming methods take `self` (mutating in-place when refcount == 1) and secondary args take `impl Borrow<T>` — pass `&x` to keep or `x` to move.
- **Exact arithmetic:** Arbitrary-precision integers/rationals (`Val`) and Presburger arithmetic (affine constraints + integer floor divisions). Never floating-point except explicit `Val::to_f64()` / `Printer::print_double()`.
- **Context identity:** Combining objects from two different `Context`s panics immediately (check with `ctx.same_context(&other)`). Exceptions that work cross-context: `Val` comparisons, `Id` equality, structural `Space` equality.

---

## 2. Type Lattice Matrix

ISL's core types are the Cartesian product of **Disjunction** (convex → union → multi-space) and **Expression** (none → affine → piecewise → multi → quasi-polynomial):

| Disjunction \ Expression | Relation / Set | Single Expression | Tuple of Expressions | Quasi-Polynomial (`feature = "polynomial"`) |
|---|---|---|---|---|
| **Single Convex** | `BasicSet`, `BasicMap` | `Aff` | `MultiAff`, `MultiVal`, `MultiId` | `QPolynomial`, `QPolynomialFold` |
| **Single-Space Union / Piecewise** | `Set`, `Map` | `PwAff` | `PwMultiAff`, `MultiPwAff` | `PwQPolynomial`, `PwQPolynomialFold` |
| **Multi-Space Union** | `UnionSet`, `UnionMap` | `UnionPwAff` | `UnionPwMultiAff`, `MultiUnionPwAff` | `UnionPwQPolynomial`, `UnionPwQPolynomialFold` |

### Supporting, Engine & I/O Types

| Category | Types |
|---|---|
| **Context & Control** | `Context`, `ContextOptions`, `CancelToken`, `Walk`, 8 option enums (`ScheduleAlgorithm`, `BoundAlgorithm`, `ClosureAlgorithm`, `ConvexHullAlgorithm`, `PipContext`, `GbrMode`, `BernsteinRecurse`, `SeparationBounds`) |
| **Scalars, IDs, Storage** | `Val`, `IntoVal`, `Id`, `IdToken`, `IdMap<V>`, `IntVec`, `IntMat`, `sccs_by` / `component_sccs_by` |
| **Spaces & Constraints** | `Space`, `SetSpace`, `MapSpace`, `LocalSpace`, `Constraint`, `ConstraintKind`, dim enums (`SpaceDim`, `SetDim`, `MapDim`, `LocalSpaceDim`, `AffCoeffDim`, `SpaceTuple`) |
| **Geometry & Iteration** | `Point`, `Points`, `StrideInfo`, `FixedBox`, `Vertices`, `Vertex`, `Cell`, `LpResult`, `Term`, `FoldKind` |
| **Dataflow / Dependence** | `UnionAccessInfo`, `UnionFlow`, `AccessInfo<T>`, `Flow<T>`, `AccessRestriction`, `ExecutionOrder`, `AccessLevelBefore` |
| **Scheduling** | `Schedule`, `ScheduleNode`, `ScheduleNodeKind`, `ScheduleNodeView`, `ScheduleConstraints`, `ScheduleSpec`, `BandSpec`, `AstLoopType` |
| **AST & Codegen** | `AstBuild`, `AstNode`, `AstNodeKind`, `AstNodeView`, `AstExpr`, `AstExprKind`, `AstExprView`, `AstOp`, `AstPrintOptions` |
| **I/O & Streaming** | `Printer<S>`, `IoWriter<W>`, `DynPrinter<'a>`, `OutputFormat`, `YamlStyle`; (`feature = "stream"`) `Stream<'a>`, `StreamObj`, `Token`, `TokenKind` |

---

## 3. 3-Tier Complexity & Error Model

| Tier | Operations | Return Type | Budget / Panics |
|---|---|---|---|
| **Tier 1 (Structural)** | `Context`, `Space`, `Val`, `Id`, `IntVec`, `Aff`, `MultiAff`, `Constraint`, O(1) queries, `plain_*` checks | `T` (infallible) | Records op count but never checks quota. Programmer bugs (wrong context, OOB dim, space mismatch) panic with `#[track_caller]`. |
| **Tier 2 (Presburger Solvers)** | `Set`/`Map`/`Union*` boolean & relational ops, `coalesce`, `gist`, `hull`, `transitive_closure`, `Pw*` algebra, `QPolynomial*` algebra | `LimitResult<T>` (`Result<T, LimitError>`) | Only fails on `LimitError::Aborted` or `LimitError::QuotaExceeded { max_operations }` (zero heap alloc). |
| **Tier 3 (Domain / Partial / I/O)** | LP/PIP (`lexmin`), point scanning (`points`), matrix algebra (`IntMat`), scheduling, AST codegen, parsing, printing | `Result<T, E>` (`LexOptError`, `ScanError`, `MatrixError`, `ScheduleError`, `CodegenError`, `ParseError`, `PrintError`) | Each domain error wraps `Limit(LimitError)` and converts via `?` into **`IslError`** (`IslResult<T>`). |

---

## 4. Top 15 Semantic Gotchas & Invariants

1. **`Set::is_disjoint(&self)` is 0-arg, NOT binary!** On `Set` and `Map`, `is_disjoint()` tests whether internal `BasicSet`s are pairwise disjoint. Always use **`a.is_disjoint_from(&b)?`** for binary disjointness (available on all 6 relation types).
2. **`m1.apply_range(&m2)` = left-to-right composition (`m2 ∘ m1`):** Maps `x -> z` via `x -> y` in `m1` and `y -> z` in `m2`. `m1.apply_domain(&m2)` composes on the *domain* side.
3. **`project_out` vs `eliminate`:** `project_out` *removes* dimensions (shrinking the space); `eliminate` existentially quantifies them out while *keeping* the dimensions unconstrained in the same space.
4. **Parameter alignment matches by `Id` identity, not string name:** Two `ctx.id("N")` calls create **distinct** `Id`s unless created via the same `Id` handle or parsed in the same context/string. Reuse `Id` handles (or parse via `ctx.read_*`, which interns names per parse? No — `read_set` creates fresh `Id`s with the same name; `align_params` matches by `Id` name when neither has a distinguishing `IdToken`, and fails/separates if tokens differ — see Ch. 02!).
5. **`PwAff::add` intersects domains; `union_add` unions them:** `a.add(&b)` is defined only on `dom(a) ∩ dom(b)`. Use `union_add` when combining pieces defined on different subdomains (see Ch. 05).
6. **`AstNode::to_str()` prints YAML, NOT C!** Use **`node.to_c_str()?`** or `Printer` with `OutputFormat::C` for C code. And C printing returns `PrintError::UnnamedIdentifier` if any `Id` is anonymous.
7. **Infinite recursion trap in `AstPrintOptions::set_print_for`:** Inside a `print_for` callback, call **`node.for_print(p, opts)?`**, NEVER `node.print(p, opts)?`.
8. **Schedule tree `Filter`-child invariant:** Children of `Sequence` and `Set` nodes must be `Filter` nodes; use `Schedule::from_spec(domain, ScheduleSpec::...)` to guarantee well-formed trees by construction.
9. **Conditional validity requires tagged relations:** In `ScheduleConstraints::set_conditional_validity_pair(cond, val)`, `cond` and `val` are maps between **wrapped/tagged** statement-access pairs (e.g. `[S[i] -> ref[]] -> [T[j] -> ref[]]`), not plain statement-to-statement maps (see Ch. 09).
10. **Implicit `AstBuild` option-map mini-DSL:** `AstBuild::set_options` expects maps `{ [d_0..] -> atomic[pos] }`, `unroll[pos]`, `separate[pos]`, `separation_class[pos, class_id]` (0-based `pos` within band; precedence `atomic > unroll > separate`). Band `isolate` goes on the band's `ast_build_options: UnionSet` as `{ isolate[[outer] -> [band]] : ... }` (see Ch. 10).
11. **`AstBuild::from_context` panics on unknown local divs:** Ensure the context set has explicit floor-div definitions (`local_space().divs_known()`).
12. **`QPolynomial` infix `+`/`-`/`*`/`-x` `.expect()` on `LimitError`:** Inside `with_max_operations` or cancellable tasks, call fallible `.add(&b)?` / `.sub(&b)?` / `.mul(&b)?` / `.neg()?` instead of operators (see Ch. 07).
13. **`UnionFlow::must_dependence()` vs `full_must_dependence()`:** Default `must_dependence()` strips domain tags (statement → statement); `full_must_dependence()` keeps `[stmt -> access_tag]` pairs needed for conditional validity and per-reference dependence tracking (see Ch. 08).
14. **`plain_*` predicates are sound one-sided approximations:** `plain_is_empty() == true` guarantees empty, but `false` means "unknown without calling the solver"; use `is_empty()?` for exact answers.
15. **Typed dim enums replace C `isl_dim_type`:** Use `SpaceDim` (on `Space`), `SetDim` (on `BasicSet`/`Set`/`SetSpace`), `MapDim` (on `BasicMap`/`Map`/`MapSpace`), `LocalSpaceDim` (on `LocalSpace`/`Constraint`), `AffCoeffDim` (on `Aff`), and `SpaceTuple` for tuple IDs/names.

---

## 5. Task → Chapter Router

| If you need to… | Read Chapter |
|---|---|
| Configure `ContextOptions` (all 40 flags & defaults), budgets (`with_max_operations`), `CancelToken`, `Val`, `IdToken`/`IdMap<V>`, `IntVec`/`IntMat`, `sccs_by` | [01-context-options-values-ids-storage.md](manual/01-context-options-values-ids-storage.md) |
| Construct/transform `Space`/`SetSpace`/`MapSpace`, align params, wrap/curry/zip nested spaces, `LocalSpace` divs, `Constraint` builders | [02-spaces-local-spaces-constraints.md](manual/02-spaces-local-spaces-constraints.md) |
| Manipulate `BasicSet`/`BasicMap`/`Set`/`Map`/`UnionSet`/`UnionMap`, relational composition, deltas, lex orders, projection vs elimination | [03-sets-maps-unions.md](manual/03-sets-maps-unions.md) |
| Simplify (`coalesce`, `gist`, `compute_divs`), hulls, Farkas duals, `StrideInfo`, `FixedBox`, `Vertices`, lazy `Points` scan, `transitive_closure`/`power` | [04-simplification-hulls-closures-geometry.md](manual/04-simplification-hulls-closures-geometry.md) |
| Build/compose `Aff`, `MultiAff`, `PwAff`, `PwMultiAff`, `MultiPwAff`, `UnionPw*`, `MultiUnionPwAff`, `pullback` vs `preimage`, `cond` | [05-affine-and-piecewise-expressions.md](manual/05-affine-and-piecewise-expressions.md) |
| Run LP (`solve_lp`), scalar ILP (`min_val`/`max_val`), PIP (`lexmin`/`lexmax`/`partial_lexmin`), `sample_point` | [06-optimization-lp-ilp-pip.md](manual/06-optimization-lp-ilp-pip.md) |
| Work with quasi-polynomials (`QPolynomial*`, `Term`, `FoldKind`), Bernstein/Range `bound()` (`feature = "polynomial"`) | [07-polynomials-folds-bounds.md](manual/07-polynomials-folds-bounds.md) |
| Compute RAW/WAW/WAR dataflow (`UnionAccessInfo`/`UnionFlow`, `full_*`, kills, generic `AccessInfo<T>`/`Flow<T>`) | [08-dependence-and-dataflow.md](manual/08-dependence-and-dataflow.md) |
| Run the Pluto/Feautrier scheduler (`ScheduleConstraints`), build/navigate/tile `Schedule` trees (`ScheduleSpec`, `.at()`, `ScheduleNode`) | [09-schedules-trees-and-scheduler.md](manual/09-schedules-trees-and-scheduler.md) |
| Lower schedules to C AST (`AstBuild`, option-map mini-DSL, callbacks, `AstPrintOptions`), format with `Printer<S>`, parse with `Stream` | [10-ast-codegen-printing-parsing.md](manual/10-ast-codegen-printing-parsing.md) |
| Translate C `isl 0.27` calls or CLI tools (`isl_cat`, `isl_pip`, `isl_bound`, `isl_flow`, `isl_schedule`, `isl_codegen`, `isl_closure`) to Rust | [11-c-to-rust-migration-map.md](manual/11-c-to-rust-migration-map.md) |
| Look up the exact signature/traits of any of the 120 public types or 2,922 inherent methods | [api-ledger.md](api-ledger.md) |
