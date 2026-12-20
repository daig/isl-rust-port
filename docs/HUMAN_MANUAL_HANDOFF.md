# Handoff: Synthesizing the Human-Readable `isl` Manual

> **Purpose:** Bootstrap the next session to distill the verified, AI-facing reference material in `rust-v3/docs/` into an approachable, narrative **human-readable manual** for users of the pure-Rust `isl` crate (`rust-v3/`).

---

## 1. Current Repository & Documentation State

- **Crate:** `isl` (`rust-v3/Cargo.toml`), Rust 2024 edition (`rust-version = "1.88"`), `#![forbid(unsafe_code)]`, default features `["polynomial", "stream"]`.
- **Git base:** `cd0ea34e` on `master` (all pre-release API redesign checkpoints committed and pushed to `origin/master`).
- **Working tree additions from the AI-docs session** *(check `git status` at session start to see if the user has already committed these)*:
  - `rust-v3/docs/AI_INDEX.md` (Layer 1)
  - `rust-v3/docs/manual/01-*.md` … `11-*.md` (Layer 2)
  - `rust-v3/docs/api-ledger.md` (Layer 3)
  - `rust-v3/scripts/gen_api_ledger.py`
  - `rust-v3/tests/api_ledger.rs`
  - `rust-v3/src/lib.rs` (wired `#[cfg(doctest)] mod manual_doctests` for all 11 chapters)
  - `CLAUDE.md` (updated to point agents to `rust-v3/docs/AI_INDEX.md`)
- **Verification baseline:** All 48 doctests (`--all-features`), 33 doctests (`--no-default-features`), `tests/api_ledger.rs`, `clippy --all-targets -D warnings`, `RUSTDOCFLAGS="-D warnings" cargo doc`, and `cargo fmt --check` pass cleanly.

---

## 2. Ground-Truth Source Material to Synthesize

Do **not** reverse-engineer the public API from the ~89.5k lines of `rust-v3/src/` unless you need a subtle algorithmic detail. Every public type, method signature, option default, and code example has already been extracted and compile-tested in the sources below:

### Layer 1 — Mental Model, Error Model & Gotchas
- **`rust-v3/docs/AI_INDEX.md`** (93 lines)
  - Contains the **Type Lattice Matrix** (disjunction × expression axes), **3-Tier Complexity & Error Model**, **Top 15 Semantic Gotchas**, and Task → Chapter router.
  - *Use for:* The manual's "Architecture & Mental Model" chapter, quick-reference cheat sheets, and callout boxes ("Common Pitfalls").

### Layer 2 — Deep Technical Chapters (1,881 lines, 38 runnable doctests)
Every code block in these chapters already compiles and passes `cargo test --doc`:

| File | Lines | Core Topics & Reusable Material |
|---|---:|---|
| `rust-v3/docs/manual/01-context-options-values-ids-storage.md` | 232 | `Context` ownership (`!Send + !Sync` COW handles), all 40 live `ContextOptions` + exact defaults, `with_max_operations`, `CancelToken`, 3-tier error hierarchy (`LimitError`, domain errors, `IslError`), `Val`, `IdToken`/`IdMap<V>`, `IntVec`/`IntMat`, `sccs_by`. |
| `rust-v3/docs/manual/02-spaces-local-spaces-constraints.md` | 184 | `Space`/`SetSpace`/`MapSpace`, typed dim enums (`SpaceDim`/`SetDim`/`MapDim`/`LocalSpaceDim`/`AffCoeffDim`/`SpaceTuple`), parameter alignment, `wrap`/`unwrap`/`curry`/`zip`, `LocalSpace` divs, `Constraint` builders. |
| `rust-v3/docs/manual/03-sets-maps-unions.md` | 144 | `BasicSet`/`BasicMap`/`Set`/`Map`/`UnionSet`/`UnionMap`, boolean & relational algebra, composition directionality (`apply_range` = left-to-right), `deltas`, lex orders, `project_out` vs `eliminate`, `plain_*` vs exact predicates. |
| `rust-v3/docs/manual/04-simplification-hulls-closures-geometry.md` | 159 | `coalesce`, `gist`, `compute_divs`, hulls (`convex_hull`, `simple_hull`, `affine_hull`, `polyhedral_hull`), Farkas `coefficients`/`solutions`, `StrideInfo`, `FixedBox`, `Vertices`/`Cell`, lazy `Points` scan, `transitive_closure`/`power`/`fixed_power`. |
| `rust-v3/docs/manual/05-affine-and-piecewise-expressions.md` | 139 | `Aff`/`MultiAff` Tier 1 infix math, `PwAff`/`PwMultiAff`/`MultiPwAff`/`UnionPw*`/`MultiUnionPwAff`, `add` vs `union_add`, `cond`, `substitute`, `pullback` vs `preimage`, `PwMultiAff::from_map -> Option`. |
| `rust-v3/docs/manual/06-optimization-lp-ilp-pip.md` | 120 | Rational LP (`solve_lp -> LpResult`), scalar ILP (`min_val`/`max_val`), PIP (`lexmin`/`lexmax`/`partial_lexmin` → `LexOptError::Unbounded`), `sample_point -> Option<Point>`. |
| `rust-v3/docs/manual/07-polynomials-folds-bounds.md` | 75 | `Term`, `QPolynomial*`, `FoldKind`, Bernstein vs Range `bound()`, `QPolynomial` infix-operator quota caveat (`feature = "polynomial"`). |
| `rust-v3/docs/manual/08-dependence-and-dataflow.md` | 104 | `UnionAccessInfo`/`UnionFlow` (`must`/`may` sources, kills, `full_*` vs default, RAW/WAW/WAR recipes), generic `AccessInfo<T>`/`Flow<T>`/`AccessRestriction`. |
| `rust-v3/docs/manual/09-schedules-trees-and-scheduler.md` | 142 | `ScheduleConstraints`, tagged conditional validity protocol, `Schedule` `Filter`-child invariant, declarative `ScheduleSpec`/`BandSpec`, `.at(path)` navigation, band tiling & tree transforms, `ScheduleError`. |
| `rust-v3/docs/manual/10-ast-codegen-printing-parsing.md` | 366 | `AstBuild` option-map mini-DSL (`atomic` > `unroll` > `separate`, `separation_class`, band `isolate`), codegen callbacks, `AstNodeView`/`AstExprView`, `AstPrintOptions` (`for_print` recursion rule), C macros, `Printer<S>` formats & borrowed writers, ISL/YAML syntax, `Stream`/`StreamObj`/`Token` (`feature = "stream"`). |
| `rust-v3/docs/manual/11-c-to-rust-migration-map.md` | 216 | Paradigm shifts (`__isl_take`/`give`/`keep` → owned COW + `Borrow<T>`, `void*` → `IdToken`/`IdMap<V>` & `AccessInfo<T>`), full C `isl_*` → Rust lookup table, and runnable Rust recipes for all 7 C CLI tools (`isl_cat`, `isl_pip`, `isl_bound`, `isl_flow`, `isl_schedule`, `isl_codegen`, `isl_closure`). |

### Layer 3 — Exact API Signature Oracle (Zero Hallucination)
- **`rust-v3/docs/api-ledger.md`** (3,961 lines — 120 top-level public items, 2,922 macro-expanded inherent methods).
  - *Rule:* Never invent or guess a method name, argument order, or return type. Verify against `api-ledger.md` (and never hand-edit `api-ledger.md` — it is auto-generated by `rust-v3/scripts/gen_api_ledger.py` and locked by `rust-v3/tests/api_ledger.rs`).

### Secondary Context
- **`rust-v3/src/lib.rs`** — existing crate-level rustdoc overview and end-to-end doc example; good baseline for tone and Rust-idiomatic framing.
- **`doc/user.pod` / `docs/user.md` (repo root)** — upstream C `isl 0.27` reference manual. Useful *only* for mathematical definitions, polyhedral intuition, and notation background; ignore C memory/error/API conventions.

---

## 3. How the Human Manual Should Differ from the AI Reference

The existing `rust-v3/docs/manual/` chapters are **reference-dense**: packed tables, compressed notation, exhaustive option catalogs, and minimal hand-holding. The human-readable manual should **synthesize and re-frame** that material rather than copy-paste it:

1. **Progressive pedagogy over completeness:** Introduce one concept at a time with concrete geometric/loop examples before generalizing to `Union*` or `MultiUnionPwAff`. Leave exhaustive method tables in rustdoc / `api-ledger.md`.
2. **Narrative & visual intuition:**
   - Use small 2D integer-lattice ASCII/Mermaid diagrams (iteration domains, convex vs. non-convex unions, schedule trees, dependence arrows, tiling).
   - Start with a **10-minute Quickstart** that builds a complete mini-polyhedral compiler pass (parse loop nest → dependence analysis → tile/schedule → emit C code) so readers immediately see why the pieces exist.
3. **"Which type should I use?" decision guides:** Humans get overwhelmed by ISL's combinatorial type lattice (`BasicSet` vs `Set` vs `UnionSet`; `Aff` vs `MultiAff` vs `PwAff` vs `PwMultiAff` vs `MultiPwAff` vs `MultiUnionPwAff`). Dedicated prose + compact decision flowcharts will pay huge dividends.
4. **Separate reference appendices from narrative prose:**
   - Keep the 40 `ContextOptions`, ISL text grammar reference, `AstBuild` option-map mini-DSL specification, and C `isl 0.27` migration guide as clean **Appendices / Reference** chapters rather than breaking the flow of core tutorials.
5. **Keep the AI reference layer intact:** Do **not** delete or dilute `AI_INDEX.md`, `docs/manual/`, or `api-ledger.md`. Place the human manual in its own clean directory (e.g., `rust-v3/docs/guide/` or an `mdBook` at `rust-v3/book/` — align with the user first!).

---

## 4. Suggested Structure (Starting Point to Align on With User)

Before writing chapters, confirm format, target reader background (Rust devs new to polyhedral compilation vs. compiler engineers who know C `isl` vs. both), and tooling (`mdBook` vs. plain GitHub-rendered Markdown). A natural starting outline:

- **Part I — Foundations**
  1. Introduction & 10-Minute Polyhedral Pipeline Quickstart
  2. Core Design: Owned Contexts, COW Handles, Budgets & the 3-Tier Error Model
  3. Reading & Writing ISL Notation (Sets, Maps, Spaces, Printers, `Stream`)
- **Part II — The Polyhedral Object Model**
  4. Spaces, Local Spaces & Building Constraints
  5. Sets, Maps & Unions (Relational Algebra & Projection vs. Elimination)
  6. Affine & Piecewise Expressions (`Aff` to `MultiUnionPwAff`)
- **Part III — Analysis, Simplification & Optimization**
  7. Simplification, Hulls, Geometry & Transitive Closure (`coalesce`, `gist`, `FixedBox`, `Points`)
  8. Linear, Integer & Parametric Optimization (LP, ILP, PIP)
  9. Quasi-Polynomials & Parametric Bounds *(optional `polynomial` feature)*
- **Part IV — Building a Polyhedral Compiler**
  10. Dependence & Dataflow Analysis (`UnionAccessInfo` → RAW/WAW/WAR)
  11. Schedule Trees & the Polyhedral Scheduler (`ScheduleSpec`, Tiling, Pluto/Feautrier)
  12. Code Generation & Custom C Printing (`AstBuild`, Callbacks, `AstPrintOptions`)
- **Part V — Reference Appendices**
  - Appendix A: `ContextOptions` Tuning Guide
  - Appendix B: Codegen Option-Map Mini-DSL (`atomic`, `unroll`, `separate`, `isolate`)
  - Appendix C: Migrating from C `isl 0.27` (and C CLI Tool Recipes)

---

## 5. Hard Technical & Testing Invariants (Don't Re-Discover These!)

### Verification Rules
1. **Compile-test every Rust code block:** Wire the new human-manual markdown files into `rust-v3/src/lib.rs` under `#[cfg(doctest)]` (gating `polynomial`- and `stream`-dependent chapters with `#[cfg(feature = "...")]`) so examples can never rot.
2. **Run feature-matrix tests sequentially (NEVER concurrently):** Oracle tests share a compiled C binary path, so run `--all-features` and `--no-default-features` one after another:
   ```sh
   cargo test --manifest-path rust-v3/Cargo.toml --doc --all-features
   cargo test --manifest-path rust-v3/Cargo.toml --doc --no-default-features
   cargo test --manifest-path rust-v3/Cargo.toml --test api_ledger
   cargo clippy --manifest-path rust-v3/Cargo.toml --all-targets --all-features -- -D warnings
   cargo clippy --manifest-path rust-v3/Cargo.toml --all-targets --no-default-features -- -D warnings
   RUSTDOCFLAGS="-D warnings" cargo doc --manifest-path rust-v3/Cargo.toml --no-deps --all-features
   cargo fmt --manifest-path rust-v3/Cargo.toml --check
   ```
3. **Zero public API drift:** Do not modify `rust-v3/docs/api-ledger.md` manually; `tests/api_ledger.rs` enforces an exact match with `cargo doc`.

### Subtle Verified Semantics (Real Traps Caught by Doctests)
Keep these accurate when writing narrative examples and callout boxes:
- **`Set::is_disjoint(&self)` is 0-arg** (internal basic-set disjointness); binary disjointness is **`a.is_disjoint_from(&b)?`**.
- **`LocalSpace::div(k)`** returns the **unfloored rational argument** `(1 + i0)/2`; call `.floor()` for `floor((1 + i0)/2)`.
- **`Map::deltas()`** preserves the shared tuple name (`{ S[i,j] -> S[i+1,j-1] }.deltas()` yields `{ S[1, -1] }`, not `{ [1, -1] }`).
- **Farkas `coefficients()` & `solutions()`** return **rational** `BasicSet`s (`is_rational() == true`); compare against `hull.set_rational(true)`.
- **Automatic GCD tightening on parse:** `{ [x, y] : 2*x + 2*y <= 3 }` is tightened immediately to `x + y <= 1` on read. To demonstrate a rational LP vs. integer ILP gap, use irreducible constraints like `2*x + y <= 2 and x + 2*y <= 2` (LP max = `4/3`, ILP max = `1`).
- **`Aff` / `MultiAff` operator type inference:** Because `Add`/`Sub`/`Mul`/`Div`/`Rem` are generic over `T: IntoVal`, write concrete integer suffixes (`2i64`) or `let expr: Aff = ...` when immediately chaining methods like `(&expr / 2i64).floor()`.
- **`AstNode::to_str()` prints YAML, NOT C** — use **`node.to_c_str()?`** (returns `PrintError::UnnamedIdentifier` if any `Id` is anonymous).
- **Inside `AstPrintOptions::set_print_for`:** call **`node.for_print(p, opts)?`**, NEVER `node.print(p, opts)?` (avoids infinite recursion).
- **`IdMap::insert_token(&mut self, value) -> IdToken`** allocates the token and inserts in one step; pair with `ctx.id_with_token(name, tok)`.
- **`QPolynomial` infix `+`/`-`/`*`/`-x`** `.expect()` on `LimitError`; inside budgeted/cancellable code use `.add(&b)?` / `.sub(&b)?` / `.mul(&b)?` / `.neg()?`.
- **Prefer `Schedule::from_spec(domain, ScheduleSpec::...)`** for constructing well-formed schedule trees (enforces the `Filter`-child invariant for `Sequence`/`Set`).

---

## 6. Bootstrap Instructions for the Next Session

Paste the following prompt to start the human-manual session cleanly:

> Read `rust-v3/docs/HUMAN_MANUAL_HANDOFF.md` and `rust-v3/docs/AI_INDEX.md`.
>
> We are ready to write the **human-readable manual** for the `rust-v3` pure-Rust `isl` library, synthesizing the verified AI-facing reference docs in `rust-v3/docs/manual/` and `rust-v3/docs/api-ledger.md`.
>
> Before writing any chapters, let's briefly align on:
> 1. **Format & location** (e.g., `mdBook` under `rust-v3/docs/guide/` vs. standalone Markdown chapters),
> 2. **Target audience & tone** (compiler engineers new to polyhedral math, experienced C `isl` users, or both), and
> 3. **Scope & visual style** (how deeply to cover tutorials, diagrams, and appendices).
>
> Once aligned, write the manual in cohesive batches with every Rust example compiled and verified via `cargo test --doc` (both `--all-features` and `--no-default-features`).
