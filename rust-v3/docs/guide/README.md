# The `isl` (Rust) Manual

Welcome to the human-readable guide for **`isl`** (`rust-v3/`), a pure-Rust (`#![forbid(unsafe_code)]`), exact-arithmetic port of the **Integer Set Library (isl 0.27)**.

Every Rust code example in this manual is compiled and verified by `cargo test --doc`.

---

## Table of Contents

### Part I — Foundations
1. [Introduction & 10-Minute Polyhedral Quickstart](01-quickstart.md)
2. [Core Design: Contexts, Ownership, Budgets & Errors](02-contexts-ownership-errors.md)
3. [Reading & Writing ISL Notation](03-notation-and-io.md)

### Part II — The Polyhedral Object Model
4. [Spaces, Local Spaces & Building Constraints](04-spaces-and-constraints.md)
5. [Sets, Maps & Unions](05-sets-maps-and-unions.md)
6. [Affine & Piecewise Expressions](06-affine-and-piecewise-expressions.md)

### Part III — Analysis, Simplification & Optimization
7. [Simplification, Hulls, Geometry & Transitive Closure](07-simplification-geometry-closure.md)
8. [Linear, Integer & Parametric Optimization (LP, ILP, PIP)](08-optimization-lp-ilp-pip.md)
9. [Quasi-Polynomials & Parametric Bounds](09-quasi-polynomials-and-bounds.md) *(`feature = "polynomial"`)*

### Part IV — Building a Polyhedral Compiler
10. [Dependence & Dataflow Analysis](10-dependence-and-dataflow.md)
11. [Schedule Trees & the Polyhedral Scheduler](11-schedules-and-scheduler.md)
12. [Code Generation & Custom C Printing](12-ast-codegen-and-printing.md)

### Part V — Reference Appendices
- [Appendix A — `ContextOptions` Tuning Guide](appendix-a-context-options.md)
- [Appendix B — Codegen Option-Map Mini-DSL](appendix-b-codegen-options.md)
- [Appendix C — Migrating from C `isl 0.27`](appendix-c-c-migration.md)

---

## Companion Reference Docs

- **[AI Reference Index](../AI_INDEX.md)** — compact mental model, type lattice, and gotcha summary.
- **[Deep Technical Chapters](../manual/)** — dense reference chapters covering every edge case.
- **[Complete API Ledger](../api-ledger.md)** — machine-extracted catalog of all 120 public types and 2,922 inherent methods (drift-checked by `tests/api_ledger.rs`).
