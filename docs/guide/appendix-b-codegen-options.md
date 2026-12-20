# Appendix B — Codegen Option-Map Mini-DSL

ISL controls loop unrolling, atomicity, separation, separation classes, and full-tile isolation using **space tuple naming conventions** inside `UnionMap` / `UnionSet` options.

---

## 1. Options Passed to `AstBuild::set_options(UnionMap)`

Used with `node_from_schedule_map` (or as global options on `AstBuild`). Let `[d_0, ..., d_{k-1}]` be the current band's schedule dimensions and `pos` be the **0-based dimension index within the current band** (`0 <= pos < k`):

| Option Name | Map Shape | Effect |
|---|---|---|
| `"atomic"` | `{ [d_0, ..., d_{k-1}] -> atomic[pos] : cond }` | Force dimension `pos` to produce at most a single loop over `cond` (no splitting). |
| `"unroll"` | `{ [d_0, ..., d_{k-1}] -> unroll[pos] : cond }` | Unroll dimension `pos` over `cond` (must have a bounded iteration count). |
| `"separate"` | `{ [d_0, ..., d_{k-1}] -> separate[pos] : cond }` | Split dimension `pos` so each statement subset gets its own branchless loop piece. |
| `"separation_class"` | `{ [d_0, ..., d_{k-1}] -> separation_class[pos, class_id] : cond }` | Partition `cond` into ordered classes indexed by finite integer `class_id`. |

### Exact Precedence Rules (Within Each Separation Class)

1. **`atomic`** wins over `unroll` and `separate` (`unroll` subtracts `atomic`).
2. **`unroll`** wins over `separate` (`separate` subtracts `atomic` and `unroll`).
3. **`separate`** applies to the remaining subset.
4. Any uncovered remainder uses default (coalesced) bounds.

For `"separation_class"`, the range of `class_id` (output dim 1) is enumerated via `points()`, so `class_id` **must be bounded**.

---

## 2. Band-Level Isolation on Schedule Trees (`isolate`)

On a `Schedule` band node, set per-member loop types with `band_member_set_ast_loop_type(pos, AstLoopType)` (or `BandSpec::ast_loop_types`) and isolation with `band_set_ast_build_options(UnionSet)` (or `BandSpec::ast_build_options`):

- **Option shape:** A set whose outer tuple name is `"isolate"` and whose flattened arity equals `outer_schedule_dims + current_band_dims`:
  - With outer bands: `{ isolate[[outer_0, ...] -> [band_0, ...]] : full_tile_constraints }`
  - Without outer bands: `{ isolate[band_0, ...] : full_tile_constraints }`
- Codegen partitions the band into up to four ordered regions: **`before`**, **`isolated`**, **`after`**, and **`other`**.
- The **`isolated`** region uses `band_member_isolate_ast_loop_type(pos)` (configured via `BandSpec::isolate_ast_loop_types` or `band_member_set_isolate_ast_loop_type`), so you can emit `AstLoopType::Atomic` branchless loops on full tiles while keeping default/separated loops on boundary tiles.
