# Appendix A — `ContextOptions` Tuning Guide

All 40 options on `ContextOptions` are actively read by `isl`'s algorithms. Configure them upfront with `ContextOptions::default().with_<opt>(val)` → `Context::with_options(opts)`, or mutate them live with `ctx.set_<opt>(val)` (live updates apply to all clones of that `Context`).

## Quotas, Simplex, PIP, Hulls & Closures

| Option | Type | Default | Effect |
|---|---|---|---|
| `max_operations` | `u64` | `0` | Initial operation quota (`0` = unlimited). Prefer `ctx.with_max_operations(...)` for scoped budgets. |
| `gbr` | `GbrMode` | `Always` | Generalized Basis Reduction frequency (`Never`, `Once`, `Always`) in integer feasibility/sampling. |
| `gbr_only_first` | `bool` | `false` | Restrict GBR to only the first variable direction when scanning/sampling. |
| `pip_context` | `PipContext` | `Gbr` | Context tableau feasibility strategy in PIP (`Gbr` vs `Lexmin`). |
| `pip_symmetry` | `bool` | `true` | Exploit parameter/variable symmetry during PIP lexicographic optimization. |
| `coalesce_bounded_wrapping` | `bool` | `true` | Allow wrapping/merging bounded disjuncts with facet shifts in `coalesce`. |
| `coalesce_preserve_locals` | `bool` | `false` | Avoid eliminating local divisions during `coalesce`. |
| `convex_hull` | `ConvexHullAlgorithm` | `Wrap` | Algorithm for `convex_hull` (`Wrap` = gift-wrapping vs `FourierMotzkin`). |
| `closure` | `ClosureAlgorithm` | `Isl` | Algorithm for `transitive_closure` (`Isl` vs `Box` approximation). |

## Polynomials & Bounds (`feature = "polynomial"`)

| Option | Type | Default | Effect |
|---|---|---|---|
| `bound_algorithm` | `BoundAlgorithm` | `Bernstein` | Polynomial range bound engine (`Bernstein` vs `Range` interval arithmetic). |
| `bernstein_recurse` | `BernsteinRecurse` | `Factors` | Subdivision mode (`None`, `Factors`, `Intervals`, `Full`) in Bernstein expansion. |
| `bernstein_triangulate` | `bool` | `true` | Triangulate non-simplex parametric domains before Bernstein expansion. |

## Scheduler & Band Tiling

| Option | Type | Default | Effect |
|---|---|---|---|
| `schedule_algorithm` | `ScheduleAlgorithm` | `Isl` | `Isl` (Pluto-style locality/bands) vs `Feautrier` (min-latency greedy carry). |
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

## AST Codegen & C Printing

| Option | Type | Default | Effect |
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
| `ast_always_print_block` | `bool` | `false` | Always wrap loop/`if` bodies in `{ ... }` even for single statements. |
| `ast_print_outermost_block` | `bool` | `true` | Wrap outermost `AstNode::Block` in `{ ... }` when printing C. |
| `ast_print_macro_once` | `bool` | `false` | Emit each helper macro (`floord`, `min`, `max`) at most once per `Printer`. |
