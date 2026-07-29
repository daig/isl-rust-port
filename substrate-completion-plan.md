# Complete the `rust-v3` foundational substrate

## Mission

Finish the native `rust-v3/` phase 0-1 substrate so later relation, affine, schedule, and polynomial work can rely on a complete, exact foundation rather than growing private substitutes. The finished substrate must expose the intended non-text scalar, option, graph, space, local-space, integer-vector, integer-matrix, `MultiVal`, and `MultiId` behavior with semantics taken from the C isl implementation in this checkout.

This document is the execution anchor for a `/goal` session. Complete the work packets in dependency order and continue through every completion gate. A green intermediate packet is not a stopping point.

## Authority and comparison rules

Use this authority order when sources disagree:

1. This plan's explicit Rust API and scope decisions.
2. The current `rust-v3/` architecture: generative context branding, persistent COW handles, dynamic nested tuple metadata, object-specific dimension selectors, and the completed identity-only `Id` model.
3. Public C headers under `include/isl/` for the operation inventory and the checked-in C implementation for behavior, algorithms, special cases, and ordering.
4. `rust-port-ledgers/api.tsv` and `rust-port-ledgers/rust_api.tsv` as coverage inventories only. Their older tuple-generic, payload-bearing ID, ownership, or spelling choices do not override this plan or the current `rust-v3` design.

The `v2` branch is an independent parallel port, not this implementation's predecessor or semantic oracle. Do not inspect, copy, cite, or compare against it unless the repository owner explicitly requests a comparison. The only implementation oracle for this plan is the checked-in C isl implementation.

## Definition of the completion surface

The in-scope surface is:

- Every non-text `SUPPORTED` phase 0-1 row for `Val`, `Space`, `SetSpace`, `MapSpace`, `LocalSpace`, `IntVec`, `IntMat`, `MultiVal`, and `MultiId` in `rust-port-ledgers/api.tsv`, adapted to the API decisions below.
- `isl_local_space_get_div` and `isl_local_space_lifting`, even though they bridge into phase-2 representations already present in `rust-v3`.
- Every supported context-option getter/setter named in the option packet below, regardless of the phase number attached to the ledger row. Finish the option storage now so `Context` does not churn later.
- The Rust-native `sccs_by` and `try_sccs_by` operations represented in `rust-port-ledgers/rust_api.tsv`, with behavior derived from `isl_tarjan.c` and `isl_list_templ.c`.
- Necessary exports, private helpers, call-site migrations, and observable tests.

For each in-scope inventory row, the implementation session must record exactly one outcome in its working checklist:

1. Implemented by an existing API and covered by an observable test.
2. Implemented in this work and covered by an observable test or C differential case.
3. Dispositioned by an explicit rule in this plan.

A method omitted from the prose is not implicitly excluded. The inventory closes the surface; the prose below fixes contracts and highlights load-bearing behavior.

### Explicit exclusions and dispositions

- Text I/O is out of scope: parsing, `Display`, printer adapters, `dump`, `to_str`, and string round trips. Existing `Debug` support remains.
- `isl_id_get_hash` has no public Rust equivalent. `Id` equality and `Hash` remain allocation identity. Do not add `Id::hash32`.
- Every C `reset_user` operation is excluded. The identity-only Rust `Id` model has no user payload to strip; token removal is not an equivalent operation.
- C callback/error-slot controls such as `on_error`, `set_max_operations`, and raw error-state APIs are not context-option substitutes and remain excluded. Equivalent Rust cost control is deferred to a Phase-4 lexical `WorkBudget` whose solver-informed fuel units are not numerically comparable to C operation counts.
- C list allocation and callback wrappers map to normal Rust iterators, `Vec`, and monomorphized closures; do not recreate C list handle types.
- Root value construction stays on `Context` where the current branded API already provides it. Do not add duplicate `Val::zero`, `Val::one`, `Val::nan`, infinity, or `Val::from_chunks` aliases.
- Existing safe borrowing or `Option`-returning getters need not be churned merely to imitate C ownership. The explicit cutovers in this plan do apply.
- ID payload redesign is complete and out of scope. Do not reintroduce `dyn Any`, owner callbacks, user pointers, or payload registries.

## Global implementation invariants

### C semantics are normative

Open the corresponding C function before implementing each operation. Preserve:

- Branch order and exceptional values.
- Exact integer and rational arithmetic.
- Floor division rather than truncated remainder where C uses `isl_int_fdiv_q` or `isl_int_fdiv_r`.
- Zero-arity and zero-dimension behavior.
- Deterministic traversal and result ordering.
- Parameter-name preconditions and implicit alignment rules.
- Matrix scaling conventions, not merely rationally equivalent answers.

Different code structure is expected; different semantics, asymptotics, or approximate fallbacks are not.

### Context branding and shape model stay intact

- Every context-bearing result retains the same generative `'id` brand as its inputs.
- Cross-context mixing remains unrepresentable for typed APIs and must stay covered by compile-fail tests.
- Do not add tuple phantom generics. Nested tuple structure stays runtime metadata.
- `SetSpace` and `MapSpace` remain checked outer-shape witnesses. Runtime checks still validate nested tuple shapes.

### COW and allocation behavior are part of correctness

- Public handles remain O(1)-clone persistent values.
- Consuming mutation reuses unique outer storage and uniquely owned arbitrary-precision integers.
- Mutating a shared handle allocates one replacement outer node and leaves siblings unchanged.
- Do not clone integer payloads, rows, matrices, vectors, or element arrays before uniqueness is known.
- Multi-step fallible updates commit only after every validation succeeds.
- Extend the existing allocation instrumentation in `rust-v3/src/cow.rs`, `rust-v3/src/val.rs`, and `rust-v3/src/storage.rs` where needed to prove these properties.

### Error model

- Wrong shape, wrong dimension category, out-of-range position, mixed space, and mixed context are contract violations and panic with `#[track_caller]` where the public caller matters.
- Expected algebraic failure returns `Result<_, MatrixError>` only on matrix operations whose C algorithm can fail for validly shaped input.
- `MatrixError` is a public enum with distinct `Singular`, `RankDeficient`, and `NonPrimitive` cases. Do not use strings as error categories.
- Predicate callback failure in `try_sccs_by` returns the original error unchanged and immediately.
- Do not recreate C's context error slot.

### Cancellation and checkpoints

Long loops and allocation-heavy algorithms must call the current context checkpoint mechanism at the same granularity used by neighboring `rust-v3` code. Cancellation unwinding must not publish partial mutation or corrupt a retained COW sibling. Work-budget charging is deferred until Phase 4 introduces the first solver kernel and semantic fuel meter.

### Clean cutover

Migrate all call sites to the selected public names and receiver placement in the same packet. Do not leave aliases, deprecated shims, parallel APIs, public placeholders, `todo!`, or `unimplemented!`.

## Work packets and dependency order

### Packet 0 - Freeze the baseline and coverage checklist

**Relevant files:**

- `rust-port-ledgers/api.tsv`
- `rust-port-ledgers/rust_api.tsv`
- `rust-v3/src/lib.rs`
- `rust-v3/tests/`

Before edits:

1. Run the final feature-matrix commands listed below and record the baseline.
2. Build the exact working checklist from the completion-surface rule above.
3. Map current methods by behavior, not name alone. A ledger row is not complete merely because a similarly named method exists.
4. Mark all exclusions from this plan explicitly so they cannot be rediscovered as missing work later.

Acceptance: every in-scope row has an owner packet and no row is silently dropped.

### Packet 1 - Complete `Val` and private integer plumbing

**Rust anchors:** `rust-v3/src/val.rs`, `rust-v3/src/context.rs`, `rust-v3/src/cow.rs`.

**C anchors:** `isl_val.c`, `isl_val_gmp.c`, `include/isl/val.h`.

Complete the C-faithful scalar surface on the existing normalized `ValKind` representation. Reuse and extend the current finite normalization, owned binary mutation, owned unary mutation, and integer-payload COW helpers rather than adding a second arithmetic path.

Required behavior includes:

- Consuming `abs`, `floor`, `ceil`, `trunc`, `inv`, `pow2`, `min`, `max`, floored `modulo`, `gcd`, and extended `gcd`.
- `abs_eq` and the full finite, integer, rational, NaN, positive-infinity, negative-infinity, zero, one, positive, negative, nonpositive, and nonnegative predicate family.
- Keep the established names `is_infinity` for either infinity, `is_pos_infinity`, and `is_neg_infinity`; do not add `infty` spelling aliases.
- `sign(&self) -> Option<Ordering>`, returning `None` for NaN. Do not encode NaN as zero.
- Checked `num_i64` and `den_i64` extraction, returning `None` for non-rationals or overflow.
- `numerator(&self) -> Option<Val>` and `denominator(&self) -> Option<Val>`, returning `None` for NaN and infinities.
- Exact `to_f64` behavior for rational values, with the established contract panic for non-rationals.
- Absolute-numerator chunk count/export and `Context::val_from_chunks`, including C's special zero behavior, least-significant-chunk-first order, and validation of chunk width and overflow.
- A crate-private arbitrary-precision integer extraction path for storage code. It must move the integer out when uniquely owned and clone only when shared.
- Seal `IntoVal` using the existing private-trait pattern used by other conversion traits in `rust-v3`.

Preserve all C exceptional cases for NaN, both infinities, zero, negative operands, and rational denominators. In particular, do not infer behavior from ordinary integer operators where C calls floor-division helpers.

Proof required:

- Table-driven edge cases against the C implementation for every scalar operation family.
- Property checks for finite arithmetic identities and normalized denominator invariants.
- Allocation tests for unique and shared owned unary/binary operations, including nested arbitrary-precision integer reuse.
- No regression in branded-context compile tests.

### Packet 2 - Finish all context options

**Rust anchors:** `rust-v3/src/context.rs`, `rust-v3/src/decl.rs`, `rust-v3/src/lib.rs`.

**C anchors:** `isl_options.c`, `include/isl/options.h`, `include/isl/ast_build.h`, `include/isl/schedule.h`.

Expose the complete supported option-name set without accepting configuration that cannot affect
native behavior. Each field needs:

- The exact checked-in C default.
- A getter on `Context`.
- A consuming `with_*` builder and `Context::set_*` method that return
  `InactiveOptionError` without mutation until the corresponding native algorithm is implemented.
- The intended Rust type.

The exact option stems are:

- Boolean: `ast_always_print_block`, `ast_build_allow_else`, `ast_build_allow_or`, `ast_build_atomic_upper_bound`, `ast_build_detect_min_max`, `ast_build_exploit_nested_bounds`, `ast_build_group_coscheduled`, `ast_build_prefer_pdiv`, `ast_build_scale_strides`, `ast_print_macro_once`, `ast_print_outermost_block`, `coalesce_bounded_wrapping`, `coalesce_preserve_locals`, `gbr_only_first`, `pip_symmetry`, `schedule_carry_self_first`, `schedule_maximize_band_depth`, `schedule_maximize_coincidence`, `schedule_outer_coincidence`, `schedule_separate_components`, `schedule_serialize_sccs`, `schedule_split_scaled`, `schedule_treat_coalescing`, `schedule_whole_component`, `tile_scale_tile_loops`, `tile_shift_point_loops`.
- Enums: `ast_build_separation_bounds: SeparationBounds`, `bound_algorithm: BoundAlgorithm`, `schedule_algorithm: ScheduleAlgorithm`.
- Integer: `schedule_max_coefficient: i32`, `schedule_max_constant_term: i32`.
- String: `ast_iterator_type: String`, with a borrowed getter and an `impl Into<String>` inactive setter/builder.

Define enums with exactly the C variants and discriminant meaning. Keep `BoundAlgorithm` storage and defaults available internally in every build, but gate its public re-export and accessors behind `feature = "polynomial"`. Do not let feature selection change `ContextOptions` layout or defaults.

`ContextOptionsDecl` remains sparse for the fields it already exposes and returns the first
`InactiveOptionError`; do not mirror all 32 fields into it in this milestone.

Proof required:

- One exhaustive test table covering every default and every inactive builder/setter.
- Direct differential comparison of every default against a checked-in C context.
- Context-isolation tests.
- Feature-gate checks proving bound accessors exist only with `polynomial` while unrelated options behave identically in all builds.

### Packet 3 - Add deterministic SCC grouping

**Rust anchors:** new private implementation in `rust-v3/src/graph.rs`, exports in `rust-v3/src/lib.rs`.

**C anchors:** `isl_tarjan.c`, `isl_list_templ.c` around `foreach_scc`.

Add:

- `sccs_by<T>(items: impl IntoIterator<Item = T>, follows: impl FnMut(&T, &T) -> bool) -> Vec<Vec<T>>`.
- `try_sccs_by<T, E>(items: impl IntoIterator<Item = T>, follows: impl FnMut(&T, &T) -> Result<bool, E>) -> Result<Vec<Vec<T>>, E>`.

Port Tarjan's traversal and extraction order exactly. Public edge meaning is: `follows(a, b) == true` means `a` follows `b`, so the dependency edge is `b -> a`; the component containing `a` appears after the component containing `b` when they are distinct. Preserve C's node visitation, neighbor visitation, component ordering, and member ordering. Store items once and group by moving them out; do not require `Clone`, `Hash`, `Eq`, a context, or dynamic dispatch.

Proof required:

- Empty, singleton, cycle, chain, diamond, disconnected, and self-edge cases.
- Exact component and member order, not partition equality alone.
- Predicate invocation-order coverage.
- Immediate first-error propagation for `try_sccs_by` with no later predicate calls.

Do not add any ID hash API in this packet.

### Packet 4 - Complete checked space algebra

**Rust anchors:** `rust-v3/src/space.rs`, all `rust-v3/src/` callers of space transforms, `rust-v3/src/lib.rs`.

**C anchors:** `isl_space.c`, `include/isl/space.h`.

Finish the non-text supported `isl_space_*` surface using the existing sparse metadata and runtime nested-tuple representation.

#### Public receiver placement

Use one canonical public entry point for each operation:

- `Space` owns dynamic kind predicates, context access, metadata queries and edits, generic dimension surgery, parameter-space conversion, and explicit parameter alignment.
- Outer-shape-specific algebra belongs on `SetSpace` or `MapSpace`. This includes reverse, wrap/unwrap, domain/range extraction, map construction, product families, join, curry/uncurry/range-curry, zip, flattening, factor extraction, and nested-shape predicates.
- Existing public dynamic shape-changing methods on `Space` must be migrated to checked wrapper methods or made private implementation helpers. Update every caller; do not retain duplicate dynamic aliases.
- Methods with a statically known outer result return `SetSpace` or `MapSpace`. Nested tuple shape remains runtime metadata and is checked at operation boundaries.

Add anonymous checked constructors with complete counts:

- `SetSpace::anonymous(ctx, n_params, n_set)`.
- `MapSpace::anonymous(ctx, n_params, n_domain, n_range)`.

Do not add tuple phantom parameters.

#### Semantic requirements

- Translate the C temporary-space composition for product, domain/range product, join, zip, curry, uncurry, range-curry, wrap, and factor operations. Do not replace it with ad hoc metadata concatenation that misses nesting or identifiers.
- Preserve tuple IDs and nested tuples exactly where C preserves them, and clear them exactly where dimension surgery invalidates them.
- Preserve zero-count surgery semantics, including tuple-identity reset when C resets it even though no dimensions move.
- Public `align_params` requires both spaces to have only named parameters before any equality fast path. It reorders and inserts named parameters exactly as C does.
- Binary constructors and algebra that require equal parameter spaces enforce the C precondition unless that C operation performs alignment itself.
- All `can_*` predicates must be behaviorally paired with their transform: `can_* == true` means the corresponding transform succeeds for the same structural input.
- Preserve current efficient borrowed metadata access where it already expresses the contract.

Proof required:

- Extend the C structural oracle for every transform family, including identifiers and nested tuples without relying on production text formatting.
- Cover zero parameters, anonymous parameters, differently ordered named parameters, partial names, zero dimensions, named tuples, wrapped and unwrapped shapes, and each invalid nesting.
- Assert structural round trips for inverse pairs such as curry/uncurry and wrap/unwrap where C promises them.
- Keep compile-fail brand tests green after receiver migration.

### Packet 5 - Complete `IntVec` and `IntMat`

**Rust anchors:** `rust-v3/src/storage.rs`, `rust-v3/src/error.rs`, `rust-v3/src/context.rs`, `rust-v3/src/lib.rs`, `rust-v3/src/cow.rs`.

**C anchors:** `isl_vec.c`, `isl_mat.c`, `isl_seq.c`, `include/isl/vec.h`, `include/isl/mat.h`.

Build the supported arbitrary-precision vector and matrix surface on the existing COW storage. Internal file splitting is allowed for maintainability, but do not expose new public modules or a second storage representation.

#### Vector requirements

Implement the supported constructors, element access/update, insertion/removal/movement, concatenation, comparison/equality, clear, zero test, normalization, sort, scale, scale-down, ceil, affine extension, matrix multiplication, and matrix-vector product. Implement addition and negation through the standard `Add` and `Neg` traits selected by the inventory rather than duplicate inherent aliases.

#### Matrix requirements

Implement the supported constructors, row/column surgery, row append, element access/update, row swap, transpose, negation, row negation, row normalization, diagonal checks, row-vector product, matrix multiplication, equality, left Hermite decomposition, inverse product, vector solve, matrix solve, right inverse, and unimodular completion.

Preserve these exact contracts:

- `left_hermite` returns `(H, U, Q)` with `M * U = H` and `M = H * Q`, including zero-sized and rectangular cases accepted by C.
- `inverse_product` returns C's integer-scaled result. Do not silently return a rational matrix or test only unimodular left operands.
- `solve_vector` and `solve_matrix` preserve C's exact diagonal/LCM scaling.
- `right_inverse` may be scaled: verify `M * R = [dI | 0]` with the scale produced by the algorithm rather than assuming `d = 1`.
- `unimodular_complete` distinguishes singular/rank-deficient input from a full-rank but non-primitive prefix and returns `MatrixError::NonPrimitive` for the latter.
- Shape mismatches and invalid ranges panic as contracts; algebraic failures use the three `MatrixError` categories.

Use the private consuming integer extraction from Packet 1 for `impl IntoVal` element setters. Values must be finite integers of the same context.

Proof required:

- Extend the C differential oracle with exact matrix/vector operations. Hand-picked unimodular fixtures alone are not sufficient.
- Cover square, rectangular, zero-row, zero-column, rank-deficient, singular, non-primitive, non-unimodular, and negative-coefficient inputs wherever the corresponding C operation accepts that shape.
- Check decomposition and scaled-inverse identities, not only expected snapshots.
- Add unique/shared COW allocation tests for vectors, matrices, row surgery, and integer element replacement.
- Exercise cancellation in long elimination loops and prove retained siblings remain unchanged.

Do not expose algebra methods whose prerequisites are missing. If implementation is split internally, complete all vector and matrix requirements before advancing to Packet 6.

### Packet 6 - Complete `LocalSpace`, `div`, and `lifting`

**Rust anchors:** `rust-v3/src/local_space.rs`, `rust-v3/src/aff.rs`, `rust-v3/src/relation.rs`, `rust-v3/src/space.rs`, `rust-v3/src/storage.rs`, `rust-v3/src/lib.rs`.

**C anchors:** `isl_local_space.c`, `include/isl/local_space.h`.

Complete the supported non-text local-space surface using the existing division table. Introduce and export the object-specific selector:

`LocalSpaceDim::{Param, Set, In, Out, Div}`.

Validate each selector against the local space's outer shape. Do not expose the broader dynamic `SpaceDim` as the public local-space selector.

Required operation families include:

- Shape and context queries.
- Dimension count, name/ID lookup and edits, tuple metadata, and name search.
- Add, insert, drop, and move dimensions, including division rows and coefficient columns.
- Domain/range extraction, flattening, wrapping, intersection, parameter projection, and parameter alignment.
- Structural equality under the canonical public name `is_equal`; any lower-level plain helper remains crate-private.
- Exact `div(position) -> Aff` extraction.
- Exact `lifting() -> BasicMap` construction.

`div` must follow the C removal algorithm, not direct row wrapping:

1. Reject map-shaped local spaces and out-of-range positions.
2. Reject an unknown target division.
3. Remove every other unknown division in reverse order.
4. Adjust the retained position when an earlier division is removed.
5. Remove the corresponding coefficient columns and rewrite local-division references through the existing surgery path.
6. Return an `Aff` whose local space contains only known divisions and whose denominator/coefficient layout matches C.

This mixed-known/unknown case is mandatory. A known target does not imply all other local divisions are known.

`lifting` must construct the full relation and constraints produced by C, including local-division floors, parameter and domain coordinates, nested range shape, and the zero-division case. Reuse existing `Aff`, `Constraint`, and `BasicMap` construction paths; do not add a solver-backed shortcut.

Proof required:

- C structural differential coverage for every transform family.
- `div` cases with unknown divisions both before and after the known target, plus unknown target, map shape, and zero divisions.
- Full structural comparison of `lifting`, including relation space, constraints, and division definitions.
- COW tests for dimension and division surgery.

### Packet 7 - Complete `MultiVal` and `MultiId`

**Rust anchors:** the existing `MultiValInner`/`MultiVal` and `MultiIdInner`/`MultiId` sections in `rust-v3/src/aff.rs`, plus `rust-v3/src/space.rs`, `rust-v3/src/lib.rs`, and focused tests.

**C anchors:** `isl_multi_templ.c`, `isl_from_range_templ.c`, `isl_multi_val_*` and `isl_multi_id_*` instantiations, and corresponding public headers.

Implement every non-text supported `MultiVal` and `MultiId` inventory row. The exact row list, not a representative subset, defines completion.

Use one shared private implementation strategy only where it preserves each element type's semantics; do not create a public generic multi abstraction.

Required contracts:

- Construction validates context, element count, and result/range space before publishing a value.
- `from_range` converts the range set space into the multi's parameter-domain form exactly as C does.
- Element access, owned iteration, setters, splice, range extraction, dimension surgery, tuple/parameter metadata, realignment, products, flattening, factor extraction, and equality follow the C templates.
- Every binary multi operation implicitly aligns differently ordered named parameter spaces before result-space compatibility checks, matching C. Equal anonymous parameter spaces remain valid; alignment of mismatched unnamed parameters is rejected.
- `MultiVal` arithmetic is exact and preserves value equality independently of allocation identity.
- `MultiId` comparisons use ID allocation identity, not names or tokens.
- `set_at` and other multi-step updates validate first and commit once; a failing update leaves retained values unchanged.
- Product, factor, splice, flatten, and range operations preserve runtime nested range metadata exactly.
- Zero arity is a real supported case.
- No `reset_user` method is added.

Proof required:

- C differential or C-derived exact structural cases for every operation family.
- Arithmetic after reordered named-parameter alignment.
- Equal anonymous parameters and rejected mismatched unnamed parameters.
- Unique/shared COW mutation and element-array allocation counts.
- Failed `set_at` rollback.
- Product/factor, splice/range, and flatten round trips.
- Zero arity and nested runtime range shapes.
- Value equality for `MultiVal` versus allocation identity for `MultiId`.

### Packet 8 - Integrate and close the surface

**Rust anchors:** `rust-v3/src/lib.rs`, every changed module, all `rust-v3/tests/`, `rust-v3/examples/minimal.rs` if its public calls changed.

Finish the clean cutover:

1. Export `LocalSpaceDim`, `MatrixError`, `SeparationBounds`, `ScheduleAlgorithm`, feature-gated `BoundAlgorithm`, `sccs_by`, and `try_sccs_by` from their intended top-level locations.
2. Migrate every internal, test, example, and doc-test call site to the chosen receiver placement and names.
3. Search for removed dynamic space methods, stale selector types, duplicate aliases, `hash32`, all `reset_user` variants, public `todo!`, public `unimplemented!`, and placeholder fallbacks. None may remain.
4. Reconcile the working checklist. Every in-scope row must have implementation and proof; every excluded row must point to this plan's explicit disposition.
5. Run every final gate below without narrowing the feature set or test selection.

## Mandatory verification strategy

### C differential oracle

Extend the existing oracle harness in:

- `rust-v3/tests/c_structural_oracle.c`
- `rust-v3/tests/c_structural_differential.rs`

The oracle is test-only and builds against the checked-in C isl implementation. It must cover Val edge semantics, space metadata/transforms, vector/matrix algebra, local-space division/lifting, and multi operations. Use a small numeric/structural test protocol; do not make production text parsing or formatting a prerequisite.

When an operation has many valid inputs, combine exact fixtures with deterministic generated cases. The C process output is the semantic reference. Rust-only properties supplement but do not replace differential coverage for C algorithms.

### Observable-contract tests

Every new test must defend an externally observable contract:

- Values and exceptional cases.
- Shape, nested metadata, IDs, and parameter order.
- Ordering and callback behavior.
- COW persistence and allocation reuse.
- Algebraic decomposition/scaling identities.
- Panics or typed errors at contract boundaries.
- Feature and context-brand availability.

Do not test source text, helper names, or implementation plumbing.

### Final commands

Run from `rust-v3/`:

```sh
cargo test --all-features
cargo test --no-default-features
cargo test --no-default-features --features polynomial
```

Also run the focused C structural differential test and the context-brand compile test explicitly if either is gated or filtered by the ordinary matrix. All commands must pass from a clean process; a previously built oracle binary is not proof.

## Completion gates

The goal is complete only when all gates hold simultaneously:

1. **Coverage:** every in-scope inventory row is implemented or explicitly dispositioned by this plan; no prose ellipsis or representative sample substitutes for the row list.
2. **C exactness:** C differential cases pass for scalar, space, vector/matrix, local-space, and multi families, including exceptional and zero-sized inputs.
3. **API coherence:** one canonical name and receiver placement per operation; no tuple phantoms, C list wrappers, raw error slots, ID payloads, hash surrogates, or `reset_user` reinterpretations.
4. **COW behavior:** unique owned mutation reuses storage, shared mutation isolates siblings, fallible updates commit atomically, and allocation assertions cover the new containers and integer payloads.
5. **Brand safety:** existing context-brand pass/fail suites still enforce one context universe for every context-bearing operation.
6. **Feature stability:** default, no-default, and polynomial builds all pass; bound options are the only substrate surface intentionally gated here.
7. **No placeholders:** no mocks, approximations, solver shortcuts, fake fallbacks, public stubs, `todo!`, or `unimplemented!` stand in for required behavior.
8. **No text-scope creep:** this milestone does not add parsers, printers, `Display`, or dump APIs merely to make tests convenient.

## Source map

| Concern | Current Rust substrate | Normative C implementation |
|---|---|---|
| Scalar values and integer COW | `rust-v3/src/val.rs`, `rust-v3/src/cow.rs` | `isl_val.c`, `isl_val_gmp.c` |
| Context and options | `rust-v3/src/context.rs`, `rust-v3/src/decl.rs` | `isl_options.c` and option headers |
| ID invariants | `rust-v3/src/id.rs`, completed ID section of `rust-v3/TODO.md` | `isl_id.c` only for C behavior being deliberately dispositioned |
| SCC grouping | new `rust-v3/src/graph.rs` | `isl_tarjan.c`, `isl_list_templ.c` |
| Spaces and metadata | `rust-v3/src/space.rs` | `isl_space.c` |
| Local spaces and divisions | `rust-v3/src/local_space.rs` | `isl_local_space.c` |
| Affine/relation bridge targets | `rust-v3/src/aff.rs`, `rust-v3/src/relation.rs` | `isl_aff.c`, local-space bridge functions |
| Integer vectors and matrices | `rust-v3/src/storage.rs`, `rust-v3/src/error.rs` | `isl_vec.c`, `isl_mat.c`, `isl_seq.c` |
| Multi values and IDs | `rust-v3/src/aff.rs` | `isl_multi_templ.c`, `isl_from_range_templ.c` |
| Public wiring | `rust-v3/src/lib.rs` | public headers under `include/isl/` |
| Differential proof | `rust-v3/tests/c_structural_oracle.c`, `rust-v3/tests/c_structural_differential.rs` | checked-in C isl build |
