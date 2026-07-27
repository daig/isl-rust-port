# `rust-v3` substrate correctness fix sprint

**Status:** Closed

**Execution anchor:** Use this document as the completion contract for the next `/goal` session.

**Source milestone:** [`substrate-completion-plan.md`](substrate-completion-plan.md)

## 1. Mission and authority

Correct the post-implementation defects found while reviewing commit `31db22eb` and close the proof gaps that allowed those defects to pass. This is a completion sprint for the existing phase 0-1 substrate, not a new API-design or scope-expansion milestone.

When sources disagree, use this order:

1. The explicit contracts and scope decisions in `substrate-completion-plan.md`.
2. The frozen rows in `rust-port-ledgers/api.tsv` and the existing `rust-v3` architecture.
3. Public declarations under `include/isl/` and the checked-in C implementation named by each issue below.
4. Existing Rust behavior only where the higher authorities do not specify the result.

The C implementation in this checkout is the semantic oracle. A plausible Rust result, a Rust-only algebraic identity, or a green existing test is not sufficient when the C operation has observable canonical behavior.

## 2. Completion protocol

An issue may be checked off only when all of its success criteria hold simultaneously.

- Fix the production behavior at its source; do not add input-specific exceptions, compatibility aliases, or test-only branches.
- Migrate all affected internal and public call sites as a clean cutover. Do not retain the defective API as a shim.
- Add an observable-contract regression test that would fail on the reviewed defect.
- Add same-source C differential evidence wherever the issue concerns C-defined numeric, structural, metadata, or feature behavior.
- Cover accepted boundary shapes, not only the single reproducer recorded here.
- Preserve generative context branding, persistent COW isolation, atomic failure, and cancellation behavior.
- Do not introduce production parsing, formatting, C linkage, or public introspection solely to make testing easier.
- Reconcile every affected row in `rust-v3/substrate-checklist.json`. A row remains incomplete until both implementation and the stated proof exist.
- Record completion by checking the issue and its criteria in this document only after the focused tests pass.

## 3. Issue index and dependency order

- [x] **SUBFIX-01 — Restore map-shaped multi range conversion.** Foundational for SUBFIX-10.
- [x] **SUBFIX-02 — Correct row-vector by matrix multiplication.** Independent.
- [x] **SUBFIX-03 — Implement rational-vector ceiling semantics.** Independent.
- [x] **SUBFIX-04 — Correct row and whole-matrix normalization.** Independent.
- [x] **SUBFIX-05 — Correct affine matrix transforms.** Independent.
- [x] **SUBFIX-06 — Preserve zero-column matrix concatenation shape.** Independent.
- [x] **SUBFIX-07 — Implement exact row-lattice basis operations.** Independent.
- [x] **SUBFIX-08 — Repair local-space domain/range division layouts.** Independent.
- [x] **SUBFIX-09 — Clear flattened tuple metadata exactly.** Required before closing nested multi metadata in SUBFIX-10.
- [x] **SUBFIX-10 — Complete multi surgery and metadata behavior.** Depends on SUBFIX-01 and SUBFIX-09.
- [x] **SUBFIX-11 — Enforce option feature and borrowing contracts.** Independent.
- [x] **SUBFIX-12 — Close the `LocalSpace` public surface.** Independent.
- [x] **SUBFIX-13 — Close differential proof and checklist coverage.** Final gate; tests should still land with each preceding fix.

SUBFIX-01 through SUBFIX-09, SUBFIX-11, and SUBFIX-12 have no hard ordering among themselves. SUBFIX-10 follows the corrected multi space model and flattening behavior. SUBFIX-13 is closed last, after auditing the evidence produced by every other issue.

## 4. Tracked issues

## SUBFIX-01 — Restore map-shaped multi range conversion

**Priority:** P1

**Status:** Closed

### Problem

`MultiVal::from_range` and `MultiId::from_range` return `self`, while both implementations store only a `SetSpace`. The C template converts a range set space into a map-shaped multi space with a zero-dimensional domain. The current representation therefore cannot expose the required post-conversion space or correctly support operations whose semantics depend on a multi's domain and range.

### Success criteria

- [x] `MultiVal::from_range` and `MultiId::from_range` produce the same runtime space as their C template instantiations.
- [x] A converted flat range of arity $n$ is map-shaped with a zero-dimensional domain and an $n$-dimensional range.
- [x] Parameter order, parameter IDs, tuple IDs/names, dimension IDs/names, and nested range shape are preserved or reset exactly where C preserves or resets them.
- [x] Zero-arity ranges remain valid and retain an explicit zero-dimensional range witness.
- [x] The public construction and storage model can represent every required pre- and post-`from_range` space without a false `SetSpace` downcast.
- [x] `space`, `domain_space`, element access, iteration, products, factors, flattening, and subsequent dimension operations remain valid on converted objects.
- [x] Exact C differential cases cover both element families, flat and nested ranges, named reordered parameters, anonymous parameters, and zero arity.
- [x] Unique and shared COW cases show that conversion preserves retained siblings and does not mutate the source allocation.

### Initial fix context

- Rust anchors: `MultiValInner`, `MultiVal::new`, `MultiVal::from_range`, `MultiIdInner`, `MultiId::new`, and `MultiId::from_range` in `rust-v3/src/aff.rs` (currently around lines 1004-1068 and 1540-1593).
- Related space machinery: `Space::from_range_raw` and typed space wrappers in `rust-v3/src/space.rs`.
- C authority: `isl_from_range_templ.c`, especially `FN(TYPE,from_range)`, instantiated for `multi_val` and `multi_id`; declarations in `include/isl/multi.h`.
- Reviewed reproducer: converting a zero `MultiVal` over a two-dimensional anonymous set remains set-shaped in Rust. C reports a map with zero input dimensions and two output dimensions.
- Architectural constraint: preserve the existing private per-family handles; do not add a public generic multi abstraction.

## SUBFIX-02 — Correct row-vector by matrix multiplication

**Priority:** P1

**Status:** Closed

### Problem

`IntVec::mul_matrix` delegates to `IntMat::mul_vector`, computing matrix-by-column-vector with the opposite shape contract. Valid rectangular row-vector products panic, and the result orientation and length are wrong for the selected C operation.

### Success criteria

- [x] For a vector of length $m$ and an $m \times n$ matrix, `mul_matrix` returns a vector of length $n$ with coordinate $j = \sum_i v_i M_{ij}$.
- [x] Accepted and rejected shapes match `isl_vec_mat_product`; invalid shapes panic before publishing a mutation.
- [x] Rectangular, square, negative-coefficient, zero-row, zero-column, and arbitrary-precision accepted cases match C.
- [x] The reviewed case `[1, 2]` multiplied by `[[1,2,3],[4,5,6]]` returns `[9,12,15]` rather than panicking.
- [x] Exact generated C differential cases cover values and output shape.
- [x] Unique/shared COW and cancellation checks preserve retained operands.

### Initial fix context

- Rust anchor: `IntVec::mul_matrix` in `rust-v3/src/storage.rs` (currently around lines 288-292); compare the separately valid `IntMat::mul_vector` implementation.
- C authority: `isl_vec_mat_product` in `isl_mat.c` (around lines 506-528) and its public declaration in `include/isl/mat.h`.
- Reviewed failure: Rust checks the matrix column count against the vector length and panics with `left: 3, right: 2` on the valid 2-by-3 example.
- Keep this operation distinct from matrix-by-vector multiplication; the ledger selected both surfaces with different receivers.

## SUBFIX-03 — Implement rational-vector ceiling semantics

**Priority:** P1

**Status:** Closed

### Problem

`IntVec::ceil` is an identity operation. In C, the vector encodes a rational vector with its common denominator in element zero; every remaining coordinate is rounded upward and the denominator is reset to one.

### Success criteria

- [x] `ceil` implements the exact denominator-first semantics of `isl_vec_ceil` for every accepted vector.
- [x] Positive, negative, exact, fractional, zero-coordinate, one-element, and arbitrary-precision cases match C.
- [x] The reviewed input `[2,3,-3]` returns `[1,2,-1]`; it must not return the input unchanged.
- [x] Boundary behavior for any denominator form accepted or rejected by C is captured by the same Rust contract.
- [x] Exact C differential tests compare every resulting element, not only a derived property.
- [x] Unique mutation reuses storage where required, while shared mutation leaves the retained sibling unchanged.

### Initial fix context

- Rust anchor: `IntVec::ceil` in `rust-v3/src/storage.rs` (currently around lines 281-284).
- C authority: `isl_vec_ceil` in `isl_vec.c:440-453`, which calls ceiling division on elements `1..` using element zero and then sets element zero to one.
- Related arbitrary-precision storage and COW paths are in `Int`, `IntVecInner`, and other consuming vector operations in the same Rust module.
- The vector is not a tuple of independent integers for this operation; element zero has structural denominator meaning.

## SUBFIX-04 — Correct row and whole-matrix normalization

**Priority:** P1

**Status:** Closed

### Problem

`normalize_row` changes the sign of a row after dividing by its gcd, while C row normalization does not impose that sign convention. `normalize` then normalizes each row independently even though C divides the entire matrix by a single gcd across all entries. Both differences change observable coefficients.

### Success criteria

- [x] `normalize_row` matches C exactly, including the sign of the first nonzero coefficient.
- [x] `normalize` uses the matrix-wide normalization contract rather than independent row normalization.
- [x] Mixed row gcds, negative leading entries, zero rows, all-zero matrices, rectangular matrices, and arbitrary-precision entries match C.
- [x] The reviewed matrix `[[-2,-4],[3,6]]` remains `[[-2,-4],[3,6]]`, matching C's global gcd of one; Rust must not produce `[[1,2],[1,2]]`.
- [x] Differential tests compare complete matrices for both operations and include deterministic generated negative-coefficient cases.
- [x] COW allocation and retained-sibling behavior are checked independently for row and whole-matrix normalization.

### Initial fix context

- Rust anchors: `IntMat::normalize_row` and `IntMat::normalize` in `rust-v3/src/storage.rs` (currently around lines 788-823).
- C authority: `isl_mat_normalize_row` and `isl_mat_normalize` in `isl_mat.c` (around lines 1974-2001), with sequence normalization in `isl_seq.c`.
- Reviewed failure: the Rust row path explicitly negates a normalized row based on its first nonzero value, and the matrix path loops over rows.
- Do not infer canonical sign behavior from Hermite or basis routines; this issue is limited to the two selected normalization contracts.

## SUBFIX-05 — Correct affine matrix transforms

**Priority:** P1

**Status:** Closed

### Problem

`IntMat::affine_direct_sum` aliases ordinary block-diagonal construction, and `IntMat::linear_to_affine` aliases the inverse-direction transform. The aliases have different shape equations and coefficient layouts from the C operations; valid rectangular inputs either produce the wrong dimensions or panic.

### Success criteria

- [x] `affine_direct_sum` matches C's shared affine-coordinate layout, value placement, row-count preconditions, and result dimensions.
- [x] The reviewed 2-by-2 and 2-by-3 operands produce a 2-by-4 result, not a 4-by-5 block diagonal matrix.
- [x] `linear_to_affine` matches C's value placement and shape equation for rectangular as well as square matrices.
- [x] A 2-by-3 linear matrix produces the same 3-by-4 affine matrix as C and does not assert that the source is square.
- [x] Zero-extent and negative/arbitrary-precision coefficient cases accepted by C are covered.
- [x] Exact C differential tests verify every element and dimension for `affine_direct_sum`, `linear_to_affine`, and the neighboring inverse-direction transform so their contracts cannot be swapped again.
- [x] Invalid shape contracts panic before mutation and retained COW siblings remain unchanged.

### Initial fix context

- Rust anchors: `IntMat::block_diagonal`, `IntMat::affine_direct_sum`, `IntMat::affine_to_linear`, and `IntMat::linear_to_affine` in `rust-v3/src/storage.rs` (currently around lines 891-920).
- C authority: `isl_mat_aff_direct_sum` in `isl_mat.c` (around lines 535-575), plus `isl_mat_aff_to_lin` and `isl_mat_lin_to_aff` around lines 893-911.
- Reviewed evidence: Rust returned 4-by-5 for the direct-sum case and panicked on a valid 2-by-3 `linear_to_affine`; C returned 2-by-4 and 3-by-4 respectively.
- Ordinary block-diagonal construction remains a separate valid operation and must retain its own behavior.

## SUBFIX-06 — Preserve zero-column matrix concatenation shape

**Priority:** P1

**Status:** Closed

### Problem

`IntMat::concat_rows` derives the number of appended rows from the flattened element count. When the column count is zero, that count is always zero, so valid bottom rows disappear even though row count is stored independently from the value buffer.

### Success criteria

- [x] Row concatenation preserves `top.rows() + bottom.rows()` for zero-column matrices.
- [x] Concatenating 2-by-0 and 3-by-0 matrices returns 5-by-0, matching C; it must not remain 2-by-0.
- [x] Zero-row, zero-column, and 0-by-0 combinations accepted by C preserve both independent dimensions.
- [x] Nonzero-column concatenation remains value- and shape-equivalent to C.
- [x] Shape mismatches retain the documented panic contract and do not mutate retained siblings.
- [x] Exact C differential cases cover all zero-extent combinations and ordinary rectangular inputs.
- [x] Unique/shared COW allocation checks do not infer row counts from `values.len()` when the width is zero.

### Initial fix context

- Rust anchor: `IntMat::concat_rows` in `rust-v3/src/storage.rs` (currently around lines 671-690), especially the appended-row calculation using `values.len()` and `self.columns().max(1)`.
- Matrix representation: `IntMatInner` stores `rows`, `columns`, and a flattened `values` vector independently in the same module.
- C authority: `isl_mat_concat` in `isl_mat.c` and declarations in `include/isl/mat.h`.
- Reviewed evidence: C returned 5-by-0; Rust returned 2-by-0. The existing 0-by-2 plus 0-by-2 case retains 0-by-2 and should remain valid.

## SUBFIX-07 — Implement exact row-lattice basis operations

**Priority:** P1

**Status:** Closed

### Problem

`row_basis` selects linearly independent original rows rather than computing the integer row-lattice basis defined by C. `row_basis_extension` computes and returns a basis of combined inputs instead of returning only rows from the second matrix that extend the first basis. Rank-only tests cannot detect either semantic difference.

### Success criteria

- [x] `row_basis` returns the exact C row-lattice basis for dependent, nonprimitive, negative, rectangular, and zero-extent inputs.
- [x] `row_basis([[2,0],[1,0]])` returns `[[1,0]]`, not `[[2,0]]`.
- [x] `row_basis_extension(mat1, mat2)` returns exactly the extending rows required by C, with the selected Rust receiver/argument order verified against the API ledger.
- [x] Extending `[[1,0]]` with `[[0,1]]` returns `[[0,1]]`, not both rows in a recomputed combined basis.
- [x] Tests establish the integer-lattice result, not merely full row rank or rational linear independence.
- [x] Exact C differential fixtures and deterministic generated cases cover nonprimitive multiples, signs, duplicate rows, zero rows, and rectangular matrices.
- [x] Cancellation is exercised in a long reduction and retained shared operands remain unchanged.

### Initial fix context

- Rust anchors: `IntMat::row_basis` and `IntMat::row_basis_extension` in `rust-v3/src/storage.rs` (currently around lines 1040-1064), plus nearby Hermite/rank helpers.
- C authority: `isl_mat_row_basis` and `isl_mat_row_basis_extension` in `isl_mat.c` (around lines 2035-2111).
- Reviewed evidence: the two small examples above were run against the checked-in C build and produce different Rust results.
- Exact C output matters even when multiple rational bases span the same vector space; this API operates on the integer row lattice.

## SUBFIX-08 — Repair local-space domain/range division layouts

**Priority:** P1

**Status:** Closed

### Problem

`LocalSpace::domain` and `LocalSpace::range` change the runtime `Space` before dropping the removed map tuple's coefficient columns. Once the space is set-shaped, the original input/output category is unavailable to the generic surgery path, leaving stale coefficients and a division matrix whose width no longer matches its space.

### Success criteria

- [x] `domain` removes every output coefficient column before or as it converts a map local space to its domain set local space.
- [x] `range` removes every input coefficient column before or as it converts a map local space to its range set local space.
- [x] Division-row width, denominator, constant, parameter, set, and local-division columns match C after extraction.
- [x] Known, unknown, and mixed known/unknown divisions preserve all surviving references and reindex local coefficients correctly.
- [x] The reviewed 1-to-1 local space with one known division shrinks from five division-row columns to four after either one-dimensional tuple extraction; it does not retain five.
- [x] Calling `division`/`div`, further dimension surgery, and `lifting` on the extracted result remains valid and matches C rather than encountering an inconsistent coefficient width.
- [x] Exact C differential cases cover asymmetric input/output widths, parameters, no divisions, multiple dependent divisions, and both extraction directions.
- [x] Unique/shared COW and panic rollback preserve the source local space.

### Initial fix context

- Rust anchors: `LocalSpace::domain`, `LocalSpace::range`, `drop_dims`, coefficient layout helpers, and `DenseRows` surgery in `rust-v3/src/local_space.rs` (currently around lines 651-755 and 830-868).
- Related layout authority: `RowLayout` and `CoeffCategory` in `rust-v3/src/storage.rs`.
- C authority: `isl_local_space_domain` and `isl_local_space_range` in `isl_local_space.c` (around lines 970-1008), which drop the map tuple's dimensions before changing the space shape.
- Reviewed evidence: the Rust runtime space had the expected one set dimension, but its division row retained the original five columns.

## SUBFIX-09 — Clear flattened tuple metadata exactly

**Priority:** P1

**Status:** Closed

### Problem

Space flattening removes nested tuple structure but retains the flattened tuple's existing ID/name. C resets the flattened tuple, which clears its tuple identity in addition to removing nesting. Retaining that identity changes structural equality, tuple matching, and metadata round trips.

### Success criteria

- [x] `SetSpace::flatten`, whole-map flattening through both typed tuple transforms, `flatten_domain`, and `flatten_range` clear exactly the tuple IDs/names that C clears.
- [x] Metadata on untouched tuples and all preserved parameters/dimensions remains intact.
- [x] A named wrapped set loses the wrapped set tuple name when flattened, matching C.
- [x] Domain-only and range-only flattening reset only the selected nested tuple.
- [x] Anonymous, named, ID-bearing, zero-dimensional, and multiply nested inputs match C.
- [x] Flattening is stable when no relevant nested tuple is present and remains compatible with product/factor round trips.
- [x] Exact C differential tests inspect tuple IDs/names, nested shape, dimensions, and parameter order rather than only total dimension counts.

### Initial fix context

- Rust anchors: `TupleRepr::clear_nested`, `Space::clear_nested`, `SetSpace::flatten`, `MapSpace::flatten_domain`, and `MapSpace::flatten_range` in `rust-v3/src/space.rs` (currently around lines 674-688, 1793-1799, and 2146-2164).
- C authority: `isl_space_flatten`, `isl_space_flatten_domain`, and `isl_space_flatten_range` in `isl_space.c` (around lines 3004-3054), particularly the calls that reset tuple metadata.
- Reviewed evidence: Rust retained `Some("wrapped")`; C returned no tuple name for the same flattened domain.
- Tuple dimension IDs are distinct from tuple identity; tests should state which metadata C preserves instead of clearing all metadata indiscriminately.

## SUBFIX-10 — Complete multi surgery and metadata behavior

**Priority:** P1

**Status:** Closed

**Depends on:** SUBFIX-01 and SUBFIX-09

### Problem

The `MultiVal` and especially `MultiId` implementations cover only a subset of their supported inventory. Several checklist rows claim domain/range dimension surgery that is not exposed, and splice operations rebuild anonymous set spaces from counts, discarding tuple and dimension metadata. The set-only representation also weakens products, factors, flattening, and domain operations.

### Success criteria

- [x] Every supported non-text `MultiVal` and `MultiId` row in `rust-port-ledgers/api.tsv` has a real public implementation with the frozen name, receiver, selector, and feature contract.
- [x] Parameter, domain, and range dimension insertion/addition/removal/projection operations update runtime spaces and element arrays exactly as the C templates require.
- [x] No checklist row maps to a nonexistent method such as the currently claimed domain-dimension operations.
- [x] `range_splice` produces the C shape `[A] -> [B1 D B2]`, preserves the elements in that order, and preserves/resets nested tuple metadata exactly as C does.
- [x] Products, flat products, factors, flattening, range extraction, and splice retain complete runtime nested range metadata and satisfy round-trip cases.
- [x] Binary operations align differently ordered named parameters before tuple compatibility checks; equal anonymous parameters work and mismatched unnamed parameters are rejected.
- [x] `MultiVal` equality remains value-based and exact; `MultiId` equality remains allocation-identity-based.
- [x] Failed `set_at` and multi-step updates validate before mutation and leave retained shared values unchanged.
- [x] Unique/shared COW tests cover both core handles and element-array allocation behavior.
- [x] Exact C differential cases cover every operation family, zero arity, nested ranges, tuple/dimension IDs and names, and reordered parameters.
- [x] A row in `rust-v3/substrate-checklist.json` is marked done only with a specific implementation and proof reference.

### Initial fix context

- Rust anchors: both multi inner structures and impl blocks in `rust-v3/src/aff.rs` (currently around lines 1004-1508 and 1540-1725).
- Current metadata loss: `MultiVal::splice` and `MultiId::range_splice` construct `SetSpace::anonymous` using only parameter and element counts before alignment.
- Current inventory discrepancies are visible around `rust-v3/substrate-checklist.json:2955-3010` and `3165-3186`; audit the complete Packet 7 section rather than only these examples.
- C authority: `isl_multi_templ.c`, `isl_from_range_templ.c`, `isl_multi_val.c`/template instantiations, and declarations generated through `include/isl/multi.h`, `include/isl/val.h`, and `include/isl/id.h`.
- `isl_multi_templ.c:810-843` documents range-splice ordering and composes the result through range products; use it as semantic evidence, not as a requirement to copy C's internal representation.
- Do not add a public generic multi abstraction or a `reset_user` reinterpretation.

## SUBFIX-11 — Enforce option feature and borrowing contracts

**Priority:** P2

**Status:** Closed

### Problem

`BoundAlgorithm` storage and builder APIs remain present in public `ContextOptions` without the `polynomial` feature, while only the top-level re-export and context accessors are gated. This leaves an unnameable type in the no-feature public surface. Separately, `ast_iterator_type()` clones and returns `String`, violating the frozen borrowed-getter and no-read-allocation contract.

### Success criteria

- [x] Without `polynomial`, `BoundAlgorithm` appears in no public field, method signature, re-export, or generated documentation surface.
- [x] The context may retain its private default option slot without exposing the gated type.
- [x] With `polynomial`, the enum, builder, getter, setter, defaults, and context isolation behavior are publicly usable and match the frozen API.
- [x] `ast_iterator_type()` satisfies the borrowed getter contract and does not clone or allocate on reads.
- [x] Setting or building an iterator type still owns the supplied value safely and context clones/isolation retain the correct value.
- [x] No-default compile-contract tests reject `BoundAlgorithm` imports/use, while polynomial-enabled compile/tests accept them.
- [x] Default values and independent-context mutation remain identical to C-derived option defaults under every tested feature configuration.

### Initial fix context

- Rust anchors: `ContextOptions`, `BoundAlgorithm`, builder methods around `rust-v3/src/context.rs:28-326`, context accessors around lines 809-837 and 1184-1208, and re-exports in `rust-v3/src/lib.rs`.
- Existing no-default external probe: direct import of `isl::BoundAlgorithm` fails, but the unconditional public `ContextOptions::with_bound_algorithm` and public field still mention the hidden type.
- C authority: option declarations/defaults in `isl_options.c` and the relevant option headers.
- Existing option tests already cover defaults and context isolation; extend them with feature-surface and allocation/borrowing evidence rather than replacing those checks.

## SUBFIX-12 — Close the `LocalSpace` public surface

**Priority:** P2

**Status:** Closed

### Problem

Public `LocalSpace` surgery still accepts the generic `SpaceDim` selector, despite the selected object-specific `LocalSpaceDim` API. Raw helpers were not kept crate-private. A public `div_matrix_i64` test helper exposes implementation storage and panics for valid arbitrary-precision coefficients, and `plain_is_equal` remains a duplicate public equality name.

### Success criteria

- [x] Public `LocalSpace` dimension queries and surgery accept only the frozen object-specific `LocalSpaceDim` selectors.
- [x] Any generic `SpaceDim` adapters needed internally are crate-private and cannot be called by downstream users.
- [x] All internal, example, unit, integration, and doc-test call sites use the canonical selectors and receiver placement.
- [x] `div_matrix_i64` is absent from the production public API; regression tests observe public semantic results without narrowing arbitrary-precision integers to `i64` through a public helper.
- [x] `is_equal` is the sole public structural equality name and any lower-level plain helper is crate-private.
- [x] Compile-contract tests reject removed generic-selector, test-helper, and duplicate-alias calls.
- [x] `LocalSpaceDim` remains exported from its intended top-level location and all required local-space operations remain reachable.
- [x] The clean cutover adds no deprecated aliases or compatibility shims.

### Initial fix context

- Rust anchors: public `LocalSpace` methods around `rust-v3/src/local_space.rs:43-865`, especially `domain`, `range`, `insert_dims`, `drop_dims`, `move_dims`, `div_matrix_i64`, `is_equal`, and `plain_is_equal`.
- Public wiring: `rust-v3/src/lib.rs` around the space/local-space re-exports.
- Frozen contract: Packet 6 and the clean-cutover gate in `substrate-completion-plan.md`, plus the corresponding local-space rows in `rust-port-ledgers/api.tsv`.
- Existing integration tests use `div_matrix_i64`; those tests need observable structural coverage rather than preserving the helper as public production API.
- Arbitrary-precision local coefficients are valid; an `i64` conversion cannot be part of the general semantic surface.

## SUBFIX-13 — Close differential proof and checklist coverage

**Priority:** P1

**Status:** Closed

**Depends on:** SUBFIX-01 through SUBFIX-12

### Problem

The current C differential suite does not exercise the operations that failed review, while `rust-v3/substrate-checklist.json` marks their rows done using generic unit-test proof labels. Existing Rust properties often establish only rank or algebraic identities and cannot detect exact C-semantic, canonical-shape, metadata, or API-surface mismatches.

### Success criteria

- [x] `rust-v3/tests/c_structural_oracle.c` exposes small structural/numeric modes for every C-defined operation corrected by SUBFIX-01 through SUBFIX-10.
- [x] `rust-v3/tests/c_structural_differential.rs` compares Rust with the checked-in C implementation for vector ceiling/product, matrix normalization/transforms/concatenation/basis, local-space extraction, flatten metadata, and all affected multi operation families.
- [x] Each family combines exact reviewed fixtures with deterministic generated cases where many valid inputs exist.
- [x] Differential cases cover square, rectangular, zero-row, zero-column, zero-arity, negative, arbitrary-precision where supported by the protocol, singular/rank-related, nested, named, anonymous, and reordered-parameter inputs as applicable.
- [x] Tests compare complete values, dimensions, IDs/names, nested tuple shape, and operation-specific errors; weaker rank/count/source-text assertions are not substituted.
- [x] Observable Rust tests cover panic boundaries, feature availability, COW unique/shared allocation behavior, atomic failure, cancellation in long loops, and retained siblings.
- [x] The oracle is rebuilt against this checkout in a clean process and remains test-only; production code gains no C dependency or text API.
- [x] Every affected `substrate-checklist.json` row names a real Rust item and a specific proof. Incorrect `done` statuses are reopened until their proof passes.
- [x] A final inventory audit finds no supported Packet 5-7 row represented only by a stub, no-op, unrelated alias, representative sample, or nonexistent method.
- [x] The focused C structural differential test and context-brand compile test pass explicitly.
- [x] All final commands below pass from `rust-v3/` in fresh processes:

```sh
cargo test --all-features
cargo test --no-default-features
cargo test --no-default-features --features polynomial
cargo test --test c_structural_differential --all-features
cargo test --test context_brand_compile --all-features
```

### Initial fix context

- Rust test anchors: `rust-v3/tests/c_structural_oracle.c`, `rust-v3/tests/c_structural_differential.rs`, module-local tests in `rust-v3/src/storage.rs`, `space.rs`, `local_space.rs`, `aff.rs`, and feature/context-brand tests.
- Current differential tests are concentrated around `rust-v3/tests/c_structural_differential.rs:796-1145`; audit the entire file because line numbers will move as modes are added.
- Checklist anchor: the full Packet 5, Packet 6, and Packet 7 ranges in `rust-v3/substrate-checklist.json`, not only the rows cited by individual issues.
- Original proof contract: `substrate-completion-plan.md:268-274`, `343-350`, `366-403`, and the eight completion gates at lines 405-416.
- Baseline evidence: all three ordinary feature-matrix commands were green during review despite the concrete C/Rust discrepancies recorded in this tracker. Green baseline suites therefore do not close this issue.

## 5. Sprint completion statement

This sprint is complete only when:

1. Every issue and every success criterion above is checked.
2. Every reviewed reproducer now matches the checked-in C implementation.
3. The exact supported Packet 5-7 inventory is implemented and accurately represented in `rust-v3/substrate-checklist.json`.
4. C exactness, API coherence, COW behavior, brand safety, feature stability, and no-placeholder gates from `substrate-completion-plan.md` all hold simultaneously.
5. The final command matrix and focused gates in SUBFIX-13 pass from fresh processes.
6. No issue is closed solely because an existing test remained green.

Completion of a subset, an implementation without its differential proof, or a proof that covers only the reviewed example does not satisfy this sprint.
