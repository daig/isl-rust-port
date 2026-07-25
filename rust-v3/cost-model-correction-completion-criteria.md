# Rust v3 cost-model correction completion criteria

**Status:** Normative completion contract for the representation and ownership correction pass.

**Completion:** `COMPLETE` on 2026-07-24. Every `COR-*` row and the command matrix below has current-tree evidence.

**Purpose:** Restore the designed isl cost model without changing mathematical semantics or inventing a second public API. This contract supplements the existing v3 acceptance documents; it does not waive them.

## 1. Authority and completion rule

Authority, from highest to lowest where relevant:

1. `../rust-port-api-design-context-brand-addendum.md` and `data-model-design-context-brand-addendum.md` for context branding and its consequences;
2. `../rust-port-ledgers/api.tsv` and `../rust-port-ledgers/rust_api.tsv` for the frozen public surface;
3. `data-model-design.md` and `data-model-acceptance-criteria.md` for retained representation, ownership, semantic, and verification requirements;
4. the C source in this checkout for operation semantics, private algorithm shape, mutation order, cache rules, and asymptotic behavior.

Current `rust-v3/src` code is implementation inventory, not authority. A convenient current signature or representation is not grandfathered when it conflicts with the authorities above.

The pass is complete only when every `COR-*` criterion below has permanent executable evidence, every retained parent criterion still passes, and the final command matrix passes together. An in-scope item may not be silently deferred.

## 2. Required work packets

Execute in this order unless a concrete dependency requires a narrower reordering:

1. freeze the pre-change semantic/API baseline and list the exact ledger-driven surface corrections;
2. correct ID interning;
3. correct schedule cursor representation and navigation;
4. restore designed structural-iterator ownership and remove unjustified wrapper caches;
5. correct all semantic-union storage and lookup families;
6. restore owned `Val` and nested unique-owner mutation paths;
7. correct sparse space metadata, contiguous coefficient storage, and sound pointer fast paths;
8. run closure evidence and the complete repository gate.

A packet is not complete after compilation or a narrow regression test. Its focused semantic, C-differential, property, ownership/allocation, lifecycle, and API checks must pass before advancing.

## 3. Acceptance criteria

### Contract and semantics

- [x] **COR-001 — Authority and public-surface lock.** The final public API matches the governing branded design and ledgers. The reviewed surface diff contains only required corrections, including consuming schedule movement and owned structural iterators where specified. Context generativity, invariant brands, tuple parameters, stable-borrow promises, feature placement, and focused errors remain intact. No compatibility aliases, C naming layer, raw-storage view, accidental generic lattice, or public representation commitment is added.

- [x] **COR-002 — Observational equivalence.** Every touched valid operation matches the same-source C implementation or the existing Rust contract where the public design intentionally differs from C. Empty and zero-arity witnesses, IDs, tuple nesting, parameter order, relation mode, local divisions, fold kind, NaN/infinity behavior, and schedule position remain exact. Dynamic contract failures occur before observable mutation; mixed contexts remain compile-time mixed-brand failures. No correction implicitly sorts, normalizes, coalesces, solves, deduplicates, formats/reparses, or changes a family-specific insertion policy.

- [x] **COR-003 — COW and cache neutrality.** Every opaque handle remains O(1)-clone. A unique consuming mutation performs zero persistent-payload forks; first mutation after cloning performs only the required shallow container/path fork and leaves the sibling unchanged. Marker erasure/refinement preserves semantic core identity. Performing and dropping an observational query does not increase a later mutation's fork count or alter semantics, except for an explicitly designed semantic memo producer with tested invalidation.

### Runtime and cursors

- [x] **COR-004 — ID interning.** A live `(name, optional IdUser token)` hit in one context returns the same allocation with zero allocator calls, no owned temporary name, and no table-wide stale-entry sweep. Collision-free construction/lookup performs total key-probe work linear in the number of operations. Last-ID teardown removes, or safely leaves one replaceable, exact weak entry without a `Drop` panic, strong cycle, stale identity reuse, or duplicate payload drop. Plain names, anonymous IDs, token reuse/distinction, cross-brand observation, hash/equality, and dead-entry replacement pass.

- [x] **COR-005 — Schedule cursor.** A cursor retains its schedule, exact path/zipper, and resolved current subtree; subtree allocation identity alone is never position identity. `kind`, `view`, `child_count`, depth, and kind-valid inspection neither allocate nor resolve from the root and do not scale with depth. Cursor clone is O(1). Unique consuming navigation updates zipper state without rebuilding the tree; shared navigation forks at most the required cursor/path state. Tree surgery rebuilds only the affected ancestor path. All 11 kinds, implicit leaves, deep paths, siblings, and one subtree reused at distinct positions pass navigation, refinement, recovery, and `same_position` checks without cycles.

### Collections and unions

- [x] **COR-006 — Structural iteration and stable borrows.** Set disjuncts, piecewise pieces, union members, fold members, and corresponding polynomial-feature collections yield owned O(1)-clone handles unless a ledger row explicitly promises `&Element`. Iterator construction and first yield perform no full-collection clone or wrapper materialization; incremental work is O(1) and complete traversal O(N). Equality and algorithms inspect semantic cores directly. No full `OnceCell<Vec<Wrapper>>` remains solely to implement an owned iterator. Retain only a ledger-justified borrow sidecar (for example `MultiAff::at`-style access), build it lazily, keep repeated borrows pointer-stable, clear it before mutation, and prove COW-neutral construction. Ledger-promised Set/Map disjunct order remains unchanged.

- [x] **COR-007 — Semantic unions.** Each relation, expression, grouped-expression, and polynomial union uses its exact C key and merge policy. Key equality/hash ignore and preserve exactly the documented fields, and forced hash collisions fall back to exact equality. Insertion follows empty omission, parameter compatibility/alignment only when needed, COW, lookup, then insert/merge. With unchanged parameters it does not clone or realign all existing entries. Parameter expansion may rekey existing members once. On collision-free fixtures, building N distinct entries performs O(N) total key probes and persistent allocations. Clone is O(1); first shared mutation shallow-clones only table/key/member handles. Equality is key-based and independent of union insertion order where the family contract requires it.

### Mutation and storage

- [x] **COR-008 — Scalar and nested reuse.** Owned `Val` negation and binary arithmetic reuse a suitable unique outer payload whenever semantics permit. Borrowed, shared, and same-allocation operands remain correct. Large finite rationals, identities, zero, signs, infinities, NaN, division, and normalization match C. Evidence counts outer allocations plus bigint clones/reallocations because the Rust global allocator does not observe GMP internals. Corrected Space, LocalSpace, affine, relation, multi, and piecewise transformations do not clone a uniquely owned nested child immediately before mutation. Shape-preserving unique chains allocate no replacement outer core; shape-changing operations may grow native buffers but do not deep-copy unchanged children.

- [x] **COR-009 — Sparse metadata and contiguous coefficients.** Unnamed high-arity spaces do not allocate metadata bytes proportional to arity; named IDs and names retain stable exact access. Insert/drop/move/alignment at first, middle, last, empty, and zero-length ranges updates sparse metadata and tuple nesting exactly and passes C differentials. Relation, division, `IntVec`, and `IntMat` coefficients use contiguous storage rather than one allocation per coefficient or row. Unique column surgery compacts or moves integer values without cloning bigint payloads and preserves row widths, known/unknown divisions, and dependency ordering.

- [x] **COR-010 — Sound identity fast paths.** Reflexive structural predicates may return early only for positive semantic-core pointer identity. Different pointers always use the complete comparison. Pointer identity never becomes public equality/hash, union ordering, schedule-position identity, formatting, or test semantics. Non-reflexive NaN behavior receives no identity shortcut.

### Evidence and closure

- [x] **COR-011 — Durable proof.** Permanent behavior-focused tests provide same-source C structural differentials, hash/equality and forced-collision properties, COW sibling isolation, strong failure, cache-history neutrality, compile-pass/fail API and brand checks, and weak/drop lifecycle checks. Test-only counters cover persistent outer allocations/forks, ID/union key probes, schedule root-resolution/path steps, iterator materialization, bigint clones where relevant, and allocated metadata bytes. Increasing-size fixtures prove the required constant or linear bounds without using wall-clock timing as the sole gate. Tests are deterministic, unignored, full-suite safe, and do not assert source text or private layout.

- [x] **COR-012 — Repository closure.** The crate remains safe Rust and contains no production C/FFI or earlier-port dependency, reachable stub, fake fallback, in-scope TODO, warning suppression, or unrecorded criterion waiver. A final evidence table maps every `COR-*` item to exact tests, commands, and observed results. The pass remains open while any row lacks evidence.

## 4. Mandatory command matrix

Run from the repository root without narrowed filters:

```text
cargo fmt --manifest-path rust-v3/Cargo.toml --check
cargo check --manifest-path rust-v3/Cargo.toml --no-default-features --all-targets
cargo test --manifest-path rust-v3/Cargo.toml --all-targets
cargo test --manifest-path rust-v3/Cargo.toml --no-default-features --features polynomial
cargo test --manifest-path rust-v3/Cargo.toml --no-default-features --features stream
cargo test --manifest-path rust-v3/Cargo.toml --all-targets --all-features
cargo test --manifest-path rust-v3/Cargo.toml --doc --all-features
cargo clippy --manifest-path rust-v3/Cargo.toml --all-targets --all-features -- -D warnings
RUSTDOCFLAGS="-D warnings" cargo doc --manifest-path rust-v3/Cargo.toml --no-deps --all-features
```

Also required:

- the non-oracle suite passes on the declared Rust 1.88 baseline;
- normal build/dependency inspection confirms no production C or prior-port linkage;
- the reviewed public-surface diff matches `api.tsv`, `rust_api.tsv`, and the branded addenda;
- the same-source C oracle remains test/dev-only.

## 5. Explicit non-goals

This pass does not authorize:

- new polyhedral, scheduling, AST, flow, parser, printer, or stream algorithms;
- `Arc`, locks, `Send`/`Sync` core handles, arenas, unsafe representation casts, or a custom bigint backend;
- public cache/index/storage types or C-compatible layouts;
- deterministic sorting of unions whose iteration order is unspecified;
- operation-limit or cancellation API redesign unrelated to preserving existing behavior;
- unrelated cleanup or speculative abstraction.

## 6. Non-completion conditions

The pass is not complete if any in-scope hotspot remains quadratic where C uses indexed lookup, any depth-independent schedule query walks the root path, any ordinary structural iterator materializes a wrapper collection, an observational cache changes later COW behavior, a unique consuming path replaces an outer payload unnecessarily, storage still allocates per unnamed dimension or coefficient row, an accidental current API is retained through a shim, or a performance claim rests only on elapsed time.

## 7. Final completion statement

Completion may be claimed only with evidence for this statement:

> The native branded `rust-v3` model preserves its frozen public and mathematical contracts while restoring isl-compatible COW, interning, cursor, union, iteration, scalar-reuse, metadata, and coefficient-storage cost behavior; every corrected path has semantic, lifecycle, and non-timing complexity proof; and no compatibility layer, implicit mathematical work, unsafe code, or production C dependency was introduced.

## 8. Evidence record

| Criterion | Permanent tests / commands | Observed result |
|---|---|---|
| `COR-001` | `tests/context_brand_compile.rs`; `tests/tuple_compile.rs`; `removed_positional_{relation,expression,polynomial}_accessors.rs`; `schedule_navigation_consumes.rs`; `python3 rust-port-ledgers/{review_high_api.py,review_rust_api.py,validate.py}` | Current-toolchain compile-pass/fail suites passed. Thirteen wrapper-only positional collection methods are compile-locked absent; schedule movement remains consuming. Reviewers verified all 879 API-high decisions, 33 Rust-only definitions, 2,783 compiled public signature declarations, and the complete 3,433-row authority ledger. |
| `COR-002` | `cargo test --manifest-path rust-v3/Cargo.toml --all-features --test c_structural_differential`; `tests/model_properties.rs`; family model tests | All eight same-source C structural differentials passed: ID interning, parameter reordering, schedule navigation, structural iteration, semantic-union insertion, pointer-fast-path semantics, rational points, and space/relation surgery. Generated property and model suites also passed in the full matrix. |
| `COR-003` | `cow::tests::{repeated_unique_mutation_allocates_no_additional_outer_core_storage,clone_under_sharing_allocates_one_outer_core_and_preserves_the_clone,shared_nested_space_mutation_forks_only_the_changed_path,immutable_views_and_marker_conversions_allocate_no_outer_core_storage}`; relation memo/COW tests; semantic-union COW tests; `multi_aff_borrow_sidecar_is_lazy_semantic_and_cow_neutral` | Allocation/fork counters proved zero outer replacement on unique paths, one required fork after sharing, sibling isolation, nested changed-path-only forks, and cache/query neutrality. The sole ledger-authorized wrapper sidecar remained lazy and COW-neutral. |
| `COR-004` | all six `id::tests`; `same_source_plain_id_interning_matches_c`; `core_model::identifiers_intern_by_identity_and_user_tokens` | Live plain and token hits allocated neither names nor IDs, collision-free probe counts were linear, dead entries were replaced, last-drop cleanup was cycle-free, and the borrowed-table teardown case left one safe replaceable weak entry. C identity behavior matched. |
| `COR-005` | schedule unit tests, especially `deep_cursor_queries_read_the_retained_subtree_in_constant_work`, `consuming_navigation_reuses_unique_cursor_and_zipper_storage`, `persistent_surgery_preserves_shared_subtrees_and_exact_positions`, and `cursor_and_tree_ownership_have_no_parent_cycle`; `same_source_schedule_cursor_navigation_matches_c`; `schedule_navigation_consumes.rs` | All schedule tests passed. Non-timing counters showed depth-independent queries perform zero root resolutions/path steps, unique navigation reuses cursor/zipper storage, shared surgery preserves unaffected subtrees, all node kinds/refinements remain valid, and the C navigation trace matched. |
| `COR-006` | owned-iterator unit tests in `relation`, `expression`, and `polynomial`; `multi_aff_borrow_sidecar_is_lazy_semantic_and_cow_neutral`; `same_source_structural_iteration_matches_c`; source audit for `OnceCell<Vec<` | Iterator construction created no yielded wrappers; each `next` created exactly one and complete traversal created N. Parent drop did not invalidate yielded handles. The sole `OnceCell<Vec<_>>` is the stable-borrow `MultiAff::at` sidecar; repeated borrows are pointer-stable and cache construction is mutation-neutral. Ordered disjunct traversal matched C. |
| `COR-007` | semantic-union collision, linear-probe, insertion, alignment, same-key merge, empty-insertion, and iterator tests in `expression` and `polynomial`; `space::tests::tuple_keys_ignore_only_parameters_and_dimension_metadata`; `same_source_semantic_union_insertion_matches_c` | Every family-specific empty/merge/alignment policy passed. Forced collisions fell back to exact key equality; collision-free N-entry fixtures used linear total probes; unchanged-parameter insertions avoided all-entry realignment; cloned siblings remained unchanged; the C insertion trace matched. |
| `COR-008` | `val::tests::{owned_arithmetic_reuses_unique_outer_and_integer_payloads,borrowed_shared_and_aliased_arithmetic_forks_once}`; all five `cow::tests`; `unique_relation_column_surgery_does_not_clone_integer_payloads`; LocalSpace/storage unique-surgery tests | Unique scalar operations reused outer and bigint payloads; shared and aliased cases forked exactly once and preserved siblings. Unique nested dimension/coefficient transformations reused retained children and moved values without integer clones. All semantic/property suites passed. |
| `COR-009` | `space::tests::unnamed_high_arity_metadata_is_sparse_and_named_surgery_is_exact`; storage row-layout/unique-surgery tests; LocalSpace and relation coefficient-surgery tests; generated space/relation surgery properties; `same_source_space_and_relation_surgery_match_c` and `same_source_parameter_reordering_matches_c` | High-arity unnamed metadata stayed sparse while named access remained exact. Contiguous row/column moves preserved offsets, values, local-division dependencies, and nested tuple metadata with zero integer clones on unique paths. First/middle/last/empty/zero-length and reordered cases passed C differentials. |
| `COR-010` | `expression::tests::nan_bearing_clone_identity_never_makes_affine_families_reflexive`; polynomial analogue; `same_source_pointer_fast_path_semantics_match_c`; source audit of `Rc::ptr_eq`/`std::ptr::eq` sites | Shared NaN-bearing values remained non-reflexive. Positive semantic-core identity shortcuts agreed with C, while independently allocated equal/unequal values took full comparisons. ID allocation identity and Context identity remained their separately designed semantics. |
| `COR-011` | `cargo test --manifest-path rust-v3/Cargo.toml --all-targets --all-features`; focused C differential; current-toolchain brand/tuple UI suites; Rust 1.88 behavior suite; all test-only allocation/probe/path/metadata counters | The all-target/all-feature run passed 104 tests across eight suites; focused C differential passed 8/8; Rust 1.88 passed 93 behavior tests across five non-oracle suites. Compile-fail contracts passed on the current compiler. All proofs are deterministic counters, structural results, compile contracts, or exact oracle outputs rather than timings. |
| `COR-012` | mandatory matrix below; strict Clippy/rustdoc; ledger validators; production-source audits for unsafe/FFI/process/old-port/stub/TODO/warning-suppression patterns; `cargo tree --no-default-features --edges normal`; package metadata inspection | Every gate passed. Production source had no prohibited match. The crate has one library target, no build script, only `rug` as a direct normal dependency, and no `libisl` or prior-port dependency; the same-source C oracle exists only as a test target. |
| Full command matrix | `cargo fmt --check`; no-default all-target check; default, polynomial-only, stream-only, and all-target/all-feature tests; all-feature doctests; strict Clippy; warning-denied rustdoc; Rust 1.88 locked/offline check and behavior tests | Formatting and checks passed. Test totals were 94 default, 110 polynomial-only, 100 stream-only, 104 all-target/all-feature, and 6 doctests. Clippy and rustdoc emitted no warnings. Rust 1.88 check passed and its selected non-oracle behavior suites passed 93 tests. |
