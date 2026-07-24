# Rust v3 cost-model correction completion criteria

**Status:** Normative completion contract for the representation and ownership correction pass.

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

- [ ] **COR-001 — Authority and public-surface lock.** The final public API matches the governing branded design and ledgers. The reviewed surface diff contains only required corrections, including consuming schedule movement and owned structural iterators where specified. Context generativity, invariant brands, tuple parameters, stable-borrow promises, feature placement, and focused errors remain intact. No compatibility aliases, C naming layer, raw-storage view, accidental generic lattice, or public representation commitment is added.

- [ ] **COR-002 — Observational equivalence.** Every touched valid operation matches the same-source C implementation or the existing Rust contract where the public design intentionally differs from C. Empty and zero-arity witnesses, IDs, tuple nesting, parameter order, relation mode, local divisions, fold kind, NaN/infinity behavior, and schedule position remain exact. Dynamic contract failures occur before observable mutation; mixed contexts remain compile-time mixed-brand failures. No correction implicitly sorts, normalizes, coalesces, solves, deduplicates, formats/reparses, or changes a family-specific insertion policy.

- [ ] **COR-003 — COW and cache neutrality.** Every opaque handle remains O(1)-clone. A unique consuming mutation performs zero persistent-payload forks; first mutation after cloning performs only the required shallow container/path fork and leaves the sibling unchanged. Marker erasure/refinement preserves semantic core identity. Performing and dropping an observational query does not increase a later mutation's fork count or alter semantics, except for an explicitly designed semantic memo producer with tested invalidation.

### Runtime and cursors

- [ ] **COR-004 — ID interning.** A live `(name, optional IdUser token)` hit in one context returns the same allocation with zero allocator calls, no owned temporary name, and no table-wide stale-entry sweep. Collision-free construction/lookup performs total key-probe work linear in the number of operations. Last-ID teardown removes, or safely leaves one replaceable, exact weak entry without a `Drop` panic, strong cycle, stale identity reuse, or duplicate payload drop. Plain names, anonymous IDs, token reuse/distinction, cross-brand observation, hash/equality, and dead-entry replacement pass.

- [ ] **COR-005 — Schedule cursor.** A cursor retains its schedule, exact path/zipper, and resolved current subtree; subtree allocation identity alone is never position identity. `kind`, `view`, `child_count`, depth, and kind-valid inspection neither allocate nor resolve from the root and do not scale with depth. Cursor clone is O(1). Unique consuming navigation updates zipper state without rebuilding the tree; shared navigation forks at most the required cursor/path state. Tree surgery rebuilds only the affected ancestor path. All 11 kinds, implicit leaves, deep paths, siblings, and one subtree reused at distinct positions pass navigation, refinement, recovery, and `same_position` checks without cycles.

### Collections and unions

- [ ] **COR-006 — Structural iteration and stable borrows.** Set disjuncts, piecewise pieces, union members, fold members, and corresponding polynomial-feature collections yield owned O(1)-clone handles unless a ledger row explicitly promises `&Element`. Iterator construction and first yield perform no full-collection clone or wrapper materialization; incremental work is O(1) and complete traversal O(N). Equality and algorithms inspect semantic cores directly. No full `OnceCell<Vec<Wrapper>>` remains solely to implement an owned iterator. Ledger-promised stable borrows remain stable. If the typed `MultiAff::at` sidecar remains, it is the explicit exception: lazy, never eagerly seeded, unused by equality/algorithms, cleared before mutation, and proven COW-neutral.

- [ ] **COR-007 — Semantic unions.** Each relation, expression, grouped-expression, and polynomial union uses its exact C key and merge policy. Key equality/hash ignore and preserve exactly the documented fields, and forced hash collisions fall back to exact equality. Insertion follows empty omission, parameter compatibility/alignment only when needed, COW, lookup, then insert/merge. With unchanged parameters it does not clone or realign all existing entries. Parameter expansion may rekey existing members once. On collision-free fixtures, building N distinct entries performs O(N) total key probes and persistent allocations. Clone is O(1); first shared mutation shallow-clones only table/key/member handles. Equality is key-based and independent of union insertion/hash iteration order, while separately promised Set/Map disjunct order remains unchanged.

### Mutation and storage

- [ ] **COR-008 — Scalar and nested reuse.** Owned `Val` negation and binary arithmetic reuse a suitable unique outer payload whenever semantics permit. Borrowed, shared, and same-allocation operands remain correct. Large finite rationals, identities, zero, signs, infinities, NaN, division, and normalization match C. Evidence counts outer allocations plus bigint clones/reallocations because the Rust global allocator does not observe GMP internals. Corrected Space, LocalSpace, affine, relation, multi, and piecewise transformations do not clone a uniquely owned nested child immediately before mutation. Shape-preserving unique chains allocate no replacement outer core; shape-changing operations may grow native buffers but do not deep-copy unchanged children.

- [ ] **COR-009 — Sparse metadata and contiguous coefficients.** Unnamed high-arity spaces do not allocate metadata bytes proportional to arity; named IDs and names retain stable exact access. Insert/drop/move/alignment at first, middle, last, empty, and zero-length ranges updates sparse metadata and tuple nesting exactly and passes C differentials. Relation, division, `IntVec`, and `IntMat` coefficients use contiguous storage rather than one allocation per coefficient or row. Unique column surgery compacts or moves integer values without cloning bigint payloads and preserves row widths, known/unknown divisions, and dependency ordering.

- [ ] **COR-010 — Sound identity fast paths.** Reflexive structural predicates may return early only for positive semantic-core pointer identity. Different pointers always use the complete comparison. Pointer identity never becomes public equality/hash, union ordering, schedule-position identity, formatting, or test semantics. Non-reflexive NaN behavior receives no identity shortcut.

### Evidence and closure

- [ ] **COR-011 — Durable proof.** Permanent behavior-focused tests provide same-source C structural differentials, hash/equality and forced-collision properties, COW sibling isolation, strong failure, cache-history neutrality, compile-pass/fail API and brand checks, and weak/drop lifecycle checks. Test-only counters cover persistent outer allocations/forks, ID/union key probes, schedule root-resolution/path steps, iterator materialization, bigint clones where relevant, and allocated metadata bytes. Increasing-size fixtures prove the required constant or linear bounds without using wall-clock timing as the sole gate. Tests are deterministic, unignored, full-suite safe, and do not assert source text or private layout.

- [ ] **COR-012 — Repository closure.** The crate remains safe Rust and contains no production C/FFI or earlier-port dependency, reachable stub, fake fallback, in-scope TODO, warning suppression, or unrecorded criterion waiver. A final evidence table maps every `COR-*` item to exact tests, commands, and observed results. The pass remains open while any row lacks evidence.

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

Fill every row before completion.

| Criterion | Permanent tests / commands | Observed result |
|---|---|---|
| `COR-001` |  |  |
| `COR-002` |  |  |
| `COR-003` |  |  |
| `COR-004` |  |  |
| `COR-005` |  |  |
| `COR-006` |  |  |
| `COR-007` |  |  |
| `COR-008` |  |  |
| `COR-009` |  |  |
| `COR-010` |  |  |
| `COR-011` |  |  |
| `COR-012` |  |  |
| Full command matrix |  |  |
