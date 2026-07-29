# Phase 0–2 C-exactness audit

This directory is the durable behavioral proof for every Phase 0–2 row retained
as `exact-now`. The machine-readable disposition of all 770 supported rows is
[`../../rust-port-ledgers/phase012_exactness.tsv`](../../rust-port-ledgers/phase012_exactness.tsv).
The classifier is
[`../../rust-port-ledgers/build_phase012_exactness.py`](../../rust-port-ledgers/build_phase012_exactness.py);
the independent closure reviewer is
[`../../rust-port-ledgers/review_phase012_exactness.py`](../../rust-port-ledgers/review_phase012_exactness.py).

## Current disposition

- 587 rows are `exact-now` and have row-specific C/Rust differential proof.
- 183 rows are `rephased` to Phase 4 because their real C call path reaches
  normalization, equality, sampling, or tableau code. They are absent from the
  normal callable surface.
- `isl_basic_map_get_div` is excluded: C always rejects a genuinely map-shaped
  local space. The useful `isl_basic_set_get_div` operation remains supported.
- `isl_ctx_set_max_operations` is explicitly excluded. Equivalent cost control is
  the distinct Phase-4 lexical `WorkBudget`, introduced with solver-informed fuel
  and no numeric-parity claim.
- Phase 3 remains frozen only until the full closure matrix passes.

All Phase-2 types remain crate-private while closure is revoked. The
differential runs through ignored, `cfg(test)` crate-internal drivers; it adds
no Cargo feature or downstream-enableable public escape hatch.

## Why the prior Phase-2 closure was invalid

The previous gate established inventory coverage, compilation, and selected
happy-path behavior. It did not prove each mapped C row. In several places the
implementation substituted an idiomatic or mathematically plausible Rust
behavior for the exact observable C behavior.

The audit found and remediated these concrete divergence classes:

1. **Invented API behavior**

   - A lexical Rust checkpoint budget was previously presented as the replacement
     for C's persistent allocation/pivot operation limit. It counted different
     events and restored lexical state, so the direct C API is now excluded and
     the old budget methods and counters are removed.
   - `BasicMap::local_div` invented a successful wrapped-domain `Aff` result.
     C obtains a map-shaped `LocalSpace` and then rejects it because `isl_aff`
     cannot carry a map-shaped domain. The invented method was removed.
   - Finite `Set`/`Map` `Display` was treated as intrinsic Phase-2 formatting.
     The C printer calls `split_aff`, `isl_basic_map_finalize`, and, for multiple
     pieces, `isl_map_plain_unshifted_simple_hull`. Those rows are rephased and
     absent; only exact dump formatting remains retained.

2. **Narrowed or broadened operation domains**

   - Prefix parsers were made strict complete-input parsers even where C
     consumes one prefix and leaves trailing input.
   - Basic relation union aligned parameters implicitly, while the C operation
     requires equal spaces.
   - Basic relation constraint insertion required byte-identical local spaces.
     C reconciles compatible division environments through local-space
     intersection and finalization. The narrowed operation is not accepted as
     a Phase-2 substitute; the row is rephased.
   - `Set::is_params` conflated a zero-dimensional set with C's distinct
     parameter-domain space kind. The current `SetSpace` cannot represent that
     kind, so the row is rephased rather than approximated.

3. **Identity, hashing, and scalar edge cases**

   - Payload-bearing IDs were always fresh instead of interning by the stable
     `(context, name, user-pointer)` identity used by C.
   - ID hashing used Rust's handle hash, formatting omitted C's payload pointer
     suffix, and dump behavior was mapped to `Debug`.
   - `Val::ne` was implemented as `!eq`; C returns false for both equality and
     inequality when either operand is NaN.
   - Floating conversion accepted NaN/infinity instead of preserving
     `isl_val_get_d`'s rational-only domain.
   - Chunk conversion order, native per-chunk byte order, and several integer
     matrix/vector algorithms required direct C-algorithm corrections.

4. **State, cache, and finalization semantics**

   - A Rust “finalized” bit was treated as equivalent to C
     `ISL_BASIC_MAP_FINAL`, although C finalization first performs redundant-div
     work.
   - Allocation, equality insertion, inequality insertion, coefficient edits,
     and constraint deletion cleared or preserved the wrong proof/sample bits.
   - Empty `Set`/`Map` and conversion-from-basic constructors published the
     wrong normalized/disjoint state.
   - C printing persistently sorts a basic relation's inequalities. Rust
     formatting originally lacked this observable representation side effect.

5. **Local-division and structural predicates**

   - Local-division extraction checked only the selected division; C rejects
     extraction when any division is unknown.
   - `involves_dims` counted coefficients in unknown division definitions that
     C deliberately skips.
   - Set bound predicates recursively followed unknown or indirect division
     dependencies. C uses only direct coefficients in known definitions,
     equality coefficients, and inequality signs; its “all” predicates are
     vacuously true on an empty union.
   - Fixed-value queries solved broader equations. C recognizes only its
     conservative row pattern, including the exact coefficient and row-order
     scan.
   - `Set::plain_fixed_values` retained parameters even though C drops every
     parameter from the returned `MultiVal` space.
   - Plain empty/universe/equality/comparison and map single-valued predicates
     were corrected to use C's structural, ordered, and deliberately
     conservative rules rather than semantic inference.

6. **Construction and text**

   - Constructing a basic relation from a constraint failed to materialize the
     known integer-division inequalities in C row order.
   - Basic relation text differed in equality order, stable inequality sorting,
     strict integer inequalities, chained opposite inequalities, modulo
     equalities, rational prefixes, division declarations, and raw dump order.
   - Constraint division rendering used the wrong availability and recursive
     naming rules.
   - Several dump rows were incorrectly treated as `Debug`; exact stderr dump
     implementations now have direct C/Rust proof.

7. **Phase dependency mistakes**

   The call-graph extraction missed same-translation-unit edges and therefore
   classified later-kernel behavior as Phase 2. Direct C-body review added the
   missing paths. Rephasing is not permission to keep a placeholder: every such
   row must remain absent until its actual Phase-4 dependency is implemented.

## Proof protocol

Run:

```text
python3 rust-port-ledgers/build_phase012_exactness.py
python3 rust-port-ledgers/review_phase012_exactness.py --allow-incomplete
python3 rust-port-audits/phase012-regressions/run.py
cargo test --offline --manifest-path rust-v2/Cargo.toml --lib
```

`run.py` compiles `reference.c` and `raw_basic.c` against the separate C
reference build, compiles the Rust driver against `rust-v2`, and requires
byte-identical stdout and stderr. Raw C fixtures cover representation states
that the public C parser would normalize before a structural predicate can
observe them. Before the behavioral comparison, it also compiles downstream
negative probes proving that all ten Phase-2 root types, the checkpoint-budget
methods, and the LocalSpace relation methods are inaccessible, and that no
`audit-internals` Cargo feature exists.

The independent reviewer additionally requires every `exact-now` row's exact C
symbol to occur as a function call in the C differential and its mapped Rust
target to occur in the Rust driver. A passing shared runner without this
row-to-entry-point coverage is not accepted as proof.

For every graph-derived `rephased` row, the reviewer independently verifies
each recorded call-graph edge and requires the path to terminate in a Phase-4
kernel translation unit. The four same-translation-unit cases missed by the
extracted graph have symbol-specific required source-review evidence.

The reviewer without `--allow-incomplete` is the closure gate. It currently
fails only for the two deliberately pending API decisions; it must not be
weakened or bypassed.
