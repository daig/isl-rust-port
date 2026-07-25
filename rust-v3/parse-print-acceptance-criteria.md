# ISL Rust v3: parse, print, and text-interchange candidate criteria

**Status:** Partitioned and non-gating; the incomplete v3 text prototype was assessed and removed on 2026-07-23.

**Source contract:** completed data-model milestone (acceptance criteria removed); architecture history in [`archive/data-model-design.md`](archive/data-model-design.md).

**API architecture:**
[`../rust-port-api-design-context-brand-addendum.md`](../rust-port-api-design-context-brand-addendum.md)
amending [`../rust-port-api-design.md`](../rust-port-api-design.md).

## 1. Partition contract

This document owns the parsing, default-format printing, dynamic textual dispatch, textual differential testing, and corpus obligations removed from the data-model completion contract. It preserves those obligations for assessment without making them part of data-model completion.

- No unchecked item here blocks completion of the persistent data model.
- This inventory does not itself commit the project to shipping any listed surface.
- An explicit later decision must define which items, if any, become normative.
- Existing text code must still compile and satisfy ordinary repository quality gates while it remains in the crate, but its presence does not imply coverage or completion.
- The persistent model must remain usable and verifiable without parsing or formatting. A later parser must enter through the model's invariant-preserving construction paths rather than a privileged invalid-state back door.

## 2. Candidate milestone boundary

The partitioned candidate surface consists of:

- generative, context-rooted whole-value parsing;
- `parse_prefix` and strict trailing-input behavior;
- default ISL-compatible `Display` emission;
- diagnostic `Debug` behavior where it was previously coupled to text acceptance;
- the optional `stream::Value` sum type and string-prefix dispatch;
- textual C-oracle differential checks and original-input corpus closure.

The previous boundary still excluded the full printer and stream subsystems:

- [ ] **TXT-SCOPE-X01 — No full printer subsystem.** Multi-format streaming `Printer<W>`, file/pipe orchestration, YAML-style selection beyond a specifically required object format, and callback printing are not implied by default-format emission.
- [ ] **TXT-SCOPE-X02 — No full stream subsystem.** Token streams, file streams, and C `isl_obj`-style vtables are not implied by optional dynamic string dispatch.
- [ ] **TXT-SCOPE-X03 — No product C dependency.** C compilation, linking, or invocation remains test-oracle-only; production parsing and printing cannot delegate to C.
- [ ] **TXT-SCOPE-X04 — No semantic algebra through text.** Formatting and reparsing cannot implement numeric conversion, equality, alignment, dimension surgery, union insertion, or any other semantic operation.

## 3. Parse errors and scalar behavior

- [ ] **ERR-001 — Focused parse errors.** Parsing returns `Result<_, ParseError>` with useful position/context information and never uses a context-global last-error slot.
- [ ] **TXT-MOD-VAL-004 — Exact rational parsing.** Exact rational parsing matches direct exact-rational construction and C value semantics; primitive numeric conversion does not route through text.

## 4. Cross-family semantic preservation

These requirements were previously embedded in family-specific data-model criteria. The data model owns the underlying states; this candidate text surface would own their textual preservation.

- [ ] **TXT-MOD-LOC-002 — Unknown divisions.** Parse/format preserves unknown local divisions distinctly from known divisions.
- [ ] **TXT-MOD-LOC-011 — Void points.** Parse/format preserves a void point's context and complete space rather than converting it to absence.
- [ ] **TXT-MOD-REL-004 — Relation mode.** Parse/format preserves integer versus rational basic-relation mode.
- [ ] **TXT-MOD-EXP-014 — Fold kind.** Formatting and textual differential comparison preserve min/max qpolynomial fold kind.
- [ ] **TXT-MOD-EXP-017 — Polynomial text feature.** When polynomial text support is selected, every retained polynomial parser/formatter passes its text-specific criteria with the polynomial feature enabled.
- [ ] **TXT-MOD-AST-014 — AST text behavior.** Any selected AST expression/node textual surface preserves every supported variant, annotation, degenerate loop, operator, and escaped identifier. Whether an AST parser belongs in the eventual surface requires separate confirmation because original `include/isl/ast.h` exposes no textual reader.
- [ ] **TXT-MOD-KIND-001 — Kind text matrix.** Every retained schedule or AST textual encoding covers each kind it claims to support; kind construction and refinement remain data-model obligations.

## 5. Parsing, formatting, and semantic interchange

- [ ] **TXT-001 — Applicable parser coverage.** Every selected type for which original isl exposes a textual reader has a Rust parser, including selected feature-gated types when enabled.
- [ ] **TXT-002 — Prefix semantics.** `parse_prefix` consumes one value and reports the unconsumed suffix exactly as the designed replacement for C's one-object reader; a strict whole-string convenience, if provided, rejects non-whitespace trailing input.
- [ ] **TXT-003 — Context-explicit parse.** Parsing always receives or uses an explicit `Context`, and all IDs and children created by the parse belong to it.
- [ ] **TXT-004 — Default semantic display.** Every selected displayable type emits valid default ISL syntax through `Display`, except AST expressions/nodes where the architecture selects C/default AST syntax.
- [ ] **TXT-005 — Debug distinction.** `Debug` is useful diagnostic output and does not expose raw addresses as semantic identity or claim to be a stable interchange format.
- [ ] **TXT-006 — Scalar edge cases.** Parsing/formatting covers arbitrary-size integers, normalized rationals, negative values, zero, positive and negative infinity, and NaN.
- [ ] **TXT-007 — Space metadata.** Round trips preserve parameter order and IDs, tuple names and IDs, ordinary dimension names, zero-dimensional kind, and nested wrapping.
- [ ] **TXT-008 — Local divisions.** Round trips preserve known and unknown divisions, dependencies, denominators, and coefficient ordering.
- [ ] **TXT-009 — Empty witnesses.** Empty relations, unions, piecewise values, zero-result multis, and explicit-domain zero-result multis round-trip without losing context, space, or domain witnesses.
- [ ] **TXT-010 — Family state.** Rational relation mode, piece/fold kind, AST node/operator kind, schedule-tree kind, annotations, and other selected semantic tags survive round trips.
- [ ] **TXT-011 — Escaping.** Names, quoted identifiers, whitespace, comments, and escapes accepted by the selected original isl grammar are parsed and re-emitted without semantic corruption.
- [ ] **TXT-012 — No false canonicality.** Rust output need not be byte-identical where isl leaves order or spelling noncanonical; it must be accepted by C and represent the same value.
- [ ] **TXT-013 — Union comparison.** Hash-backed union output is compared as semantic member sets, never as raw iteration-order text.
- [ ] **TXT-014 — Cross-context transfer.** Formatting in one context and parsing in another reconstructs equal anonymous/numeric structure while creating target-context IDs as required.
- [ ] **TXT-015 — Dynamic value dispatch.** When the stream feature is selected, `Value` dispatch preserves the concrete parsed variant without C vtables or untyped pointers.
- [ ] **TXT-016 — Corpus closure.** Every original repository input whose top-level syntax belongs entirely to selected parsed families is classified and exercised; skipped files have a documented scope exclusion rather than an ad hoc ignore.

## 6. Text-specific verification

- [ ] **TXT-VER-001 — Same-source C oracle.** Textual differential tests use the original C implementation from this checkout, not a system library of unknown version.
- [ ] **TXT-VER-002 — Oracle-only C.** Tests may pass strings or fixtures to C, but Rust production objects contain no C pointer and production correctness does not depend on the oracle being installed.
- [ ] **VER-003 — Parse differential.** For each selected family, C and Rust parse the same input; Rust output reparsed by C is semantically or structurally equal according to the appropriate C predicate or inspected fields.
- [ ] **TXT-VER-004 — Construct/display differential.** Native Rust construction of edge-case values emits text accepted as the same semantic object by C.
- [ ] **TXT-VER-005 — No eager parse normalization.** Parsing does not trigger excluded normalization, coalescing, sampling, hull, or solver work unless the accepted grammar's constructor contract strictly requires it.
- [ ] **TXT-VER-006 — Determinism without order promises.** Tests do not depend on hash iteration order, pointer values, wall-clock timing, network access, or mutable external state.
- [ ] **TXT-VER-007 — No ignored evidence.** Activated text requirements are not ignored, conditionally skipped on the supported workstation, or reduced to source-text assertions.
- [ ] **TXT-VER-008 — Feature matrix.** Every activated text feature builds and passes its text tests alone and in the all-features configuration.

## 7. Partitioned acceptance fixtures

- [ ] **FIX-019 — Malformed text.** Malformed text for every selected parser category has stable focused error classification.
- [ ] **FIX-020 — Original corpus.** Selected original-corpus parse/display/reparse cases pass, with union results compared independently of iteration order.

The semantic inputs exercised by these fixtures—large values, IDs, nested spaces, divisions, rational mode, empty witnesses, concrete expression families, schedules, AST values, and subsystem state—remain covered independently by native construction and inspection in the data-model contract.

## 8. Removed prototype inventory and disposition (2026-07-23)

The existing implementation was measured and reviewed before removal. These numbers describe the deleted prototype, not the current crate.

### 8.1 Removed surface

- `src/text.rs` was 3,436 of 13,294 lines across `src/*.rs` (25.8%, including feature-specific modules), with smaller hooks in `val.rs`, `id.rs`, `context.rs`, and `lib.rs`.
- Seventeen concrete families implemented strict whole-input `Parse`. Sixteen corresponded by family name to the 25 frozen supported reader families in `rust-port-ledgers/api.tsv`; `UnionMultiPwAff` was an extra parser outside that frozen reader set. Only `Val` implemented one of the five frozen prefix-reader contracts.
- Eighteen families implemented `Display`, 17 of the 33 frozen supported display families by family name. Seventeen families implemented `Printable`, 16 from the frozen display set.
- The native grammar covered arbitrary-size scalar integers and rationals, infinities and NaN, flat relation tuples, Boolean affine constraints, floor/ceil/modulus, known and unknown local divisions, set/map unions, and several scalar/multi/piecewise/union affine forms.
- The writer-backed `Printer<W>` scaffolding broadly matched the eventual architecture, but only ISL format emitted output. Alternate formats, YAML behavior, dynamic dispatch, and AST callbacks were absent.
- Nine all-feature unit tests passed: seven representative structural/plain-equality round trips, one multi-union arity check, and one writer/unsupported-format error check.

### 8.2 Removal rationale

The prototype was too incomplete to expose as a compatibility surface and too large to leave as an attractive distraction during the model-first milestone. Known gaps included four missing prefix contracts; nine missing reader families; 16 missing display families; rational relation mode; nested spaces; anonymous and empty-space metadata preservation; UTF-8 quoted identifiers; payload-aware ID display; empty-slice printing; schedules, fixed-box YAML, polynomial, AST, flow, and alternate-format output; and all same-source C differential, corpus, malformed-input, and feature-matrix evidence. The existing tests did not establish grammar compatibility.

### 8.3 Applied disposition

The selected disposition was **remove the prototype**. The crate now contains no `text` module, `Parse`/`Printable`/`Printer` surface, `ParseError`, context parse hook, value prefix parser, or semantic `Display` implementation. `Val` retains a model-native structured `Debug` implementation with no formatting allocation.

The model-only crate passes:

- `cargo test --no-default-features`
- `cargo test --no-default-features --features polynomial`
- `cargo test --no-default-features --features stream`
- `cargo test --all-features`

A future text milestone starts from this contract, `rust-port-api-design.md`, the original isl source, and repository history rather than retained production parser/printer code.

## 9. Open compatibility decisions before activation

These decisions are deliberately not resolved by partitioning:

1. **`FixedBox` invalid state.** The frozen API includes `FixedBox::parse` and `FixedBox::is_valid`, while the data-model architecture currently makes computational failure `Option<FixedBox>` and admits only valid boxes. Invalid NaN-offset text therefore needs an explicit policy before `FixedBox` parsing can be accepted.
2. **AST parsing.** The previous completion contract required AST parsing even though original `include/isl/ast.h` exposes no AST reader. Formatting and parsing must be assessed separately.
3. **Full parser breadth.** Relation syntax, affine syntax, schedules, fixed-box YAML, polynomial syntax, and dynamic dispatch have materially different grammar and algorithm dependencies and need not share one keep/remove decision.
4. **Printer breadth.** Default `Display`, writer-backed `Printer<W>`, alternate formats, and callback-aware AST printing are distinct surfaces and need not be activated together.

## 10. Candidate completion statement

If a later decision activates the entire partition unchanged, its completion claim would be:

> The selected v3 textual surface parses applicable original isl forms with explicit contexts, emits semantically equivalent default syntax, preserves every represented state across round trips, passes same-source C differential and corpus checks, exposes focused parse errors, and contains no production C dependency or text-based semantic implementation shortcut.

Until activation, no weaker or stronger text claim is implied by completion of the data-model milestone.
