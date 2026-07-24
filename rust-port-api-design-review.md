# Rust Port API Design Review Against the isl User Manual

**Date:** 2026-07-23
**Scope:** Review of `rust-port-api-design.md` against `docs/user.md` only.

## Verdict

**Do not freeze the v1 API yet.** The proposal gets the core Rust architecture right—ownership, COW handles, concrete object families, context-bearing values, dimension-specific enums, typed node views, builders, and explicit printers. The manual exposes several user-visible semantics that the source-derived design underweights or contradicts.

The main problem is not naming or ownership. It is **classifying runtime conditions as panics when isl treats them as recoverable data-dependent errors**. Exact-number interchange, AST formatting, low-level flow customization, tuple proofs, containers, and context movement also need revision.

## Must change before the surface freeze

### 1. Reopen the contract-panic policy

The proposal classifies wrong spaces, failed parameter alignment, and other applicability failures as panics (`rust-port-api-design.md:559-589`). The manual uses incompatible spaces in `isl_map_intersect` as its canonical example of a **runtime error**, then states that the context remains usable afterward (`docs/user.md:694-715`).

That distinction matters because:

- `Dyn` is the default API.
- Parsed spaces are runtime data.
- Tuple parameters intentionally omit context and parameter identity.
- Even `Exact<S>` cannot prove compatible parameter lists.
- High-level builders combine independently constructed schedules, domains, and accesses.

[INFERENCE] A server, compiler service, or interactive tool processing valid-but-incompatible input would panic in ordinary use.

**Recommended classification:**

| Condition | Rust result |
|---|---|
| Different `Context` objects | Panic; programmer mixed object universes |
| Invalid index/range or wrong typed-node operation | Panic |
| Incompatible tuple spaces | `Result<_, CompatibilityError>` |
| Parameters cannot be aligned, including unnamed parameters | `Result<_, CompatibilityError>` |
| Valid but unsupported computation | Focused `Result` |
| Empty/unbounded/inexact mathematical answer | `Option`, special `Val`, or explicit exactness field |
| Internal invariant failure | Panic |

Representative signatures should therefore be closer to:

```rust
pub fn intersect(self, other: Self) -> Result<Self, CompatibilityError>;
pub fn is_subset(&self, other: &Self) -> Result<bool, CompatibilityError>;
pub fn from_sets(
    params: ParameterSpace,
    sets: impl IntoIterator<Item = Set>,
) -> Result<UnionSet, CompatibilityError>;
```

This is not a need for both `union` and `try_union`; make the named method checked.

Set/map/affine binary operators should consequently be omitted from the general `Dyn` surface in v1. `BitAnd`, `BitOr`, and `Sub` cannot expose recoverable compatibility failure naturally. They could later exist on a branded, prevalidated compatible-space type. `Val` arithmetic operators remain reasonable because values have one mathematical domain and represent division failure as NaN.

The same audit must cover illustrative signatures currently returning plain values:

- `UnionAccessInfo::compute_flow`
- AST generation from a schedule or schedule map
- schedule-constraint setters
- conditional union-to-base conversions
- scans and advanced optimization operations

Removing the context error slot (§2.19) is sound **only after every recoverable case has a structured replacement**.

### 2. Add backend-neutral arbitrary-precision interchange

The private Rug/GMP implementation is a good v1 backend decision. The public scalar API is not yet sufficient.

The manual makes arbitrary precision observable through chunk-based integer construction and extraction (`docs/user.md:494-543`). The proposal only specifies primitive construction and narrowing accessors such as `from_i64`, `num_i64`, and `den_i64` (`rust-port-api-design.md:798-834`). Parsing and printing are not an adequate numeric interchange API.

Add backend-neutral operations for:

- signed integer construction from bytes/chunks;
- arbitrary numerator and denominator extraction;
- rational construction;
- optional conversions to ecosystem big integers behind integration features;
- explicit NaN and both infinities.

Do not expose `rug::Integer`. A sign-plus-magnitude byte API is sufficient to keep the backend private.

`num_i64() -> Option<i64>` also conflates at least overflow and “not rational.” Prefer a focused conversion error when the distinction matters.

#### `Val: PartialEq` needs an explicit semantic decision

The proposal says `PartialEq` should be f64-like (`rust-port-api-design.md:806-823`). The manual says NaN is neither equal **nor different** from any value, including itself (`docs/user.md:594`). Rust/f64 semantics produce:

```text
NaN == NaN  => false
NaN != NaN  => true
```

That does not preserve isl’s `eq`/`ne` pair.

Two defensible choices:

1. Keep `PartialEq` with ordinary Rust/f64 semantics and additionally expose named isl comparisons such as `is_equal` and `is_not_equal`.
2. Omit `PartialEq` and expose only named comparisons.

Recommendation: use the first choice for Rust ergonomics, but make the semantic deviation explicit. Do not describe it simply as preserving isl’s NaN semantics.

The proposal is correct that empty optimization results, infinities, NaN expressions, and inexact closures are values rather than errors. Preserve that.

### 3. Fix the tuple-specification proof model

`Dyn`, `Pair`, stable arity, explicit erasure, and checked refinement are useful. `Exact<S>` currently overclaims what it proves.

The proposed trait is an arbitrary predicate:

```rust
fn matches(space: &Space, tuple: SpaceTuple) -> bool;
```

The example checks only a tuple name and arity (`rust-port-api-design.md:1322-1344`). Yet the proposal also allows multiple distinct IDs with the same name through `Id::with_user` (`rust-port-api-design.md:1087-1114`). Two distinct tuple IDs can therefore both satisfy the same `Exact<S>` predicate while still being incompatible. That contradicts the claim that equal `Exact<S>` parameters imply equal runtime identity.

Choose one:

- Rename it to `Schema<S>` and state that it is a classification, not proof of exact identity.
- Require `TupleSchema` to define a canonical context-local identity and exact nested shape.
- Introduce a checked runtime `TupleToken<S>`/`SetSpace<S>` minted from one concrete identity and require typed values to share that token.

The second or third option is needed if `Exact` is to retain its name.

The weakening rule also needs to become operation-specific. The current rule preserves `Role<R>` through general `move_dims` (`rust-port-api-design.md:1455-1467`). Moving an array dimension into a statement domain can make neither endpoint semantically a pure `Statement` nor `Array`. General cross-endpoint surgery should weaken affected roles to `Dyn`; preserving `Role` is appropriate only for operations explicitly known to preserve application meaning.

Keep the typed layer, but treat it as an additional correctness check—not as justification for infallible runtime algebra.

### 4. Restore the documented low-level flow API

The proposal explicitly drops `isl_access_info`, `isl_flow`, and `isl_restriction` as superseded (`rust-port-api-design.md:1284-1286`). The current manual documents behavior not represented by `UnionAccessInfo`:

- source/sink user tokens;
- a callback defining relative source order (`docs/user.md:10038-10072`);
- dependence results associated with individual source tokens;
- `isl_access_restrict`, which modifies the last-source computation and is specifically motivated by fuzzy dataflow analysis (`docs/user.md:10076-10107`).

The proposal itself recognizes the stored restriction hook in Part I (`rust-port-api-design.md:241-243`) but provides no replacement.

Port this functionality under `low_level::flow`, preferably as a one-shot Rust computation with borrowed closures rather than callback-bearing core handles. For example, store typed source records and pass ordering/restriction sidecars to `compute_flow`. Dropping the C wrapper names is acceptable; dropping the capability is not consistent with “nothing else” being omitted.

### 5. Correct AST formatting and printer callbacks

#### `Display for AstExpr = C` contradicts an intentional manual change

The proposal says `Display for AstExpr` is C expression syntax (`rust-port-api-design.md:1135-1136`). The manual explicitly records that `isl_ast_expr_to_str` no longer prints C by default and directs callers to `isl_ast_expr_to_C_str` instead (`docs/user.md:197`, `docs/user.md:10817-10827`).

Use:

- `Display` matching the type’s normal `to_str` representation;
- `to_c_string` or `write_to(..., Format::C)` for C;
- analogous explicit C output for `AstNode`.

More generally, “Display = ISL format for all types” is too broad. The manual specifies:

- `FixedBox`, schedules, access info, and flows: flow format;
- `ScheduleNode`: block format;
- AST: default format distinct from explicit C.

Define a per-family default-format table rather than one universal rule (`docs/user.md:5854`, `9338`, `9913`, `9990`, `10029`).

#### `Option<String>` is too weak for AST print hooks

The manual’s print callbacks receive and return the active printer, including its formatting and macro state (`docs/user.md:10884-10902`). They may invoke normal nested-node printing from inside a customization.

The proposed hooks return `Option<String>` (`rust-port-api-design.md:1034-1053`). This:

- allocates for every customized node;
- cannot naturally share indentation, prefixes, suffixes, macro-once state, or writer errors;
- cannot faithfully reproduce the documented recursive default-print behavior.

Use a borrowed printer façade:

```rust
enum PrintAction {
    Handled,
    UseDefault,
}

FnMut(
    &mut AstPrinter<'_>,
    ForNodeRef<'_>,
    &AstPrintOptions,
) -> Result<PrintAction, E>
```

The sidecar/lifetime architecture itself is good. Only the callback contract needs changing.

AST construction should also return an AST-build error in addition to callback errors when a valid input cannot be generated.

### 6. Separate structural iteration from fallible scanning

The structural iterators are well designed:

- owned O(1)-clone handles;
- exact sizes where a stored count exists;
- unspecified union order;
- `ControlFlow` for tree descent.

Retain them.

Point enumeration needs refinement. The manual limits it to bounded sets and permits callback failure (`docs/user.md:2401-2415`). The proposal requires a `CancelScope` (`rust-port-api-design.md:875-905`), but that scope is only constructible in unwind-enabled builds. [INFERENCE] Point enumeration consequently becomes unavailable in `panic = "abort"` builds.

Provide a baseline API independent of quota support:

```rust
pub fn try_for_each_point<E>(
    &self,
    f: impl FnMut(Point) -> Result<ControlFlow<()>, E>,
) -> Result<(), PointScanError<E>>;
```

An optional lazy iterator may additionally accept a cancellation scope. Unbounded input should be a structured scan error rather than a contract panic.

Other manual-derived traversal contracts must remain visible:

- `sample_point` on an empty set should become `Option<Point>` rather than exposing a “void” point (`docs/user.md:2428-2431`).
- `basic_sets()` and `basic_maps()` must document that returned disjuncts may overlap (`docs/user.md:2187-2189`).
- SCC traversal should not force allocation of all SCCs into `Vec<Vec<T>>`; retain a fallible per-SCC visitor and offer collection as convenience.
- `find_dim_*` should be audited as `Option<usize>` or `Result<Option<usize>, _>`, not mechanically mapped to `usize`.
- Conditional single-space conversions need checked conversion APIs, while `extract_map(space)` should continue returning an empty map when that exact space is absent. These are distinct semantics.

### 7. Narrow the standard-container replacement rule

`Vec<T>` is a reasonable replacement for ordinary list plumbing, provided every operation needing an empty-input context or shape accepts an explicit witness. The proposal correctly recognizes this (`rust-port-api-design.md:686-703`), matching the manual’s empty affine-list and explicit-domain rules (`docs/user.md:203`, `2056`, `2705`, `2735`).

The blanket hmap replacement is incomplete. The manual’s associative arrays include `(isl_map, isl_basic_set)`, not only ID-keyed maps (`docs/user.md:8772-8775`).

[INFERENCE] `HashMap<Map, BasicSet>` is unavailable under the proposal because `Map` deliberately implements neither `Eq` nor `Hash`. Standard `HashMap` also does not automatically replace the documented isl equality and printing operations.

Use one of:

- a retained opaque `MapToBasicSet`;
- an explicit `PlainKey<Map>` with consistent plain equality and hashing;
- a specialized crate-owned map.

ID-keyed maps can remain ordinary `HashMap<Id, T>`, but add explicit helpers where the old type’s printing or obvious-equality operation remains part of the promised functionality.

There is a related empty-context hole in `Printable for [T]`: `write_to` cannot derive a context from an empty slice. Permit slices only through an existing `Printer`, accept an explicit context, or retain a small context-bearing adapter for those operations.

### 8. Correct the concurrency claim

The proposal says textual serialization is the only transport C offers (`rust-port-api-design.md:1533-1543`). The manual says the opposite: an individual object cannot safely move between threads **unless the whole `isl_ctx` is moved** (`docs/user.md:354`).

Keeping all v1 object types `!Send + !Sync` is a safe and defensible Rust restriction. Describe it accurately:

- independent contexts may run on separate threads;
- v1 deliberately forbids C’s whole-context transfer because clonable `Rc` handles cannot prove universe-wide uniqueness;
- textual reconstruction is available only for parseable mathematical state.

[INFERENCE] Textual transfer is not equivalent to context transfer: it loses `Id` user payload identity, printer state, and objects without a parser such as generated AST graphs.

The unwind-only quota/cancellation scope is acceptable as an explicitly optional facility—the manual itself labels operation limits experimental (`docs/user.md:363-365`). It must not be a prerequisite for otherwise ordinary APIs such as point enumeration.

### 9. Strengthen validation beyond semantic set comparison

The compatibility plan is strong but its final comparison rule is too broad (`rust-port-api-design.md:2046-2055`).

Use three distinct test modes:

1. **Parser compatibility:** consume documented ISL and auto-detected PolyLib inputs.
2. **Semantic differential tests:** compare sets/maps/functions by semantic equality after parsing outputs.
3. **Printer/tool compatibility:** exact golden output for each documented format.

Do not normalize “anything printing unions” as a set. Union clause order may be irrelevant, but schedule sequence order, AST statement order, YAML structure, and C code order are observable semantics.

Required edge corpus:

- incompatible spaces and unalignable parameters leave the context usable;
- same tuple spelling with distinct payload IDs;
- arbitrary integers and rationals beyond 64 bits;
- NaN `eq` versus `ne`, infinities, empty optimization;
- empty and unbounded point operations;
- overlapping basic disjuncts;
- zero-dimensional explicit domains;
- empty collection construction and printing;
- AST default versus C format;
- nested/default AST printing from a custom hook;
- low-level flow ordering and restriction callbacks;
- cross-context textual round-trips with documented identity loss.

## Section-by-section disposition

| Proposal section | Disposition |
|---|---|
| §2.0 principles | Keep ownership, vocabulary, performance, and concrete-type goals. Reopen the error and “surface closed” claims. |
| §2.1 crate layout | Good. `polynomial` may be feature-gated, but should be default-on or clearly described as a reduced build because the manual treats it as public functionality. |
| §2.2 handles | Keep. Consuming transforms, borrowed queries, O(1) `Clone`, `Drop`, `#[must_use]`, and no null state are the strongest part of the design. |
| §2.3 `Context` | Keep cheap cloned ownership and mixed-context panic. Correct the thread-transfer explanation. |
| §2.4 errors | Reopen. Space and alignment failures are recoverable runtime conditions. Keep focused errors rather than one catch-all enum. |
| §2.5 type lattice | Keep concrete macro-generated types and explicit structural conversions. Revise associative-container replacement. |
| §2.6 spaces/dimensions | Keep owner-specific selectors, `RangeBounds`, tuple-specific methods, and parameter alignment. Alignment failure must return `Result`. `Space` equality’s cross-context behavior is a Rust extension, not “exactly” the C operation because the manual requires same-context arguments. |
| §2.7 scalars | Keep private Rug/GMP baseline and `IntoVal`; add arbitrary-precision interchange and resolve NaN comparison semantics. |
| §2.8 operators | Keep `Val` arithmetic and unambiguous unary operations. Defer binary set/map/affine operators until compatibility can be proven. |
| §2.9 iteration | Keep structural iterators and tree traversal controls. Revise point scans and eager SCC collection; document overlap. |
| §2.10 callbacks | Keep lifetime-bearing sidecars. Replace AST `Option<String>` printing with active-printer callbacks. |
| §2.11 IDs | Keep typed owned payloads and identity-based `Eq`/`Hash`. Document that serialization does not carry payload identity; use exact IDs in `Exact` matching. |
| §2.12 parsing/printing | Keep context-bound runtime parsing and explicit `Printer`. Fix type-specific `Display` formats and empty-container context handling. |
| §2.13 dynamic kinds | Keep borrowed views and non-lossy owned downcasts. This matches schedule/AST usage well. |
| §2.14 subsystems | Keep consuming builders and schedule/AST refinements. Make flow/AST computations fallible and restore low-level flow customization. |
| §2.15 tuple specs | Keep `Dyn`, `Pair`, fixed arity, and explicit transitions. Redesign `Exact` and operation-specific role weakening. |
| §2.16 concurrency | Keep `!Send + !Sync` for v1; rewrite the rationale as a deliberate restriction beyond C. |
| §2.17 performance | Keep COW/no-normalization guarantees. Streaming print callbacks and non-eager SCC traversal are required to honor them. |
| §2.18 naming | Mostly keep. Add explicit policies for C aliases, `find_* -> Option`, and type-specific `to_str` mappings. |
| §2.19 omissions | Deprecated APIs and `isl_arg` may stay omitted. Low-level flow and blanket hmap removal should not. Error slots may disappear only after fallibility is complete. |
| §2.20 resolved decisions | Not resolved. Reopen decisions 1, 4, 5, and the public part of 6. Keep runtime parsing and the sidecar architecture; qualify unwind-only cancellation. |

## Bottom line

The proposal should retain its ownership and object-model architecture. Before implementation, revise:

1. fallibility;
2. exact scalar interchange;
3. `Exact` tuple invariants and role weakening;
4. low-level flow support;
5. AST formats and streaming callbacks;
6. point scanning;
7. non-inert container replacements;
8. concurrency wording;
9. differential-validation rules.

The declaration that “no architecture or v1 implementation question remains open” (`rust-port-api-design.md:1641`) is premature. The manual identifies observable contracts that the current freeze either changes unintentionally or omits.
