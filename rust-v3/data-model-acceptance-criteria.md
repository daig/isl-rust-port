# ISL Rust v3: data-model port acceptance and completion criteria

**Status:** Normative acceptance contract for the representation-first v3 data-model implementation.

**Companion architecture:** [`data-model-design.md`](data-model-design.md)

**Normative context-brand amendment:**
[`data-model-design-context-brand-addendum.md`](data-model-design-context-brand-addendum.md), with
executable completion requirements in
[`data-model-context-brand-migration-completion-criteria.md`](data-model-context-brand-migration-completion-criteria.md).
Those documents replace this contract's unbranded `Context`, runtime mixed-context, constructor,
identity-token, and lifecycle criteria. Unrelated representation and behavioral criteria here
remain in force.

**Purpose:** This document, together with the companion architecture and amendment above, is the
anchor for the implementation `/goal`. It defines what “port the data model” means, what evidence
proves completion, and what work is explicitly outside the milestone. It is not an implementation
sequence or permission to broaden the task into the full isl algorithm port. Parsing, printing,
dynamic text dispatch, and textual corpus validation are partitioned into
[`parse-print-acceptance-criteria.md`](parse-print-acceptance-criteria.md) and do not gate this
milestone.

## 1. Normative language and completion rule

The terms **MUST**, **MUST NOT**, **SHOULD**, and **MAY** have their RFC 2119 meanings.

Every unchecked criterion in this document is mandatory unless it is explicitly feature-conditional. The data-model port is complete only when:

1. every in-scope type family has a real, invariant-preserving native Rust representation;
2. every mandatory behavioral and structural criterion has executable evidence;
3. all required build, differential, property, compile-pass, and compile-fail checks pass together;
4. there are no stubs, placeholders, fake fallbacks, ignored failures, or deferred mandatory criteria;
5. none of the explicitly excluded algorithms or subsystems has been implemented merely to enlarge the result.

A type declaration without valid construction, inspection, ownership behavior, and invariant tests is not a completed data model. A narrowed test selection is not completion. “Scaffold,” “foundation,” “MVP,” or “follow-up” does not weaken this contract.

## 2. Authorities and conflict handling

- [ ] **AUTH-001 — Architecture authority.** Public ownership, typing, error, and representation decisions conform to `data-model-design.md`. This document governs the milestone boundary; the architecture's parse/print sequencing and validation recommendations do not enlarge it.
- [ ] **AUTH-002 — Rust API authority.** Where the companion document delegates a public semantic decision, `../rust-port-api-design.md` supplies it.
- [ ] **AUTH-003 — Semantic oracle.** The original C source, private headers, public headers, `doc/user.pod`, and original tests in this checkout define isl representation semantics and edge cases.
- [ ] **AUTH-004 — Scope isolation.** Existing Rust ports, progress files, ledgers, generated reviews, and unrelated repository documents are neither implementation dependencies nor semantic authorities for this milestone.
- [ ] **AUTH-005 — No silent conflict resolution.** If these authorities expose a genuine contradiction, implementation stops at that point until this contract or the architecture is explicitly amended. Code convenience does not resolve it.
- [ ] **AUTH-006 — Private-layout freedom.** Illustrative private structs in the architecture are not ABI requirements. A different private layout is acceptable only if every semantic, ownership, cost, and verification criterion remains true.
- [ ] **AUTH-007 — No C ABI or text goal.** Binary compatibility with C structs is not required. Semantic compatibility is required where specified; textual compatibility is owned by the separate non-gating parse/print inventory.

## 3. Exact milestone boundary

### 3.1 In-scope persistent model

The following families are in scope. The exact module organization follows the architecture; all core mathematical handles are re-exported from the crate root as designed.

| Area | Mandatory model |
|---|---|
| Context support | `Context`, scoped operation-accounting state, `CancelToken`, `CancelScope`, cancellation result types, focused errors needed by this milestone |
| Scalars and identity | private `Int`, `Val`, `IntoVal`, `Id`, `IdArg`, `IntoIdArg`, typed user payload storage |
| Tuple typing | `Dyn`, `Role`, `Fixed`, `Exact`, `Pair`, `Anonymous`, sealed `TupleSpec`, `TupleSchema` |
| Spaces | `Space`, `SetSpace`, `MapSpace`, `SetDim`, `MapDim`, `SpaceDim`, `SpaceTuple`, `AffCoeffDim`, `LocalSpace`, private parameter `Reordering` |
| Low-level storage | opaque `IntVec` and `IntMat`, private dense rows/blocks, `Constraint`, broad low-level selectors needed by the original advanced model |
| Relations | `BasicSet`, `Set`, `BasicMap`, `Map`, `UnionSet`, `UnionMap` |
| Points and derived set data | `Point`, `FixedBox`, `StrideInfo`, `Vertices`, `Vertex`, `Cell` |
| Affine lattice | `Aff`, `PwAff`, `MultiAff`, `PwMultiAff`, `MultiPwAff`, `UnionPwAff`, `UnionPwMultiAff`, `MultiUnionPwAff`, `MultiVal`, `MultiId` |
| Polynomial feature | `QPolynomial`, `Term`, `PwQPolynomial`, `QPolynomialFold`, `PwQPolynomialFold`, `UnionPwQPolynomial`, `UnionPwQPolynomialFold`, and their fold-kind state, behind the designed optional feature |
| Dependence model | `UnionAccessInfo`, `UnionFlow`, their execution-order and relation fields |
| Schedule model | `ScheduleConstraints`, `Schedule`, private persistent schedule tree/band state, `ScheduleNode`, all borrowed and owned node-kind refinements |
| AST model | `AstExpr`, `AstNode`, `AstBuild`, `AstPrintOptions`, all borrowed and owned kind refinements, exhaustive operation/kind enums |

The feature-gated polynomial family is mandatory for overall completion: it must build and pass its data-model criteria when that feature is enabled. Text and stream features are outside this milestone.

### 3.2 Minimum functional envelope

For each in-scope family, the milestone includes only behavior needed to establish and validate its persistent model:

- valid construction and destruction;
- stable inspection of stored semantic components;
- O(1) handle cloning and correct copy-on-write mutation;
- context and space validation;
- tuple-specification refinement, erasure, and checked construction;
- shape-preserving or representation-structural transformations needed to prove storage correctness;
- insertion/removal/reordering primitives on private coefficient layouts, with explicit preconditions;
- container insertion/iteration needed to establish family invariants;
- complete native construction reachability for every represented state, independent of parsing or formatting;
- borrowed/owned kind inspection for schedule and AST variants;
- consuming builder setters for persistent subsystem inputs;
- private or test-only validated constructors for result-only objects whose producer algorithm is excluded.

A public constructor or setter MUST either enforce every invariant needed by its output or be absent from this milestone. A safe public API MUST NOT create an invalid object and promise that a later algorithm will repair it.

### 3.3 Explicit exclusions

The following are outside this milestone:

- [ ] **SCOPE-X01 — No full API parity claim.** The milestone does not implement every method in the eventual frozen Rust API.
- [ ] **SCOPE-X02 — No core polyhedral algorithms.** Emptiness solving, subset/equality solving, projection/elimination, sampling, optimization, lexicographic operations, hulls, coalescing, gist, closure, power, transitive closure, factorization, basis reduction, Farkas transformations, and related computations are excluded.
- [ ] **SCOPE-X03 — No solver state.** Tableaux, simplex/PIP/ILP working state, scheduler graphs, clustering state, morph workspaces, and algorithm work queues are excluded.
- [ ] **SCOPE-X04 — No dependence computation.** `UnionAccessInfo` is modeled, but `compute_flow` and legacy flow algorithms are excluded.
- [ ] **SCOPE-X05 — No schedule computation.** `ScheduleConstraints` and persistent schedules are modeled, but schedule synthesis is excluded.
- [ ] **SCOPE-X06 — No AST generation.** `AstBuild`, schedules, AST values, and options are modeled, but schedule-to-AST generation is excluded.
- [ ] **SCOPE-X07 — No derived-set computation.** Algorithms that calculate vertices, cells, stride information, or fixed boxes are excluded; their valid result models are included.
- [ ] **SCOPE-X08 — No polynomial bounding algorithms.** Polynomial values and folds are modeled; bound/optimization computation is excluded.
- [ ] **SCOPE-X09 — No lazy computational scans.** Point enumeration and other traversals that perform hidden computation are excluded.
- [ ] **SCOPE-X10 — No parse or print surface requirement.** `Parse`, `parse_prefix`, ISL-compatible `Display`, full `Printer<W>`, alternate formats, file/pipe orchestration, and callback printing are outside this milestone and inventoried separately.
- [ ] **SCOPE-X11 — No dynamic text dispatch requirement.** The optional `stream::Value` sum type, string-prefix dispatch, token streams, file streams, and C `isl_obj`-style vtables are outside this milestone and inventoried separately.
- [ ] **SCOPE-X12 — No callback plumbing.** AST-build, AST-print, legacy flow, and traversal callback trampolines/sidecars are excluded until their computations are ported. Core objects must remain compatible with later sidecars.
- [ ] **SCOPE-X13 — No deprecated or superseded API.** Deprecated C entry points, legacy `isl_access_info`/`isl_flow`/`isl_restriction`, legacy schedule-band public objects, ctx error-slot inspection, `isl_arg`, public list wrappers, public maybe wrappers, and public hmap wrappers are excluded as designed.
- [ ] **SCOPE-X14 — No product FFI implementation.** Calling the original C library is allowed only in tests/oracles. The shipped Rust model must not wrap or delegate to C.
- [ ] **SCOPE-X15 — No prior-port dependency.** Production or test code must not import, copy wholesale from, or execute `rust-v2` or any earlier Rust port.
- [ ] **SCOPE-X16 — No unrelated repository work.** Ledgers, progress trackers, CLI ports, original C code, and unrelated documentation remain unchanged unless a test oracle requires an isolated build adapter.

Excluded computational and subsystem methods MUST be absent. They MUST NOT exist as `todo!()`, `unimplemented!()`, panic-only placeholders, no-ops, dummy values, or calls through C. Parse/print code already present is instead governed by the separate non-gating inventory pending an explicit disposition; it is not completion evidence and must not become a production C dependency.

## 4. Deliverables

- [ ] **DEL-001 — Native crate.** `rust-v3/` contains a buildable native Rust crate implementing the in-scope model.
- [ ] **DEL-002 — Stable baseline.** The crate builds on stable Rust 1.88 or the exact later stable baseline explicitly adopted by the architecture before implementation begins; no nightly feature is required.
- [ ] **DEL-003 — Feature boundaries.** Optional polynomial support is feature-gated as designed. Every in-scope feature combination compiles without changing core semantics.
- [ ] **DEL-004 — Test oracle separation.** Any C compilation, linking, or process invocation is confined to test/dev tooling and is absent from normal library dependencies and produced artifacts.
- [ ] **DEL-005 — Behavioral tests.** Unit, integration, property, compile-pass/compile-fail, and structural differential tests required below live with the crate and run deterministically.
- [ ] **DEL-006 — No generated junk.** Build products, generated oracle output, and temporary corpora are not checked in unless a small reviewed fixture is intentionally source-controlled.
- [ ] **DEL-007 — No unfinished markers.** In-scope production paths contain no implementation TODOs, placeholders, unreachable fake branches, or intentionally unused model fields masquerading as completion.
- [ ] **DEL-008 — Traceable final evidence.** The final implementation report maps every criterion group in this document to concrete tests and commands, and reports any criterion as incomplete rather than silently omitting it.

## 5. Global object and ownership contract

- [ ] **OBJ-001 — Opaque handles.** Every public isl object is an opaque owned handle with private fields. No coefficient block, internal enum payload, `Rc`, Rug/GMP value, cache cell, or context internals are public.
- [ ] **OBJ-002 — No representation commitment.** Public types have no `#[repr(C)]`, `#[repr(transparent)]`, field-layout promise, or public unsafe constructor.
- [ ] **OBJ-003 — O(1) clone.** Cloning every opaque isl handle performs only bounded handle/refcount work independent of payload size.
- [ ] **OBJ-004 — COW isolation.** Mutating one of two cloned handles never changes the semantic value observed through the other.
- [ ] **OBJ-005 — Unique-owner fast path.** A consuming mutation of a uniquely owned payload does not fork or deep-copy that payload.
- [ ] **OBJ-006 — Object-specific fork policy.** Shared-payload forking preserves valid semantic facts and child handles while dropping or resetting every invalidated memo/transient field.
- [ ] **OBJ-007 — Consuming transformations.** Model transformations consume `self` and return the transformed value. Queries and stable inspections borrow.
- [ ] **OBJ-008 — Stable borrows only.** A getter returns `&T` only when `T` is stored as a stable component for the borrow duration. Reconstructed/computed components return owned O(1)-clone handles.
- [ ] **OBJ-009 — Must-use discipline.** Every public model type and every consuming result is `#[must_use]`.
- [ ] **OBJ-010 — No null state.** Core handles have no null, invalid, deferred-error, or “allocated but not initialized” public state. Absence with semantic meaning is `Option` or an explicit enum variant.
- [ ] **OBJ-011 — No accidental default.** Mathematical handles do not implement `Default` unless the architecture defines one unambiguous context-free semantic value; core isl values therefore normally have no `Default`.
- [ ] **OBJ-012 — Thread traits.** `Context` and every context-bearing core handle are statically `!Send + !Sync`. `CancelToken` is cloneable and statically `Send + Sync`.
- [ ] **OBJ-013 — No whole-object dynamic borrow.** The complete semantic payload is not hidden behind `RefCell`/runtime borrow checking. Interior mutability is restricted to options, operation accounting, and semantics-preserving memo/fact cells.
- [ ] **OBJ-014 — No aliased unsafe mutation.** Shared semantic payload is never mutated through raw-pointer aliasing. Any internal unsafe code requires a documented invariant and dedicated Miri-capable tests; public unsafe plumbing is forbidden.
- [ ] **OBJ-015 — Honest standard-container cost.** Standard `Vec`/`HashMap` values retain normal O(n) clone semantics, while opaque isl handles and semantic unions retain O(1) clone semantics.
- [ ] **OBJ-016 — No implicit expensive cleanup.** Construction or structural mutation does not silently normalize, coalesce, sort constraints, deduplicate disjuncts, solve emptiness, or compute derived facts unless that behavior is required by the original constructor contract.
- [ ] **OBJ-017 — No text as internal algebra.** Numeric conversion, space surgery, insertion, reordering, and COW mutation operate on native storage. Formatting and reparsing are never used as an internal implementation shortcut.
- [ ] **OBJ-018 — Equality surface.** `Id`, `Val`, and `Space` implement only the equality/ordering traits explicitly designed for them. Sets, maps, affine/piecewise/union mathematical objects, schedules, and AST values do not acquire representation-based `PartialEq`/`Eq`; future mathematical and plain equality remain distinct named operations, and excluded equality algorithms are not stubbed here.

## 6. Error and contract behavior

- [ ] **ERR-002 — Contract panics.** Mixed contexts, incompatible spaces, invalid kind access, unnamed parameters required for alignment, and invalid ranges/positions are checked and panic at the caller boundary with `#[track_caller]` where designed.
- [ ] **ERR-003 — Internal invariant failures.** Impossible private states panic as library bugs; they are not exposed as a catch-all public `Error::Internal`.
- [ ] **ERR-004 — Semantic absence.** Optional payloads, invalid fixed-box answers, and similar valid negative results use `Option`; empty sets, infinity, NaN, void points, and unknown divisions remain their own semantic values/states.
- [ ] **ERR-005 — No broad result tax.** Ordinary construction, inspection, and algebra-compatible structural methods do not return a catch-all `Result` merely because the C function could return NULL.
- [ ] **ERR-006 — OOM policy.** Out-of-memory behavior follows Rust’s allocation policy; no attempt is made to reproduce C NULL propagation.

## 7. Context, cancellation state, and lifecycle

- [ ] **CTX-001 — Shared context handle.** `Context` is a cheap-clone handle over one private context allocation; no global or thread-local context participates in object behavior.
- [ ] **CTX-002 — Object ownership.** Every persistent object directly stores or unambiguously derives a strong `Context` handle and therefore keeps its context alive after the caller drops its original `Context` value.
- [ ] **CTX-003 — Constant-time identity check.** Same-context validation uses allocation identity and occurs before space matching or mutation.
- [ ] **CTX-004 — Mixed-context rejection.** Every public composite constructor and binary structural operation rejects mixed contexts consistently.
- [ ] **CTX-005 — No lifetime branding.** Core handles have no context lifetime or context-brand type parameter.
- [ ] **CTX-006 — Typed options.** Context option state is represented by typed fields/accessors with original defaults; no stringly typed option bag or C `isl_arg` structure is exposed.
- [ ] **CTX-007 — Operation checkpoint.** Relevant private allocations and future pivot-capable storage paths pass through one operation/cancellation checkpoint abstraction rather than embedding uncoordinated counters.
- [ ] **CTX-008 — Nested scopes.** Operation-budget frames nest as a stack; the effective budget is the tightest active limit and child work is charged to active parent frames.
- [ ] **CTX-009 — Scope restoration.** Budget/cancellation state is restored after success, user error, library cancellation, and unrelated panic unwinding.
- [ ] **CTX-010 — Cancellation isolation.** Scoped recovery catches only the library’s private cancellation payload and resumes unrelated panics.
- [ ] **CTX-011 — Sticky token.** `CancelToken` cancellation is thread-safe, clone-visible, and sticky once set.
- [ ] **CTX-012 — Abort-build honesty.** Recoverable cancellation APIs are only available where panic unwinding makes their contract true.
- [ ] **CTX-013 — No cycles.** Dropping the last external context/object handles releases the context; intern tables or object graphs do not keep it alive cyclically.
- [ ] **CTX-014 — Scope cannot escape.** `CancelScope<'scope>` is not publicly constructible, carries the designed invariant lifetime, and cannot be retained by safe code after its context scope returns.

## 8. Identifier model

- [ ] **ID-001 — Weak intern table.** The context stores weak references for interned IDs, preventing a context/ID strong-reference cycle.
- [ ] **ID-002 — Named interning.** Repeated `Id::new` with the same context and name yields the same identity while that interned ID is alive.
- [ ] **ID-003 — Context locality.** Equal spelling in different contexts does not produce equal `Id` values.
- [ ] **ID-004 — Payload identity.** Each `Id::with_user`/anonymous-user allocation is a fresh identity, even when names and payload types match; cloning preserves that identity.
- [ ] **ID-005 — Typed payload.** User payloads are stored as `Any`, downcast by exact type, and dropped exactly once with the final ID allocation.
- [ ] **ID-006 — Stable name.** `name()` returns a stable optional borrow with correct handling of anonymous IDs and original name bytes/UTF-8 contract.
- [ ] **ID-007 — Identity equality/hash.** `PartialEq`, `Eq`, and `Hash` are based on ID allocation identity and are mutually consistent.
- [ ] **ID-008 — No lexical ordering.** `Id` implements neither `Ord` nor `Borrow<str>` and is not silently interchangeable with a string key.
- [ ] **ID-009 — Context-aware arguments.** `IdArg`/`IntoIdArg` distinguish an existing ID from a name. A name is interned in the receiver/explicit target context; an existing ID must already belong to that context.
- [ ] **ID-010 — Intern cleanup.** After the last interned ID handle drops, a later allocation can cleanly replace the dead weak entry without leaks or stale identity reuse.

## 9. Scalar and integer model

- [ ] **VAL-001 — Private integer backend.** Arbitrary-precision integer storage uses the selected private Rug/GMP adapter. Rug/GMP types and backend traits are absent from the public API.
- [ ] **VAL-002 — Extended rational states.** `Val` distinguishes normalized finite rational, positive infinity, negative infinity, and NaN states without sentinel pointers.
- [ ] **VAL-003 — Canonical finite values.** Every finite value has a strictly positive denominator and coprime numerator/denominator; zero has the canonical denominator one.
- [ ] **VAL-004 — Construction coverage.** Signed and unsigned primitive conversions plus direct exact-rational construction produce normalized values with C-compatible overflow behavior and never route through text.
- [ ] **VAL-005 — Optional extraction.** Narrow integer extraction uses `Option` for non-integral/out-of-range values and never truncates silently.
- [ ] **VAL-006 — Comparison semantics.** `PartialEq` and `PartialOrd` match `f64`-style NaN behavior while finite/infinite values compare exactly.
- [ ] **VAL-007 — Cross-context comparison.** Numeric comparison is allowed across contexts; any included arithmetic or context-consuming combination rejects mixed contexts.
- [ ] **VAL-008 — No invalid trait promise.** `Val` does not claim `Eq`/`Ord` semantics incompatible with NaN.
- [ ] **VAL-009 — O(1) clone.** A large finite `Val` clones without cloning its bigint payload.
- [ ] **VAL-010 — Future arithmetic compatibility.** Any scalar arithmetic included because construction/normalization needs it obeys exact C finite/infinity/NaN rules. The full scalar arithmetic method surface is not required by this milestone.

## 10. Tuple-specification model

- [ ] **TUP-001 — Complete descriptor vocabulary.** `Dyn`, `Role<R>`, `Fixed<R, N>`, `Exact<S>`, `Pair<A, B>`, and `Anonymous` exist with the meanings in the architecture.
- [ ] **TUP-002 — Sealed implementations.** `TupleSpec` is sealed so downstream code cannot manufacture unsupported weakening/equality behavior. `TupleSchema` remains the deliberate user extension point for exact schemas.
- [ ] **TUP-003 — Zero runtime payload.** Tuple descriptors add no runtime field beyond zero-sized phantom state and do not change the underlying handle representation.
- [ ] **TUP-004 — Dynamic default.** Applicable public handles default to `Dyn`; `Anonymous` is never used as the wildcard.
- [ ] **TUP-005 — No implicit weakening.** `Set<Exact<S>>`, `Set<Role<R>>`, and `Set<Dyn>` are distinct types. Moving to a broader descriptor requires an explicit operation.
- [ ] **TUP-006 — Zero-cost erasure.** Erasure/retyping operations move the same core allocation and do not clone or rebuild semantic payload.
- [ ] **TUP-007 — Runtime refinement.** Fixed-arity and exact-schema refinement checks runtime space metadata, including context-local IDs and nesting where the schema requests it.
- [ ] **TUP-008 — Explicit role assertion.** Application roles not derivable from runtime isl metadata require an explicit assertion/widening operation.
- [ ] **TUP-009 — Correct weakening.** Runtime dimension surgery weakens only the affected endpoint; parameter-only changes preserve endpoint descriptors.
- [ ] **TUP-010 — Pair shape.** Wrapped/product tuple structure is represented by `Pair`, and checked conversion rejects a runtime shape that does not match it.
- [ ] **TUP-011 — Stable Rust only.** No nightly const expressions, Peano arithmetic, typenum proof vocabulary, or public dependent-style machinery is introduced.
- [ ] **TUP-012 — Expressiveness witnesses.** Compile-pass witnesses prove the descriptors can express domain/range preservation, reversal, composition unification, wrapping, and side-specific weakening without implementing excluded algorithms.
- [ ] **TUP-013 — Rejection witnesses.** Compile-fail tests reject implicit `Dyn` conversion, wrong-side relation use, incompatible fixed arities, incompatible exact schemas, and invalid wrapped-shape use.
- [ ] **TUP-014 — No fake algorithm methods.** Type-equation tests do not add placeholder domain/projection/composition methods whose semantics are not implemented in this milestone.

## 11. Runtime space model

- [ ] **SPC-001 — Explicit kinds.** Parameter domains, sets, and maps are distinct runtime variants. A zero-dimensional set is not a parameter domain or zero-input map.
- [ ] **SPC-002 — Complete metadata.** Space storage preserves ordered parameters, parameter IDs, set/domain/range arity, tuple IDs, ordinary dimension IDs, and recursive wrapped/nested tuple structure.
- [ ] **SPC-003 — Cheap nesting.** Cloning an outer wrapped space does not recursively deep-copy nested spaces.
- [ ] **SPC-004 — Checked wrappers.** `SetSpace<S>` and `MapSpace<D, R>` validate kind and tuple descriptor claims and retain the same underlying `Space` handle.
- [ ] **SPC-005 — Exact equality.** Public `Space` equality matches `isl_space_is_equal`: positional parameter IDs, tuple arity, tuple IDs, and nesting participate; ordinary input/output dimension IDs do not.
- [ ] **SPC-006 — Cross-context equality.** Anonymous structural spaces may compare equal across contexts; context-local parameter or tuple IDs make otherwise named structures unequal as in C, while ordinary input/output dimension IDs remain ignored.
- [ ] **SPC-007 — Distinct private relations.** Parameter equality, tuple equality ignoring parameters, tuple-key equality, domain/range compatibility, and operation applicability are separate functions/key types rather than aliases of public equality.
- [ ] **SPC-008 — Hash consistency.** Every internal hash key is consistent with the exact equality relation it serves. Union tuple keys ignore parameters and ordinary dimension IDs exactly where C does.
- [ ] **SPC-009 — Object-specific selectors.** Public selectors prevent set/input/output/div/constant category confusion. The C alias `isl_dim_set = isl_dim_out` does not leak into Rust.
- [ ] **SPC-010 — Bounds validation.** All positions and ranges are validated before mutation with no integer wraparound or partial mutation on failure.
- [ ] **SPC-011 — Structural surgery.** Insertion, movement, and permitted removal of dimensions update counts, IDs, nesting constraints, and every dependent row layout consistently.
- [ ] **SPC-012 — Named alignment.** Parameter alignment uses `Id` identity, keeps model parameters first in model order, appends remaining parameters in source order, and rejects required alignment involving unnamed parameters.
- [ ] **SPC-013 — Reordering propagation.** One validated private reordering applies identically to spaces, constraints, affine coefficients, local divisions, points, basic relations, and every containing family.
- [ ] **SPC-014 — No lexical alignment.** Parameter alignment never sorts or joins by displayed string spelling.
- [ ] **SPC-015 — Applicability predicates.** Structural predicates needed by the model (`is_set`, `is_map`, `is_params`, wrapping/nesting checks, and analogous cheap shape checks) inspect runtime structure without invoking excluded algorithms.

## 12. Dense coefficients, vectors, and matrices

- [ ] **NUM-001 — Contiguous owned coefficients.** Coefficient-heavy payloads use contiguous owned arbitrary-precision values with no `Rc`/box allocation per coefficient.
- [ ] **NUM-002 — Typed row layout.** One private checked layout abstraction computes constant, parameter, input, output/set, and local column ranges; call sites do not duplicate unchecked offset arithmetic.
- [ ] **NUM-003 — Constraint encoding.** Equality and inequality rows use `[constant | params | input | output | locals]` and retain the exact `== 0` / `>= 0` meaning.
- [ ] **NUM-004 — Division encoding.** Local-division rows use `[denominator | constant | params | input | output | locals]` with explicit known/unknown interpretation.
- [ ] **NUM-005 — Shape invariants.** Every matrix/row collection validates width against its associated space/local count; malformed widths cannot enter a public object.
- [ ] **NUM-006 — Strong mutation guarantee.** A rejected resize/reordering/range operation leaves the original semantic value unchanged.
- [ ] **NUM-007 — Surgery properties.** Property tests cover inserting, moving, and removing every dimension category at boundaries and in the middle, including zero-length ranges and nested spaces.
- [ ] **NUM-008 — Reordering properties.** Applying a reordering and its inverse restores every row, ID, point coordinate, and division dependency for generated valid cases.
- [ ] **NUM-009 — Opaque low-level wrappers.** `IntVec` and `IntMat` expose checked construction/inspection without exposing relation coefficient blocks or the backend integer type.
- [ ] **NUM-010 — Capacity is nonsemantic.** Allocation capacity, spare rows, and C block bookkeeping never affect equality, hashing, or observable model semantics.

## 13. Local spaces, affine values, constraints, and points

- [ ] **LOC-001 — Local-space composition.** `LocalSpace` stores a valid runtime `Space` plus ordered local-division definitions in the same context.
- [ ] **LOC-002 — Unknown divisions.** Unknown divisions are first-class internal states and survive clone, dimension surgery, parameter alignment, and equality/hash operations that support them.
- [ ] **LOC-003 — Dependency order.** A known local division may refer only to permitted earlier local divisions; invalid forward/self dependency is rejected.
- [ ] **LOC-004 — Floor semantics.** Known division coefficients retain the exact floored-affine interpretation and denominator sign/normalization required by C.
- [ ] **LOC-005 — Affine validity.** `Aff` contains a set-shaped `LocalSpace` with all local divisions known and a coefficient vector of exact expected width, or an explicit affine NaN state.
- [ ] **LOC-006 — No accidental NaN encoding.** Affine NaN is modeled explicitly or behind a private invariant-safe representation; ordinary zero coefficients cannot be confused with NaN by public code.
- [ ] **LOC-007 — Stable affine elements.** `MultiAff::at` can return the designed stable borrow because elements are stored as first-class `Aff` handles.
- [ ] **LOC-008 — Constraint kind.** `Constraint` distinguishes equality from inequality semantically, retains its `LocalSpace`, and validates coefficient width/context.
- [ ] **LOC-009 — Constraint round trip.** Converting a valid low-level constraint to stored row form and back preserves kind, coefficients, local definitions, and space.
- [ ] **LOC-010 — Point states.** `Point` distinguishes `Void` from rational coordinates. Coordinate points have a positive common denominator and exactly the tuple’s coordinate count.
- [ ] **LOC-011 — Void preservation.** Void points retain their context and complete space through clone and typed erasure/refinement without becoming absence.
- [ ] **LOC-012 — Point reordering.** Parameter/dimension transformations reorder point coordinates and metadata consistently without treating the homogeneous denominator as a dimension.

## 14. Basic relations and finite unions

- [ ] **REL-001 — Distinct public views.** `BasicSet`/`Set` and `BasicMap`/`Map` are distinct public types even if each pair shares a private representation.
- [ ] **REL-002 — Valid public basic relation.** Every public basic relation has a valid space, exact-width equality rows, exact-width inequality rows, ordered local divisions, semantic mode, and initialized fact/cache state.
- [ ] **REL-003 — Kind enforcement.** `BasicSet` accepts only its designed set-like space; `BasicMap` accepts only map space. No unchecked public cast bypasses this.
- [ ] **REL-004 — Semantic mode.** Integer and rational basic-relation modes remain distinguishable through clone and structural changes.
- [ ] **REL-005 — Fact truth state.** Empty, finalized, sorted, normalized-division, implicit-equality, redundancy, and related facts retain unknown/known distinctions where C relies on them; “not known true” is not silently “known false.”
- [ ] **REL-006 — Cache state.** Feasibility-sample and other included memo slots distinguish not-computed from computed-absent and computed-present where required.
- [ ] **REL-007 — Central invalidation.** Adding/removing/reordering a row, dimension, division, disjunct, or space invalidates exactly the facts/memos it can make stale.
- [ ] **REL-008 — Private construction state.** Partially initialized/finalizing states exist only in private builders and cannot escape through panic/error paths as public handles.
- [ ] **REL-009 — Constraint insertion.** Safe insertion validates context, space, row width, local definitions, and kind before committing mutation.
- [ ] **REL-010 — Finite-union invariant.** A `Set`/`Map` stores a full parent space and only same-space basic disjuncts; obviously empty stored disjuncts are omitted where the original constructor does so.
- [ ] **REL-011 — Empty witness.** A zero-disjunct `Set`/`Map` retains its complete context and space and supports typed empty/universe construction through checked space wrappers.
- [ ] **REL-012 — Order and overlap.** Disjunct insertion order is retained. Overlap is permitted unless a disjoint fact is explicitly known.
- [ ] **REL-013 — No implicit simplification.** Adding constraints/disjuncts does not silently sort, normalize, deduplicate, coalesce, or compute emptiness beyond constructor-required obvious cases.
- [ ] **REL-014 — Cache/COW tests.** Test-only probes demonstrate that shared mutation forks once, unique mutation forks zero times, preserved caches remain shared/valid, and invalidated caches are cleared without affecting the sibling clone.

## 15. Semantic union relations

- [ ] **UNI-001 — Opaque semantic handle.** `UnionSet` and `UnionMap` are opaque COW objects, not aliases/re-exports of `HashMap`.
- [ ] **UNI-002 — Empty parameter witness.** An empty union retains a context and complete parameter space; no first element is needed to recover them.
- [ ] **UNI-003 — Shared parameters.** Every member is aligned to and semantically shares the union’s parameter space.
- [ ] **UNI-004 — Correct tuple key.** Members are keyed by the C tuple-space relation that ignores parameters and ordinary dimension IDs but preserves tuple IDs, arity, and nesting.
- [ ] **UNI-005 — Same-key merge.** Inserting a member with an existing tuple key merges the relation value rather than replacing it or storing a duplicate key.
- [ ] **UNI-006 — Empty omission.** Inserting an empty member does not create a stored entry while preserving the union’s parameter witness.
- [ ] **UNI-007 — Alignment before keying.** Named parameter alignment occurs before lookup/merge, with the same rejection rules as other parameter alignment.
- [ ] **UNI-008 — Unspecified iteration order.** Public iteration makes no ordering promise and correctness tests never depend on hash iteration order.
- [ ] **UNI-009 — No witness-free collection conversion.** There is no bare `FromIterator` or empty constructor that must guess context/parameters. Context/space-aware collection APIs retain the witness explicitly.
- [ ] **UNI-010 — COW collection behavior.** Cloning a large union is O(1); first mutation of a shared union forks only its container and cheap-clones retained member handles.

## 16. Multi, piecewise, union-expression, and polynomial families

- [ ] **EXP-001 — Concrete public families.** Public API exposes only the concrete designed names. No public `Pw<T>`, `Multi<T>`, `Union<T>`, generic expression-lattice trait, or blanket operation surface is introduced.
- [ ] **EXP-002 — Irregular operation readiness.** Private reuse does not erase distinctions among the actual C instantiations; `MultiVal`, `MultiId`, affine families, union families, and fold families can retain different invariant/state sets.
- [ ] **EXP-003 — Multi arity.** A multi expression stores its full result space and exactly one element per output/set result dimension.
- [ ] **EXP-004 — Shared domain.** Every element in a domain-bearing multi expression belongs to the required shared/aligned domain.
- [ ] **EXP-005 — Zero-result witness.** A zero-element multi retains its full result space.
- [ ] **EXP-006 — Explicit-domain exception.** `MultiPwAff` and `MultiUnionPwAff` preserve an explicit domain when result arity is zero; no other multi family invents this state.
- [ ] **EXP-007 — Piece compatibility.** Every piecewise cell is a set in the exact domain required by its expression, in the same context and aligned parameter space.
- [ ] **EXP-008 — Piece disjointness safety.** No safe public constructor can produce overlapping piece domains. If exact disjointness validation depends on an excluded algorithm, arbitrary-piece construction remains private/absent and only invariant-preserving construction paths are exposed.
- [ ] **EXP-009 — Zero-piece witness.** An empty piecewise value retains the complete expression/result space and the correct default-zero/fold semantics for its concrete family.
- [ ] **EXP-010 — Simple union keying.** Simple union-expression families store at most one expression per domain tuple key.
- [ ] **EXP-011 — Grouped union keying.** `UnionPwMultiAff` retains its distinct grouping by domain tuple and then full expression space.
- [ ] **EXP-012 — No implicit merging policy drift.** Piece/union insertion follows the corresponding C family’s zero/empty/default and same-key behavior; a generic helper cannot impose one family’s policy on another.
- [ ] **EXP-013 — Stable element borrow.** Any API promising `&Element` stores that element stably; other iteration yields owned O(1)-clone handles.
- [ ] **EXP-014 — Fold kind.** Qpolynomial fold kind is explicit semantic state and participates in construction, compatibility checks, and structural differential comparison.
- [ ] **EXP-015 — Polynomial representation.** `QPolynomial` retains its domain space, local-division matrix, recursive polynomial structure, exact coefficients, and variable ordering without exposing the recursive storage publicly.
- [ ] **EXP-016 — Term representation.** `Term` retains exact rational coefficient, domain/local divisions, and complete exponent vector with validated width.
- [ ] **EXP-017 — Feature isolation.** Disabling the polynomial feature removes its public types and dependencies without altering core representation behavior; enabling it passes all polynomial data-model criteria.

## 17. Derived result objects and low-level vertices

- [ ] **DRV-001 — Valid fixed boxes only.** `FixedBox` stores compatible offset and size values describing `[offset, offset + size)`. A failed fixed-box computation will later return `None`; there is no public invalid box encoded by NaN offsets.
- [ ] **DRV-002 — Fixed-box consistency.** Offset range, size space, arity, context, and tuple metadata agree at construction.
- [ ] **DRV-003 — Stride semantics.** `StrideInfo` stores an exact stride and affine offset in one context/domain, representing `offset + stride * k` without reducing failure to null.
- [ ] **DRV-004 — Vertex identity.** `Vertices` retains the rational source basic set, indexed parametric vertices, chamber/cell domains, and active-vertex IDs with bounds-checked references.
- [ ] **DRV-005 — Vertex/domain consistency.** Each vertex’s singleton parametric set and activity domain share the correct parameter space; each cell/chamber ID names an existing vertex.
- [ ] **DRV-006 — Shared backing.** `Vertex` and `Cell` views/handles keep their parent `Vertices` allocation alive without cycles or dangling indexes.
- [ ] **DRV-007 — No producer requirement.** Valid private/test constructors and public inspectors prove these result models; convex-hull/vertex, stride, and fixed-box producer algorithms remain absent.

## 18. Schedule persistent tree and cursor

- [ ] **SCH-001 — Exhaustive node variants.** The persistent schedule tree represents all 11 designed kinds: band, context, domain, expansion, extension, filter, leaf, guard, mark, sequence, and set.
- [ ] **SCH-002 — Variant payloads.** Each kind stores exactly its semantic payload. A band retains its partial `MultiUnionPwAff`, member count, per-member coincidence flags, permutability, anchoring, AST-build options, and default/explicit normal and isolate loop types with matching lengths. Other kinds retain the context set, domain union set, contraction/expansion pair, extension union map, filter union set, guard set, mark ID, or kind-appropriate children.
- [ ] **SCH-003 — Child invariants.** Leaf, unary, sequence, and set child cardinalities follow the original tree contract; invalid child counts cannot enter a public schedule.
- [ ] **SCH-004 — Implicit leaves.** The original implicit-leaf representation and observable navigation semantics are preserved.
- [ ] **SCH-005 — Anchoring state.** Position-dependent/anchored state is represented and updated consistently by structural tree construction and replacement.
- [ ] **SCH-006 — Persistent COW tree.** Schedule-tree clone is O(1); replacing one subtree rebuilds/forks only the affected persistent path and cannot mutate sibling schedule handles.
- [ ] **SCH-007 — Cursor identity.** `ScheduleNode<S>` identifies a tree position using schedule plus path/zipper state. Subtree allocation identity alone is never treated as position identity.
- [ ] **SCH-008 — O(1) cursor clone.** Cloning a deep `ScheduleNode` is O(1), not proportional to depth.
- [ ] **SCH-009 — Navigation correctness.** Root/parent/child/sibling/depth queries preserve exact positions even when the same subtree allocation appears at multiple positions.
- [ ] **SCH-010 — No reference cycles.** Tree and cursor ownership use no parent-pointer strong cycle.
- [ ] **SCH-011 — Borrowed views.** `ScheduleNodeView<'_>` exhaustively dispatches all kinds and borrowed `*Ref` refinements expose inspection only.
- [ ] **SCH-012 — Owned refinements.** `ScheduleNodeOwned` and owned kind wrappers move the same cursor handle and unlock only kind-valid consuming structural operations.
- [ ] **SCH-013 — Downcast recovery.** Failed `try_into_*` returns the original node unchanged together with expected/actual kind information.
- [ ] **SCH-014 — Explicit conversion.** Kind refinements use `as_node`/`into_node`, not `Deref` inheritance.
- [ ] **SCH-015 — Tuple parameter.** `Schedule<S>`, `ScheduleNode<S>`, and `ScheduleConstraints<S>` retain the scheduled-domain tuple descriptor without inventing a descriptor for individual tree payloads.
- [ ] **SCH-016 — Schedule constraints state.** `ScheduleConstraints` always contains a domain, parameter context, and valid default/current validity, proximity, coincidence, condition, and conditional-validity relations in compatible contexts/spaces.
- [ ] **SCH-017 — Model-only builder.** Consuming setters preserve the builder invariant and COW behavior. `compute_schedule` is absent in this milestone.

## 19. AST persistent values and options

- [ ] **AST-001 — Expression variants.** `AstExpr` is an exhaustive enum-backed handle over integer `Val`, identifier `Id`, or operation plus argument list.
- [ ] **AST-002 — Operation enum.** All original AST operation kinds are represented by one exhaustive `AstOp` enum; unknown integer tags cannot enter safe values.
- [ ] **AST-003 — Operation arity.** Safe construction validates the required/allowed argument count for each operation kind where C defines one.
- [ ] **AST-004 — Node variants.** `AstNode` represents block, if, for, user, and mark nodes plus optional annotation.
- [ ] **AST-005 — Optional branches.** An absent `else` branch is `None`, not a null child hidden inside the handle.
- [ ] **AST-006 — Degenerate loops.** Degenerate for nodes preserve their explicit degenerate state and the corresponding absence of condition/increment without conflating them with malformed loops.
- [ ] **AST-007 — Context consistency.** Every AST child, expression, ID, annotation, and option belongs to the same context as its parent.
- [ ] **AST-008 — Borrowed views.** Borrowed expression/node view enums exhaustively expose kind-correct inspection without cloning the outer handle.
- [ ] **AST-009 — Owned refinements.** Owned kind wrappers move the same handle, return it on failed downcast, and use explicit `as_expr`/`into_expr` or `as_node`/`into_node` conversions rather than `Deref`.
- [ ] **AST-010 — COW trees.** Cloning a large AST is O(1); replacing a child of one clone does not affect the other and forks only the required persistent structure.
- [ ] **AST-011 — Non-generic cores.** `AstBuild`, `AstPrintOptions`, `AstNode`, and `AstExpr` carry no callback lifetime or callback error generic.
- [ ] **AST-012 — No stored callbacks.** Core AST-build/print option objects do not store callback function pointers, closures, or user-data lifetimes.
- [ ] **AST-013 — Valid build state.** `AstBuild` persistent configuration/state is internally valid and context-consistent even though AST generation is excluded.
- [ ] **AST-014 — Direct construction coverage.** Every AST expression/node variant, annotation state, degenerate loop, and operator can be created without parsing through invariant-preserving constructors or validated private fixtures.

## 20. Dependence subsystem data

- [ ] **FLOW-001 — Four access classes.** `UnionAccessInfo<S, A>` stores sink, must-source, may-source, and kill relations with the domain/range equations defined by the original subsystem.
- [ ] **FLOW-002 — Execution-order enum.** Execution order is a valid enum containing either a `Schedule<S>` or schedule map, never two unrelated optional fields and never neither.
- [ ] **FLOW-003 — Constructor validity.** `from_sink` creates a valid builder with context/parameter/tuple witnesses and valid empty defaults for all remaining relations.
- [ ] **FLOW-004 — Setter validity.** Consuming setters validate context and stable tuple equations before replacing one field and leave the original unmodified on panic.
- [ ] **FLOW-005 — Flow result fields.** `UnionFlow<S, A>` can represent must dependence, may dependence, must-no-source, and may-no-source relations with their documented tuple shapes.
- [ ] **FLOW-006 — Result inspection.** Stored result relations are inspectable with the designed ownership semantics through validated private/test construction.
- [ ] **FLOW-007 — Superseded API absent.** Legacy callback-based access/flow/restriction types and the superseded all-arguments flow function are not present.
- [ ] **FLOW-008 — Computation absent.** No placeholder or C-backed `compute_flow` exists in this milestone.

## 21. Collections and iteration

- [ ] **COL-001 — Standard replacements.** Public list and maybe families are represented by `Vec`/slices/iterators and `Option`, not one wrapper type per C template instantiation.
- [ ] **COL-002 — Inert ID maps.** Crate-facing inert ID dictionaries use standard `HashMap<Id, T>` and validate context compatibility when consumed by an isl object.
- [ ] **COL-003 — Semantic unions stay opaque.** Standard-container replacement does not apply to `UnionSet`, `UnionMap`, or union-expression handles.
- [ ] **COL-004 — Structural iterator cost.** Iteration over already-materialized disjuncts, pieces, union members, and child nodes performs no hidden mathematical computation or full collection clone.
- [ ] **COL-005 — Iterator ownership.** Structural iterators yield stable borrows only where promised; otherwise they yield O(1)-clone owned handles.
- [ ] **COL-006 — Empty witness APIs.** Any collection operation accepting empty input receives context/space explicitly or preserves it from the owning object.
- [ ] **COL-007 — No computational materialization.** No excluded lazy traversal is disguised as an eager `Vec`-returning data-model method.

## 22. Native construction and future-boundary readiness

- [ ] **MOD-001 — No parse-only model state.** Every state required by this milestone can be created through an invariant-preserving public structural path or a validated private/test fixture when its producer algorithm is excluded.
- [ ] **MOD-002 — Reconstructable inspection.** Stable inspectors expose enough semantic structure to compare or reconstruct each represented state without formatting it.
- [ ] **MOD-003 — Shared validation paths.** Private construction helpers validate complete objects independently of their caller, so a future parser can reuse them without privileged invalid-state access.
- [ ] **MOD-004 — Semantic metadata retention.** The model retains every identity, ordering, nesting, division, mode, empty witness, explicit domain, kind tag, and payload needed by later algorithms and textual interchange.
- [ ] **MOD-005 — Lexical trivia is nonsemantic.** Whitespace, comments, quoting choice, and source spelling are not stored in persistent mathematical objects unless the original API identifies them as semantic metadata.

Parsing, default-format printing, dynamic textual dispatch, textual differential testing, and corpus closure are owned by [`parse-print-acceptance-criteria.md`](parse-print-acceptance-criteria.md). No unchecked item in that document affects data-model completion.

## 23. Differential and property verification

- [ ] **VER-001 — Same-source C oracle.** Differential tests use the original C implementation from this checkout, not a system library of unknown version.
- [ ] **VER-002 — Oracle-only C.** Tests may pass fixtures or structural descriptions to C, but Rust production objects contain no C pointer and production correctness does not depend on the oracle being installed.
- [ ] **VER-004 — Construct differential.** Native Rust construction of edge-case values is compared with equivalent C construction through inspected values or fields; no production parser or formatter is required.
- [ ] **VER-005 — Structural differential.** Space, dimension, and parameter reordering operations included in the milestone are compared against the equivalent C operations across generated valid cases.
- [ ] **VER-006 — Equality/hash laws.** Property tests establish reflexivity/symmetry/transitivity wherever `Eq` is claimed and `a == b => hash(a) == hash(b)` for every type that implements `Hash`, including `Id` and each private union/key relation; this criterion does not require public `Space: Hash`.
- [ ] **VER-007 — COW laws.** Generated objects satisfy clone equality, sibling isolation, and unique/shared mutation fork-count properties without timing-based assertions.
- [ ] **VER-008 — Strong-failure law.** Generated invalid context/space/range inputs panic or return the focused error before committing any mutation observable through retained clones.
- [ ] **VER-009 — Empty/zero matrix.** A dedicated matrix covers every empty and zero-arity witness listed in the architecture.
- [ ] **VER-010 — Context matrix.** Tests cover same-context construction, mixed-context rejection, cross-context value/space equality, context lifetime extension, and cycle-free teardown.
- [ ] **VER-011 — Kind matrix.** Every schedule and AST kind has construction, borrowed view, owned view, successful downcast, failed downcast recovery, and clone/COW coverage.
- [ ] **VER-012 — Feature matrix.** Default, no-default-features, every in-scope optional model feature alone, and all-features builds/tests pass. The all-features run is a repository-health gate and does not activate partitioned text criteria.
- [ ] **VER-013 — No ignored evidence.** Required tests are not `#[ignore]`, conditionally skipped on the supported workstation, or reduced to source-text assertions.
- [ ] **VER-014 — Determinism.** Tests do not depend on hash iteration order, pointer values, wall-clock timing, network access, or mutable external state.

## 24. Performance and allocation acceptance

- [ ] **PERF-001 — Clone evidence.** Test-only allocation/fork/refcount instrumentation proves that clone cost does not scale with payload size for every opaque family kernel.
- [ ] **PERF-002 — Unique mutation evidence.** Instrumentation proves that a unique consuming mutation performs no payload fork.
- [ ] **PERF-003 — Shared mutation evidence.** First mutation after cloning performs at most the required shallow container/path fork and does not deep-copy unchanged child payloads.
- [ ] **PERF-004 — Marker conversion evidence.** Tuple erasure/refinement and borrowed kind inspection allocate no mathematical payload and preserve core allocation identity.
- [ ] **PERF-005 — Contiguous arithmetic storage.** Row iteration and structural coefficient surgery access contiguous integer storage rather than pointer-chasing one allocation per coefficient.
- [ ] **PERF-006 — No eager normalization.** Bench/test probes demonstrate that native construction and structural iteration do not trigger excluded normalization, coalescing, sampling, hull, or solver work.
- [ ] **PERF-007 — Honest iteration.** Structural iteration is linear in yielded materialized elements with O(1) incremental state and no hidden full-copy prepass.
- [ ] **PERF-008 — Cache correctness over hit rate.** Memoization never changes semantics. A cache may be omitted until its producer exists, but an included cache must have verified valid sharing and invalidation behavior; an unused fake cache does not satisfy this criterion.

## 25. Build and quality gates

Unless the concrete plan adopts equivalent workspace commands, completion evidence includes all of the following from the repository root:

```text
cargo fmt --manifest-path rust-v3/Cargo.toml --check
cargo check --manifest-path rust-v3/Cargo.toml --no-default-features
cargo test --manifest-path rust-v3/Cargo.toml --all-targets
cargo test --manifest-path rust-v3/Cargo.toml --all-targets --all-features
cargo clippy --manifest-path rust-v3/Cargo.toml --all-targets --all-features -- -D warnings
```

Additional mandatory gates:

- [ ] **BLD-001 — Clean commands.** All applicable commands above exit successfully without suppressed warnings or narrowed package/test filters.
- [ ] **BLD-002 — MSRV check.** The crate builds and runs its non-oracle tests on the declared stable baseline.
- [ ] **BLD-003 — Documentation tests.** Any public examples compile and run where they claim runtime behavior.
- [ ] **BLD-004 — No production C link.** Dependency/build inspection confirms normal crate builds do not compile or link original isl C.
- [ ] **BLD-005 — No prior-port link.** Dependency inspection confirms no path/package dependency on earlier Rust ports or repository review tooling.
- [ ] **BLD-006 — Unsafe gate.** If internal unsafe code exists, Miri-capable unit tests for its invariants pass on supported targets; otherwise the crate remains entirely safe Rust.
- [ ] **BLD-007 — No leaks/cycles.** Drop-counter or weak-reference lifecycle tests cover context/ID, persistent schedule tree/cursor, AST, union, and parent-backed vertex/cell ownership.
- [ ] **BLD-008 — Public-surface audit.** The public API exposes the designed types and data-model operations only: no internal storage, accidental generic lattice, compatibility aliases, C naming layer, or excluded stub methods.

## 26. Required acceptance fixtures

At minimum, the permanent test suite contains behavior-focused fixtures for:

- [ ] **FIX-001:** parameter domain, anonymous zero-dimensional set, named zero-dimensional set, and zero-input/zero-output maps;
- [ ] **FIX-002:** nested wrapped tuples with tuple IDs, ordinary dimension IDs, and user-payload IDs;
- [ ] **FIX-003:** same names across contexts versus same interned IDs within one context;
- [ ] **FIX-004:** finite rationals with large numerators/denominators, both infinities, NaN, and failed integer extraction;
- [ ] **FIX-005:** all dimension-column categories at first, middle, last, empty, and zero-length ranges;
- [ ] **FIX-006:** known divisions, unknown divisions, chains of earlier-division dependencies, and rejected forward dependencies;
- [ ] **FIX-007:** integer and rational basic sets/maps with equality/inequality mixtures and nontrivial locals;
- [ ] **FIX-008:** empty/universe relations with retained spaces and cloned/mutated disjunct collections;
- [ ] **FIX-009:** empty unions, same-tuple insertion/merge, distinct nested tuple keys, and parameter alignment order;
- [ ] **FIX-010:** zero-piece piecewise values, zero-result multis, and explicit-domain zero-result `MultiPwAff`/`MultiUnionPwAff`;
- [ ] **FIX-011:** every concrete affine/union family’s distinct storage policy, including grouped `UnionPwMultiAff`;
- [ ] **FIX-012:** every qpolynomial/fold state with the polynomial feature enabled;
- [ ] **FIX-013:** void and rational-coordinate points;
- [ ] **FIX-014:** valid fixed box, stride info, vertices, vertex IDs, and cells built through validated internal fixtures;
- [ ] **FIX-015:** all 11 schedule kinds, implicit leaves, repeated subtree allocation at different paths, and deep cursor cloning/navigation;
- [ ] **FIX-016:** all AST node kinds, all AST expression kinds, every AST operator, missing else, degenerate for, marks, and annotations;
- [ ] **FIX-017:** valid `UnionAccessInfo` for schedule and schedule-map execution orders plus every `UnionFlow` result field;
- [ ] **FIX-018:** nested operation budgets, sticky cross-thread cancellation token, restoration after user error, and restoration after unrelated panic;

## 27. Non-completion conditions

The milestone is not complete if any of the following is true:

- an in-scope type is only declared, cannot be validly constructed, or has no invariant tests;
- `Clone` of any opaque mathematical handle deep-copies payload;
- safe public code can construct inconsistent context, space, row-width, local-division, piece, tree, or result state;
- empty or zero-arity values lose their context, parameter space, tuple shape, or explicit domain;
- tuple parameters are deferred to a future wrapper layer;
- set/map public distinctions or concrete expression-family distinctions are erased;
- string names replace ID identity in equality, hashing, alignment, or union keying;
- a semantic operation is implemented by formatting and reparsing;
- C or an earlier Rust port is used as the production implementation;
- an excluded method exists as a stub, fake result, or panic placeholder;
- only default-feature or only hand-selected tests pass;
- required structural differential or property cases are skipped without a criterion-backed exclusion;
- implementation work unrelated to a criterion in this document is included;
- the final report cannot point from every criterion group to executable evidence.

## 28. Final completion statement

The implementation may be declared complete only with this exact substantive claim supported by evidence:

> The v3 crate contains a native, opaque, context-safe, tuple-typed, copy-on-write Rust representation of every persistent data family in scope; preserves original isl spaces, identities, coefficients, local divisions, empty witnesses, irregular expression families, schedule/AST variants, and subsystem input/result state; satisfies the required ownership and cost model; exposes no invalid states or production C dependency; and implements none of the excluded complex algorithms or placeholder APIs.

Anything weaker is partial implementation and must be reported as such.
