# Native Rust ISL API design

**Status:** Normative target design for the native `rust-v3` crate.

This document defines the intended Rust API architecture for the complete native
port of the Integer Set Library (ISL). It covers both the surface implemented
today and the surface intended for later relation, solver, schedule, flow, AST,
polynomial, and text milestones. It is a design specification, not a status
report or a record of earlier proposals.

Current implementation status belongs in [`rust-v3/README.md`](rust-v3/README.md).
Existing constructors and examples belong in
[`QUICKSTART_REF.md`](QUICKSTART_REF.md). The exact API that compiles today is
defined by [`rust-v3/src/lib.rs`](rust-v3/src/lib.rs) and item rustdoc.

## 1. Authority and scope

Use the following authority order:

1. This document for Rust architecture, public API shape, and intended semantic
   capability.
2. `rust-v3/src/lib.rs` and item rustdoc for the exact surface implemented now.
3. Public C headers under `include/isl/` for the operation inventory.
4. The checked-in C implementation for observable semantics, branch behavior,
   exact arithmetic, canonicalization, and edge cases.
5. `rust-v3/README.md` for milestone status, current limitations, and validation
   commands.

A signature in this document marked **representative** fixes an architectural
pattern but is not an implemented method declaration. An unimplemented family
receives an exact operation inventory and acceptance contract before its
milestone begins.

The port targets semantic and capability parity, not C ABI or spelling parity.
Rust does not reproduce ownership plumbing, null propagation, list wrappers,
context-global error slots, or redundant integer-width overloads merely because
C requires them.

### 1.1 Design goals

1. Exact ISL semantics with no production C dependency.
2. One native Rust object lattice, not parallel raw, safe, typed, and dynamic
   wrappers.
3. Compile-time context-universe identity.
4. Persistent owned values with O(1) `Clone` and copy-on-write mutation.
5. Runtime spaces as the authoritative representation of tuple shape and
   metadata.
6. Focused errors at recoverable boundaries and explicit contract failures for
   programmer misuse.
7. Rust iterators, closures, enums, and standard containers where they preserve
   the semantic contract.
8. Deterministic behavior wherever ISL promises ordering, without inventing an
   order for hash-backed mathematical unions.
9. Exact same-source C differential evidence for every ported C-defined
   operation family.
10. No text round trips as an implementation technique for algebra.

### 1.2 Non-goals

The core crate does not provide:

- C ABI compatibility or an FFI object layer;
- nullable or invalid object handles;
- ID-owned `void *` or `dyn Any` payloads;
- a runtime-erased context owner that allows branded objects to escape;
- a second tuple-phantom object lattice;
- automatic parallelism or synchronized `Arc` variants of every type;
- compatibility aliases for superseded Rust spellings;
- literal ports of deprecated C APIs or C container plumbing.

The superseded tuple-phantom design is preserved only as an archive in
[`rust-v3/archive/tuple-phantom-architecture.md`](rust-v3/archive/tuple-phantom-architecture.md).
It is not part of the target API.

## 2. Crate and feature shape

The crate is one package named `isl`. Implementation modules remain private and
public families are re-exported from the crate root. Users should not need to
know whether two concrete families share a private generic implementation.

| Implementation area | Public families | Target role |
|---|---|---|
| `context.rs` | `Context`, `ContextOptions`, cancellation types and option enums | context universe and control |
| `val.rs`, `id.rs` | `Val`, `IntoVal`, `Id`, `IdToken`, name/ID argument traits | exact scalars and identity |
| `storage.rs` | `IntVec`, `IntMat` | exact dense integer storage |
| `space.rs`, `local_space.rs` | `Space`, `SetSpace`, `MapSpace`, dimension selectors, `LocalSpace` | runtime shape and local divisions |
| `aff.rs` | `Constraint`, `Aff`, `MultiAff`, `MultiVal`, `MultiId` | affine and tuple values |
| `relation.rs` | `BasicSet`, `BasicMap`, `Set`, `Map`, `Point` | Presburger relations |
| `expression.rs` | piecewise, multi-piecewise, union set/map, and union affine families | composite algebra |
| `schedule.rs` | schedules, constraints, nodes, node views and refinements | schedule representation and engine |
| `ast_model.rs` | AST expressions, nodes, build state, print state | AST representation and engine |
| `flow_model.rs` | `UnionAccessInfo`, `ExecutionOrder`, `UnionFlow` | dependence analysis |
| `derived.rs` | fixed boxes, strides, vertices, cells | derived geometric results |
| `polynomial.rs` | quasi-polynomial, fold, piecewise, and union families | polynomial algebra and bounds |
| `decl.rs` | `Declare` and declaration records | optional construction sugar |
| `graph.rs` | SCC helpers | context-free graph algorithms |

The default feature set stays small. `polynomial` gates the polynomial family.
The `stream` feature is reserved for heterogeneous textual dispatch described in
§15. Typed parsing and printing are separate text-surface decisions; `stream`
does not mean asynchronous computation. A feature must not silently change the
semantics of an existing operation.

## 3. Generative context universes

### 3.1 The only safe context root

```rust
pub struct Context<'id> { /* private, invariant in 'id */ }

impl<'id> Context<'id> {
    pub fn with<R>(
        f: impl for<'fresh> FnOnce(Context<'fresh>) -> R,
    ) -> R;

    pub fn with_options<R>(
        options: ContextOptions,
        f: impl for<'fresh> FnOnce(Context<'fresh>) -> R,
    ) -> R;
}
```

Each call creates one fresh context universe and one unnameable invariant brand.
`Context::new`, `Default for Context`, and a safely constructible
`Context<'static>` do not exist. The closure may return only context-free data.
No context, object, branded error, iterator, callback sidecar, or future can
escape the higher-ranked boundary.

The brand is an identity proof, not a borrow of the closure's local `ctx`
binding. A `Context<'id>` is cloneable. Every context-bearing object directly or
transitively owns a strong path to that same context and may move freely through
ordinary structs and collections while the scope is active.

### 3.2 Same-context algebra

Every context-bearing public type carries `'id` as its first and normally only
public generic parameter:

```rust
Val<'id>
Space<'id>
Set<'id>
Map<'id>
Schedule<'id>
AstNode<'id>
```

Operations combining objects require one shared brand. Distinct nested contexts
fail to type-check; there is no runtime mixed-context fallback, rebranding API,
or hidden print-and-reparse conversion.

Pure value inspection may compare across brands where the operation produces no
context-bearing result:

- finite/rational `Val` equality and ordering compare numeric values;
- NaN remains unordered and unequal under ordinary equality;
- `Id` equality is allocation identity and is false across contexts;
- `Space` structural equality may compare across contexts, with context-local IDs
  participating in the result.

Mathematical set/map/affine equality is a named same-brand computation, not
`PartialEq`.

### 3.3 Context ownership and application structure

A long-lived application model is generic over one brand:

```rust
struct Analysis<'id> {
    ctx: Context<'id>,
    domains: Vec<Set<'id>>,
    dependences: Vec<Map<'id>>,
}
```

The context field is useful when empty collections still need a construction
root. Objects do not borrow that field, so the containing value is not
self-referential.

Frameworks requiring `'static` state must scope the context to a session, actor,
request, or worker and communicate through context-free input and output. The
core API intentionally does not erase existential brands to permit a
`Vec<OwnedSession>` containing directly accessible values from unrelated
contexts.

## 4. Constructor placement and context inference

A constructor whose only contextual witness is the context is a method on
`Context<'id>`:

```rust
ctx.val(42)
ctx.val_fraction(3, 2)
ctx.val_nan()
ctx.id("S")
ctx.anonymous_id()
ctx.params_space(2)
ctx.set_space(2, 3)
ctx.map_space(2, 3, 4)
ctx.int_vec(values)
ctx.int_mat(rows, cols)
```

A richer witness remains on the result type:

```rust
Set::empty(set_space)
BasicMap::universe(map_space)
Aff::zero_on_domain(local_space)
Schedule::from_domain(union_set)
AstBuild::from_context(parameter_set)
```

A method or constructor with a branded receiver, operand, `Space`, or
`LocalSpace` omits a redundant `&Context`. Additional branded inputs must share
`'id`. Scalar and ID convenience arguments are resolved in the receiver's
context through sealed traits such as `IntoVal<'id>`, `IntoIdArg`, and
`IntoName`.

There are no public type-associated twins for roots moved to `Context`. Empty
container construction always receives a context, parameter space, full space,
or other witness; it never guesses from the first iterator element.

`Context::declare(description)` and `value.apply(description)` are thin optional
façades over canonical constructors and setters. They must not create a second
semantic model, bypass validation, or allocate an intermediate representation
unnecessarily.

## 5. Ownership, persistence, and performance

### 5.1 C ownership mapping

| C contract | Rust contract |
|---|---|
| `__isl_give` result | owned return value |
| `__isl_take` receiver/input | consuming `self` or owned argument |
| `__isl_keep` receiver/input | shared borrow |
| `isl_X_copy` | ordinary O(1) `Clone` where another owner is required |
| `isl_X_free` | `Drop` |
| null propagation | non-null values plus focused `Result` at real failure boundaries |

Transformations normally consume `self` and return the transformed value.
Queries borrow. Public `Clone` bumps an `Rc`; it never eagerly clones matrices,
rows, pieces, disjuncts, or trees.

### 5.2 Copy-on-write contract

- Uniquely owned outer and nested storage is mutated in place.
- Shared mutation detaches only the changed path.
- Retained siblings remain observationally unchanged.
- Multi-step validation completes before a mutation becomes observable.
- No operation clones storage before uniqueness is known.
- Memoization of semantic facts may use interior mutability under shared
  handles, but must not change the represented value.
- The API promises no implicit normalization, coalescing, sorting, or solver
  invocation unless the method contract names it.

Transformers are `#[must_use]`. Identity transformations should return the
existing allocation where practical. Iterators over materialized storage must
not allocate or clone the whole container.

### 5.3 Representation boundary

Public handles are opaque. The current implementation uses non-atomic `Rc` and
private exact integer storage backed by `rug::Integer`; neither is a public ABI
or a license for users to depend on backend types. Representation changes must
preserve observable allocation and COW guarantees.

## 6. Runtime spaces, not tuple phantoms

`Space<'id>` is the authoritative runtime description of:

- parameter order and IDs;
- set, domain, and range arity;
- tuple names and IDs;
- dimension names and IDs;
- nested wrapping;
- set versus map shape.

`SetSpace<'id>` and `MapSpace<'id>` are checked outer-shape witnesses. They
prevent constructing a set from a map-shaped space or vice versa without
encoding application roles, tuple names, or every dimension in Rust generic
parameters.

There is no `Dyn`, `Role`, `Fixed`, `Exact`, `Pair`, `TupleSpec`, or
`TupleSchema` parameter on object families. Dimension surgery therefore returns
the same brand-only object type while updating its runtime `Space` exactly. This
avoids conservative type weakening, generic proliferation, and duplicate typed
and dynamic APIs.

### 6.1 Dimension selectors

C's numerically aliased dimension enum is replaced by object-specific enums:

- `SpaceDim` for general space operations;
- `SetDim` for set objects;
- `MapDim` for map objects;
- `AffCoeffDim` for affine coefficient positions;
- `LocalSpaceDim` for local-space surgery;
- `SpaceTuple` for tuple metadata.

APIs should prefer semantic side-specific names such as `domain`, `range`,
`set_tuple_id`, and `range_tuple_name` over passing an untyped enum. Range
operations accept `RangeBounds<usize>` where that improves clarity and use
checked arithmetic before mutation.

### 6.2 Parameter alignment

Parameter alignment is a structural rewrite, not a boolean compatibility check.
It preserves IDs, names, coefficient columns, local-division references, nested
spaces, and deterministic order. Differently ordered named parameters may align;
unnamed or contradictory layouts may not.

Structural constructors that require an already matching witness may panic on a
violated programmer contract. General algebra over independently constructed
runtime objects treats valid but incompatible spaces or unalignable parameters
as recoverable data-dependent failure and returns a focused
`CompatibilityError`. The port does not publish both unchecked and checked twins
for every operation.

## 7. Error, abort, cancellation, and work budgets

The C global error slot is not reproduced. Each boundary uses the narrowest
useful Rust mechanism.

| Condition | Rust treatment |
|---|---|
| different context universes | compile-time brand mismatch |
| invalid index/range, wrong dimension category, wrong checked shape | `#[track_caller]` contract panic |
| invalid structural constructor input | contract panic after complete validation |
| valid but incompatible dynamic operands in general algebra | focused `Result` such as `CompatibilityError` |
| checked shape or kind refinement | `Result`, preserving the original value when useful |
| singular/rank-deficient/non-primitive matrix operation | `MatrixError` |
| parse, print, I/O, schedule, flow, AST, scan, callback failure | operation-specific `Result` |
| persistent local abort | `Context::abort`, `Context::is_aborted`, checkpoint panic |
| cross-thread token cancellation | lexical cancellation scope returning `Cancelled` |
| work-budget exhaustion | lexical work scope with a distinct typed outcome |
| internal representation inconsistency | library-bug panic |

A broad `IslError` enum is not threaded through operations that cannot fail.
Likewise, valid mathematical states such as empty sets, NaN, infinity, an
inexact closure, or absence of a witness are values, flags, or `Option`, not
library errors.

### 7.1 Cancellation

`CancelToken` is context-free, cloneable, `Send + Sync`, and sticky. Recovery is
lexically bound to its originating context:

```rust
ctx.with_cancellation(&token, |scope| run(scope))
ctx.try_with_cancellation(&token, |scope| try_run(scope))
```

`CancelScope<'id, 'scope>` cannot escape or be used with another context.
Recoverable scopes require `panic = "unwind"`; ordinary bounded structural APIs
remain available in abort builds. Private cancellation payloads are caught only
by their owning scope; arbitrary user panics preserve normal Rust behavior.

### 7.2 Work budgets

The port does not expose C's persistent `max_operations` counter. The first
unbounded tableau, PIP, normalization search, or recursive solver introduces a
lexical `WorkBudget` in the same milestone.

Fuel is charged in documented Rust semantic events such as pivots or search-node
expansion, not C allocation counts. Budget exhaustion, token cancellation, and
caller errors remain distinguishable. Nested RAII scopes restore state on every
exit, including unwinding. No placeholder budget API is published before a real
solver consumes it.

### 7.3 Context options

`ContextOptions` stores the complete selected ISL option state and starts at
C-compatible defaults. An option setter becomes active only with the algorithm
that consumes it. Before then, the getter reports the default and every setter
or consuming builder returns `InactiveOptionError`; accepting a silent no-op is
forbidden.

## 8. Concrete object lattice

The public API uses concrete Rust names matching ISL's intentionally irregular
family lattice. There is no public `Pw<T>`, `Multi<T>`, `Union<T>`, or generic
relation base class.

Primary levels include:

- `BasicSet` / `BasicMap`: one conjunction of affine constraints;
- `Set` / `Map`: finite ordered disjunctions of basic relations;
- `UnionSet` / `UnionMap`: heterogeneous collections keyed by runtime spaces;
- `Aff`, `PwAff`, `UnionPwAff`: scalar affine levels;
- `MultiAff`, `PwMultiAff`, `MultiPwAff`, `UnionPwMultiAff`,
  `MultiUnionPwAff`: distinct tuple/piece/union combinations with their actual
  ISL semantics;
- `MultiVal` and `MultiId`: map-shaped tuple values whose result length is the
  range arity and which do not acquire affine domain semantics accidentally.

Private helpers may factor storage and behavior. Public methods are implemented
only on concrete combinations for which the operation is semantically defined.
This avoids an attractive but false uniformity.

Conversions between levels are structural and explicit. They preserve the
context brand and runtime witnesses and do not normalize, solve, or reparse.
Conditional conversions use checked refinements; failed owned refinements return
the original value where continued use is likely.

## 9. Scalars, IDs, and dense storage

### 9.1 `Val`

`Val<'id>` represents normalized exact rationals, positive and negative
infinity, and NaN. It supports the C-defined arithmetic, floor/ceil/truncation,
modulo, gcd variants, powers, signs, predicates, comparisons, and primitive
conversions selected by the API inventory.

- Finite rationals are normalized with a positive denominator.
- Primitive conversions return `Option` when the value or magnitude does not
  fit.
- `sign()` returns `None` for NaN.
- `PartialOrd` returns `None` for NaN.
- Consuming and borrowed operator forms may coexist where they preserve COW and
  avoid needless copies.
- `IntoVal<'id>` accepts selected primitive integers without exposing the
  backend.
- Arbitrary precision crosses the public boundary through documented chunk
  import/export APIs, not `rug::Integer`.
- Context-only roots remain on `Context`; duplicate `Val::zero`, `Val::one`, and
  infinity aliases are not added.

### 9.2 `Id` and application data

`Id<'id>` is an interned context-local identity with an optional name and
optional opaque `IdToken`. Equality and hashing use allocation identity, not the
name. Named and anonymous IDs, and tokenized and un-tokenized IDs, remain
distinct according to their construction rules.

Core IDs never own application payloads. Applications store typed values in an
owner-controlled `HashMap<IdToken, T>` and recover them through `id.token()`.
`T` may borrow application state and has no `'static` requirement. There is no
`reset_user`, destructor callback, pointer hash, or global typemap.

Text interchange preserves supported names and structural identity but cannot
serialize an owner token or recreate application payload identity unless an
application supplies its own external protocol.

### 9.3 `IntVec` and `IntMat`

Dense storage uses exact integers and COW handles. The public surface includes
checked indexing, element updates, row/column surgery, concatenation,
reordering, normalization helpers, matrix multiplication, transpose,
inverse/solve/basis operations, and focused algebraic failures.

Zero rows, zero columns, rectangular shapes, and empty operations are first-class
cases. Shape/index contract failures occur before any mutation is published.
No backend integer or raw storage pointer is public.

## 10. Spaces, local spaces, affine rows, and constraints

### 10.1 Space algebra

The target space surface includes exact dimension counts, names and IDs, tuple
metadata, nested spaces, parameter alignment, add/insert/drop/move operations,
products and factors, wrapping, flattening, curry/uncurry, zip, reverse,
domain/range extraction, and checked set/map refinement.

Predicates such as `can_curry` accompany partially applicable transforms. A
failed consuming refinement preserves the original value through a focused
error when that is more useful than a precondition predicate.

### 10.2 Local spaces

`LocalSpace<'id>` stores a runtime `Space` plus exact local-division rows.
Divisions may be known or unknown. Every dimension operation updates both the
space and all affected coefficient columns and local references.

`LocalSpace::div` uses ISL's removal algorithm: reject invalid targets, remove
other unknown divisions in reverse order, adjust the retained index, rewrite
columns through normal surgery, and return an `Aff` with a valid known-division
layout. `LocalSpace::lifting` constructs the complete relation and floor
constraints, including the zero-division case.

Local-space intersection is structural. General relation simplification and
feasibility remain relation/solver responsibilities.

### 10.3 `Constraint` and `Aff`

`Constraint` is a typed equality or inequality over one set-shaped local space.
Its coefficient vector is exact and complete. `Aff` is an exact scalar affine
expression with denominator, constant, parameters, domain coefficients, and
local coefficients.

The target affine surface includes construction, coefficient access and update,
dimension/metadata surgery, arithmetic, floor/ceil/modulo where defined,
comparisons producing sets, pullbacks, gist/normalization operations, and exact
conversions to/from relation forms. Operations that need feasibility or
simplification use the semantic kernels in §11 rather than private substitutes.

## 11. Relation semantics and solver layers

### 11.1 Represented state

`BasicSet`, `BasicMap`, `Set`, and `Map` are persistent values over exact
constraints and local spaces. Integer/rational mode, explicit emptiness, known
facts, disjunct order, and memoized witnesses are represented deliberately.
Structural queries report represented state only; they do not pretend to answer
a missing semantic question.

Basic disjunct iterators may yield overlapping basic relations. Union order is
not automatically canonical mathematical order.

### 11.2 Exact base kernels

The next semantic layer is rooted in `BasicSet` and `BasicMap` and must provide:

- normalization and finalization;
- local-division normalization and compatibility;
- exact emptiness and feasibility;
- equality, subset, disjointness, and related predicates;
- intersection and constraint combination;
- projection and elimination;
- domain/range application and image/preimage;
- map composition;
- gist, coalescing, redundant-constraint removal, and equality detection where
  selected;
- canonical result flags, memo invalidation, COW behavior, cancellation, and
  strong failure.

`plain_*` methods remain syntactic and cheap. Semantic methods receive the
canonical public names such as `is_equal`; a similarly named method must not be
implemented with a weaker structural test.

### 11.3 Solver kernels

Native tableau, LP/ILP, PIP, basis-reduction, and recursive search kernels
provide the substrate for:

- feasibility witnesses and point sampling;
- affine and convex hulls;
- bounds and dimension extrema;
- lexicographic minima and maxima;
- optimization and counting where selected;
- transitive closure/power exactness results;
- dependence, scheduling, and polynomial algorithms.

The public API exposes mathematical outcomes, exactness flags, and focused
failure types rather than internal tableau objects unless a stable low-level use
case requires them. Algorithms do not allocate solver state when a plain
structural answer is already decisive.

### 11.4 Binary algebra and operators

Named methods define the primary set/map/affine algebra. Because runtime spaces
can be valid yet incompatible, general binary algebra returns focused
compatibility failures rather than panicking or silently aligning impossible
inputs.

Operator traits are implemented only where their failure and ownership semantics
are unambiguous. `Val` arithmetic is the model. Set/map operators are not added
merely to imitate mathematical notation if they would hide recoverable
compatibility, cancellation, or budget outcomes.

## 12. Piecewise, multi, and union algebra

Composite families retain their distinct invariants:

- piece domains match expression domains;
- pieces and elements preserve deterministic stored order;
- explicit domains are retained where the ISL family carries them;
- zero-result multis retain complete map-shaped witnesses;
- union members align parameters before insertion;
- heterogeneous unions retain a parameter-space witness even when empty;
- union keys are derived from parameter-insensitive runtime tuple structure;
- grouped union-piecewise families preserve their required two-level grouping.

The target operation lattice includes component access/replacement, arithmetic,
scaling, floor/ceil, constants, products, splices, factor operations, parameter
alignment, domain/range transforms, pullbacks, conversions, and semantic
comparisons supported by the C family.

No bare `FromIterator` constructs a context-bearing semantic union from
possibly empty input. Constructors accept an explicit context/parameter-space
witness. Hash-backed union comparison is semantic and independent of incidental
iteration order; APIs that promise ordered output maintain it explicitly.

Standard `Vec` and `HashMap` replace C containers only when empty-input context,
key equality, ordering, and callback-error semantics are preserved. A
non-ID-keyed associative family receives a specialized Rust representation if
ordinary `HashMap` cannot implement its semantic key contract.

## 13. Iteration, scanning, callbacks, and dynamic kinds

### 13.1 Materialized iteration

Immediate C `foreach` and `every` operations become standard iterators and
closure helpers. Iterators over materialized rows, pieces, members, children,
or disjuncts:

- borrow the container;
- yield borrowed data or O(1)-clone handles as appropriate;
- implement `ExactSizeIterator` only when the count is stored cheaply;
- preserve documented order;
- do not allocate a collection merely to iterate it.

Fallible immediate traversal uses `Result` and early termination uses
`ControlFlow` where useful.

### 13.2 Computed scans

Point enumeration, optimization streams, and other lazy computation are not
ordinary structural iterators. They have focused APIs that can report unbounded
input, solver failure, budget exhaustion, callback failure, or cancellation.
A baseline one-shot scan remains available without requiring unwind-only quota
support; an optional lazy iterator is lexically tied to its cancellation/work
scope and cannot escape it.

Sampling an empty set returns absence rather than forcing callers to interpret a
void point as a successful witness. The explicit `Point::void` representation
remains available where ISL data itself requires it.

### 13.3 Stored computation hooks

Callbacks invoked later by AST generation, AST printing, low-level flow, or
similar computations are not hidden inside cloneable core handles. They live in
lifetime-bearing sidecars passed explicitly to the computation:

```rust
AstBuildCallbacks<'id, 'cb, E>
AstPrintCallbacks<'id, 'cb, E>
```

A sidecar may borrow stack state and same-context values. `&mut` access prevents
accidental re-entry of one `FnMut` sidecar. Plain and fallible callbacks compose;
callback errors remain distinguishable from library computation errors.
Arbitrary Rust panics unwind normally through native code and are not converted
into callback errors.

AST print callbacks receive a borrowed active-printer façade and return an
action such as `Handled` or `UseDefault`. They do not return an allocated
`Option<String>`, because that would lose indentation, macro state, nested
default printing, and writer errors.

### 13.4 Dynamic kind refinement

Schedule and AST kinds use two complementary APIs:

- borrowed enum views for inspection without cloning;
- owned enums/newtypes for kind-specific consuming transformations.

A failed owned downcast returns `KindDowncastError` containing the original
value, expected kind, and actual kind. There is no subclass hierarchy and no
lossy `Option` downcast for owned values.

## 14. Flow, scheduling, AST, polynomial, and derived engines

### 14.1 Dependence and flow

`UnionAccessInfo` is a persistent builder/state value rooted in a sink
`UnionMap`; `UnionFlow` is the computed result shape. The target engine computes
must/may dependences and no-source relations with exact ISL semantics.

The modern union API is primary, but semantic capability from C's lower-level
flow path is not discarded merely because its wrapper names are obsolete.
Caller-defined source order, source records/tokens, and restrictions are exposed
through a one-shot Rust API with borrowed closures or records. Core flow handles
do not store raw callback pointers or application-owned erased payloads.

Flow computation returns a focused error for valid inputs that cannot be
processed, plus normal cancellation/budget outcomes from the active scope.

### 14.2 Scheduling

`Schedule`, `ScheduleConstraints`, and schedule-node refinements are persistent
values. The existing zipper/cursor is the algorithm-facing edit primitive:
navigation consumes and returns a cursor rooted in the same whole schedule.
Kind-specific methods live on owned refinements such as `BandNode`.

The target scheduler consumes constraints and produces a schedule or a focused
`ScheduleError`. It activates scheduler options only as each option is consumed.
Path sugar, edit batches, and declaration records may be added as thin lowering
layers but cannot define a second tree representation.

### 14.3 AST generation and emission

`AstExpr`, `AstNode`, `AstBuild`, and `AstPrintOptions` preserve every supported
kind and represented field. The target generator builds ASTs from schedules or
schedule maps, supports lifetime-bearing build callbacks, and reports AST-build
and callback errors separately.

AST emission is distinct from AST generation and from general ISL object
printing. Default AST syntax and explicit C syntax are separate formats.
Callback-aware emission receives the active printer state and supports nested
default printing without intermediate strings.

### 14.4 Polynomial families

The `polynomial` feature contains the concrete quasi-polynomial, fold,
piecewise, and union representations. The target engine adds exact evaluation,
substitution, simplification, bounds, comparison, and optimization backed by
relation and solver kernels. Fold kind, domains, parameter alignment, and zero
or empty witnesses remain explicit.

`QPolynomialNodeKind` is re-exported from the crate root with every other public
return type. Future public methods must not expose unnameable private-module
types.

### 14.5 Derived results

`FixedBox`, `StrideInfo`, `Vertices`, `Vertex`, `Cell`, and related values have
stable result shapes independent of whether their producing algorithms exist.
The target relation/solver milestones add the native computations that produce
them. Invalid, empty, or unavailable results use an explicit validity state,
`Option`, or focused error according to the C semantic contract; placeholder
objects are forbidden.

## 15. Text parsing, printing, and `stream`

Text is an interchange surface, not the representation and not an algebra
implementation shortcut. Parsing, default formatting, multi-format printing,
AST emission, and heterogeneous dispatch are distinct capabilities that may be
activated in dependency order.

### 15.1 Typed parsing

Typed parsing is explicit-context because every result belongs to one universe.
The intended shape is:

```rust
pub trait Parse<'id>: private::Sealed { /* private parse hook */ }

impl<'id> Context<'id> {
    pub fn parse<T: Parse<'id>>(&self, input: &str)
        -> Result<T, ParseError>;

    pub fn parse_prefix<'a, T: Parse<'id>>(&self, input: &'a str)
        -> Result<(T, &'a str), ParseError>;
}
```

`parse` is strict and rejects non-whitespace trailing input. `parse_prefix`
consumes exactly one value and returns the exact suffix. `ParseError` carries a
focused category and useful source position/context without using a context
error slot.

The grammar must support arbitrary integers, rationals, infinities, NaN, nested
spaces, parameter and tuple IDs, known and unknown divisions, rational relation
mode, empty witnesses, piece/fold/kind tags, schedules and YAML-like families
selected for the milestone, comments, whitespace, quoting, and escaping.
Parsing does not normalize, coalesce, sample, solve, or otherwise perform work
outside the source constructor contract.

### 15.2 The `stream` feature

`stream` gates heterogeneous one-value dispatch for tools that accept multiple
ISL object kinds. It replaces C's `isl_obj` vtable with a closed Rust sum type:

```rust
#[cfg(feature = "stream")]
pub enum Value<'id> {
    Val(Val<'id>),
    Set(Set<'id>),
    Map(Map<'id>),
    UnionSet(UnionSet<'id>),
    UnionMap(UnionMap<'id>),
    Schedule(Schedule<'id>),
    // every selected dynamically readable family
}
```

The canonical entry points are context-rooted strict and prefix parsers for
`Value<'id>`. A caller pattern-matches the concrete variant; there are no
untyped pointers or public vtables.

The initial feature does **not** expose C's lexer token types, keyword table,
pushback stack, `FILE *` ownership, or YAML state machine as public API. Rust
`Read`/`BufRead` adapters may feed the same parser when a real streaming consumer
requires them. Public tokenization is added only for an independent consumer,
not for C surface-count parity.

The existing empty Cargo feature is a reservation only. It is not considered
implemented until `Value<'id>` and its tested dispatch surface exist.

### 15.3 Printing

Default semantic formatting and tool-grade output are separate:

- `Display` is implemented only where one infallible, documented family-default
  representation exists.
- `Debug` is diagnostic and is not a stable interchange format.
- A sealed `Printable` contract and `Printer<'id, W: io::Write>` provide explicit
  formats, YAML/block/flow style, writer errors, and callback-aware AST output.
- String output uses a private UTF-8 accumulator and returns `String` only after
  successful completion.
- Empty slices are printable only through an existing context-bearing printer or
  another explicit witness.
- There is no `dump` API that writes implicitly to stderr.

Default format is family-specific. Mathematical sets/maps/affine objects use
normal ISL syntax; schedules, fixed boxes, access-info/flow objects, schedule
nodes, and AST families follow their documented default formats. Explicit C AST
output uses a named format or `to_c_string`, not `Display` by assumption.

Output order is compared semantically only where ISL leaves it unspecified.
Schedule sequence order, AST order, YAML structure, and generated C text remain
observable.

### 15.4 Interchange limits

Text can reconstruct mathematical state in another context but does not preserve
owner tokens, application payloads, pointer identity, memo caches, cancellation
state, or objects with no selected parser. Text APIs never implement numeric
conversion, equality, alignment, dimension surgery, union insertion, or any
other semantic operation internally.

## 16. Concurrency and parallelism

All context-bearing handles are `!Send + !Sync`. This follows from non-atomic
COW, context-local mutable state, interning, and memo caches. Generative branding
proves identity but does not add synchronization.

Independent contexts may execute on separate threads by creating each context
inside its worker. `CancelToken` is the deliberate context-free `Send + Sync`
exception. The Rust API intentionally does not expose C's possible whole-context
thread transfer because clonable `Rc` graphs cannot prove universe-wide unique
ownership.

Future parallelism belongs at deterministic algorithm boundaries over genuinely
independent work. Possible implementation tools include private context-free
math cores and explicit export/import records for expensive kernels. The public
API does not add an `Arc` object lattice, lock every context, or promise
fine-grained parallel mutation before sequential semantics match C.

## 17. Naming and mechanical mapping

### 17.1 Naming

- Remove the `isl_<type>_` prefix.
- Drop `get_` for ordinary getters.
- Retain semantic `is_`, `has_`, `can_`, and `plain_` distinctions.
- Use one canonical public name and receiver placement.
- Use Rust keywords and standard trait names only where their semantics match.
- Use `usize` for dimensions and indexes; reject C signed-error sentinels.
- Use `RangeBounds<usize>` for coherent ranges and checked arithmetic internally.
- Return `Option<usize>` for searches where absence is ordinary.
- Return tuples or named result structs instead of C out-parameters.
- Use `Option<T>` instead of `isl_maybe_*` wrappers.
- Use iterators and closures instead of immediate callback/user-pointer pairs.
- Do not add aliases solely to preserve an earlier Rust proposal.

### 17.2 Operation mapping

For every public C candidate:

1. determine whether it expresses unique semantic capability;
2. identify the owning Rust family and canonical receiver;
3. map ownership to consuming values or borrows;
4. derive context from the receiver or richest witness;
5. assign runtime shape validation and parameter alignment;
6. classify contract failure, recoverable error, mathematical absence, and
   cancellation/budget behavior separately;
7. define ordering, canonicalization, COW, and allocation behavior;
8. define same-source C proof, including exceptional and zero-sized inputs;
9. implement one canonical method or record an explicit replacement/exclusion.

### 17.3 Deliberate replacements and omissions

The complete port does not expose:

- `_copy`, `_free`, raw reference counts, or null-object propagation;
- C list/maybe wrappers when Rust containers preserve all semantics;
- deprecated functions superseded by current ISL operations;
- the raw context error slot or `on_error` policy;
- persistent `max_operations` accounting;
- ID user pointers, `reset_user`, or C pointer hashes;
- redundant `_si`, `_ui`, and `_val` overload families;
- duplicate context-only root constructors;
- public C implementation structs or generic template cores.

An obsolete wrapper may be removed while its unique capability is retained in a
more idiomatic API. Low-level flow customization and specialized associative
semantics are examples where dropping the C wrapper must not drop behavior.

## 18. Capability roadmap

Work proceeds by semantic dependency, not by C file order.

### 18.1 Completed foundation

The foundation consists of generative context branding, exact values and IDs,
options/cancellation scaffolding, SCC helpers, spaces, local spaces and local
divisions, integer vectors/matrices, constraints and structural relations,
affine/multi-value models, persistent piecewise/union containers, schedule/AST/
flow/polynomial result shapes, dynamic kind refinement, declaration sugar, and
COW/feature/compile-time proof.

The exact closed inventory is `rust-v3/substrate-checklist.json`; this section is
not a substitute for status evidence.

### 18.2 Relation and affine semantics

Implement exact `BasicSet`/`BasicMap` kernels, then lift them to `Set`, `Map`, and
affine operations. Close a selected inventory completely, including semantic
queries, intersection, projection, composition, image/preimage, normalization,
local divisions, canonical results, compatibility failures, COW, cancellation,
and C differential fixtures.

### 18.3 Composite algebra

Complete piecewise, multi, and union operation lattices after their base
relations and affine expressions are semantic. Preserve explicit witnesses,
parameter alignment, deterministic stored order, and semantic union comparison.

### 18.4 Solvers and work budgets

Introduce tableau/PIP/search kernels and lexical `WorkBudget` together. Add
sampling, hulls, extrema, lexicographic optimization, bounds, and other
solver-backed operations only with exact outcomes and cancellation/budget proof.

### 18.5 Engines

In dependency order:

1. flow/dependence computation, including low-level ordering/restriction
   capability;
2. schedule synthesis;
3. schedule-to-AST generation;
4. AST emission and callback-aware formatting;
5. polynomial evaluation/bounds/optimization and derived geometric algorithms.

### 18.6 Text interchange

Activate typed parsing, family-correct output, explicit printers, and optional
`stream::Value` only after their selected breadth and corpus are fixed. Text is
not a prerequisite for native algebra and cannot be used to shortcut it.

### 18.7 Ergonomics and performance

After semantic parity, add only consumer-driven convenience layers: declaration
records, path sugar, admitted parameter-universe witnesses, specialized
containers, context-free kernel boundaries, or deterministic parallelism. Every
layer lowers to the same canonical values and algorithms.

### 18.8 Representative complete pipeline

The completed API should support one branded, allocation-conscious pipeline
without tuple phantoms or text-based internal conversions. This sketch is
representative; exact error composition belongs to the engine milestones.

```rust,ignore
fn generate(input: &Input, state: &mut State) -> Result<String, GenerateError> {
    Context::with(|ctx| {
        let reads: UnionMap<'_> = ctx.parse(input.reads())?;
        let writes: UnionMap<'_> = ctx.parse(input.writes())?;
        let initial: UnionMap<'_> = ctx.parse(input.initial_schedule())?;
        let domain: UnionSet<'_> = ctx.parse(input.domain())?;
        let parameter_context: Set<'_> = ctx.parse(input.parameter_context())?;

        let flow = UnionAccessInfo::from_sink(reads)
            .set_must_source(writes)
            .set_schedule_map(initial)
            .compute_flow()?;
        let dependences = flow.must_dependence();

        let schedule = ScheduleConstraints::on_domain(domain)
            .set_validity(dependences.clone())
            .set_proximity(dependences)
            .compute_schedule()?;

        let mut callbacks = AstBuildCallbacks::fallible()
            .try_at_each_domain(|node, build| annotate(node, build, state));
        let tree = AstBuild::from_context(parameter_context)
            .try_node_from_schedule_with(schedule, &mut callbacks)?;

        let mut output = Vec::new();
        tree.write_to(&mut output, Format::C)?;
        Ok(String::from_utf8(output).expect("AST C output is UTF-8"))
    })
}
```

Every ISL value in the pipeline has one inferred `'id`; application state stays
borrowed by an explicit callback sidecar; only the context-free generated string
leaves `Context::with`.

## 19. Verification contract

### 19.1 Operation proof

Every C-defined operation family requires:

- direct review of the checked-in C implementation;
- a Rust observable-contract test;
- same-source C differential cases for normal, exceptional, and zero-sized
  inputs;
- complete space, metadata, coefficient, local-division, flag, and result-order
  comparison where applicable;
- COW unique-reuse and shared-isolation checks;
- atomic-failure checks for multi-step mutations;
- cancellation and budget checks for long-running work;
- feature-specific build and test coverage.

An algebraic identity test supplements but does not replace C differential
proof. A similarly named method or one green representative case does not close
an inventory row.

### 19.2 Compile-time proof

Compile-pass and compile-fail suites cover:

- context non-escape and invariance;
- mixed-context rejection for every major family;
- allowed pure cross-brand comparisons;
- `!Send + !Sync` handles and `Send + Sync` cancellation tokens;
- feature-gated type availability;
- kind refinement and non-lossy downcasts;
- absence of removed constructors, aliases, and tuple-phantom APIs.

### 19.3 Text proof

Text milestones use three distinct modes:

1. parser compatibility against selected original ISL and PolyLib inputs;
2. semantic differential comparison after C and Rust parse/reparse;
3. exact golden output for formats where ordering and bytes are observable.

Malformed input, arbitrary-size values, nested spaces, unknown divisions,
rational mode, empty witnesses, escaping, schedules, AST defaults versus C
format, callback printing, dynamic `Value` dispatch, and cross-context identity
loss are explicit cases. Production code never links to or invokes C.

## 20. Final architectural commitments

1. `Context::with` is the only safe context constructor.
2. Every context-bearing value is invariantly branded and owns its context path.
3. Public handles are persistent O(1)-clone COW values.
4. Runtime `Space` metadata is authoritative; there is no tuple-phantom lattice.
5. Context-only roots live on `Context`; richer witnesses own their constructors.
6. Concrete ISL families remain concrete; private sharing does not force a false
   generic public lattice.
7. Structural contract failures panic; data-dependent computation failures use
   focused results.
8. General algebra preserves recoverable compatibility failures.
9. Cancellation and solver fuel are lexical and distinct.
10. IDs use context-local identity and owner-managed tokens, never embedded user
    payloads.
11. Standard Rust containers replace C plumbing only when semantic behavior is
    preserved.
12. Borrowed views inspect dynamic kinds; owned refinements transform them and
    preserve failed values.
13. Schedule, flow, AST, polynomial, and derived model types do not imply their
    engines are implemented.
14. Typed parsing is context-rooted; `stream` means optional heterogeneous
    `Value<'id>` dispatch, not a public C lexer port.
15. Printing is writer-aware and family-format-aware; implicit `dump` APIs are
    excluded.
16. All context-bearing handles remain `!Send + !Sync`; parallelism occurs only
    across explicit independent boundaries.
17. No production path depends on C, text round trips, placeholders, or weaker
    semantic substitutes.
18. Each milestone closes an explicit inventory with same-source C evidence
    before its surface is called complete.
