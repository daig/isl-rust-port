# Complete the relation and affine semantic kernels

**Role:** named milestone completion contract
**Rust baseline:** `a4545670` (`fix: close substrate review edge cases`)  
**Machine inventory:** `rust-v3/relation-affine-checklist.json`  
**Inventory rows:** 282  
**C-symbol selection fingerprint:** `e41532104ae8de78977802224745dacb3452437679d87c1eca4f70fbd70d468c`  
**Immutable API mapping fingerprint:** `268a333112ed58cf07c8a4a3f8e4b91c5ed01e5af91c82095462b4b90e1b6296`

## 1. Mission

Turn the existing persistent relation and affine representations into exact native
ISL operations. The completed milestone must provide C-faithful `Constraint`,
`Aff`, `BasicSet`, `BasicMap`, `Set`, and `Map` semantics without text
round-trips, production C linkage, bounded-enumeration substitutes, or
representative-only API coverage.

This document is executable only while `rust-v3/README.md` names it as the active
milestone. Complete its work packets in dependency order and continue through
every completion gate. A green packet, a plausible algebraic identity, or an
already-existing method is not a stopping point.

## 2. Definition of complete

The milestone is complete only when all of the following hold simultaneously:

1. Every one of the 282 frozen rows in
   `rust-v3/relation-affine-checklist.json` has status `done`.
2. Every semicolon-separated Rust item named by a row is implemented and proven;
   one implemented overload does not close the row.
3. The clean-cutover API and error contracts in this document are the actual
   public API; no compatibility aliases or unchecked twins remain.
4. Semantic queries are exact for integer and rational relations, including
   local divisions. Structural `plain_*` queries remain visibly distinct.
5. Valid but incompatible dynamic operands return `CompatibilityError`; contract
   panics are restricted to the programmer errors listed below.
6. The first unbounded feasibility machinery consumes the lexical `WorkBudget`
   introduced by this milestone and observes cancellation.
7. Same-source C differential proof covers every inventory row, including normal,
   exceptional, zero-dimensional, metadata, local-division, and rational cases.
8. COW unique-reuse, shared-isolation, memo invalidation, strong failure, feature,
   compile-time, and documentation gates pass.
9. Production Rust contains no C dependency, parser/printing shortcut, stub,
   placeholder, finite search bound, or fake fallback.

Anything less is incomplete. Do not relabel a subset as a first version or defer
an in-inventory row without amending this contract and its fingerprint.

## 3. Authority and comparison rules

Use this authority order when sources disagree:

1. This contract's explicit Rust API, scope, ownership, error, and completion
   decisions.
2. `rust-v3/relation-affine-checklist.json` for the closed positive C-symbol
   inventory.
3. `rust-port-api-design.md`, especially §§6.2, 7, 10.3, 11, 17, and 19, for the
   settled native Rust architecture.
4. The `rust-v3/` implementation at baseline `a4545670` for unaffected current
   signatures, context branding, persistent COW storage, selectors, and feature
   boundaries.
5. Public declarations in `include/isl/{constraint,aff,set,map}.h` for C operation
   shape and the checked-in C implementation for inherited semantics, edge
   cases, canonical results, and operation direction.
6. `rust-port-ledgers/api.tsv` only as a candidate inventory aid. Its
   `component` and `oracle_id` fields help form coherent proof groups but neither
   establishes dependency order, project status, or completion.

The checked-in C implementation is the semantic oracle. A different native
algorithm is allowed only when every observable result required here matches C.
A Rust-only identity, parser comparison, or existing green test is insufficient.

Primary C implementation anchors are:

| Concern | C sources |
|---|---|
| Constraints and affine rows | `isl_constraint.c`, `isl_aff.c` |
| Relation storage, composition, projection, and local divisions | `isl_map.c` |
| Normalization, gist, equalities, and redundancy | `isl_map_simplify.c` |
| Set/map subtraction and disjointification | `isl_map_subtract.c`, related templates |
| Exact feasibility and integer reasoning | `isl_tab.c`, `isl_tab_pip.c`, `isl_ilp.c`, related tableau sources |
| Parameter and tuple compatibility | `isl_space.c`, relation checks in the files above |

## 4. Frozen scope

### 4.1 Positive inventory

The checklist is the complete positive scope. It contains one row per selected C
symbol with fields

```text
packet, c_symbol, rust_type, rust_item, proof, status
```

At contract creation all rows are `todo`, including rows for methods that already
exist. Existing code earns `done` only after direct C review and all row proof.

`proof` is frozen per row and records that row's minimum proof profile. Every
packet requires `impl+unit+c-differential+cow+strong-failure`; packet-3 rows
additionally encode `cancellation+budget`. Independently, every operation path
that reaches a work charge or checkpoint must satisfy the cancellation and
budget cases in §9.2, including such paths first closed in packet 2. These gates
are conjunctive; the path-level requirement does not alter the frozen packet-2
proof strings or inventory fingerprint.

The inventory is distributed as follows:

| Packet | Focus | Rows |
|---:|---|---:|
| 1 | `Constraint` and scalar `Aff` | 80 |
| 2 | Basic relation canonical core | 40 |
| 3 | Exact semantic predicates | 35 |
| 4 | Basic relation algebra and composition | 28 |
| 5 | `Set` and `Map` semantic lift | 84 |
| 6 | Affine/relation bridges and lifted composition | 15 |
| **Total** | | **282** |

| Rust family | Rows |
|---|---:|
| `Constraint` | 25 |
| `Aff` | 60 |
| `BasicSet` | 36 |
| `BasicMap` | 44 |
| `Set` | 51 |
| `Map` | 66 |

`selection_sha256` hashes the ordered `c_symbol` values joined with `\n`.
`inventory_sha256` hashes each row's immutable first five fields, joined within
a row by `\t` and between rows by `\n`; `status` is deliberately omitted.
Reordering or changing any immutable field requires an explicit contract
amendment and updated applicable fingerprints. Status changes alter neither.

### 4.2 Explicitly outside this milestone

The following are deferred even when a related C function exists:

- parsing, `to_str`, `dump`, semantic `Display`, printers, and stream dispatch;
- piecewise, multi-piecewise, union, and polynomial operation lattices;
- public sampling, point enumeration, hulls, bounds, extrema, lexicographic
  optimization, counting, basis reduction, and solution-set APIs;
- transitive closure, powers, reachability, and derived geometry;
- flow, scheduling, AST generation/emission, and option activation for those
  engines;
- public tableau, LP, ILP, or PIP implementation objects;
- parameter binding/unbinding convenience not present in the checklist;
- C list/maybe wrappers, callback/user-pointer pairs, copy/free/reference-count
  functions, hashes of C representations, and raw error-slot behavior;
- duplicate affine roots taking a `Space` when the canonical `LocalSpace` root
  carries the same capability;
- BasicSet-returning affine comparison helpers when the selected public
  Set-returning comparison is canonical;
- broad relation metadata or convenience parity not named by the positive
  inventory.

These are milestone exclusions, not permanent port exclusions. Do not implement
them opportunistically in this session.

## 5. Cross-cutting public contracts

### 5.1 Signature authority

For a selected item already public at baseline `a4545670`, retain its signature
unless this contract explicitly replaces it. For a missing item, the declarations
and family rules below are exact. The notation

```text
Compat<T> = Result<T, CompatibilityError<'id>>
```

is used only to shorten this document; do not export a `Compat` alias.

All constructors and structural edits validate every argument before mutating a
unique COW core. Index/range overflow, an inapplicable selector, a wrong checked
shape, a malformed structural constructor, or violation of a documented
`can_*` precondition is a `#[track_caller]` contract panic. Valid but incompatible
runtime operands are not contract violations.

### 5.2 Compatibility errors

Add and re-export this exact focused error surface:

```rust,ignore
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum CompatibilityKind {
    ParameterAlignment,
    Space,
    LocalSpace,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompatibilityError<'id> {
    // private fields: kind plus cheap owned clones of both runtime spaces
}

impl<'id> CompatibilityError<'id> {
    pub fn kind(&self) -> CompatibilityKind;
    pub fn left_space(&self) -> &Space<'id>;
    pub fn right_space(&self) -> &Space<'id>;
    pub fn into_spaces(self) -> (Space<'id>, Space<'id>);
}
```

`CompatibilityError` implements `Display` and `std::error::Error`. It never
stores formatted text in place of spaces.

Use `ParameterAlignment` when differently ordered parameters cannot be aligned,
`Space` when endpoint/nested tuple shapes cannot satisfy the operation equation,
and `LocalSpace` when an operation requiring exact local rows cannot merge or
match them. Compile-time context branding continues to reject different context
universes.

### 5.3 Lexical work budgets

Packet-2 canonicalization and existential-elimination operations are the first
unbounded native solver consumers; packet 3 is the first packet centered on
public semantic predicates. This milestone therefore also adds and re-exports:

```rust,ignore
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct WorkBudget { /* private limit */ }

impl WorkBudget {
    pub const fn new(limit: u64) -> Self;
    pub const fn limit(self) -> u64;
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct BudgetExceeded { /* private limit and consumed count */ }

impl BudgetExceeded {
    pub const fn limit(self) -> u64;
    pub const fn consumed(self) -> u64;
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum WorkScopeError<E> {
    Exhausted(BudgetExceeded),
    User(E),
}

pub struct WorkScope<'id, 'scope> { /* private, invariant scope */ }

impl<'id> WorkScope<'id, '_> {
    pub fn context(&self) -> &Context<'id>;
    pub fn remaining(&self) -> u64;
    pub fn checkpoint(&self);
}

impl<'id> Context<'id> {
    #[cfg(panic = "unwind")]
    pub fn with_work_budget<T>(
        &self,
        budget: WorkBudget,
        f: impl for<'scope> FnOnce(&'scope WorkScope<'id, 'scope>) -> T,
    ) -> Result<T, BudgetExceeded>;

    #[cfg(panic = "unwind")]
    pub fn try_with_work_budget<T, E>(
        &self,
        budget: WorkBudget,
        f: impl for<'scope> FnOnce(
            &'scope WorkScope<'id, 'scope>,
        ) -> Result<T, E>,
    ) -> Result<T, WorkScopeError<E>>;
}
```

`BudgetExceeded` and `WorkScopeError<E>` implement `Display`; they implement
`std::error::Error` when their generic bounds permit it. A zero budget fails
before the first charged event. `consumed` includes the event that crossed the
limit.

Charges are Rust semantic events, not C operation counts:

- one charge per tableau pivot;
- one charge per integer branch/search node;
- one charge per generated Fourier-Motzkin inequality pair;
- one charge per disjunct pair entering an exact semantic binary test or
  composition.

Implementation comments at each charge site name the event. A charge increments
every active budget and exhausts when `consumed > limit`. If one event crosses
multiple limits, the outermost exhausted scope wins; an inner scope must not
swallow an outer cap. Each scope catches only its own private exhaustion payload
and restores its frame on every exit. `remaining` is the saturating
`limit - consumed`.

At a combined checkpoint/charge site, cancellation and sticky abort are checked
before charging, so cancellation wins a coincident event. Cancellation and
budget payloads remain separate. Operations are unlimited when no work scope is
active. Recoverable work scopes, like cancellation scopes, are available only
with unwind panics; ordinary operations continue to compile under
`panic=abort`.

### 5.4 General ownership and operator rules

- Transformations consume owned handles and may reuse uniquely owned COW cores.
- Queries borrow.
- General binary affine/relation transforms return `Compat<T>` after named
  parameter alignment and runtime tuple validation.
- General binary semantic predicates return `Compat<bool>`; incompatibility is
  not silently reported as `false`.
- Structural constructors such as `BasicSet::add_constraint` continue to require
  an already identical local-space witness and panic on violation.
- Do not implement `Add`, `Sub`, `Mul`, `Div`, `BitAnd`, or `BitOr` for dynamic
  affine/set/map algebra because those traits cannot report compatibility.
- `Neg<Output = Aff<'id>>` is permitted because it is total and infallible.
- No borrowed operator matrix is added merely to avoid writing `.clone()`.

### 5.5 Parameter alignment

Binary algebra first takes the exact-order fast path. Otherwise it constructs the
same named-parameter union/order as C and rewrites both operands before semantic
work. Alignment preserves IDs, names, coefficient columns, division references,
nested tuple metadata, flags, and deterministic member order.

Unnamed parameters are compatible when the complete parameter layouts already
match positionally. They are not guessed, renamed, or reordered. Duplicate names,
contradictory IDs, or an order that cannot be established produce
`CompatibilityKind::ParameterAlignment` before either operand is mutated.

### 5.6 Plain versus semantic names: mandatory clean cutover

| Baseline surface | Required surface |
|---|---|
| `BasicSet::is_explicit_empty` | remove; use `plain_is_empty` for the stored flag and `is_empty` for exact feasibility |
| `BasicMap::is_explicit_empty` | same cutover |
| `Constraint::plain_is_equal` | rename to the selected canonical `is_equal`; constraint row equality is structural, so a second public spelling adds no capability |
| baseline `BasicSet::is_universe` / `BasicMap::is_universe` syntactic behavior | move the syntactic test to `plain_is_universe`; canonical `is_universe` becomes semantic |
| baseline `Set::is_empty` / `Map::is_empty` disjunct-count behavior | move to `plain_is_empty`; canonical `is_empty` becomes semantic |
| no-argument `Set::is_disjoint` / `Map::is_disjoint` fact query | rename to `disjuncts_are_known_disjoint`; canonical `is_disjoint(&self, other)` is semantic |
| public `remove_*` raw coefficient-column deletion | replace with the selected C `remove_dims` semantics; raw surgery becomes crate-private |
| `Aff::denominator() -> Option<Val>` | `Aff::denominator() -> Val`; NaN affine values return `Val::nan()` as C does |

Migrate every caller and test. Leave no deprecated alias or compatibility shim.

## 6. Selected public API

The blocks below define the missing/changed signatures. Existing baseline
constructors, raw coefficient-vector accessors, and already-selected surgery
methods not repeated here retain their baseline signatures and acquire the
semantics/proof attached to their checklist rows.

The retained selected baseline surface is explicit: affine
`add_params`/`add_domain_dims`/`add_local_divs`,
`insert_params`/`insert_domain_dims`/`insert_local_divs`,
`drop_params`/`drop_domain_dims`/`drop_local_divs`,
`move_params_to_domain`, `move_domain_to_params`, `domain_reverse`, and
`is_rational`; relation `from_basic_set`, `from_basic_map`, `n_basic_set`,
`n_basic_map`, `basic_sets`, and `basic_maps`; and `Neg::neg`. These names are
inventory work, not documentation shorthand for unselected overloads.

### 6.1 `Constraint`

```rust,ignore
impl<'id> Constraint<'id> {
    pub fn equality(local_space: LocalSpace<'id>, coefficients: IntVec<'id>) -> Self;
    pub fn inequality(local_space: LocalSpace<'id>, coefficients: IntVec<'id>) -> Self;
    pub fn equality_from_aff(aff: Aff<'id>) -> Self;
    pub fn inequality_from_aff(aff: Aff<'id>) -> Self;

    pub fn ctx(&self) -> &Context<'id>;
    pub fn space(&self) -> &Space<'id>;
    pub fn local_space(&self) -> &LocalSpace<'id>;
    pub fn dim(&self, dimension: LocalSpaceDim) -> usize;
    pub fn total_dim(&self) -> usize;
    pub fn dim_name(&self, dimension: LocalSpaceDim, position: usize) -> Option<&str>;
    pub fn constant(&self) -> Val<'id>;
    pub fn coefficient(&self, dimension: LocalSpaceDim, position: usize) -> Val<'id>;
    pub fn local_div(&self, position: usize) -> Aff<'id>;
    pub fn aff(&self) -> Aff<'id>;
    pub fn bound(&self, dimension: LocalSpaceDim, position: usize) -> Aff<'id>;

    pub fn set_constant(self, value: impl IntoVal<'id>) -> Self;
    pub fn set_coefficient(
        self,
        dimension: LocalSpaceDim,
        position: usize,
        value: impl IntoVal<'id>,
    ) -> Self;
    pub fn negate(self) -> Self;

    pub fn involves_dims(
        &self,
        dimension: LocalSpaceDim,
        range: impl RangeBounds<usize>,
    ) -> bool;
    pub fn is_equality(&self) -> bool;
    pub fn is_div_constraint(&self) -> bool;
    pub fn is_lower_bound(&self, dimension: LocalSpaceDim, position: usize) -> bool;
    pub fn is_upper_bound(&self, dimension: LocalSpaceDim, position: usize) -> bool;
    pub fn is_equal(&self, other: &Self) -> bool;
    pub fn plain_cmp(&self, other: &Self) -> Ordering;
    pub fn cmp_last_non_zero(&self, other: &Self) -> Ordering;
}
```

Constraint coefficients are integral. A constraint may be set- or map-shaped,
matching `BasicSet`, `BasicMap`, and the clarified API-design §10.3. Setters
panic on non-integral values after
validating without mutation. Ordering methods require compatible local spaces
and panic otherwise.

`aff`, `bound`, and `local_div` require a set-shaped local space so `Aff` remains
set-shaped. `bound` additionally requires a nonzero target coefficient;
`local_div` requires an in-range known target and removes other unknown
divisions through the canonical local-space path. `equality_from_aff` and
`inequality_from_aff` reject NaN. `negate` accepts inequalities only and follows
C's integer offset rule; it is not coefficient-wise sign flipping guessed from
algebra.

### 6.2 `Aff`

```rust,ignore
impl<'id> Aff<'id> {
    pub fn zero_on_domain(local_space: LocalSpace<'id>) -> Self;
    pub fn nan_on_domain(local_space: LocalSpace<'id>) -> Self;
    pub fn constant_on_domain(
        local_space: LocalSpace<'id>,
        value: impl IntoVal<'id>,
    ) -> Self;
    pub fn variable_on_domain(
        local_space: LocalSpace<'id>,
        dimension: AffCoeffDim,
        position: usize,
    ) -> Self;
    pub fn param_on_domain(space: SetSpace<'id>, id: impl IntoIdArg<'id>) -> Self;

    pub fn ctx(&self) -> &Context<'id>;
    pub fn local_space(&self) -> &LocalSpace<'id>;
    pub fn domain_space(&self) -> SetSpace<'id>;
    pub fn function_space(&self) -> MapSpace<'id>;
    pub fn function_local_space(&self) -> LocalSpace<'id>;
    pub fn dim(&self, dimension: AffCoeffDim) -> usize;
    pub fn total_dim(&self) -> usize;
    pub fn dim_name(&self, dimension: AffCoeffDim, position: usize) -> Option<&str>;
    pub fn find_dim_by_name(&self, dimension: AffCoeffDim, name: &str) -> Option<usize>;
    pub fn denominator(&self) -> Val<'id>;
    pub fn constant(&self) -> Val<'id>;
    pub fn coefficient(&self, dimension: AffCoeffDim, position: usize) -> Val<'id>;
    pub fn coefficient_sign(&self, dimension: AffCoeffDim, position: usize) -> Ordering;
    pub fn local_div(&self, position: usize) -> Aff<'id>;
    pub fn involves_dims(
        &self,
        dimension: AffCoeffDim,
        range: impl RangeBounds<usize>,
    ) -> bool;
    pub fn involves_locals(&self) -> bool;
    pub fn is_constant(&self) -> bool;
    pub fn is_nan(&self) -> bool;
    pub fn plain_is_zero(&self) -> bool;
    pub fn plain_is_equal(&self, other: &Self) -> bool;

    pub fn set_constant(self, value: impl IntoVal<'id>) -> Self;
    pub fn set_coefficient(
        self,
        dimension: AffCoeffDim,
        position: usize,
        value: impl IntoVal<'id>,
    ) -> Self;
    pub fn add_constant(self, value: impl IntoVal<'id>) -> Self;
    pub fn add_coefficient(
        self,
        dimension: AffCoeffDim,
        position: usize,
        value: impl IntoVal<'id>,
    ) -> Self;
    pub fn set_dim_id(
        self,
        dimension: AffCoeffDim,
        position: usize,
        id: impl IntoIdArg<'id>,
    ) -> Self;
    pub fn set_dim_name(
        self,
        dimension: AffCoeffDim,
        position: usize,
        name: impl IntoName,
    ) -> Self;
    pub fn set_domain_tuple_id(self, id: impl IntoIdArg<'id>) -> Self;
    pub fn align_params(self, model: &Space<'id>) -> Compat<Self>;

    pub fn add(self, other: Self) -> Compat<Self>;
    pub fn sub(self, other: Self) -> Compat<Self>;
    pub fn mul(self, other: Self) -> Compat<Self>;
    pub fn div(self, other: Self) -> Compat<Self>;
    pub fn neg(self) -> Self;
    pub fn scale(self, value: impl IntoVal<'id>) -> Self;
    pub fn scale_down(self, value: impl IntoVal<'id>) -> Self;
    pub fn floor(self) -> Self;
    pub fn ceil(self) -> Self;
    pub fn mod_floor(self, modulus: impl IntoVal<'id>) -> Self;

    pub fn eq_set(self, other: Self) -> Compat<Set<'id>>;
    pub fn ne_set(self, other: Self) -> Compat<Set<'id>>;
    pub fn le_set(self, other: Self) -> Compat<Set<'id>>;
    pub fn lt_set(self, other: Self) -> Compat<Set<'id>>;
    pub fn ge_set(self, other: Self) -> Compat<Set<'id>>;
    pub fn gt_set(self, other: Self) -> Compat<Set<'id>>;
    pub fn eval(&self, point: &Point<'id>) -> Compat<Val<'id>>;
    pub fn gist(self, context: Set<'id>) -> Compat<Self>;
    pub fn gist_params(self, context: Set<'id>) -> Compat<Self>;
    pub fn pullback_aff(self, function: Aff<'id>) -> Compat<Self>;
    pub fn pullback(self, function: MultiAff<'id>) -> Compat<Self>;
    pub fn project_domain_on_params(self) -> Self;
    pub fn domain_reverse(self) -> Self;
    pub fn try_into_basic_map(self) -> Result<BasicMap<'id>, Self>;
}

impl<'id> Neg for Aff<'id> {
    type Output = Aff<'id>;
    fn neg(self) -> Self::Output;
}
```

`AffCoeffDim::Constant` has extent one and only position zero; metadata operations
reject it. `Param`, `In`, and `Div` map to parameter, domain, and local-division
coefficients. NaN value accessors return NaN values. `coefficient_sign` is not a
value accessor and rejects NaN with a contract panic, matching C's
invalid-operation classification. NaN arithmetic propagates exactly as C.
`mul` requires at least one constant operand and `div` requires a constant
divisor; violating those affine-closure preconditions is a contract panic after
compatibility validation. `scale` requires a rational factor; `scale_down`
requires a positive rational factor; `mod_floor` requires a positive integer
modulus. Violations are contract panics. C's zero-divisor and NaN arithmetic
outcomes remain values.

`domain_reverse` requires a wrapped map domain and preserves its nested metadata
while reversing that map. `try_into_basic_map` returns `Err(self)` for NaN and
converts every finite affine graph exactly.

### 6.3 Basic relations

```rust,ignore
impl<'id> BasicSet<'id> {
    pub fn align_params(self, model: &Space<'id>) -> Compat<Self>;
    pub fn plain_is_empty(&self) -> bool;
    pub fn plain_is_universe(&self) -> bool;
    pub fn plain_is_equal(&self, other: &Self) -> bool;
    pub fn is_empty(&self) -> bool;
    pub fn is_universe(&self) -> bool;
    pub fn is_equal(&self, other: &Self) -> Compat<bool>;
    pub fn is_subset(&self, other: &Self) -> Compat<bool>;
    pub fn is_disjoint(&self, other: &Self) -> Compat<bool>;

    pub fn compute_divs(self) -> Set<'id>;
    pub fn detect_equalities(self) -> Self;
    pub fn drop_unused_params(self) -> Self;
    pub fn remove_divs(self) -> Self;
    pub fn remove_unknown_divs(self) -> Self;
    pub fn remove_redundancies(self) -> Self;
    pub fn eliminate_params(self, range: impl RangeBounds<usize>) -> Self;
    pub fn eliminate_set(self, range: impl RangeBounds<usize>) -> Self;
    pub fn project_out_params(self, range: impl RangeBounds<usize>) -> Self;
    pub fn project_out_set(self, range: impl RangeBounds<usize>) -> Self;
    pub fn remove_local_divs_involving_params(
        self,
        range: impl RangeBounds<usize>,
    ) -> Self;
    pub fn remove_local_divs_involving_set(
        self,
        range: impl RangeBounds<usize>,
    ) -> Self;
    pub fn remove_local_divs_involving_local_divs(
        self,
        range: impl RangeBounds<usize>,
    ) -> Self;

    pub fn intersect(self, other: Self) -> Compat<Self>;
    pub fn intersect_params(self, params: Self) -> Compat<Self>;
    pub fn intersect_all(
        values: impl IntoIterator<Item = Self>,
    ) -> Compat<Option<Self>>;
    pub fn gist(self, context: Self) -> Compat<Self>;
    pub fn union(self, other: Self) -> Compat<Set<'id>>;
    pub fn apply(self, relation: BasicMap<'id>) -> Compat<Self>;
    pub fn preimage(self, function: MultiAff<'id>) -> Compat<Self>;
    pub fn parameter_domain(self) -> Self;
    pub fn lift(self) -> Self;
}

impl<'id> BasicMap<'id> {
    pub fn align_params(self, model: &Space<'id>) -> Compat<Self>;
    pub fn plain_is_empty(&self) -> bool;
    pub fn plain_is_universe(&self) -> bool;
    pub fn is_empty(&self) -> bool;
    pub fn is_universe(&self) -> bool;
    pub fn is_equal(&self, other: &Self) -> Compat<bool>;
    pub fn is_subset(&self, other: &Self) -> Compat<bool>;
    pub fn is_strict_subset(&self, other: &Self) -> Compat<bool>;
    pub fn is_disjoint(&self, other: &Self) -> Compat<bool>;
    pub fn is_single_valued(&self) -> bool;

    pub fn compute_divs(self) -> Map<'id>;
    pub fn detect_equalities(self) -> Self;
    pub fn drop_unused_params(self) -> Self;
    pub fn remove_divs(self) -> Self;
    pub fn remove_redundancies(self) -> Self;
    pub fn eliminate_params(self, range: impl RangeBounds<usize>) -> Self;
    pub fn eliminate_domain(self, range: impl RangeBounds<usize>) -> Self;
    pub fn eliminate_range(self, range: impl RangeBounds<usize>) -> Self;
    pub fn project_out_params(self, range: impl RangeBounds<usize>) -> Self;
    pub fn project_out_domain(self, range: impl RangeBounds<usize>) -> Self;
    pub fn project_out_range(self, range: impl RangeBounds<usize>) -> Self;
    pub fn remove_local_divs_involving_params(
        self,
        range: impl RangeBounds<usize>,
    ) -> Self;
    pub fn remove_local_divs_involving_domain(
        self,
        range: impl RangeBounds<usize>,
    ) -> Self;
    pub fn remove_local_divs_involving_range(
        self,
        range: impl RangeBounds<usize>,
    ) -> Self;
    pub fn remove_local_divs_involving_local_divs(
        self,
        range: impl RangeBounds<usize>,
    ) -> Self;

    pub fn intersect(self, other: Self) -> Compat<Self>;
    pub fn intersect_domain(self, domain: BasicSet<'id>) -> Compat<Self>;
    pub fn intersect_range(self, range: BasicSet<'id>) -> Compat<Self>;
    pub fn intersect_params(self, params: BasicSet<'id>) -> Compat<Self>;
    pub fn intersect_all(
        values: impl IntoIterator<Item = Self>,
    ) -> Compat<Option<Self>>;
    pub fn gist(self, context: Self) -> Compat<Self>;
    pub fn gist_domain(self, context: BasicSet<'id>) -> Compat<Self>;
    pub fn sum(self, other: Self) -> Compat<Self>;
    pub fn union(self, other: Self) -> Compat<Map<'id>>;
    pub fn apply_domain(self, transform: Self) -> Compat<Self>;
    pub fn apply_range(self, transform: Self) -> Compat<Self>;
    pub fn preimage_domain(self, function: MultiAff<'id>) -> Compat<Self>;
    pub fn preimage_range(self, function: MultiAff<'id>) -> Compat<Self>;
    pub fn deltas(self) -> Compat<BasicSet<'id>>;
    pub fn deltas_map(self) -> Compat<Self>;
    pub fn domain(self) -> BasicSet<'id>;
    pub fn range(self) -> BasicSet<'id>;
    pub fn reverse(self) -> Self;
    pub fn parameter_domain(self) -> BasicSet<'id>;
}
```

The selected baseline `remove_params`, `remove_set_dims`,
`remove_domain_dims`, `remove_range_dims`, and `remove_local_divs` signatures
remain consuming and range-based, but their implementation changes as specified
in §7.4.

`intersect_all` returns `Ok(None)` for empty input because there is no context or
space witness from which to construct a semantic universe. It never guesses a
context.

### 6.4 `Set` and `Map`

```rust,ignore
impl<'id> Set<'id> {
    pub fn align_params(self, model: &Space<'id>) -> Compat<Self>;
    pub fn plain_is_empty(&self) -> bool;
    pub fn plain_is_universe(&self) -> bool;
    pub fn plain_is_equal(&self, other: &Self) -> bool;
    pub fn plain_is_disjoint(&self, other: &Self) -> bool;
    pub fn disjuncts_are_known_disjoint(&self) -> bool;
    pub fn is_empty(&self) -> bool;
    pub fn is_equal(&self, other: &Self) -> Compat<bool>;
    pub fn is_subset(&self, other: &Self) -> Compat<bool>;
    pub fn is_strict_subset(&self, other: &Self) -> Compat<bool>;
    pub fn is_disjoint(&self, other: &Self) -> Compat<bool>;

    pub fn union(self, other: Self) -> Compat<Self>;
    pub fn union_disjoint(self, other: Self) -> Compat<Self>;
    pub fn union_all(values: impl IntoIterator<Item = Self>) -> Compat<Option<Self>>;
    pub fn intersect(self, other: Self) -> Compat<Self>;
    pub fn intersect_params(self, params: Self) -> Compat<Self>;
    pub fn intersect_factor_domain(self, factor: Self) -> Compat<Self>;
    pub fn intersect_factor_range(self, factor: Self) -> Compat<Self>;
    pub fn subtract(self, other: Self) -> Compat<Self>;
    pub fn sum(self, other: Self) -> Compat<Self>;
    pub fn add_constraint(self, constraint: Constraint<'id>) -> Compat<Self>;
    pub fn gist(self, context: Self) -> Compat<Self>;
    pub fn gist_params(self, context: Self) -> Compat<Self>;
    pub fn coalesce(self) -> Self;
    pub fn complement(self) -> Self;
    pub fn make_disjoint(self) -> Self;
    pub fn compute_divs(self) -> Self;
    pub fn detect_equalities(self) -> Self;
    pub fn drop_unused_params(self) -> Self;
    pub fn remove_divs(self) -> Self;
    pub fn remove_unknown_divs(self) -> Self;
    pub fn remove_redundancies(self) -> Self;
    pub fn eliminate_params(self, range: impl RangeBounds<usize>) -> Self;
    pub fn eliminate_set(self, range: impl RangeBounds<usize>) -> Self;
    pub fn project_out_params(self, range: impl RangeBounds<usize>) -> Self;
    pub fn project_out_set(self, range: impl RangeBounds<usize>) -> Self;
    pub fn project_out_named_param(self, id: &Id<'id>) -> Self;
    pub fn project_out_named_params(
        self,
        ids: impl IntoIterator<Item = Id<'id>>,
    ) -> Self;
    pub fn remove_local_divs_involving_params(
        self,
        range: impl RangeBounds<usize>,
    ) -> Self;
    pub fn remove_local_divs_involving_set(
        self,
        range: impl RangeBounds<usize>,
    ) -> Self;
    pub fn split_dims(self, dimension: SetDim, range: impl RangeBounds<usize>) -> Self;
    pub fn lift(self) -> Self;
    pub fn parameter_domain(self) -> Self;

    pub fn apply(self, relation: Map<'id>) -> Compat<Self>;
    pub fn preimage(self, function: MultiAff<'id>) -> Compat<Self>;
    pub fn lex_ge_set(self, other: Self) -> Compat<Map<'id>>;
    pub fn lex_gt_set(self, other: Self) -> Compat<Map<'id>>;
    pub fn lex_le_set(self, other: Self) -> Compat<Map<'id>>;
    pub fn lex_lt_set(self, other: Self) -> Compat<Map<'id>>;
}

impl<'id> Map<'id> {
    pub fn align_params(self, model: &Space<'id>) -> Compat<Self>;
    pub fn plain_is_empty(&self) -> bool;
    pub fn plain_is_universe(&self) -> bool;
    pub fn plain_is_equal(&self, other: &Self) -> bool;
    pub fn plain_is_single_valued(&self) -> bool;
    pub fn plain_is_injective(&self) -> bool;
    pub fn disjuncts_are_known_disjoint(&self) -> bool;
    pub fn is_empty(&self) -> bool;
    pub fn is_equal(&self, other: &Self) -> Compat<bool>;
    pub fn is_subset(&self, other: &Self) -> Compat<bool>;
    pub fn is_strict_subset(&self, other: &Self) -> Compat<bool>;
    pub fn is_disjoint(&self, other: &Self) -> Compat<bool>;
    pub fn is_single_valued(&self) -> bool;
    pub fn is_injective(&self) -> bool;
    pub fn is_bijective(&self) -> bool;
    pub fn is_identity(&self) -> bool;

    pub fn union(self, other: Self) -> Compat<Self>;
    pub fn union_disjoint(self, other: Self) -> Compat<Self>;
    pub fn intersect(self, other: Self) -> Compat<Self>;
    pub fn intersect_domain(self, domain: Set<'id>) -> Compat<Self>;
    pub fn intersect_range(self, range: Set<'id>) -> Compat<Self>;
    pub fn intersect_params(self, params: Set<'id>) -> Compat<Self>;
    pub fn intersect_domain_factor_domain(self, factor: Self) -> Compat<Self>;
    pub fn intersect_domain_factor_range(self, factor: Self) -> Compat<Self>;
    pub fn intersect_domain_wrapped_domain(self, domain: Set<'id>) -> Compat<Self>;
    pub fn intersect_range_factor_domain(self, factor: Self) -> Compat<Self>;
    pub fn intersect_range_factor_range(self, factor: Self) -> Compat<Self>;
    pub fn intersect_range_wrapped_domain(self, domain: Set<'id>) -> Compat<Self>;
    pub fn subtract(self, other: Self) -> Compat<Self>;
    pub fn subtract_domain(self, domain: Set<'id>) -> Compat<Self>;
    pub fn subtract_range(self, range: Set<'id>) -> Compat<Self>;
    pub fn sum(self, other: Self) -> Compat<Self>;
    pub fn add_constraint(self, constraint: Constraint<'id>) -> Compat<Self>;
    pub fn gist(self, context: Self) -> Compat<Self>;
    pub fn gist_domain(self, context: Set<'id>) -> Compat<Self>;
    pub fn gist_range(self, context: Set<'id>) -> Compat<Self>;
    pub fn gist_params(self, context: Set<'id>) -> Compat<Self>;
    pub fn coalesce(self) -> Self;
    pub fn complement(self) -> Self;
    pub fn make_disjoint(self) -> Self;
    pub fn compute_divs(self) -> Self;
    pub fn detect_equalities(self) -> Self;
    pub fn drop_unused_params(self) -> Self;
    pub fn remove_divs(self) -> Self;
    pub fn remove_unknown_divs(self) -> Self;
    pub fn remove_redundancies(self) -> Self;
    pub fn eliminate_params(self, range: impl RangeBounds<usize>) -> Self;
    pub fn eliminate_domain(self, range: impl RangeBounds<usize>) -> Self;
    pub fn eliminate_range(self, range: impl RangeBounds<usize>) -> Self;
    pub fn project_out_params(self, range: impl RangeBounds<usize>) -> Self;
    pub fn project_out_domain(self, range: impl RangeBounds<usize>) -> Self;
    pub fn project_out_range(self, range: impl RangeBounds<usize>) -> Self;
    pub fn project_out_named_param(self, id: &Id<'id>) -> Self;
    pub fn project_out_named_params(
        self,
        ids: impl IntoIterator<Item = Id<'id>>,
    ) -> Self;
    pub fn remove_local_divs_involving_params(
        self,
        range: impl RangeBounds<usize>,
    ) -> Self;
    pub fn remove_local_divs_involving_domain(
        self,
        range: impl RangeBounds<usize>,
    ) -> Self;
    pub fn remove_local_divs_involving_range(
        self,
        range: impl RangeBounds<usize>,
    ) -> Self;

    pub fn apply_domain(self, transform: Self) -> Compat<Self>;
    pub fn apply_range(self, transform: Self) -> Compat<Self>;
    pub fn preimage_domain(self, function: MultiAff<'id>) -> Compat<Self>;
    pub fn preimage_range(self, function: MultiAff<'id>) -> Compat<Self>;
    pub fn deltas(self) -> Compat<Set<'id>>;
    pub fn deltas_map(self) -> Compat<Self>;
    pub fn domain(self) -> Set<'id>;
    pub fn range(self) -> Set<'id>;
    pub fn reverse(self) -> Self;
    pub fn parameter_domain(self) -> Set<'id>;
}
```

Baseline `empty`, `universe`, `from_basic_*`, `n_basic_*`, and borrowed
`basic_*s` iterator signatures remain canonical. `union_all` returns `Ok(None)`
for empty input.

`union_disjoint` validates compatibility and exact disjointness before setting a
disjoint fact; overlap is a contract panic rather than trusted metadata that can
corrupt later answers. `make_disjoint` is the operation for arbitrary input.

### 6.5 Direction and shape equations

Runtime spaces, not phantoms, enforce these equations:

| Operation | Required equation | Result shape |
|---|---|---|
| `BasicSet::apply(S, R)` / `Set::apply(S, R)` | set tuple = relation domain | relation range set |
| `M.apply_range(T)` | `M.range = T.domain` | `M.domain -> T.range` |
| `M.apply_domain(T)` | `M.domain = T.domain` | `T.range -> M.range` |
| set preimage by `MultiAff` | function range = set tuple | function domain set |
| map domain preimage | function range = map domain | function domain -> old range |
| map range preimage | function range = map range | old domain -> function domain |
| `Aff::pullback(MultiAff)` | function range = affine domain | function domain affine |
| `Aff::pullback_aff(f)` | affine domain is the one-dimensional scalar range represented by `f` | `f` domain affine |
| set factor-domain/range intersection | set tuple is wrapped `[A -> B]`; factor tuple is respectively `A` or `B` | original wrapped set |
| map domain-factor-domain/range intersection | map is `[A -> B] -> C`; factor is respectively `A -> C` or `B -> C` | original map |
| map range-factor-domain/range intersection | map is `A -> [B -> C]`; factor is respectively `A -> B` or `A -> C` | original map |
| map wrapped-domain restriction | selected endpoint is wrapped `[A -> B]`; factor set has tuple `A` | original map |
| set lexicographic comparison | aligned set spaces agree completely | map from the first set tuple to that tuple, restricted by both inputs |
| `domain` / `range` | extract the corresponding endpoint and constraints | set-shaped value |
| `deltas` / `deltas_map` | domain and range tuple structures agree | range-minus-domain set/relation |
| `parameter_domain` | retain parameters and parameter constraints | zero-set-dimensional set |
| `lift` | expose local divisions as ordinary coordinates | C lifting space and floor constraints |

Nested tuple IDs, names, and shape must follow the C result exactly. Total arity
alone is never sufficient compatibility.

## 7. Semantic invariants

### 7.1 Structural queries never masquerade as semantic queries

`plain_*` methods inspect represented rows, flags, and cheap contradictions only.
They do not allocate a solver, normalize unrelated state, or claim a negative
answer unless C's corresponding plain predicate does.

Canonical `is_*` methods answer the mathematical C question exactly. They may
normalize, solve, and memoize. Algebraic equality is independent of row order,
division numbering, redundant constraints, and disjunct decomposition wherever
C says it is.

### 7.2 Canonical rows and flags

Normalization/finalization must match C for:

- positive affine denominators and primitive coefficient gcd;
- equality sign normalization;
- inequality gcd/sign rules;
- constant tautology and contradiction detection;
- equality/inequality ordering and duplicate elimination;
- implicit equality detection;
- redundant constraint removal;
- normalized local divisions and their dependency order;
- rational, explicit-empty, finalized, sorted, normalized-division,
  implicit-equality, all-equality, and reduced-coefficient facts;
- feasibility witness and hull memo invalidation.

Rust may represent facts with enums rather than C bit positions, but every
observable query, result row, iterator order, and invalidation transition must
match. Explicit empty values preserve their full runtime space and valid row
width.

### 7.3 Local divisions

Known and unknown divisions are first-class. Operations must use the same C merge,
renumber, dependency, and floor semantics:

- merging operands rewrites all constraint and division references;
- known equivalent divisions deduplicate when C does;
- unknown divisions are never fabricated as known or casually equated;
- integer projection introduces the exact local divisions C introduces;
- rational projection uses rational elimination and does not invent integer
  floors;
- `compute_divs` may split a basic relation and therefore returns `Set` or `Map`;
- removing unknown or involving divisions follows C's constraint-removal rules,
  including recursive dependencies;
- zero-division and zero-dimensional layouts remain valid.

No operation may remove a local coefficient column without rewriting every row
that can reference it.

### 7.4 Eliminate, project, remove, and drop are distinct

- `eliminate_*` eliminates dependence on coordinates but retains those
  coordinates in the runtime space.
- `project_out_*` performs exact existential projection and removes the
  coordinates, introducing local divisions as required for integer semantics.
- selected public `remove_*` methods implement C `remove_dims`: eliminate the
  variables using the C algorithm, then remove their dimensions.
- `remove_divs` eliminates all local divisions.
- `drop_unused_params` removes only parameters C proves unused.
- direct coefficient-column dropping is crate-private representation surgery and
  cannot back a public semantic operation.

The baseline raw-column behavior of relation `remove_*` methods is therefore a
bug to replace, not a compatibility contract to preserve.

### 7.5 Integer and rational feasibility

`BasicSet`/`BasicMap::is_empty` is exact over arbitrary-precision coefficients.
Integer mode handles congruences and local floors; rational mode follows C's
rational semantics. `Set`/`Map::is_empty` checks semantic disjunct emptiness, not
only whether the vector is empty.

A private feasibility witness may be memoized, but this milestone exposes no
sampling API. There is no fixed coordinate bound, timeout-as-answer, random
search, floating point relaxation reported as exact, or “unknown means nonempty”
fallback.

Subset, strict subset, disjointness, universe, single-valuedness, injectivity,
bijectivity, and identity reduce to exact native kernels with C short-circuits.
They observe cancellation and budget charges at deterministic semantic events.

### 7.6 Set/Map disjunctions

`Set` and `Map` retain finite ordered disjunct vectors. Operations distribute the
basic kernels exactly as C does, remove semantically empty pieces when C does,
and preserve or invalidate disjoint/normalized facts correctly.

Iterator order is observable. Differential tests compare it. Hash order,
parallel completion order, or a Rust sort chosen for convenience cannot replace
C order. `coalesce` and `make_disjoint` may reorder only as the C operation does.

### 7.7 Cancellation, strong failure, and COW

Long-running loops call the existing context checkpoint and the new work-charge
primitive. A cancelled or exhausted operation unwinds only to its owning lexical
scope. Persistent local abort remains sticky and distinct.

All compatibility, index, shape, and scalar preconditions are checked before
`Rc::make_mut`. On any recoverable error or panic, aliases retain their original
semantic value. Multi-step mutations either complete or publish nothing.

Required allocation behavior:

- an unchanged unary operation returns the same outer `Rc` when uniquely owned;
- a changed unary operation may reuse one uniquely owned outer allocation;
- mutating one of multiple aliases allocates one outer core and leaves siblings
  unchanged;
- iterators clone only O(1) handles per item;
- memo writes do not clone semantic matrices or change equality;
- binary operations do not clone both complete operands before discovering an
  error that structural validation could detect first.

## 8. Work packets and dependency order

### Packet 0 — Errors, alignment, cancellation, and budgets

Implement `CompatibilityKind`, `CompatibilityError`, `WorkBudget`,
`BudgetExceeded`, `WorkScope`, `WorkScopeError`, context scope machinery, private
binary-alignment helpers, and deterministic charge/checkpoint primitives.

Success criteria:

- parameter, space, and local-space failures are distinguishable and preserve
  both diagnostic spaces;
- nested cancellation/work scopes restore frames on success, user error,
  exhaustion, cancellation, and arbitrary panic;
- zero/exact/one-over budget boundaries are tested;
- compile tests prove scopes cannot escape, foreign contexts cannot be used, and
  context-free budget values have the intended `Send + Sync` behavior;
- no budget API is a no-op: charged packet-2 transformations consume it and
  packet-3 predicates extend that proof.

### Packet 1 — Constraint and scalar affine semantics

Close all 80 checklist rows in packet 1. Implement exact constraint access,
conversion, ordering and negation; complete affine access, metadata, arithmetic,
rounding, scaling, comparison loci, evaluation, and finite-affine graph
conversion.

Success criteria:

- NaN, arbitrary rational coefficients, negative denominators, zero-dimensional
  domains, and local divisions match C;
- affine binary operations merge divisions and return compatibility errors as
  specified;
- comparison sets carry exact domain spaces and integer strictness offsets;
- every consuming operation has unique/shared COW proof.

Packet numbers specify row-closure order, not permission to fake a dependency
cut. A selected operation may require private kernels whose public rows close in
a later packet. Land only those private prerequisites, do not mark the later
rows done, and reuse the same kernels when those rows close.

### Packet 2 — Basic relation canonical core

Close all 40 checklist rows in packet 2. Implement finalization, row
normalization, parameter realignment, division normalization/removal, equality
detection, redundancy handling, domain/range/reverse extraction, and the
structural `plain_*` cutover.

This packet is the first atomic landing of shared solver/normalization
machinery. In C, equality detection and redundancy removal reach affine-hull
and tableau code; `compute_divs` reaches quantifier elimination/PIP and may
split a basic relation; domain/range extraction and division removal reach
projection/elimination. Implement the required private kernels here rather than
using structural substitutes. Packets 3 and 4 must extend and reuse them.

Success criteria:

- every row width and division reference is valid after each transformation;
- explicit empty, universe, rational, known/unknown-division, and metadata-rich
  cases match C structurally;
- nontrivial equality-detection, redundancy, `compute_divs`, and elimination
  paths match C; a fast-path or identity-only case is insufficient;
- `BasicSet::local_div` rejects the whole local space when any division is
  unknown, even if the selected division itself is known;
- charged paths prove cancellation-before-work and zero/exact/one-short budget
  boundaries;
- current public raw-column removal is no longer reachable as semantic API;
- invalidation truth tables are covered directly.

### Packet 3 — Exact feasibility and semantic predicates

Complete and extend the shared private rational/integer feasibility core first
exercised by packet 2, then close all 35 packet-3 rows.

Success criteria:

- exact empty/nonempty results for unbounded, congruence-only, rational,
  contradictory, zero-dimensional, and division-heavy relations;
- equality, subset, strict subset, disjointness, universe,
  single-valuedness, injectivity, bijectivity, and identity match C;
- fast plain/flag answers avoid solver allocation;
- hard cases consume cancellation checkpoints and documented work units;
- memo reuse and every widening/narrowing/layout invalidation transition are
  proven.

### Packet 4 — Basic relation algebra and composition

Close all 28 packet-4 rows: intersection, gist, elimination, projection,
`remove_dims`, domain/range restrictions, sum, lifting, apply, preimage, deltas,
and list intersection.

Reuse packet 2's projection, elimination, normalization, and division kernels;
do not add a second algebra implementation for the public packet-4 surface.

Success criteria:

- operation direction and runtime result shapes satisfy §6.5;
- integer and rational projection match C division behavior;
- list empty-input and first-error behavior are exact;
- asymmetric input/output arities, nested tuples, and parameter orderings are in
  the C differential corpus;
- strong failure and COW checks cover every multi-step family.

### Packet 5 — Lift kernels to `Set` and `Map`

Close all 84 packet-5 rows. Distribute exact basic operations across disjuncts;
implement union, verified disjoint union, intersection, complement, subtraction,
gist, coalescing, disjointification, local-division transforms, factor
restrictions, parameter projection, and deterministic iteration.

Success criteria:

- semantically empty basic pieces do not make `is_empty` false;
- disjunct facts and memos are preserved or invalidated exactly;
- pairwise operations match C order and do not accidentally depend on hash order;
- `union_disjoint` cannot mark overlapping input as disjoint;
- all empty/single/many-disjunct combinations are covered.

### Packet 6 — Affine/relation bridges and lifted composition

Close all 15 packet-6 rows: affine gist and pullback, parameter projection,
Set/Map apply and preimage, and lexicographic comparison-relation constructors.

Success criteria:

- every bridge uses native values, not text or a private weaker representation;
- complete runtime shape equations, parameter alignment, metadata, local
  divisions, and output order match C;
- composite-family APIs not selected by the checklist remain absent.

### Packet 7 — Proof closure and public wiring

After packets 0–6 work end to end:

- close every checklist status only after its proof exists;
- add root exports and complete rustdoc for all new public errors/scopes/methods;
- update `rust-v3/README.md` and `QUICKSTART_REF.md` to the observed completed
  surface, then move the README's active pointer without claiming later solvers
  or engines;
- run the full completion matrix from fresh processes;
- verify production dependency and unsafe-code boundaries remain unchanged.

## 9. Differential and test contract

### 9.1 Same-source C oracle

Use and extend the dedicated fixtures:

- `rust-v3/tests/c_relation_affine_oracle.c`
- `rust-v3/tests/c_relation_affine_differential.rs`

They build the checked-in C ISL as a test-only oracle using the existing
structural-oracle build pattern. Production Rust never links to or invokes C.

The protocol uses one versioned checklist-case grammar and coverage registry
across packets. Do not add a parallel packet-specific oracle or result model.
When packet 2 generalizes the packet-1-only dispatch, preserve every closed
packet-1 direct case and exact registry; if the grammar changes incompatibly,
update its version coherently on both sides and retain malformed-version proof.

The protocol transmits explicit integers, spaces, tuple/dimension metadata,
local-division rows, equality/inequality matrices, rational and explicit-empty
state, canonical observable facts, and operation arguments. It does not use ISL
text parsing or compare pretty-printed sets.
Results compare:

- success versus compatibility/contract classification;
- result kind and runtime space;
- parameter, tuple, and dimension IDs/names;
- rational, explicit-empty, and universe state;
- every division denominator/numerator row and known/unknown marker;
- every equality and inequality coefficient;
- disjunct count and iterator order;
- scalar NaN/rational values;
- semantic booleans;
- result flags or their observable Rust equivalents.

### 9.2 Mandatory case matrix

Every applicable row covers:

- zero parameters and zero tuple dimensions;
- parameters only;
- asymmetric map domain/range widths;
- arbitrary-precision positive and negative coefficients;
- equalities, inequalities, tautologies, contradictions, and duplicates;
- integer and rational mode;
- no divisions, known divisions, unknown divisions, and mixed dependencies;
- unnamed parameters, reordered named parameters, duplicate/conflicting names;
- tuple and dimension IDs/names, including nested wrapped spaces;
- compatible and valid-but-incompatible operands;
- empty, universe, one-disjunct, overlapping-disjunct, and disjoint-disjunct input;
- NaN affine values, nonintegral coefficients, zero divisors, and strict
  comparison offsets where applicable;
- cancellation before work, cancellation during work, budget zero, exact budget,
  and one unit short for unbounded paths.

### 9.3 Rust contract and property tests

Add focused Rust tests for observable behavior, boundaries, and state transitions.
Properties such as commutativity or `A ⊆ A ∪ B` supplement differential cases;
they never replace a row's C oracle.

COW tests use the existing allocation instrumentation to cover unique reuse,
shared isolation, iterator O(1) clones, memo writes, and failure paths. Compile
suites cover context branding, error lifetimes, scope non-escape, feature gates,
and the absence of removed aliases/operators.

No test passes by inspecting source text or method names.

## 10. Checklist rules

`rust-v3/relation-affine-checklist.json` is immutable except for `status` while
executing this contract.

- Allowed status values are `todo` and `done`.
- A row becomes `done` only when its implementation and all applicable proof are
  present and passing.
- A row naming multiple Rust items remains `todo` until every item is complete.
- Existing methods start `todo`; prior tests are evidence inputs, not automatic
  closure.
- Never delete or mark a row done because a similarly named weaker method exists.
- Scope changes require editing this document, `expected_rows`, the row list, and
  the selection fingerprint in one reviewed change.

A completion validator must assert:

```text
schema_version == 1
contract == "../relation-affine-semantics-plan.md"
baseline == "a4545670"
fields == [packet, c_symbol, rust_type, rust_item, proof, status]
every row has exactly six fields
expected_rows == 282
len(rows) == 282
all c_symbol values are unique
all packet values are in 1..=6
all rust_type values are Constraint|Aff|BasicSet|BasicMap|Set|Map
proof equals the frozen packet-specific profile above for every row
all status values are done
SHA256(join(ordered c_symbol, "\n")) == selection_sha256
SHA256(join(ordered immutable row fields with "\t" and rows with "\n")) == inventory_sha256
```

During implementation the same validator runs with the final `all status == done`
assertion disabled so malformed inventory changes fail immediately.

## 11. Completion commands

Run from `rust-v3/` in fresh processes after all rows are closed:

```sh
cargo fmt --check
RUSTFLAGS="-D warnings" cargo check --all-features
cargo test --all-features
cargo test --no-default-features
cargo test --no-default-features --features polynomial
cargo test --no-default-features --features stream
cargo test --test c_relation_affine_differential --all-features
cargo test --test context_brand_compile --all-features
cargo doc --all-features --no-deps
cargo run --example minimal --all-features
```

The focused C differential suite must be run once more as its own fresh process
after the full suite, so cached in-process state cannot hide ordering, memo, or
scope-restoration defects.

## 12. Final acceptance statement

The milestone may be called complete only when the frozen 282-row inventory is
closed, the exact public contracts in this document are present, all semantic and
cross-cutting proof gates pass, and the final command matrix succeeds from fresh
processes. A callable method, a green identity test, a structurally plausible
result, or completion of one relation level is not evidence for unclosed rows.
