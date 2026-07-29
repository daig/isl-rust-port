# Archived tuple-phantom API architecture

**Status:** Superseded. This document preserves a previously complete design
alternative for reference. It is not part of the native Rust ISL API.

The current architecture is defined by
[`../../rust-port-api-design.md`](../../rust-port-api-design.md): every
context-bearing value has only its generative context brand as a public lifetime
parameter, while runtime `Space`, `SetSpace`, and `MapSpace` carry tuple shape,
identity, arity, and nesting.

This archive exists because the removed tuple-phantom proposal was substantial
and may still inform future discussions about application-level wrappers. None
of the names or signatures below should be restored to the core crate without a
new design decision.

## 1. Goal of the superseded design

The proposal attempted to encode domain/range relationships in the primary Rust
types while retaining dynamic ISL spaces. It rejected a separate typed wrapper
crate and instead parameterized concrete object families directly.

The intended benefits were compile-time rejection of:

- intersecting a map with a set on the wrong side;
- composing `A -> B` with an unrelated `C -> D`;
- reversing or wrapping values without updating endpoint types;
- mixing application roles such as statements, arrays, and schedule time;
- using a known-arity value where another arity was required.

Runtime `Space` checks would still have enforced context identity, parameters,
concrete tuple IDs, names, and other facts not encoded by the descriptors.

## 2. Descriptor vocabulary

```rust
pub struct Dyn;
pub struct Role<R>(PhantomData<R>);
pub struct Fixed<R, const N: usize>(PhantomData<R>);
pub struct Exact<S>(PhantomData<S>);
pub struct Pair<A, B>(PhantomData<(A, B)>);
pub struct Anonymous;
```

| Descriptor | Proposed static claim |
|---|---|
| `Dyn` | No static role, identity, arity, or nested shape |
| `Role<R>` | Application semantic role `R`; concrete identity and arity remain dynamic |
| `Fixed<R, N>` | Semantic role `R` and arity `N`; concrete identity remains dynamic |
| `Exact<S>` | User-declared schema, including expected identity and arity |
| `Pair<A, B>` | Nested/wrapped tuple composed of `A` and `B` |
| `Anonymous` | Tuple position known to be anonymous rather than erased |

`Dyn` was the default for values discovered at runtime. `Anonymous` was not a
wildcard; it represented a known anonymous position such as a scalar affine
result.

### 2.1 Exact schemas

The proposal used a nominal schema trait checked against runtime space metadata:

```rust
pub trait TupleSchema: 'static {
    type Role: 'static;

    fn matches(space: &Space, tuple: SpaceTuple) -> bool;
}

struct S;
struct Statement;

impl TupleSchema for S {
    type Role = Statement;

    fn matches(space: &Space, tuple: SpaceTuple) -> bool {
        space.tuple_name(tuple) == Some("S")
            && space.tuple_dim(tuple) == 2
    }
}
```

A derive or declaration macro could have generated this boilerplate. Schema
matching was expected to inspect context-local IDs and nested tuple structure,
not merely displayed names.

`Role<Statement>` was deliberately broader than `Exact<S>`: several concrete
tuples with different names and arities could share one application role.
`Fixed<Statement, 2>` represented known role and arity without claiming a
specific tuple identity.

## 3. Parameterized object families

The concrete ISL families would have carried tuple descriptors directly:

```rust
pub struct BasicSet<'id, S = Dyn> { /* opaque */ }
pub struct Set<'id, S = Dyn> { /* opaque */ }
pub struct Point<'id, S = Dyn> { /* opaque */ }

pub struct BasicMap<'id, D = Dyn, R = Dyn> { /* opaque */ }
pub struct Map<'id, D = Dyn, R = Dyn> { /* opaque */ }

pub struct Aff<'id, D = Dyn> { /* anonymous scalar result */ }
pub struct PwAff<'id, D = Dyn> { /* anonymous scalar result */ }
pub struct MultiAff<'id, D = Dyn, R = Dyn> { /* tuple result */ }
pub struct PwMultiAff<'id, D = Dyn, R = Dyn> { /* tuple result */ }

pub struct UnionSet<'id, S = Dyn> { /* heterogeneous */ }
pub struct UnionMap<'id, D = Dyn, R = Dyn> { /* heterogeneous */ }
```

Only families with meaningful tuple algebra would receive these parameters.
`Val`, `Id`, and other context-bearing values without tuple equations would
remain branded but otherwise non-generic.

Subsystem types would carry a descriptor where the proposal considered it a
stable contract:

```rust
pub struct UnionAccessInfo<'id, S = Dyn, A = Dyn>;
pub struct UnionFlow<'id, S = Dyn, A = Dyn>;
pub struct ScheduleConstraints<'id, S = Dyn>;
pub struct Schedule<'id, S = Dyn>;
pub struct ScheduleNode<'id, S = Dyn>;
```

`AstNode` was intentionally unparameterized because one tree can contain
extension/user nodes and callback-produced expressions without one useful tuple
equation across the whole value.

Checked spaces were similarly parameterized:

```rust
pub struct SetSpace<'id, S = Dyn>;
pub struct MapSpace<'id, D = Dyn, R = Dyn>;

impl<'id, S> Set<'id, S> {
    pub fn empty(space: SetSpace<'id, S>) -> Self;
    pub fn universe(space: SetSpace<'id, S>) -> Self;
}
```

The explicit space witness prevented empty collections from guessing a
descriptor from a nonexistent first element.

## 4. Operations as tuple equations

Method signatures would encode descriptor preservation and transformation with
ordinary Rust type unification:

```rust
impl<'id, D, R> Map<'id, D, R> {
    pub fn domain(self) -> Set<'id, D>;
    pub fn range(self) -> Set<'id, R>;
    pub fn reverse(self) -> Map<'id, R, D>;

    pub fn intersect_domain(
        self,
        set: Set<'id, D>,
    ) -> Map<'id, D, R>;

    pub fn intersect_range(
        self,
        set: Set<'id, R>,
    ) -> Map<'id, D, R>;

    pub fn apply_range<X>(
        self,
        next: Map<'id, R, X>,
    ) -> Map<'id, D, X>;

    pub fn product<X, Y>(
        self,
        other: Map<'id, X, Y>,
    ) -> Map<'id, Pair<D, X>, Pair<R, Y>>;

    pub fn wrap(self) -> Set<'id, Pair<D, R>>;
}

impl<'id, D, R> Set<'id, Pair<D, R>> {
    pub fn unwrap(self) -> Map<'id, D, R>;
}
```

The full operation inventory would assign each method one equation:

- preserve descriptors;
- rearrange domain and range;
- combine descriptors using `Pair`;
- weaken invalidated facts;
- or remain fully dynamic.

Runtime checks would still validate parameters, context-local IDs hidden by
broad roles, partial applicability, ranges, and all facts not represented in the
descriptor types.

## 5. Stable arity policy

Known arities used stable const generics:

```rust
type Statement2 = Fixed<Statement, 2>;
type Array1 = Fixed<Array, 1>;

let access: Map<'id, Statement2, Array1>;
```

The proposal deliberately excluded type-level arithmetic:

- no `{N + K}` or `{N - K}`;
- no nightly `generic_const_exprs`;
- no Peano naturals or `typenum` proof vocabulary;
- no type-level inequalities for range surgery.

Composition needed only ordinary type equality. Operations changing arity by a
runtime range would weaken static facts rather than calculate a new const type.

## 6. Weakening after dimension surgery

A sealed `TupleSpec` trait would have supplied an associated weakened form:

```text
Exact<S>    -> Role<S::Role>
Fixed<R,N>  -> Role<R>
Role<R>     -> Role<R>
Dyn         -> Dyn
```

Parameter projection preserved both endpoints. Domain projection weakened only
the domain. Range projection weakened only the range. General `move_dims`
conservatively weakened both.

Callers could restore known facts explicitly after a runtime check:

```rust
let one_dimensional: Set<'id, Fixed<Statement, 1>> =
    projected.try_fix_arity::<1>()?;
```

Parsing could not synthesize a const generic from input text. It would either
return a dynamic value or validate a caller-selected exact/fixed target.

## 7. Explicit gradual transitions

Every change in static knowledge had a named operation:

```rust
typed.erase()                         // any descriptor -> Dyn
exact.widen_roles()                   // Exact<S> -> Role<S::Role>
role_typed.try_fix_arity::<N>()       // checked arity refinement
dynamic.try_exact::<S>()              // checked schema refinement
dynamic.assume_role::<Statement>()    // application assertion
```

The intended rules were:

- erasure changes only zero-sized phantom information and is O(1);
- exact and arity refinement validate runtime metadata;
- role assertion is explicit because ISL metadata cannot prove application
  semantics;
- a false role assertion is a logical error, not memory unsafety;
- `Dyn` is not an implicit wildcard, so mixed typed/dynamic algebra requires
  explicit erasure or refinement;
- exact checking, arity checking, role assertion, widening, and erasure stay
  separate because they have different proof obligations.

## 8. Heterogeneous unions

A union could contain members with different names and arities:

```text
S[i]       -> A[x, y]
T[i, j, k] -> B[x]
```

The proposed useful type was therefore broad:

```rust
UnionMap<'id, Role<Statement>, Role<Array>>
```

An individual `Map<Exact<S>, Exact<A>>` would widen explicitly before insertion.
Iteration would preserve broad roles while each member's concrete runtime space
remained dynamic. Extracting an exact member required a checked `MapSpace` or
schema. Heterogeneous unions never carried one const arity.

## 9. Deliberate boundary of that design

Even the tuple-phantom proposal did not attempt to encode:

- parameter lists;
- individual dimension names or positions;
- context identity before generative branding was added independently;
- emptiness, boundedness, injectivity, or other computed properties;
- heterogeneous union-member arities;
- complete schedule or AST shape.

Its criterion was to encode a fact only if it survived normal operations,
composed through ordinary Rust types, and prevented a meaningful error without
dependent-style proofs.

## 10. Why it is not the core architecture

The native crate instead uses branded concrete handles with authoritative
runtime spaces. That design was selected because:

- ISL permits pervasive runtime dimension surgery and nested tuple rewriting;
- exact tuple IDs are context-local runtime identities;
- heterogeneous unions routinely contain several names and arities;
- application roles are external assertions rather than ISL semantics;
- weakening after ordinary operations would spread generic transitions through
  nearly every API;
- concrete families already form a large irregular lattice before adding role,
  arity, exact-schema, and pair parameters;
- checked `SetSpace`/`MapSpace` witnesses catch the stable outer-shape mistakes
  without imposing those costs;
- one runtime-shape API is easier to inventory, implement, document, and verify
  against C.

Application crates may still build their own newtypes or role wrappers around
core values when a particular compiler has stable domain/range roles. Such
wrappers should remain outside the core ISL object lattice and lower explicitly
to the canonical runtime-space API.
