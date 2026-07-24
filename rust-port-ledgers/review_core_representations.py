#!/usr/bin/env python3
"""Review and write the frozen G08 core representation ledger entries."""

from __future__ import annotations

import argparse
import copy
import csv
import json
import re
import sys
from pathlib import Path
from typing import Any, Callable

ROOT = Path(__file__).resolve().parents[1]
LEDGER = ROOT / "rust-port-ledgers" / "representations.json"
SCHEMA = ROOT / "rust-port-ledgers" / "schema.json"
API = ROOT / "rust-port-ledgers" / "api.tsv"


def entry(
    type_name: str,
    module: str,
    public_identity: str,
    private_payload: str,
    *,
    public_generics: str = "none",
    context_ownership: str = "none",
    coefficient_ordering: str = "not applicable",
    div_ordering: str = "not applicable",
    cow_clone_for_write: str = "not a COW handle",
    semantic_flags: str = "none",
    caches: str = "none",
    mutation_validity: str = "immutable after construction",
    send_sync: str = "private type; no public auto-trait commitment",
    variance: str = "not applicable",
    equality: str = "no public equality contract",
    hashing: str = "no public hashing contract",
    iterator_lifetimes: str = "not applicable",
    parse_owner: str = "not parseable",
    format_owner: str = "not directly formatted",
    feature: str = "default",
    rationale: str,
) -> dict[str, str]:
    return {
        "type": type_name,
        "module": module,
        "public_generics": public_generics,
        "public_identity": public_identity,
        "private_payload": private_payload,
        "context_ownership": context_ownership,
        "coefficient_ordering": coefficient_ordering,
        "div_ordering": div_ordering,
        "cow_clone_for_write": cow_clone_for_write,
        "semantic_flags": semantic_flags,
        "caches": caches,
        "mutation_validity": mutation_validity,
        "send_sync": send_sync,
        "variance": variance,
        "equality": equality,
        "hashing": hashing,
        "iterator_lifetimes": iterator_lifetimes,
        "parse_owner": parse_owner,
        "format_owner": format_owner,
        "feature": feature,
        "status": "FROZEN",
        "rationale": rationale,
    }


TYPED_HANDLE_CLONE = (
    "Clone is O(1): clone the checked Space handle and the one CowHandle<P>; "
    "consuming mutation reuses unique P or clone_for_write, and updates space plus payload as one "
    "transaction"
)
SEMANTIC_HANDLE_TRAITS = "!Send + !Sync through Context, Rc, and interior cache cells"
NO_PUBLIC_HASH = (
    "no public Hash; representation hashes are private and never claim compatibility with semantic "
    "equality"
)
CANONICAL_CONSTRAINT_ORDER = (
    "constraint rows are [constant, parameters, input/set, output, local divisions]; set rows omit "
    "the input block and affine-domain rows omit the output block"
)
CANONICAL_DIV_ORDER = (
    "division rows are [denominator, constant, parameters, input/set, output, all local divisions]; "
    "set/affine-domain rows omit output; denominator zero means unknown, otherwise it is positive"
)


ENTRIES = [
    entry(
        "Dyn / Role<R> / Fixed<R, N> / Exact<S> / Pair<A, B> / Anonymous",
        "tuple",
        "final sealed zero-sized tuple-descriptor vocabulary; Anonymous is a proof of anonymity and Dyn is the sole erased wildcard",
        "unit structs carrying only private PhantomData where parameters exist; Pair preserves nesting and no descriptor stores a runtime Space",
        public_generics="Role<R>; Fixed<R, const N: usize>; Exact<S>; Pair<A, B>; all R/S/A/B are 'static",
        mutation_validity="values are zero-sized and immutable; tuple knowledge changes only by constructing the explicitly declared result descriptor",
        send_sync="Send + Sync zero-sized proof vocabulary; it contains no Context or semantic handle",
        variance="invariant in every marker parameter so descriptor substitution is never inferred",
        equality="type identity is the proof; runtime values carry no semantic equality",
        hashing="not applicable",
        rationale="The settled gradual tuple algebra must exist before any tuple-carrying handle and must never be retrofitted onto untyped objects.",
    ),
    entry(
        "TupleSpec / TupleSchema",
        "tuple",
        "sealed TupleSpec controls weakening and checked wrappers; user-implemented TupleSchema supplies nominal exact-schema matching",
        "TupleSpec is sealed with associated type Weakened; TupleSchema: 'static has associated Role and matches(&Space, SpaceTuple) -> bool",
        public_generics="traits only; TupleSchema implementations are user-defined 'static schema types",
        mutation_validity="schema checks borrow immutable Space metadata; Exact, arity, role, widening, and erasure transitions never mutate semantic payloads",
        send_sync="traits carry no values or Context; implementors used as descriptors are 'static",
        variance="not applicable; concrete wrappers are invariant in descriptor parameters",
        equality="schema matching is validation, not a second Space equality relation",
        hashing="not applicable",
        rationale="One proof vocabulary supports checked refinement without a parallel typed object hierarchy or runtime type registry.",
    ),
    entry(
        "TupleMismatch",
        "tuple",
        "focused owned checked-refinement failure with private expected and actual tuple descriptions",
        "two private owned strings describing the requested tuple contract and observed dynamic shape",
        mutation_validity="immutable after construction; no semantic handle or temporary representation is retained",
        send_sync="Send + Sync; contains no Context or semantic handle",
        equality="no public equality contract",
        hashing="not a hash key",
        format_owner="tuple owns Display and std::error::Error",
        rationale="A concrete final error type makes checked tuple refinement implementable without exposing unstable tuple internals.",
    ),
    entry(
        "Dimension and tuple selectors",
        "space",
        "closed object-specific value enums: SetDim, MapDim, SpaceDim, SpaceTuple, AffCoeffDim, BasicSetDim, BasicMapDim, ConstraintDim, and LocalSpaceDim",
        "fieldless enums with only variants applicable to their owning object; constant and all-count vocabulary are methods, not variants",
        mutation_validity="immutable Copy values; range normalization validates the selected owner's dimension count exactly once",
        send_sync="Send + Sync plain value enums",
        equality="structural enum equality",
        hashing="structural enum hashing where internally useful",
        rationale="Object-specific selectors prevent the C isl_dim_set/isl_dim_out alias and universal-selector misuse from entering safe APIs.",
    ),
    entry(
        "Space",
        "space",
        "dynamic set/map/parameter-space reflection handle with allocation-free structural PartialEq/Eq",
        "CowHandle<SpaceData>; SpaceData owns Context, parameter Vec<Option<Id>>, and SpaceKind::{Params, Set(TupleData), Map { domain: TupleData, range: TupleData }}; TupleData stores optional tuple Id, ordinary dimension Ids, arity, and optional boxed Pair-shaped nested tuples",
        context_ownership="SpaceData owns a cloned Context; all stored Id handles belong to it",
        cow_clone_for_write="Clone is O(1); consuming metadata/shape changes reuse unique SpaceData or clone its Id handles and recursive tuple tree",
        mutation_validity="shape edits update arity, dimension IDs, and nesting atomically; tuple-identity edits are callable on typed objects only after explicit Dyn erasure; no hidden parameter alignment",
        send_sync=SEMANTIC_HANDLE_TRAITS,
        equality="exactly isl_space_is_equal: compare parameter IDs positionally, tuple arity/IDs/nesting, ignore ordinary input/output dimension IDs, perform no alignment, and allow fully anonymous spaces to compare equal across Contexts",
        hashing="no public Hash; private tuple/full hashes use exactly their matching structural equivalence and never backend hash values",
        parse_owner="space::syntax lowers dynamic Space text through syntax-format-core",
        format_owner="space owns canonical ISL Display and typed wrappers delegate to it",
        rationale="The recursive payload preserves C space algebra and the special cross-context anonymous equality contract without raw C arrays.",
    ),
    entry(
        "SetSpace<S>",
        "space",
        "checked set-shaped Space witness carrying final tuple descriptor S; construction validates rather than asserts static facts",
        "one Space plus private invariant PhantomData<S>; no duplicated SpaceData and no unchecked public constructor",
        public_generics="S: TupleSpec = Dyn",
        context_ownership="owns the contained O(1)-clone Space handle",
        cow_clone_for_write="Clone is O(1); shape mutation consumes the witness and returns the exact preserved/weakened descriptor declared by the API",
        mutation_validity="every constructor/refinement validates set kind and S; erase/widen is allocation-free; dimension surgery returns S::Weakened when it invalidates facts",
        send_sync=SEMANTIC_HANDLE_TRAITS,
        variance="invariant in S",
        equality="delegates to Space structural equality; the descriptor is proof metadata, not another equality input",
        hashing="no public Hash",
        parse_owner="typed parsing validates caller-selected S; ordinary parsing returns Dyn",
        format_owner="delegates to Space canonical Display",
        rationale="A checked witness gives empty constructors a tuple identity and prevents typed handles from guessing shape from missing elements.",
    ),
    entry(
        "MapSpace<D, R>",
        "space",
        "checked map-shaped Space witness carrying final domain D and range R descriptors",
        "one Space plus private invariant PhantomData<(D, R)>; no duplicated SpaceData and no unchecked public constructor",
        public_generics="D: TupleSpec = Dyn, R: TupleSpec = Dyn",
        context_ownership="owns the contained O(1)-clone Space handle",
        cow_clone_for_write="Clone is O(1); tuple algebra rewraps the same or transformed Space under the exact result descriptors",
        mutation_validity="every constructor/refinement validates map kind and both descriptors; endpoint surgery weakens only affected descriptors and general moves weaken both",
        send_sync=SEMANTIC_HANDLE_TRAITS,
        variance="invariant in D and R",
        equality="delegates to Space structural equality; generic descriptors do not alter runtime equality",
        hashing="no public Hash",
        parse_owner="typed parsing validates caller-selected D/R; ordinary parsing returns Dyn/Dyn",
        format_owner="delegates to Space canonical Display",
        rationale="The two-endpoint checked witness is the runtime anchor for every statically stated map tuple equation.",
    ),
    entry(
        "TypedSetHandle<S, P> / TypedMapHandle<D, R, P>",
        "private::typed_handle",
        "private safe-Rust storage seam for concrete typed public handles; never exported as a generic object lattice",
        "a checked SetSpace<S> or MapSpace<D, R> stored beside exactly one CowHandle<P>; payload P is descriptor-erased and its coefficient layout must match the checked space",
        public_generics="private P plus invariant tuple descriptors; public types remain concrete newtypes",
        context_ownership="the checked Space keeps Context alive; every nested semantic component is context-checked",
        cow_clone_for_write=TYPED_HANDLE_CLONE,
        mutation_validity="a private transaction validates the post-space/layout equation before publication; panic/cancellation drops partial state; erasure/refinement rewraps the same two handles without payload clone",
        send_sync=SEMANTIC_HANDLE_TRAITS,
        variance="invariant in S/D/R and private P",
        equality="delegated only to each concrete public contract",
        hashing="delegated only to private structural keys; never public by default",
        rationale="Storing the checked space permits frozen borrowed space() getters without unsafe reference casting, while tuple erasure remains O(1).",
    ),
    entry(
        "ReorderingPlan",
        "space::reorder",
        "private immutable parameter-alignment and dimension-reordering plan",
        "target Space, source length, destination length, and Vec<usize> mapping every source coefficient position to one destination position",
        context_ownership="owns target Space and therefore its Context; source compatibility is checked before application",
        mutation_validity="construction validates total mapping, bounds, injectivity where required, and named-parameter identity; extension creates a new validated plan",
        send_sync="private type reachable only in a !Send + !Sync context universe",
        equality="no public equality",
        hashing="not hashed",
        rationale="One final alignment plan feeds spaces, divisions, affine rows, relations, and composite components without separate ad hoc reorderings.",
    ),
    entry(
        "DenseMatrix / CoefficientLayout",
        "private::coeff",
        "private single owned row format for vectors, matrices, local divisions, affine coefficients, constraints, and relation tableaux",
        "DenseMatrix { rows: usize, cols: usize, data: Vec<Integer> } in row-major contiguous storage; CoefficientLayout fixes block counts and checked offsets without owning coefficients",
        coefficient_ordering=CANONICAL_CONSTRAINT_ORDER,
        div_ordering=CANONICAL_DIV_ORDER,
        cow_clone_for_write="DenseMatrix is owned by a final payload; the owning CowHandle controls cloning, and unique writers mutate contiguous storage in place",
        mutation_validity="row width and data length are checked on construction and every shape edit; block moves use CoefficientLayout; no second tableau or per-row Vec representation exists",
        send_sync="private exact storage; public containing objects remain !Send + !Sync",
        equality="exact shape and Integer entries for private structural comparisons",
        hashing="private stable exact-entry hash only where a matching structural key requires it",
        rationale="One row-major representation preserves C's dense row access, allocation order, and solver input without conversion to a temporary tableau.",
    ),
    entry(
        "SetMatrixOrder / MapMatrixOrder",
        "low_level::mat",
        "validated coefficient-block permutations for public equality/inequality matrix import and export",
        "SetMatrixOrder contains each of Constant, Param, Set, Div exactly once; MapMatrixOrder contains each of Constant, Param, In, Out, Div exactly once; construction rejects duplicates or omissions",
        coefficient_ordering="values describe only external matrix block permutation; internal rows always remain canonical [constant, parameters, input/set, output, divisions]",
        mutation_validity="immutable after validation; conversion copies/reorders columns once and never changes the relation's internal canonical layout",
        send_sync="Send + Sync plain validated values",
        equality="structural block-order equality",
        hashing="structural hashing if used as a private plan key",
        rationale="Validated family-specific values replace raw repeated isl_dim_type arguments without making arbitrary coefficient layouts persistent.",
    ),
    entry(
        "LocalSpace",
        "space::local",
        "dynamic Space plus an ordered local-division environment; deliberately has no tuple generic because constraints may be set- or map-shaped",
        "CowHandle<LocalSpaceData>; LocalSpaceData stores Space and one DenseMatrix division table whose CoefficientLayout matches the Space and division count",
        context_ownership="stored Space owns the originating Context",
        coefficient_ordering=CANONICAL_CONSTRAINT_ORDER,
        div_ordering=CANONICAL_DIV_ORDER + "; definitions retain all div columns, and normalized order permits dependencies only on earlier known divisions",
        cow_clone_for_write="Clone is O(1); unique edits reuse LocalSpaceData, shared edits clone Space plus one contiguous division table",
        semantic_flags="known division iff denominator is nonzero; no implicit sorted/normalized claim is inferred from storage order",
        mutation_validity="dimension reorder applies the same ReorderingPlan to Space and every row; div insertion/removal updates every row width; normalization/sorting is explicit and cancellation cannot publish a half-reordered table",
        send_sync=SEMANTIC_HANDLE_TRAITS,
        equality="named plain equality compares Space and exact ordered division definitions; no PartialEq trait",
        hashing=NO_PUBLIC_HASH,
        parse_owner="space::local syntax lowering owns LocalSpace grammar",
        format_owner="space::local writes canonical division definitions through syntax-format-core",
        rationale="The table matches isl_local_space's exact division equations and remains the only local-division representation used by later algorithms.",
    ),
    entry(
        "IntVec",
        "low_level::vec",
        "opaque initialized exact-integer vector; arbitrary uninitialized allocation is impossible",
        "CowHandle<IntVecData>; IntVecData owns Context and one DenseMatrix constrained to one row",
        context_ownership="IntVecData owns a cloned Context",
        coefficient_ordering="raw positional integer elements; semantic owners apply CoefficientLayout rather than IntVec itself guessing blocks",
        cow_clone_for_write="Clone is O(1); unique vector operations mutate the row in place, shared operations clone exactly its contiguous Integer elements",
        mutation_validity="length/initialized-data invariant always holds; all resizing initializes new entries to zero and bounds are contract checked",
        send_sync=SEMANTIC_HANDLE_TRAITS,
        equality="named is_equal compares exact length and entries after Context compatibility checking; no PartialEq trait",
        hashing=NO_PUBLIC_HASH,
        format_owner="low_level::vec owns canonical/debug integer-vector formatting",
        rationale="The final initialized vector is both an advanced public tool and the shared dense row carrier for exact algorithms.",
    ),
    entry(
        "IntMat / MatrixError",
        "low_level::mat",
        "opaque initialized exact-integer matrix plus focused singular/rank failure values",
        "CowHandle<IntMatData> over Context plus DenseMatrix; MatrixError is an owned enum for singular, rank-deficient, or dimension-inapplicable valid inputs",
        context_ownership="IntMatData owns a cloned Context; MatrixError owns no Context",
        coefficient_ordering="raw row-major matrix elements unless a SetMatrixOrder/MapMatrixOrder import/export boundary supplies semantic blocks",
        cow_clone_for_write="IntMat Clone is O(1); unique operations mutate contiguous rows in place, shared operations clone one DenseMatrix; MatrixError is not COW",
        mutation_validity="rows*cols initialized-data invariant always holds; row/column edits preserve rectangular shape; Result is committed only after exact elimination completes",
        send_sync="IntMat is !Send + !Sync; MatrixError is Send + Sync",
        equality="named is_equal compares exact shape and entries after Context compatibility checking; MatrixError is structural",
        hashing=NO_PUBLIC_HASH,
        format_owner="low_level::mat owns canonical/debug matrix formatting and MatrixError Display/Error",
        rationale="One dense matrix representation supports public algebra and later solver kernels without borrowed submatrix flags or uninitialized safe APIs.",
    ),
    entry(
        "MultiVal<S>",
        "aff::value_tuple",
        "concrete homogeneous tuple of exact Val components with result descriptor S",
        "CowHandle<MultiValData> containing result Space and Vec<Val> in result-coordinate order; public wrapper carries invariant S but exposes no generic Multi<T>",
        public_generics="S: TupleSpec = Dyn",
        context_ownership="stored Space and every Val retain one compatible Context universe",
        coefficient_ordering="component index is exactly result-coordinate order; no scalar coefficient rows",
        cow_clone_for_write="Clone is O(1); unique mutation updates Vec slots in place, shared mutation clones the Vec and O(1) component handles",
        mutation_validity="Vec length always equals result arity; tuple surgery updates Space and components transactionally; no implicit sorting",
        send_sync=SEMANTIC_HANDLE_TRAITS,
        variance="invariant in S",
        equality="named is_equal/plain_is_equal only; no PartialEq because Val NaN and Context contracts require explicit semantics",
        hashing=NO_PUBLIC_HASH,
        iterator_lifetimes="iter borrows self and yields owned O(1)-clone Val handles in exact coordinate order with ExactSizeIterator",
        parse_owner="aff::multi_val owns semantic lowering from shared parser mechanics",
        format_owner="aff::multi_val owns canonical ISL Display/Debug",
        rationale="The phase-1 multi value is a concrete final family, not a public instantiation of a generic object lattice.",
    ),
    entry(
        "MultiId<S>",
        "aff::value_tuple",
        "concrete homogeneous tuple of Id components with result descriptor S",
        "CowHandle<MultiIdData> containing result Space and Vec<Id> in result-coordinate order; public wrapper carries invariant S",
        public_generics="S: TupleSpec = Dyn",
        context_ownership="stored Space and every Id belong to one retained Context universe",
        coefficient_ordering="component index is exactly result-coordinate order",
        cow_clone_for_write="Clone is O(1); unique mutation updates Vec slots in place, shared mutation clones the Vec and O(1) Id handles",
        mutation_validity="Vec length equals result arity; every replacement checks Context; tuple surgery updates Space and components transactionally",
        send_sync=SEMANTIC_HANDLE_TRAITS,
        variance="invariant in S",
        equality="named plain_is_equal uses component Id identity and exact Space contract; no PartialEq trait",
        hashing=NO_PUBLIC_HASH,
        iterator_lifetimes="iter borrows self and yields owned O(1)-clone Id handles in exact coordinate order with ExactSizeIterator",
        parse_owner="aff::multi_id owns semantic lowering from shared parser mechanics",
        format_owner="aff::multi_id owns canonical ISL Display/Debug",
        rationale="This concrete tuple preserves identity-bearing component order needed by bind/unbind operations.",
    ),
    entry(
        "Aff<S>",
        "aff::model",
        "single rational quasi-affine expression over typed domain S with anonymous scalar result",
        "CowHandle<AffData>; AffData stores LocalSpace plus one IntVec homogeneous coefficient row; public wrapper carries invariant S",
        public_generics="S: TupleSpec = Dyn",
        context_ownership="LocalSpace and coefficient IntVec retain the same originating Context",
        coefficient_ordering="[denominator, constant, parameters, input/domain, local divisions]; normal denominator is positive and the published row is gcd-normalized; denominator=0 with constant=0 is NaN",
        div_ordering=CANONICAL_DIV_ORDER + "; every Aff LocalSpace division is known before publication",
        cow_clone_for_write="Clone is O(1); unique arithmetic reuses AffData and nested unique rows, shared mutation clones LocalSpace/IntVec handles before their writes",
        semantic_flags="NaN is encoded only by the frozen homogeneous-row state; no hidden normalized flag or special public bigint",
        mutation_validity="coefficient and LocalSpace shapes always match; arithmetic/reordering preserves exact denominator semantics; explicit normalize/remove-unused-divs commits atomically and no partial result survives cancellation",
        send_sync=SEMANTIC_HANDLE_TRAITS,
        variance="invariant in S",
        equality="named plain/is_equal predicates only; no PartialEq or Hash",
        hashing=NO_PUBLIC_HASH,
        parse_owner="aff::syntax owns Aff grammar/lowering and validates requested S",
        format_owner="aff owns canonical ISL Display/Debug using LocalSpace division order",
        rationale="The payload directly matches isl_aff's local-space plus homogeneous vector and remains the solver-facing affine form.",
    ),
    entry(
        "Constraint",
        "low_level::constraint",
        "dynamic equality or nonnegative inequality over one LocalSpace",
        "CowHandle<ConstraintData>; ConstraintData stores ConstraintKind::{Equality, Inequality}, LocalSpace, and one IntVec coefficient row",
        context_ownership="LocalSpace and IntVec retain one compatible Context",
        coefficient_ordering=CANONICAL_CONSTRAINT_ORDER + "; there is no denominator column",
        div_ordering="uses the LocalSpace division order; coefficients address every local division position",
        cow_clone_for_write="Clone is O(1); unique scalar edits reuse ConstraintData and row storage, shared edits clone handles before write",
        semantic_flags="ConstraintKind is the complete equality/inequality state",
        mutation_validity="row width always matches LocalSpace; coefficient edits require integer Val; negate changes inequality constant by the exact isl rule and never changes kind accidentally",
        send_sync=SEMANTIC_HANDLE_TRAITS,
        equality="named exact structural predicates/comparison only; no PartialEq trait",
        hashing=NO_PUBLIC_HASH,
        format_owner="low_level::constraint owns canonical ISL Display/Debug",
        rationale="A standalone constraint reuses the exact final coefficient order instead of introducing an alternate formula representation.",
    ),
    entry(
        "BasicRelationData",
        "private::relation",
        "descriptor-erased final payload shared only by distinct BasicSet and BasicMap public wrappers",
        "CoefficientLayout plus row-major DenseMatrix equalities, inequalities, and division definitions; Cell<BasicFacts>; RefCell<SampleCache>; the checked typed wrapper owns the matching Space",
        context_ownership="matching typed Space retains Context; every cached IntVec is checked against it",
        coefficient_ordering=CANONICAL_CONSTRAINT_ORDER + "; equality rows precede inequality rows only as separate dense tables, never by pointer aliasing",
        div_ordering=CANONICAL_DIV_ORDER,
        cow_clone_for_write="clone_for_write copies exact rows, semantic proof facts, and SampleCache like isl_basic_map_dup; CowHandle supplies COW isolation and public Clone remains O(1)",
        semantic_flags="Published is a Rust ownership/visibility invariant, not C ISL_BASIC_MAP_FINAL and not evidence that isl_basic_map_finalize ran; Empty is represented through SampleCache::Empty; NoImplicit; NoRedundant; Rational mode; Sorted; NormalizedDivs; AllEqualities; ReducedCoefficients; every proof flag is known-true or unknown, never guessed false",
        caches="SampleCache::{Unknown, Empty, Witness(IntVec)}; witness order is [denominator, parameters, input/set, output, local divisions] and is retained only while it satisfies all rows",
        mutation_validity="metadata-only relabel preserves facts/sample; adding a constraint preserves Empty, invalidates Witness, and applies the distinct C equality or inequality proof-bit mask; deleting at least one constraint invalidates Empty but preserves a valid Witness; semantics-preserving div or coefficient edits preserve Empty, invalidate an untransformed Witness, and clear affected NoImplicit/NoRedundant/Sorted/NormalizedDivs/AllEqualities/ReducedCoefficients proofs; explicit algorithms set proofs only after successful completion",
        send_sync="private payload is !Sync through Cell/RefCell and reachable only from !Send + !Sync handles",
        equality="private plain structural comparison follows ordered rows/flags only where the named public method requires it",
        hashing="private representation hash may index algorithms but is never a Rust Hash contract",
        rationale="C semantic proof states and the sample cache are explicit; Rust publication is kept separate from C finalization so Phase-4 code cannot mistake ownership state for completed redundant-div removal.",
    ),
    entry(
        "BasicSet<S>",
        "set::model",
        "distinct public basic set handle; never an alias of BasicMap even though both use BasicRelationData",
        "TypedSetHandle<S, BasicRelationData>; checked set Space determines the layout's parameter/set blocks",
        public_generics="S: TupleSpec = Dyn",
        context_ownership="typed Space keeps the originating Context alive",
        coefficient_ordering="[constant, parameters, set, local divisions]",
        div_ordering="[denominator, constant, parameters, set, all local divisions]",
        cow_clone_for_write=TYPED_HANDLE_CLONE + "; BasicRelationData applies its frozen fact/sample transition table",
        semantic_flags="delegates to BasicRelationData; set kind is guaranteed by TypedSetHandle",
        caches="delegates SampleCache to BasicRelationData",
        mutation_validity="all public results are Published, which is not evidence that C isl_basic_map_finalize ran; tuple facts and checked Space/layout remain coherent after every structural operation",
        send_sync=SEMANTIC_HANDLE_TRAITS,
        variance="invariant in S",
        equality="named plain/semantic equality only; no PartialEq trait",
        hashing=NO_PUBLIC_HASH,
        iterator_lifetimes="constraints iterator borrows self and yields owned O(1)-clone Constraint handles without an intermediate list",
        parse_owner="set::syntax owns BasicSet lowering and typed validation",
        format_owner="set owns canonical ISL Display/Debug",
        rationale="Public set/map type separation is enforced independently of shared private algorithm storage.",
    ),
    entry(
        "BasicMap<D, R>",
        "map::model",
        "distinct public basic relation handle; never an alias of BasicSet",
        "TypedMapHandle<D, R, BasicRelationData>; checked map Space determines parameter/input/output layout blocks",
        public_generics="D: TupleSpec = Dyn, R: TupleSpec = Dyn",
        context_ownership="typed Space keeps the originating Context alive",
        coefficient_ordering="[constant, parameters, input, output, local divisions]",
        div_ordering="[denominator, constant, parameters, input, output, all local divisions]",
        cow_clone_for_write=TYPED_HANDLE_CLONE + "; BasicRelationData applies its frozen fact/sample transition table",
        semantic_flags="delegates to BasicRelationData; map kind is guaranteed by TypedMapHandle",
        caches="delegates SampleCache to BasicRelationData",
        mutation_validity="all public results are Published, which is not evidence that C isl_basic_map_finalize ran; endpoint-specific surgery transforms only the matching blocks and tuple facts",
        send_sync=SEMANTIC_HANDLE_TRAITS,
        variance="invariant in D and R",
        equality="named plain/semantic equality only; no PartialEq trait",
        hashing=NO_PUBLIC_HASH,
        iterator_lifetimes="constraints iterator borrows self and yields owned O(1)-clone Constraint handles without an intermediate list",
        parse_owner="map::syntax owns BasicMap lowering and typed validation",
        format_owner="map owns canonical ISL Display/Debug",
        rationale="The wrapper makes domain/range identity and set/map separation compile-time facts while reusing the exact same tableau engine.",
    ),
    entry(
        "Point<S>",
        "set::point",
        "typed rational point in set space S; invalid/empty samples are represented by Option<Point>, never a sentinel Point",
        "TypedSetHandle<S, PointData>; PointData stores one gcd-normalized IntVec homogeneous coordinate row",
        public_generics="S: TupleSpec = Dyn",
        context_ownership="typed Space and coordinate row retain one Context",
        coefficient_ordering="[positive denominator, parameter numerators, set-coordinate numerators] with one shared denominator",
        cow_clone_for_write="Clone is O(1); unique coordinate writes reuse PointData/IntVec, shared writes clone the one row",
        mutation_validity="row width matches Space; denominator stays positive and common gcd is removed before publication; parameter alignment transforms the full row atomically",
        send_sync=SEMANTIC_HANDLE_TRAITS,
        variance="invariant in S",
        equality="named coordinate/space semantics only; no PartialEq trait",
        hashing=NO_PUBLIC_HASH,
        format_owner="set::point owns canonical ISL Display/Debug",
        rationale="A shared-denominator homogeneous vector preserves the C point fast path and avoids per-coordinate rational allocation.",
    ),
    entry(
        "RelationData",
        "private::relation",
        "descriptor-erased union-of-basic payload shared only by distinct Set and Map public wrappers",
        "Vec<CowHandle<BasicRelationData>> pieces plus Cell<RelationFacts> and [OnceCell<CowHandle<BasicRelationData>>; 2] simple-hull caches; typed wrapper owns the one matching Space",
        context_ownership="typed Space retains Context; all pieces and cached hulls are layout/context compatible",
        coefficient_ordering="every piece uses the one BasicRelationData canonical layout",
        div_ordering="each piece owns its ordered definitions; pieces need not share local divisions",
        cow_clone_for_write="clone_for_write O(n)-clones piece handles and copies Normalized/Disjoint facts but always starts both hull caches empty; unique mutation also clears both hull caches before write, exactly like isl_map_cow",
        semantic_flags="RelationFacts has independently known Normalized and Disjoint states; absence means unknown and never triggers hidden work",
        caches="simple_hull[Unshifted] and simple_hull[Shifted] are two interior OnceCell basic-relation handles and may be filled through a shared receiver",
        mutation_validity="metadata/bijective space transforms preserve Normalized/Disjoint only when their proof is invariant; add/remove/replace/edit piece clears Normalized and clears Disjoint unless the operation proves disjointness; every mutation clears both hull slots; explicit normalize/coalesce/sort sets facts only after completion",
        send_sync="private payload is !Sync through Cell/OnceCell and reachable only from !Send + !Sync handles",
        equality="no trait equality; named predicates select plain structural or solver semantic comparison",
        hashing="private structural hashes only; no public Hash",
        rationale="The payload reserves both C relation flags and both shifted hull caches before phase-4 algorithms begin.",
    ),
    entry(
        "Set<S>",
        "set::model",
        "distinct public union-of-basic set handle; never a Map alias",
        "TypedSetHandle<S, RelationData>; RelationData pieces are interpreted with the checked set Space",
        public_generics="S: TupleSpec = Dyn",
        context_ownership="typed Space retains the Context for pieces and caches",
        coefficient_ordering="delegates canonical set rows to every BasicRelationData piece",
        div_ordering="local to each BasicRelationData piece",
        cow_clone_for_write=TYPED_HANDLE_CLONE + "; RelationData always clears both hull caches before mutation",
        semantic_flags="Normalized and Disjoint delegate to RelationData",
        caches="shifted/unshifted simple hulls delegate to RelationData; each basic piece owns SampleCache",
        mutation_validity="piece changes follow RelationData transitions; no implicit normalization, coalescing, sorting, or disjointness proof",
        send_sync=SEMANTIC_HANDLE_TRAITS,
        variance="invariant in S",
        equality="no PartialEq; plain and solver-backed named predicates remain distinct",
        hashing=NO_PUBLIC_HASH,
        iterator_lifetimes="basic_sets borrows self and yields BasicSet<S> O(1) handles; points additionally borrow the invariant CancelScope and cannot escape it",
        parse_owner="set::syntax owns Set lowering and typed validation",
        format_owner="set owns canonical ISL Display/Debug and sorts only output views when canonical text requires it",
        rationale="The set wrapper preserves its public identity and all cache behavior while sharing private relation algorithms.",
    ),
    entry(
        "Map<D, R>",
        "map::model",
        "distinct public union-of-basic map handle; never a Set alias",
        "TypedMapHandle<D, R, RelationData>; RelationData pieces are interpreted with the checked map Space",
        public_generics="D: TupleSpec = Dyn, R: TupleSpec = Dyn",
        context_ownership="typed Space retains the Context for pieces and caches",
        coefficient_ordering="delegates canonical map rows to every BasicRelationData piece",
        div_ordering="local to each BasicRelationData piece",
        cow_clone_for_write=TYPED_HANDLE_CLONE + "; RelationData always clears both hull caches before mutation",
        semantic_flags="Normalized and Disjoint delegate to RelationData",
        caches="shifted/unshifted simple hulls delegate to RelationData; each basic piece owns SampleCache",
        mutation_validity="piece changes follow RelationData transitions; domain/range transforms apply exact coefficient blocks and tuple equations; no implicit normalization/coalescing/sorting",
        send_sync=SEMANTIC_HANDLE_TRAITS,
        variance="invariant in D and R",
        equality="no PartialEq; plain and solver-backed named predicates remain distinct",
        hashing=NO_PUBLIC_HASH,
        iterator_lifetimes="basic_maps borrows self and yields BasicMap<D, R> O(1) handles without materializing a list",
        parse_owner="map::syntax owns Map lowering and typed validation",
        format_owner="map owns canonical ISL Display/Debug",
        rationale="Domain/range typing and public identity remain separate from the shared union-of-basic payload.",
    ),
    entry(
        "StoredResult2<A, B>",
        "private::shared",
        "private immutable two-component result aggregate; never exported as a generic public object",
        "two already-opaque semantic handles A and B stored in private fields; there is no independently mutable outer payload and no duplicate component data",
        public_generics="private A/B only; concrete users are FixedBox and StrideInfo",
        context_ownership="component handles retain their Context and construction checks they share one universe",
        cow_clone_for_write="Clone is O(1) by cloning the two existing COW handles; no outer clone_for_write exists because the aggregate has no mutation API",
        mutation_validity="constructed only after both completed components and their tuple equation validate; typed erasure/widening rewraps the component handles allocation-free",
        send_sync="follows its !Send + !Sync semantic components",
        variance="private helper; concrete public wrappers are invariant in tuple descriptors",
        equality="delegated only to the concrete named result contract",
        hashing="not public",
        iterator_lifetimes="stored component getters borrow the concrete owner and therefore need no refcount increment",
        rationale="An immutable aggregate is the safe representation for borrowed typed component getters; all mutable semantic storage still uses the universal CowHandle mechanism.",
    ),
    entry(
        "FixedBox<D, R>",
        "set::model",
        "opaque fixed-size half-open box result over D -> R, including the parseable invalid value state",
        "private fields store Space plus StoredResult2<MultiAff<D, R>, MultiVal<R>>; invalidity is encoded by NaN offsets with matching infinite sizes exactly as ISL text permits",
        public_generics="D: TupleSpec = Dyn, R: TupleSpec = Dyn",
        context_ownership="Space, offset, and size retain one compatible Context",
        cow_clone_for_write="Clone is allocation-free O(1) by cloning Space and the two component COW handles; the public value is immutable after construction and has no outer clone-for-write path",
        semantic_flags="validity is derived from the frozen NaN/infinity component state, not a contradictory cached bool",
        mutation_validity="constructors/parsing validate matching D/R spaces and component arity; solver failure returns Option before construction, while parsed invalid boxes retain their exact observable state",
        send_sync=SEMANTIC_HANDLE_TRAITS,
        variance="invariant in D and R",
        equality="named plain_is_equal compares the stored component values; no PartialEq trait",
        hashing=NO_PUBLIC_HASH,
        parse_owner="set::box owns FixedBox grammar/lowering",
        format_owner="set::box owns canonical ISL Display/Debug",
        rationale="Stored components permit the frozen borrowed getters and preserve C's invalid-box textual/value semantics.",
    ),
    entry(
        "StrideInfo<S>",
        "set::model",
        "opaque stride and affine offset result for one typed set coordinate",
        "StoredResult2<Val, Aff<S>> in private fields so stride and offset are stable typed borrows",
        public_generics="S: TupleSpec = Dyn",
        context_ownership="stride and offset retain one compatible Context",
        cow_clone_for_write="Clone is allocation-free O(1) by cloning the two component COW handles; immutable result has no outer clone-for-write path",
        semantic_flags="none; stride sign/value and offset are exact semantic values",
        mutation_validity="constructor validates compatible Context and the algorithm publishes only a completed combined gcd/offset result",
        send_sync=SEMANTIC_HANDLE_TRAITS,
        variance="invariant in S",
        equality="no public equality contract",
        hashing="no public hashing",
        iterator_lifetimes="borrowed stride/offset getters are valid for self because both components are stored",
        format_owner="not independently formatted",
        rationale="The immutable two-component payload matches C while making both getters stable borrows.",
    ),
    entry(
        "MultiData<E> / ExplicitDomain<E>",
        "private::composite::multi",
        "private concrete-family storage helper; never a public Multi<T>",
        "MultiData stores Vec<E> in result order; explicit-domain families use ExplicitDomain::{Components(Vec<E>), EmptyResult { domain }} so only zero-result values carry an independently stored domain",
        public_generics="private E only; allowed instantiations are enumerated by concrete public families",
        cow_clone_for_write="owning public CowHandle makes Clone O(1); clone_for_write allocates one Vec and O(1)-clones elements, while unique component edits stay in place",
        mutation_validity="component count equals result arity; EmptyResult is selected iff arity is zero; component domains/spaces match and no operation invents a domain from an empty Vec",
        send_sync="private helper follows its !Send + !Sync semantic elements",
        equality="delegated only to concrete named operations",
        hashing="private structural hashing only where explicitly required",
        iterator_lifetimes="coordinate iterators borrow the concrete owner and yield owned O(1) element handles in exact result order",
        rationale="This mirrors isl_multi_templ's vector and its zero-result explicit-domain union without exposing false uniformity.",
    ),
    entry(
        "PiecewiseData<E>",
        "private::composite::piecewise",
        "private concrete-family piece storage helper; never a public Pw<T>",
        "Vec<Piece<E>> preserving algorithm/insertion order; each Piece stores a non-plain-empty Set domain and E value with the exact matching function space",
        public_generics="private E only; allowed instantiations are enumerated per concrete public family",
        cow_clone_for_write="owning public CowHandle makes Clone O(1); clone_for_write allocates one Vec and O(1)-clones domain/value handles; unique edits reuse capacity",
        semantic_flags="published piece domains are pairwise disjoint for function families; no normalized/coalesced/sorted flag is inferred",
        mutation_validity="piece insert validates Context/space, elides only plainly empty/default pieces under the C family rule, and preserves disjointness; general union/refinement algorithms rebuild before commit; no implicit coalescing or sorting",
        send_sync="private helper follows its !Send + !Sync semantic elements",
        equality="delegated to concrete named plain/semantic operations",
        hashing="private representation hash only; no public Hash",
        iterator_lifetimes="pieces borrows the owner and yields owned O(1)-clone (domain, value) pairs in stored order",
        rationale="The vector payload preserves C piece traversal and allocation behavior while keeping family capabilities explicit.",
    ),
    entry(
        "UnionData<P> / UnionMultiData<P>",
        "private::composite::union",
        "private semantic-union storage helpers; never public Union<T>",
        "parameter Space plus HashMap<TupleKey, P>; TupleKey ignores parameters and ordinary dimension IDs but preserves tuple arity/Id/nesting; UnionMultiData adds domain groups whose inner HashMap is keyed by full result tuple for multiple ranges on one domain",
        public_generics="private P only; concrete union families enumerate the sole legal instantiations",
        context_ownership="parameter Space and every part retain one compatible Context",
        cow_clone_for_write="owning public CowHandle makes Clone O(1); clone_for_write clones the hash tables and O(1) part handles; unique insertion/removal mutates in place",
        semantic_flags="empty-part elision and same-key semantic merging are invariants; HashMap iteration order has no semantic meaning",
        mutation_validity="alignment rebuilds keys under the aligned parameter Space; insertion validates role descriptors and merges the same tuple key with the family-specific union operation; removal drops empty groups; no implicit normalize/coalesce/sort",
        send_sync="private helper follows its !Send + !Sync semantic parts",
        equality="unordered named comparison by TupleKey and semantic parts; no public PartialEq inherited from HashMap",
        hashing="TupleKey hash exactly matches its parameter-ignoring structural equality; no public union Hash",
        iterator_lifetimes="member iterators borrow the union and yield owned O(1)-clone concrete parts; order is explicitly unspecified and no temporary Vec is built",
        rationale="Opaque COW hash storage retains empty witnesses, same-space merging, heterogeneous roles, and honest unordered iteration costs.",
    ),
    entry(
        "MultiAff<D, R>",
        "aff::model",
        "concrete tuple of Aff coordinates defining D -> R",
        "TypedMapHandle<D, R, MultiData<Aff<Dyn>>>; each erased component is checked against the wrapper domain and corresponds to one range coordinate",
        public_generics="D: TupleSpec = Dyn, R: TupleSpec = Dyn",
        context_ownership="typed Space and all Aff components retain one Context",
        coefficient_ordering="component order is range-coordinate order; each Aff uses canonical affine row/div ordering",
        div_ordering="component LocalSpaces may differ until explicit align_divs-style internal preparation; no duplicated common tableau",
        cow_clone_for_write=TYPED_HANDLE_CLONE + "; MultiData clone_for_write clones only component handles",
        mutation_validity="component count equals R arity and every component domain matches D; tuple products/reversal rebuild exact checked Space and component order transactionally",
        send_sync=SEMANTIC_HANDLE_TRAITS,
        variance="invariant in D and R",
        equality="named plain/is_equal only; no PartialEq or Hash",
        hashing=NO_PUBLIC_HASH,
        iterator_lifetimes="iter/at borrow self; iter yields owned Aff<D> handles in exact range order and is ExactSizeIterator",
        parse_owner="aff::multi_aff owns grammar/lowering and typed validation",
        format_owner="aff::multi_aff owns canonical ISL Display/Debug",
        rationale="The final concrete multi-affine family shares affine rows directly and never converts to a separate vector-function representation.",
    ),
    entry(
        "PwAff<S>",
        "aff::composite",
        "concrete piecewise scalar affine function over S with anonymous result",
        "TypedMapHandle<S, Anonymous, PiecewiseData<Aff<Dyn>>>; every piece domain/value is checked against the stored map Space",
        public_generics="S: TupleSpec = Dyn",
        context_ownership="typed Space and all piece handles retain one Context",
        coefficient_ordering="delegates to each Aff component",
        div_ordering="local to each Aff/Set piece",
        cow_clone_for_write=TYPED_HANDLE_CLONE + "; PiecewiseData clone_for_write clones only piece handles",
        semantic_flags="pairwise-disjoint published domains; no hidden simplification state",
        mutation_validity="piece operations follow PiecewiseData rules and preserve scalar anonymous result; no implicit coalescing/sorting/normalization",
        send_sync=SEMANTIC_HANDLE_TRAITS,
        variance="invariant in S",
        equality="named plain/is_equal only; no PartialEq or Hash",
        hashing=NO_PUBLIC_HASH,
        iterator_lifetimes="pieces borrows self and yields owned (Set<S>, Aff<S>) handles with ExactSizeIterator",
        parse_owner="aff::pw_aff owns grammar/lowering and typed validation",
        format_owner="aff::pw_aff owns canonical ISL Display/Debug",
        rationale="The stored typed function Space makes the frozen borrowed space() getter possible without changing COW behavior.",
    ),
    entry(
        "PwMultiAff<D, R>",
        "aff::composite",
        "concrete piecewise multi-affine function D -> R",
        "TypedMapHandle<D, R, PiecewiseData<MultiAff<Dyn, Dyn>>> with pairwise-disjoint domains",
        public_generics="D: TupleSpec = Dyn, R: TupleSpec = Dyn",
        context_ownership="typed Space and every domain/MultiAff retain one Context",
        coefficient_ordering="piece order is stored order; each MultiAff component uses result-coordinate and affine canonical order",
        div_ordering="local to nested affine/basic-set components",
        cow_clone_for_write=TYPED_HANDLE_CLONE + "; PiecewiseData clone_for_write clones only piece handles",
        semantic_flags="pairwise-disjoint published domains; no implicit normalized/coalesced state",
        mutation_validity="pieces match the exact D -> R Space; tuple transforms update space, domains, and values atomically; no implicit coalescing/sorting",
        send_sync=SEMANTIC_HANDLE_TRAITS,
        variance="invariant in D and R",
        equality="named plain/is_equal only; no PartialEq or Hash",
        hashing=NO_PUBLIC_HASH,
        iterator_lifetimes="pieces borrows self and yields owned (Set<D>, MultiAff<D, R>) handles with ExactSizeIterator",
        parse_owner="aff::pw_multi_aff owns grammar/lowering and typed validation",
        format_owner="aff::pw_multi_aff owns canonical ISL Display/Debug",
        rationale="This preserves the C piecewise-vector layout rather than flattening it into componentwise piecewise scalars.",
    ),
    entry(
        "MultiPwAff<D, R>",
        "aff::composite",
        "concrete result-coordinate tuple of PwAff values D -> R with explicit domain for zero-result functions",
        "TypedMapHandle<D, R, ExplicitDomain<PwAff<Dyn>>>; Components are in R order, while EmptyResult stores Set<Dyn> domain exactly when R arity is zero",
        public_generics="D: TupleSpec = Dyn, R: TupleSpec = Dyn",
        context_ownership="typed Space, components, and explicit empty-result domain retain one Context",
        coefficient_ordering="component order is R-coordinate order; nested PwAff/Aff rows remain canonical",
        div_ordering="local to nested component pieces",
        cow_clone_for_write=TYPED_HANDLE_CLONE + "; ExplicitDomain clone_for_write clones component/domain handles only",
        semantic_flags="explicit-domain variant is determined solely by zero result arity",
        mutation_validity="nonempty result domain is the intersection semantics of components; zero-result operations transform the stored explicit domain; never infer a domain from an empty component Vec",
        send_sync=SEMANTIC_HANDLE_TRAITS,
        variance="invariant in D and R",
        equality="named plain/is_equal only; no PartialEq or Hash",
        hashing=NO_PUBLIC_HASH,
        iterator_lifetimes="iter borrows self and yields owned PwAff<D> handles in exact R order",
        parse_owner="aff::multi_pw_aff owns grammar/lowering and typed validation",
        format_owner="aff::multi_pw_aff owns canonical ISL Display/Debug",
        rationale="The explicit-domain enum faithfully preserves isl_multi_pw_aff's otherwise-unrepresentable zero-component domain.",
    ),
    entry(
        "UnionSet<S>",
        "union_map::model",
        "opaque heterogeneous semantic union of set members whose runtime tuples satisfy broad descriptor S",
        "CowHandle<UnionSetData> containing parameter Space and UnionData<Set<Dyn>> keyed by set TupleKey; public wrapper carries invariant S",
        public_generics="S: TupleSpec = Dyn",
        context_ownership="parameter Space and every member retain one Context",
        cow_clone_for_write="Clone is O(1); unique union insertion/removal mutates hash storage, shared mutation clones tables and member handles",
        semantic_flags="plain-empty members are absent; each tuple key has one semantically merged Set part; iteration order is unspecified",
        mutation_validity="insertion validates S, aligns named parameters, merges same-space members, and removes a plain-empty result; no implicit normalize/coalesce/sort",
        send_sync=SEMANTIC_HANDLE_TRAITS,
        variance="invariant in S",
        equality="named unordered semantic/plain predicates only; no PartialEq or Hash",
        hashing=NO_PUBLIC_HASH,
        iterator_lifetimes="sets borrows self and yields owned Set<S> role-preserving handles; exact extraction uses an independent checked SetSpace<X>",
        parse_owner="union_map::syntax owns UnionSet lowering and role validation",
        format_owner="union_map owns canonical Display/Debug by sorted output view without mutating member order",
        rationale="A semantic COW union is not a public HashMap, yet retains the C table's parameter witness and heterogeneous tuple keys.",
    ),
    entry(
        "UnionMap<D, R>",
        "union_map::model",
        "opaque heterogeneous semantic union of map members satisfying broad D/R descriptors",
        "CowHandle<UnionMapData> containing parameter Space and UnionData<Map<Dyn, Dyn>> keyed by full domain/range TupleKey; public wrapper carries invariant D/R",
        public_generics="D: TupleSpec = Dyn, R: TupleSpec = Dyn",
        context_ownership="parameter Space and every member retain one Context",
        cow_clone_for_write="Clone is O(1); unique union insertion/removal mutates hash storage, shared mutation clones tables and member handles",
        semantic_flags="plain-empty members are absent; each full tuple key has one semantically merged Map part; iteration order is unspecified",
        mutation_validity="insertion validates D/R, aligns named parameters, merges same-space members, and removes a plain-empty result; no implicit normalize/coalesce/sort",
        send_sync=SEMANTIC_HANDLE_TRAITS,
        variance="invariant in D and R",
        equality="named unordered semantic/plain predicates only; no PartialEq or Hash",
        hashing=NO_PUBLIC_HASH,
        iterator_lifetimes="maps borrows self and yields owned Map<D, R> role-preserving handles; extraction uses independent checked MapSpace<X, Y>",
        parse_owner="union_map::syntax owns UnionMap lowering and role validation",
        format_owner="union_map owns canonical Display/Debug by sorted output view without mutating member order",
        rationale="Distinct UnionMap identity sits over final semantic COW hash storage and never aliases UnionSet.",
    ),
    entry(
        "UnionPwAff<S>",
        "aff::composite",
        "opaque heterogeneous union of scalar PwAff functions over domains satisfying S",
        "CowHandle<UnionPwAffData> containing parameter Space and UnionData<PwAff<Dyn>> keyed by domain TupleKey; public wrapper carries invariant S",
        public_generics="S: TupleSpec = Dyn",
        context_ownership="parameter Space and every PwAff retain one Context",
        coefficient_ordering="delegates to nested PwAff pieces/Aff rows",
        div_ordering="local to nested parts",
        cow_clone_for_write="Clone is O(1); unique updates reuse hash storage, shared updates clone table and PwAff handles",
        semantic_flags="empty/default parts are absent; one union-added PwAff per domain tuple; unordered iteration",
        mutation_validity="parts align named parameters and merge on the same domain key with union-add semantics; no implicit coalesce/sort/normalize",
        send_sync=SEMANTIC_HANDLE_TRAITS,
        variance="invariant in S",
        equality="named unordered plain/semantic comparison only",
        hashing=NO_PUBLIC_HASH,
        iterator_lifetimes="members borrow self and yield owned PwAff<S> handles; exact extraction takes independent SetSpace<X>",
        parse_owner="aff::union_pw_aff owns grammar/lowering and role validation",
        format_owner="aff::union_pw_aff owns canonical ISL Display/Debug",
        rationale="The union remains an opaque semantic handle rather than an exposed HashMap or generic Union<PwAff>.",
    ),
    entry(
        "UnionPwMultiAff<D, R>",
        "aff::composite",
        "opaque heterogeneous union of PwMultiAff functions with broad D/R tuple roles",
        "CowHandle<UnionPwMultiAffData> containing parameter Space and UnionMultiData<PwMultiAff<Dyn, Dyn>> grouped by domain then keyed by full result tuple",
        public_generics="D: TupleSpec = Dyn, R: TupleSpec = Dyn",
        context_ownership="parameter Space and every PwMultiAff retain one Context",
        coefficient_ordering="delegates to nested piecewise/multi/affine storage",
        div_ordering="local to nested parts",
        cow_clone_for_write="Clone is O(1); unique updates reuse two-level hash storage, shared updates clone tables and part handles",
        semantic_flags="empty parts/groups are absent; multiple result tuples may coexist for one domain; unordered iteration",
        mutation_validity="parts validate D/R, align parameters, and merge only identical full spaces; empty inner groups are removed; no implicit coalesce/sort/normalize",
        send_sync=SEMANTIC_HANDLE_TRAITS,
        variance="invariant in D and R",
        equality="named unordered plain/semantic comparison only",
        hashing=NO_PUBLIC_HASH,
        iterator_lifetimes="members borrow self and yield owned PwMultiAff<D, R> role-preserving handles; extraction uses an independent MapSpace<X, Y>",
        parse_owner="aff::union_pw_multi_aff owns grammar/lowering and role validation",
        format_owner="aff::union_pw_multi_aff owns canonical ISL Display/Debug",
        rationale="Two-level grouping faithfully retains C's ability to store several result spaces over the same heterogeneous domain.",
    ),
    entry(
        "MultiUnionPwAff<D, R>",
        "aff::composite",
        "concrete result tuple of UnionPwAff components over heterogeneous domains, with explicit UnionSet domain when result arity is zero",
        "one checked SetSpace<R> stored beside CowHandle<MultiUnionPwAffData>; data contains parameter Space and ExplicitDomain<UnionPwAff<Dyn>>, whose EmptyResult domain is UnionSet<Dyn>; wrapper carries invariant D/R",
        public_generics="D: TupleSpec = Dyn, R: TupleSpec = Dyn",
        context_ownership="result Space, parameter Space, components, and explicit domain retain one Context",
        coefficient_ordering="component order is R-coordinate order; nested union/piece/affine rows remain canonical",
        div_ordering="local to nested union members",
        cow_clone_for_write="Clone is O(1); clone_for_write clones the component Vec/domain handles while unique component changes reuse storage",
        semantic_flags="explicit UnionSet domain exists exactly for zero result arity; component unions share one result role and parameter order",
        mutation_validity="nonzero components remain aligned and match R arity; zero-result transforms update explicit heterogeneous domain; never infer a domain from an empty Vec or expose the internal generic lattice",
        send_sync=SEMANTIC_HANDLE_TRAITS,
        variance="invariant in D and R",
        equality="named plain/is_equal only; no PartialEq or Hash",
        hashing=NO_PUBLIC_HASH,
        iterator_lifetimes="iter borrows self and yields owned UnionPwAff<D> handles in exact R order",
        parse_owner="aff::multi_union_pw_aff owns grammar/lowering and typed role validation",
        format_owner="aff::multi_union_pw_aff owns canonical ISL Display/Debug",
        rationale="The stored result witness supports borrowed space() and preserves the C multi-union zero-result domain exactly.",
    ),
]

EXPECTED_TYPES = [item["type"] for item in ENTRIES]
PUBLIC_HANDLES = {
    "Space",
    "SetSpace<S>",
    "MapSpace<D, R>",
    "LocalSpace",
    "IntVec",
    "IntMat / MatrixError",
    "MultiVal<S>",
    "MultiId<S>",
    "Aff<S>",
    "Constraint",
    "BasicSet<S>",
    "BasicMap<D, R>",
    "Point<S>",
    "Set<S>",
    "Map<D, R>",
    "FixedBox<D, R>",
    "StrideInfo<S>",
    "MultiAff<D, R>",
    "PwAff<S>",
    "PwMultiAff<D, R>",
    "MultiPwAff<D, R>",
    "UnionSet<S>",
    "UnionMap<D, R>",
    "UnionPwAff<S>",
    "UnionPwMultiAff<D, R>",
    "MultiUnionPwAff<D, R>",
}
REQUIRED_API_TYPES = {
    "Space",
    "SetSpace",
    "MapSpace",
    "LocalSpace",
    "IntVec",
    "IntMat",
    "MultiVal",
    "MultiId",
    "Aff",
    "Constraint",
    "BasicSet",
    "BasicMap",
    "Point",
    "Set",
    "Map",
    "FixedBox",
    "StrideInfo",
    "MultiAff",
    "PwAff",
    "PwMultiAff",
    "MultiPwAff",
    "UnionSet",
    "UnionMap",
    "UnionPwAff",
    "UnionPwMultiAff",
    "MultiUnionPwAff",
}


def by_type(entries: list[dict[str, str]]) -> dict[str, dict[str, str]]:
    return {item["type"]: item for item in entries}


def require_fragments(
    errors: list[str], item: dict[str, str], field: str, fragments: tuple[str, ...]
) -> None:
    for fragment in fragments:
        if fragment not in item[field]:
            errors.append(f"{item['type']}: {field} missing {fragment!r}")


def validate(entries: list[dict[str, str]]) -> list[str]:
    schema: dict[str, Any] = json.loads(SCHEMA.read_text(encoding="utf-8"))["representations"]
    errors: list[str] = []
    types = [item.get("type") for item in entries]
    if types != EXPECTED_TYPES:
        errors.append("core representation type order/universe differs")
    if len(types) != len(set(types)):
        errors.append("core representation types are not unique")
    expected_fields = set(schema["entry_fields"])
    for index, item in enumerate(entries):
        if set(item) != expected_fields:
            errors.append(f"entry {index}: field set differs from schema")
        for field in expected_fields:
            if not isinstance(item.get(field), str) or not item[field]:
                errors.append(f"entry {index}: {field} must be non-empty text")
        if item.get("status") != "FROZEN":
            errors.append(f"entry {index}: status must be FROZEN")

    indexed = by_type(entries)
    for type_name in PUBLIC_HANDLES:
        item = indexed.get(type_name)
        if not item:
            continue
        if "!Send" not in item["send_sync"] or "!Sync" not in item["send_sync"]:
            errors.append(f"{type_name}: semantic public handle must be !Send + !Sync")
        if "O(1)" not in item["cow_clone_for_write"]:
            errors.append(f"{type_name}: public Clone must remain O(1)")
        if not any(token in item["private_payload"] for token in ("CowHandle<", "TypedSetHandle<", "TypedMapHandle<", "CowHandle<Multi", "one checked SetSpace", "one Space plus", "StoredResult2<", "private fields store Space")):
            errors.append(f"{type_name}: final COW handle storage is missing")
        payload = item["private_payload"]
        for forbidden in ("Arc<", "Mutex<", "RwLock<", "unsafe", "#[repr"):
            if forbidden in payload:
                errors.append(f"{type_name}: forbidden payload token {forbidden}")

    for type_name in (
        "SetSpace<S>", "MapSpace<D, R>", "BasicSet<S>", "BasicMap<D, R>",
        "Point<S>", "Set<S>", "Map<D, R>", "MultiAff<D, R>", "PwAff<S>",
        "PwMultiAff<D, R>", "MultiPwAff<D, R>", "UnionSet<S>", "UnionMap<D, R>",
        "UnionPwAff<S>", "UnionPwMultiAff<D, R>", "MultiUnionPwAff<D, R>",
    ):
        if type_name in indexed and "invariant" not in indexed[type_name]["variance"]:
            errors.append(f"{type_name}: tuple descriptors must be invariant")

    require_fragments(errors, indexed[EXPECTED_TYPES[0]], "public_identity", ("Anonymous", "Dyn"))
    require_fragments(errors, indexed[EXPECTED_TYPES[0]], "private_payload", ("Pair preserves nesting",))
    require_fragments(errors, indexed["TupleSpec / TupleSchema"], "private_payload", ("associated type Weakened", "matches(&Space, SpaceTuple)"))
    require_fragments(errors, indexed["Space"], "private_payload", ("SpaceKind::{Params, Set", "ordinary dimension Ids", "Pair-shaped nested tuples"))
    require_fragments(errors, indexed["Space"], "equality", ("perform no alignment", "ordinary input/output dimension IDs", "across Contexts"))
    require_fragments(errors, indexed["TypedSetHandle<S, P> / TypedMapHandle<D, R, P>"], "mutation_validity", ("transaction", "without payload clone"))
    require_fragments(errors, indexed["ReorderingPlan"], "private_payload", ("source length", "destination length", "Vec<usize>"))
    dense = indexed["DenseMatrix / CoefficientLayout"]
    require_fragments(errors, dense, "private_payload", ("row-major contiguous", "Vec<Integer>"))
    require_fragments(errors, dense, "coefficient_ordering", ("[constant, parameters, input/set, output, local divisions]",))
    require_fragments(errors, dense, "div_ordering", ("[denominator, constant, parameters, input/set, output, all local divisions]", "denominator zero means unknown"))
    orders = indexed["SetMatrixOrder / MapMatrixOrder"]["private_payload"]
    if "Constant, Param, Set, Div exactly once" not in orders or "Constant, Param, In, Out, Div exactly once" not in orders:
        errors.append("matrix orders: exact family-specific block permutations are missing")
    require_fragments(errors, indexed["Aff<S>"], "coefficient_ordering", ("[denominator, constant, parameters, input/domain, local divisions]", "denominator=0 with constant=0 is NaN"))
    require_fragments(errors, indexed["Constraint"], "coefficient_ordering", ("there is no denominator column",))
    require_fragments(errors, indexed["Point<S>"], "coefficient_ordering", ("[positive denominator, parameter numerators, set-coordinate numerators]", "shared denominator"))

    basic = indexed["BasicRelationData"]
    for flag in (
        "Published", "Empty", "NoImplicit", "NoRedundant", "Rational", "Sorted",
        "NormalizedDivs", "AllEqualities", "ReducedCoefficients",
    ):
        if flag not in basic["semantic_flags"]:
            errors.append(f"BasicRelationData: missing semantic state {flag}")
    require_fragments(errors, basic, "caches", ("SampleCache::{Unknown, Empty, Witness(IntVec)}", "local divisions"))
    require_fragments(errors, basic, "cow_clone_for_write", ("copies exact rows", "SampleCache", "COW isolation"))
    require_fragments(errors, basic, "semantic_flags", ("not C ISL_BASIC_MAP_FINAL", "not evidence that isl_basic_map_finalize ran"))
    require_fragments(errors, basic, "mutation_validity", ("adding a constraint preserves Empty", "distinct C equality or inequality proof-bit mask", "deleting at least one constraint", "semantics-preserving div or coefficient edits preserve Empty", "only after successful completion"))

    relation = indexed["RelationData"]
    require_fragments(errors, relation, "private_payload", ("[OnceCell<CowHandle<BasicRelationData>>; 2]",))
    require_fragments(errors, relation, "semantic_flags", ("Normalized", "Disjoint", "absence means unknown"))
    require_fragments(errors, relation, "caches", ("simple_hull[Unshifted]", "simple_hull[Shifted]", "shared receiver"))
    require_fragments(errors, relation, "cow_clone_for_write", ("always starts both hull caches empty", "unique mutation also clears both hull caches"))
    require_fragments(errors, relation, "mutation_validity", ("add/remove/replace/edit piece", "clears Disjoint unless", "every mutation clears both hull slots"))

    if "never an alias" not in indexed["BasicSet<S>"]["public_identity"] or "never an alias" not in indexed["BasicMap<D, R>"]["public_identity"]:
        errors.append("BasicSet/BasicMap: distinct public wrapper identity is missing")
    if "never a Map alias" not in indexed["Set<S>"]["public_identity"] or "never a Set alias" not in indexed["Map<D, R>"]["public_identity"]:
        errors.append("Set/Map: distinct public wrapper identity is missing")
    if "BasicRelationData" not in indexed["BasicSet<S>"]["private_payload"] or "BasicRelationData" not in indexed["BasicMap<D, R>"]["private_payload"]:
        errors.append("BasicSet/BasicMap: shared private payload is missing")
    if "RelationData" not in indexed["Set<S>"]["private_payload"] or "RelationData" not in indexed["Map<D, R>"]["private_payload"]:
        errors.append("Set/Map: shared private payload is missing")

    require_fragments(errors, indexed["MultiData<E> / ExplicitDomain<E>"], "private_payload", ("EmptyResult { domain }", "only zero-result"))
    require_fragments(errors, indexed["PiecewiseData<E>"], "semantic_flags", ("pairwise disjoint",))
    require_fragments(errors, indexed["UnionData<P> / UnionMultiData<P>"], "private_payload", ("HashMap<TupleKey, P>", "ignores parameters", "inner HashMap"))
    require_fragments(errors, indexed["MultiPwAff<D, R>"], "private_payload", ("EmptyResult stores Set<Dyn>", "arity is zero"))
    require_fragments(errors, indexed["MultiUnionPwAff<D, R>"], "private_payload", ("EmptyResult domain is UnionSet<Dyn>",))
    require_fragments(errors, indexed["UnionPwMultiAff<D, R>"], "private_payload", ("grouped by domain", "full result tuple"))

    for type_name in ("Set<S>", "Map<D, R>", "PwAff<S>", "PwMultiAff<D, R>", "UnionSet<S>", "UnionMap<D, R>"):
        validity = indexed[type_name]["mutation_validity"]
        if "no implicit" not in validity.lower():
            errors.append(f"{type_name}: no-implicit-normalization policy is missing")

    with API.open(newline="", encoding="utf-8") as handle:
        rows = list(csv.DictReader(handle, delimiter="\t"))
    supported_text = "\n".join(
        row["target_type"] + " " + row["target_signature"]
        for row in rows
        if row["status"] == "SUPPORTED"
    )
    api_identifiers = set(re.findall(r"\b[A-Z][A-Za-z0-9_]*\b", supported_text))
    missing = sorted(REQUIRED_API_TYPES - api_identifiers)
    if missing:
        errors.append("core representation/API coverage missing: " + ", ".join(missing))
    return errors


def self_test() -> list[str]:
    failures: list[str] = []

    def mutate(type_name: str, field: str, transform: Callable[[str], str]) -> None:
        candidate = copy.deepcopy(ENTRIES)
        item = by_type(candidate)[type_name]
        item[field] = transform(item[field])
        if not validate(candidate):
            failures.append(f"mutation was accepted: {type_name}.{field}")

    mutate(EXPECTED_TYPES[0], "private_payload", lambda value: value.replace("Pair preserves nesting", "Pair is flattened"))
    mutate("Space", "equality", lambda value: value.replace("perform no alignment", "align first"))
    mutate("TypedSetHandle<S, P> / TypedMapHandle<D, R, P>", "mutation_validity", lambda value: value.replace("without payload clone", "with payload clone"))
    mutate("DenseMatrix / CoefficientLayout", "coefficient_ordering", lambda value: value.replace("constant, parameters", "parameters, constant"))
    mutate("DenseMatrix / CoefficientLayout", "div_ordering", lambda value: value.replace("denominator, constant", "constant, denominator"))
    mutate("Aff<S>", "coefficient_ordering", lambda value: value.replace("denominator, constant", "constant, denominator"))
    mutate("BasicRelationData", "semantic_flags", lambda value: value.replace("NormalizedDivs", ""))
    mutate("BasicRelationData", "caches", lambda value: value.replace("Witness(IntVec)", "Witness"))
    mutate("RelationData", "private_payload", lambda value: value.replace("; 2]", "; 1]"))
    mutate("RelationData", "cow_clone_for_write", lambda value: value.replace("always starts both hull caches empty", "copies both hull caches"))
    mutate("Set<S>", "public_identity", lambda value: value.replace("never a Map alias", "Map alias"))
    mutate("MultiPwAff<D, R>", "private_payload", lambda value: value.replace("EmptyResult stores Set<Dyn>", "EmptyResult has no domain"))
    mutate("UnionData<P> / UnionMultiData<P>", "private_payload", lambda value: value.replace("HashMap<TupleKey, P>", "Vec<P>"))
    mutate("Map<D, R>", "send_sync", lambda value: "Send + Sync")
    mutate("UnionMap<D, R>", "mutation_validity", lambda value: value.replace("no implicit", "implicit"))
    return failures


def document(entries: list[dict[str, str]]) -> dict[str, Any]:
    return {"ledger": "representations", "schema_version": 1, "representations": entries}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()

    errors = validate(ENTRIES)
    if errors:
        print("\n".join(errors), file=sys.stderr)
        return 1
    if args.self_test:
        failures = self_test()
        if failures:
            print("\n".join(failures), file=sys.stderr)
            return 1

    actual_document = json.loads(LEDGER.read_text(encoding="utf-8"))
    existing = actual_document.get("representations", [])
    owned = set(EXPECTED_TYPES)
    unowned = [item for item in existing if item.get("type") not in owned]
    expected = document(unowned + ENTRIES)
    if args.write:
        LEDGER.write_text(json.dumps(expected, indent=2) + "\n", encoding="utf-8")

    actual = json.loads(LEDGER.read_text(encoding="utf-8"))
    actual_owned = [item for item in actual.get("representations", []) if item.get("type") in owned]
    if actual_owned != ENTRIES:
        print(f"{LEDGER}: owned core representation entries differ", file=sys.stderr)
        return 1
    mode = "wrote" if args.write else "verified"
    suffix = "; 15 semantic mutations rejected" if args.self_test else ""
    print(f"{mode} {len(ENTRIES)} frozen core representations{suffix}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
