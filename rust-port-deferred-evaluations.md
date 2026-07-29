# Rust isl port: deferred evaluations and benchmark record

**Status:** v1 decisions fixed; research retained for non-blocking follow-up
**Date:** 2026-07-19  
**Related design:** [`rust-port-api-design.md`](rust-port-api-design.md), especially §2.20

## Purpose

The v1 architecture is closed. This memo preserves research for two evaluations and one approved
deferred implementation contract that must not delay substrate work:

1. **Integer backends:** use Rug/GMP first, then compare alternative implementations against that
   working correctness and performance baseline.
2. **Compile-time literals:** ship runtime parsing in v1 and reconsider a procedural macro only
   after parser compatibility is stable.
3. **Work budgeting:** exclude C's persistent `isl_ctx_set_max_operations` API and introduce a
   distinct lexical `WorkBudget` only when Phase 4 adds the first solver-informed semantic meter.

None is an open substrate choice. The architecture owns the current contracts; this document
records alternatives, implementation/evaluation criteria, and the gates for revisiting them.

## Current disposition

| Evaluation | Earliest useful point | Fixed disposition |
|---|---:|---|
| Integer backend alternatives | After Rug/GMP passes differential end-to-end workloads | Implement a private `rug::Integer` adapter over GMP for v1. Later benchmark Dashu, Malachite, `num-bigint`, or a custom small/big representation without changing public APIs. |
| Literal macro | After runtime parser compatibility is stable | Defer the decision. V1 exposes runtime parsing only and preserves a context-free syntax/context-bound construction boundary. |
| Work budgeting | With the first Phase-4 pivot, normalization, or recursive-search kernel | Introduce `WorkBudget` and its private semantic fuel meter together. Charge every unbounded path, keep `CancelToken` separate, recover through a typed invariant RAII scope, and promise no numeric relationship to C operation counts. |

---

# 1. Rug/GMP v1 baseline and deferred integer-backend comparison

## 1.1 Why this is more than a `Val` implementation detail

Arbitrary-precision integers are the substrate of isl, not an occasional large-number feature.
Coefficient arrays are stored densely in:

- vectors (`isl_vec_private.h:9-18`),
- matrices (`isl_mat_private.h:7-24`), and
- equality, inequality, and local-division rows in basic maps/sets
  (`isl_map_private.h:37-79`).

The choice therefore affects:

- the size of every coefficient slot;
- whether common small coefficients allocate;
- row operations such as add-multiply, gcd normalization, exact division, floor division, and
  comparisons;
- clone/move costs inside COW objects;
- build portability, licensing, `no_std` prospects, and cross-compilation;
- how much unsafe or FFI code sits underneath otherwise-safe Rust.

The public API should continue to hide this choice. `Val`, constraints, matrices, and affine
expressions should not expose a third-party integer type. That preserves the freedom to replace the
backend after real measurements.

## 1.2 What reference isl does

Reference isl makes the integer backend a **build-time implementation choice**. `configure.ac:56-92`
accepts:

- `--with-int=gmp` — the default;
- `--with-int=imath`; or
- `--with-int=imath-32` — IMath plus isl's small-integer optimization.

Only one backend is compiled into a library. `isl_int.h:19-29` selects a backend header, while
`isl_int_gmp.h` and `isl_int_imath.h` map a common macro vocabulary onto that backend. The required
vocabulary is broader than ordinary `Add`/`Mul`:

- in-place set/swap and native-integer operations;
- `addmul` and `submul`;
- gcd, lcm, exact division;
- truncating, ceiling, and floor division/remainder;
- comparison, sign, divisibility, hashing, parsing, formatting, and chunk import/export.

This abstraction is private C preprocessor plumbing; users normally see `isl_val`, not `isl_int`.
The GMP-specific `include/isl/val_gmp.h` is a deliberate low-level interoperability exception.

The `imath-32` backend is especially relevant to a Rust port. `isl_int_sioimath.h:31-76` stores an
`int32_t` directly in a pointer-sized tagged word and uses a heap IMath object only for larger
values. It avoids promotion allocations with stack scratch space (`isl_int_sioimath.h:238-324`),
implements small-small operations directly, and demotes large results when they fit again
(`isl_int_sioimath.c:99-148`). This is evidence that coefficient density and small-number behavior
matter to isl's maintainers.

`isl_val` itself contains two `isl_int` fields, numerator and denominator
(`isl_val_private.h:9-23`). Reference isl represents finite normalized rationals as `n/d`, positive
and negative infinity as `±1/0`, and NaN as `0/0`. A Rust big-rational type that forbids a zero
denominator therefore cannot directly replace `Val`; the port still needs its own special-value
representation.

## 1.3 Rust options

### Option A — Rug over GMP

Use [`rug::Integer`](https://docs.rs/rug/latest/rug/) or a thinner private wrapper over
`gmp-mpfr-sys`.

**Advantages**

- Closest algorithmic lineage to isl's default GMP build.
- Mature operation set, including efficient in-place assignment and “incomplete computation”
  values that can reuse destination allocations.
- Provides a strong performance/conformance baseline for porting row algorithms.
- Existing C isl and Rust port can use comparable GMP behavior during differential bring-up.

**Costs and risks**

- Native build dependency and FFI complicate Windows, cross-compilation, sandboxed builds, and
  supply-chain/build reproducibility.
- Rug and GMP carry LGPL/GPL-family licensing considerations, unlike this repository's MIT license.
  The exact distribution obligations need project-level legal review.
- Unsafe code exists below the abstraction boundary even if the public port is safe Rust.
- Rug's public arithmetic idioms should not leak into the isl API; incomplete-computation types and
  assignment traits belong inside the arithmetic implementation.

**V1 disposition**

- Selected as the initial backend because its mature operation set and lineage with C isl minimize
  integration and correctness risk.
- Serves as the performance baseline for later alternatives, not as a permanent public commitment.

### Option B — Malachite

Use [`malachite::Integer`](https://docs.rs/malachite/latest/malachite/) from the pure-Rust Malachite
family.

**Advantages**

- Native Rust implementation with algorithms partially derived from GMP, FLINT, and MPFR.
- Integers and rationals are first-class, actively documented numeric types.
- Small naturals that fit one limb are stored inline, avoiding allocation for a useful common case.
- Avoids a C toolchain and GMP ABI at deployment time.

**Costs and risks**

- Malachite 0.9.2 declares `LGPL-3.0-only`; pure Rust does not mean permissively licensed.
- Its APIs and allocation behavior must be mapped carefully onto isl's destination-reuse-heavy row
  operations.
- A direct `malachite::Rational` still should not become `Val`, because isl has NaN and infinities.
- Performance relative to GMP or other Rust libraries on Presburger workloads is not established by
  this repository and must be measured rather than inferred from generic arithmetic benchmarks.

**Best fit**

- A native implementation is desired and LGPL-3.0-only is acceptable.
- The benchmark shows adequate gcd/division/addmul behavior on mostly-small dense matrices.

### Option C — Dashu

Use [`dashu_int::IBig`](https://docs.rs/dashu-int/latest/dashu_int/struct.IBig.html), possibly with
`dashu_ratio` for implementation helpers but not as the public `Val` representation.

**Advantages**

- Pure Rust with MIT/Apache-2.0 licensing.
- `IBig`/`UBig` inline values that fit a double machine word; larger values use heap words. This is
  conceptually closest among the surveyed crates to isl's `imath-32` goal.
- Supports `no_std` with allocation and exposes integer, rational, chunk, division, and conversion
  facilities.
- The inline range is wider than reference isl's signed 32-bit small representation on common
  targets.

**Costs and risks**

- Version 0.5.0 and its maintenance/API stability need an explicit dependency review before making
  it foundational.
- Having the right representation does not establish performance for isl's exact operation mix.
- The adapter must verify floor/ceiling/truncating division semantics, exact division, addmul,
  hashing, and destination reuse; operator availability alone is insufficient.
- As with every third-party backend, exposing its types would make later replacement expensive.

**Best fit**

- Permissive licensing, native builds, and inline small coefficients are high priorities.
- It passes the targeted conformance and performance bakeoff.

### Option D — `num-bigint` as a conservative pure-Rust baseline

Use [`num_bigint::BigInt`](https://docs.rs/num-bigint/latest/num_bigint/), plus `num-integer` and
private helpers.

**Advantages**

- Long-established Rust ecosystem choice, MIT/Apache-2.0, low MSRV, and no native dependency.
- Straightforward signed integer representation and familiar trait ecosystem.
- Useful as a correctness and maintainability baseline in a benchmark comparison.

**Costs and risks**

- The documented representation is a sign plus a vector-backed magnitude; common small
  coefficients therefore need careful allocation/size measurement.
- Some isl primitives would need adapter code or fused-operation implementations.
- Choosing it solely for familiarity could impose a permanent dense-matrix cost.

**Best fit**

- Simplicity and ecosystem conservatism win the measured tradeoff.
- A baseline against which more specialized choices are judged.

### Option E — A custom small/big integer wrapper

Build a private tagged `Small(i64)`/`Big(BackendInteger)` representation or port the essential
`sioimath` strategy.

**Advantages**

- Exact control over coefficient size, inline range, promotion/demotion, fused operations, and
  semantics.
- Can put a permissive backend behind a representation tuned for isl.
- Avoids depending on a third party's public representation guarantees.

**Costs and risks**

- Highest implementation and correctness burden in the most load-bearing component.
- Tagged compact layouts may require unsafe code and architecture-specific assumptions.
- Every arithmetic path must handle promotion, aliasing, panic safety, and demotion correctly.
- Duplicates optimization already provided by Dashu or Malachite unless benchmarks demonstrate a
  real gap.

**Best fit**

- Only after profiling proves that existing inline-small implementations are inadequate.
- Not a reasonable first implementation merely to preserve the option.

### Option F — Multiple selectable Rust backends

Mirror C's `--with-int` flexibility using Cargo features or a generic internal arithmetic trait.

**Advantages**

- Lets users choose licensing/build/performance tradeoffs.
- Makes differential backend testing possible.

**Costs and risks**

- Multiplies conformance testing for division, hashing, normalization, parsing, and special values.
- Cargo features are additive, making mutually exclusive backend features awkward.
- A generic backend can spread type parameters through storage unless fully erased behind private
  modules; dynamic dispatch is inappropriate for coefficient hot paths.
- Public backend selection can become a compatibility promise before there is demand.

**Recommendation:** do not promise this in v1. Keep a narrow private arithmetic adapter and use
alternative backends in benchmark branches or internal test configurations. That preserves
replaceability without creating a supported matrix.

## 1.4 Deferred bakeoff against the Rug/GMP baseline

Run the comparison only after the Rug/GMP adapter and representative end-to-end isl workloads are
working. Use actual isl-shaped operations:
1. Dense row allocation and destruction with overwhelmingly small coefficients.
2. Small-small and mixed-size add/sub/mul.
3. `dst += a * b` and `dst -= a * b`, including destination reuse.
4. gcd/lcm normalization across rows.
5. exact, floor, ceiling, and truncating division for all sign combinations.
6. Promotion after overflow and demotion after cancellation/gcd.
7. Hashing and decimal parse/print.
8. A few end-to-end C differential cases from `isl_test.c`, not only microbenchmarks.

Record coefficient slot size, allocations, wall time, and peak memory. A backend that wins huge
integer multiplication but allocates for every `-1`, `0`, and `1` may be a poor isl backend.

## 1.5 Settled baseline contract

- Implement v1 with `rug::Integer` over GMP behind one private integer adapter containing exactly
  the operations the port uses.
- Keep coefficient storage and `Val` independent of Rug's rational and incomplete-computation
  types.
- Represent `Val` explicitly as finite normalized rational, `+∞`, `-∞`, or NaN, with two private
  backend integers in the finite case.
- Expose native integer/chunk conversions through port-owned APIs, never Rug types.
- Do not promise selectable public backends in v1.
- Later compare Dashu, Malachite, `num-bigint`, and a custom small/big wrapper only after the
  Rug/GMP baseline supplies correctness, allocation, memory, and wall-time measurements.

---

# 2. Deferred compile-time-checked isl literals

## 2.1 What problem a literal macro would solve

Text is a first-class isl construction language. It is concise, readable, and often clearer than a
long chain of dimension and constraint builders. This repository's `isl_test.c` contains 431
`read_from_str` calls across 21 constructor families. A Rust port will also use text heavily in
tests, examples, compiler configuration, and dynamic tools.

Runtime parsing has two costs for static literals:

- syntax mistakes are discovered only when the code path executes;
- repeated startup parsing does work that could partly happen at compile time.

A procedural macro could provide source-located compiler errors and, eventually, reduce runtime
parsing. These are separate benefits and do not require the same implementation.

## 2.2 What reference isl does

Reference isl provides no compile-time literal facility.

Every `isl_X_read_from_str(ctx, str)` creates an `isl_stream`, tokenizes the string, and immediately
builds context-owned isl objects (`isl_read_from_str_templ.c:15-27`). The stream tracks line and
column information (`isl_stream.c:199-265`), while the type-specific parser in `isl_input.c`
constructs spaces, IDs, affine expressions, constraints, maps, and sets as it parses. Errors are
recorded in the context and reported as NULL/negative sentinels. The C++ wrapper turns the same
runtime failures into exceptions.

The parser supports more than the canonical set/map language: values, affine families, polynomial
families, lists/maps, legacy PolyLib input, and YAML-like schedules. It is not currently separated
into a context-free syntax AST followed by a semantic builder. A Rust proc macro therefore cannot
simply “reuse the C parser” without running a host-built C library and creating host-side `isl_ctx`
objects during compilation—an undesirable design for the native port.

Rust procedural macros run as separate compile-time crates over token streams, can emit
`compile_error!`, and have their own build/security/diagnostic considerations. See the
[Rust Reference](https://doc.rust-lang.org/reference/procedural-macros.html).

## 2.3 Rust options

### Option A — Runtime parsing only

```rust
let set: Set = ctx.parse("[n] -> { S[i] : 0 <= i < n }")?;
```

**Advantages**

- One parser and one semantic path.
- Handles dynamic strings, files, generated expressions, every supported input family, and runtime
  context/ID semantics naturally.
- Smallest build graph and fastest route to compatibility with reference isl.
- Error behavior is already covered by the focused `ParseError` design.

**Costs**

- Static syntax mistakes are runtime errors.
- Static literals are reparsed on each execution unless users cache objects.
- Diagnostics point into a string at runtime rather than directly into Rust source.

**Reference relationship:** idiomatic `Result` projection of exactly what C does.

### Option B — Compile-time validation, runtime parsing

A proc macro validates a canonical literal during compilation but expands to the ordinary runtime
parser:

```rust
let set: Set = isl!(ctx, Set, "[n] -> { S[i] : 0 <= i < n }")?;
```

or, with a token DSL:

```rust
let set: Set = isl_set!(ctx, [n] -> { S[i] : 0 <= i < n })?;
```

**Advantages**

- Compile-time syntax and expected-object-kind errors.
- Runtime behavior remains exactly the canonical parser behavior.
- Lower implementation risk than compiling object construction.
- Macro can be added without changing `Set`, `Map`, or `Context` APIs.

**Costs**

- Parses twice: once in the proc macro and once at runtime.
- Requires a separate proc-macro crate and a parser component usable by both host and target builds.
- Parser drift could make a literal pass compile-time validation but fail at runtime; shared grammar
  code and conformance tests are mandatory.
- A string-literal form gives easy grammar fidelity but coarser spans; a token DSL gives better spans
  and interpolation but must reconcile Rust tokenization with isl syntax.

**Best fit:** first macro version if compile-time diagnostics alone justify the feature.

### Option C — Compile to a context-free parsed plan

The macro parses the literal into a stable syntax/semantic plan embedded in the binary; runtime code
instantiates that plan in a supplied `Context` without re-tokenizing or re-parsing.

```rust
static PLAN: SetLiteral = isl_literal!("[n] -> { S[i] : 0 <= i < n }");
let set = PLAN.instantiate(&ctx);
```

**Advantages**

- Compile-time validation and no runtime text parse.
- One compact plan can be instantiated in multiple contexts.
- Keeps context-specific interning and object allocation at runtime where they belong.

**Costs**

- Requires a stable, context-free intermediate representation for identifiers, tuples, affine
  expressions, divisibility, quantifiers, and boolean formulas.
- Embedded plan format becomes an internal compatibility boundary between the proc-macro crate and
  runtime crate; their versions must remain locked.
- May increase binary size and compile time.
- Still needs runtime semantic validation for context-bound or interpolated values.
- It must be proven equivalent to the runtime parser across the canonical corpus.

**Best fit:** mature follow-up after the parser has a clean syntax/builder split.

### Option D — Expand directly into Rust builder/combinator calls

Translate the literal into calls such as `Space::set_alloc`, affine construction, constraint
insertion, unions, and simplification.

**Advantages**

- No runtime parser or embedded interpreter.
- Generated Rust is statically type-checked and potentially optimizable.

**Costs**

- Couples macro output to a large private construction API.
- Generated code can be huge and may perform differently from the canonical parser.
- Preserving every grammar feature, normalization rule, rational mode, parameter rule, and error
  location is difficult.
- Public expansion paths are sensitive to crate renaming and proc-macro hygiene.
- Debugging expanded combinator code is worse than debugging a compact parsed plan.

**Recommendation:** reject for the initial macro. A compact plan is a cleaner optimization target.

### Option E — Interpolated token literals

Permit dynamic Rust expressions in otherwise-static isl syntax, for example:

```rust
let set = isl_set!(ctx, { S[i] : 0 <= i && i < #{upper} });
```

**Advantages**

- Avoids `format!` and string escaping.
- Can type each hole: integer/`IntoVal`, identifier/`IntoIdArg`, affine expression, set, or map.
- Preserves a static grammar around dynamic values.

**Costs**

- The macro cannot fully validate values known only at runtime.
- Untyped interpolation invites injection-like ambiguity; each hole needs an explicit grammatical
  category rather than textual substitution.
- Hygiene, ownership, evaluation order, and context compatibility become public contracts.
- Combining token syntax with nested isl braces/brackets requires a carefully specified grammar.

**Recommendation:** design room for typed holes, but do not make interpolation part of the first
macro milestone.

## 2.4 String input versus token DSL

A macro still needs an input surface.

| Surface | Strengths | Weaknesses |
|---|---|---|
| `isl!(ctx, Set, "{ [i] : i >= 0 }")` | Exact isl text; easy sharing with files/reference tests; simplest parser reuse | Diagnostics often span a string literal; interpolation needs separate arguments |
| `isl_set!(ctx, { [i] : i >= 0 })` | Natural-looking DSL; token-level spans; future typed holes | Rust token trees are not raw text; grammar reconstruction and nested delimiters require care |
| `isl_literal!("…")` returning a plan | Separates compile-time data from context instantiation; cache/reuse friendly | Extra type/concept; still string-level diagnostics initially |

Start with a string literal or plan macro. A token DSL should follow only if its improved diagnostics
and interpolation justify maintaining a second lexical surface.

## 2.5 Deferred disposition and parser staging

### V1 commitment

- Implement `ctx.parse::<T>(&str) -> Result<T, ParseError>` and type-specific `T::parse`.
- Match reference textual semantics and consume the full test corpus.
- Keep schedules and legacy formats on runtime parsers.
- Do not implement or commit to a procedural macro in v1.

### Parser boundary retained for its own merits

Split the native parser into:

1. a context-free tokenizer/parser producing a private syntax tree or construction plan; and
2. a context-bound builder that interns IDs, creates spaces, and constructs isl objects.

This separation improves diagnostics, fuzzing, parser tests, and dynamic streaming independent of
any macro. It also preserves the option to share syntax code with a future proc-macro crate.

### If the macro is revisited

- Decide first whether compile-time diagnostics justify an additional crate and public syntax.
- Share the syntax implementation with the runtime parser; never fork the grammar.
- Compare expansion to ordinary parsing against embedding a stable parsed plan.
- Keep runtime parsing as the semantic compatibility oracle.
- Add interpolation only with explicit hole categories and single-evaluation guarantees.

---

# 3. Deferred implementation and evaluation gates

```text
Rug/GMP implementation ──> differential correctness ──> representative workload baseline
                                                   └──> optional backend comparison

runtime parser ──> textual compatibility suite ──> optional proc-macro reconsideration

first Phase-4 solver event ──> private semantic fuel meter ──> lexical WorkBudget
                           └──> every unbounded path charged from first implementation
```

Implementation order:

1. Build coefficient storage and `Val` on the private Rug/GMP adapter.
2. Establish end-to-end correctness and performance measurements before changing integer
   representation.
3. Keep parser syntax separate from context-bound construction while implementing runtime parsing.
4. Introduce the private fuel meter and public lexical `WorkBudget` in the same Phase-4 change as
   the first real pivot, normalization loop, or recursive solver search.
5. Define fuel in deterministic solver events, not allocations or generic container iterations.
   Never claim numeric parity or conversion with C isl `max_operations`.
6. Charge every unbounded control-flow path, compose independently with `CancelToken`, and restore
   nested meter frames through typed invariant RAII scopes on every exit.
7. Keep event weights and counters private and solver-informed.
8. Revisit neither alternative backends nor a macro until its corresponding baseline is mature.

These follow-ups do not change the settled ownership, COW, context-isolation, fallibility,
callback, kind-view, collection, dimension-selector, space-equality, or tuple-specification
architecture.

---

# 4. Source index

## Reference isl sources

- Integer backend selection: `configure.ac:56-92`, `Makefile.am:49-88`, `isl_int.h:19-49`
- GMP and IMath adapters: `isl_int_gmp.h`, `isl_int_imath.h`
- Small-integer optimization: `isl_int_sioimath.h:31-172`, `isl_int_sioimath.c:81-181`
- Dense coefficient storage: `isl_vec_private.h:9-18`, `isl_mat_private.h:7-24`,
  `isl_map_private.h:37-79`
- `Val` representation: `isl_val_private.h:9-23`, `isl_val.c:60-123`
- Runtime textual parsing: `isl_read_from_str_templ.c:15-27`, `isl_stream.c:199-265`,
  `isl_input.c`, `doc/user.pod:4349-4413`
- C operation limit and pivot checkpoints: `isl_ctx.c:64-130`, `isl_ctx_private.h:11-50`,
  `isl_tab.c:1115-1170`

## External Rust references, observed 2026-07-19

- Rug: <https://docs.rs/rug/latest/rug/>
- Malachite: <https://docs.rs/malachite/latest/malachite/>
- Malachite package/license metadata:
  <https://github.com/mhogrefe/malachite/blob/master/malachite/Cargo.toml>
- Dashu: <https://docs.rs/dashu/latest/dashu/>
- Dashu integer layout: <https://docs.rs/dashu-int/latest/dashu_int/struct.UBig.html>
- `num-bigint`: <https://docs.rs/num-bigint/latest/num_bigint/>
- Rust procedural macros: <https://doc.rust-lang.org/reference/procedural-macros.html>
