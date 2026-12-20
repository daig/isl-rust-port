# Chapter 2 — Core Design: Contexts, Ownership, Budgets & Errors

Before we manipulate sets and schedules, it helps to understand four design pillars that make the Rust `isl` crate feel very different from C `isl`—and much safer to use.

---

## 1. Owned Contexts & Copy-on-Write Handles

Every object in `isl` (`Set`, `Map`, `Space`, `Aff`, `Val`, `Id`, `Schedule`, `AstNode`, …) belongs to a **`Context`**. Internally, each handle holds an `Rc` pointer to its `Context` and an `Rc` pointer to its data.

That gives you three ergonomic properties:

1. **Everything is owned and `'static`.** You can store a `Set` or `Schedule` inside a struct without lifetime parameters, and return handles from helper functions even after dropping your local `Context` variable—the internal context stays alive as long as any handle references it.
2. **Cloning is `O(1)`.** `set.clone()` only bumps a reference count.
3. **Flexible ownership on method calls.** Consuming methods take `self` (and mutate **in place** when the reference count is 1), while secondary arguments take `impl Borrow<T>`. Pass `&x` when you want to keep `x`, or move `x` directly when you are done with it:

```rust
use isl::{Context, IslResult, Point};

let ctx = Context::new();
let a = ctx.read_set("{ [i] : 0 <= i < 10 }")?;
let b = ctx.read_set("{ [i] : 5 <= i < 15 }")?;

// Borrow `b` to keep it alive, move `a` to allow in-place COW reuse:
let both = a.intersect(&b)?;
assert!(b.contains_point(&Point::read_from_str(&ctx, "{ [12] }")?)?);
assert!(!both.is_empty()?);
# Ok::<(), isl::IslError>(())
```

### Threading Rule: One Context per Thread

Because handles use `Rc`, **`Context` and ISL objects are `!Send + !Sync`**. They stay on the thread that created them.

For parallel compilation across multiple functions or loops, simply create one `Context::new()` per worker thread. Only a small set of coordination/metadata types are `Send + Sync`:

- `ContextOptions` (immutable configuration blueprint)
- `CancelToken` (cross-thread abort switch)
- `IdToken` and `IdMap<V>` (when `V: Send + Sync`)
- All error types (`LimitError`, `IslError`, …)

> **Common Pitfall (Mixing Contexts):** Combining two objects created from *different* `Context`s **panics immediately** (before checking cancellation or consuming quota). When debugging multi-context code, check `ctx.same_context(other.ctx())`.
>
> *Three exceptions work safely across contexts:* numeric comparisons of `Val`, identity comparisons of `Id`, and structural equality of `Space` / `SetSpace` / `MapSpace`.

---

## 2. The 3-Tier Complexity & Error Model

In C `isl`, almost every function returns `NULL` or `-1` on *both* programmer bugs and resource exhaustion, leaving you to check a mutable global error flag. In Rust `isl`, operations are grouped into **three explicit tiers**:

| Tier | What Lives Here | Return Type | Budget & Panic Behavior |
|---|---|---|---|
| **Tier 1 — Structural** | `Context`, `Space`, `Val`, `Id`, `IntVec`, `Aff`, `MultiAff`, `Constraint`, O(1) queries, `plain_*` fast checks | `T` (infallible) | Records op count but never aborts on quota. Programmer bugs (wrong context, out-of-bounds dim, space mismatch) panic with `#[track_caller]`. |
| **Tier 2 — Presburger Solvers** | Boolean & relational algebra on `Set`/`Map`/`Union*`, `coalesce`, `gist`, hulls, `transitive_closure`, `Pw*` and `QPolynomial*` algebra | `LimitResult<T>` (`Result<T, LimitError>`) | Only fails on `LimitError::Aborted` or `LimitError::QuotaExceeded { max_operations }` (`Copy`, 16 bytes, zero allocation). |
| **Tier 3 — Domain, Partial & I/O** | LP/PIP (`lexmin`), point scanning (`points`), matrix inversion (`IntMat`), scheduling, AST codegen, parsing, printing | `Result<T, DomainError>` | Narrow errors: `LexOptError`, `ScanError`, `MatrixError`, `ScheduleError`, `CodegenError`, `ParseError`, `PrintError`. Each wraps `Limit(LimitError)`. |

Every Tier 2 and Tier 3 error implements `From<...> for IslError`, so you can write functions returning `IslResult<T>` and use `?` everywhere without ceremony.

---

## 3. Operation Budgets & Cross-Thread Cancellation

Presburger arithmetic can occasionally blow up on pathological inputs. To keep a compiler responsive (or enforce deterministic timeouts in tests and fuzzers), use **scoped budgets** and **`CancelToken`**:

- **`ctx.with_max_operations(limit, |ctx| ...)`** resets the scoped counter to `0`, enforces `limit` (`0` = unlimited), **restores the outer limit on exit (even on panic)**, and folds the scoped count back into the outer counter.
- **`ctx.cancel_token()`** returns a `Send + Sync` handle targeting the current context generation. Calling `token.cancel()` from another thread makes subsequent checked operations return `Err(LimitError::Aborted)`.
- **`ctx.resume()`** clears the abort flag and advances the generation, **invalidating all earlier `CancelToken`s** while preserving `ctx.operations()`. Call `ctx.reset_operations()` to zero the counter.

```rust
use isl::{Context, IslResult, LimitError};

fn bounded_intersection(ctx: &Context, a: &str, b: &str) -> IslResult<bool> {
    let cancel = ctx.cancel_token();
    let handle = std::thread::spawn(move || {
        // Safe to inspect or call `cancel.cancel()` from another thread.
        cancel.is_cancelled()
    });
    assert!(!handle.join().unwrap());

    ctx.with_max_operations(100_000, |ctx| -> IslResult<bool> {
        let s1 = ctx.read_set(a)?;
        let s2 = ctx.read_set(b)?;
        Ok(s1.intersect(&s2)?.is_empty()?)
    })
}

let ctx = Context::new();
assert!(!bounded_intersection(&ctx, "{ [i] : 0 <= i < 10 }", "{ [i] : 5 <= i < 15 }")?);

// Quota exhaustion is deterministic and recoverable:
let err = ctx
    .with_max_operations(1, |ctx| -> isl::LimitResult<()> {
        ctx.check()?;
        ctx.check()
    })
    .unwrap_err();
assert_eq!(err, LimitError::QuotaExceeded { max_operations: 1 });
# Ok::<(), isl::IslError>(())
```

---

## 4. Exact Numbers (`Val`) & Typed Metadata (`Id`, `IdToken`, `IdMap<V>`)

### Exact Extended Rationals: `Val`

`Val` represents arbitrary-precision reduced rationals (`num / den`, `den > 0`) plus `+∞`, `-∞`, and `NaN`. You can mix `Val`, `&Val`, and Rust integer primitives freely on either side of `+`, `-`, `*`, and `/`.

Because `NaN != NaN` (matching IEEE floating-point rules), `Val` implements `PartialEq` and `PartialOrd`—not `Eq` or `Hash`.

```rust
use isl::Context;

let ctx = Context::new();
let v = ctx.val_fraction(3, 2);
assert_eq!(1 + &v, ctx.val_fraction(5, 2));
assert_eq!(6 / &v, ctx.val(4));
assert_eq!(v.clone().floor(), ctx.val(1));
assert_eq!(v.ceil(), ctx.val(2));
assert_ne!(ctx.val_nan(), ctx.val_nan());

// Extended Euclidean algorithm: a * 12 + b * 18 == gcd(12, 18)
let (g, a, b) = ctx.val(12).gcdext(ctx.val(18));
assert_eq!(g, ctx.val(6));
assert_eq!(a * 12 + b * 18, g);
```

### Safe Identifiers Without `void *user`: `IdToken` & `IdMap<V>`

> **For C `isl` Users:** C attaches arbitrary `void *user` pointers directly to `isl_id`. In pure Rust, `Id` carries **only name and identity**, while payloads live in a typed **`IdMap<V>`** keyed by **`IdToken`**.

This design eliminates lifetime hazards and `unsafe` casts—you can even store borrowed compiler IR references (`&'hir Stmt`) directly in an `IdMap`.

- Plain named IDs (`ctx.id("N")`) are weak-interned by name per `Context`: calling `ctx.id("N")` twice returns equal IDs.
- Anonymous IDs (`ctx.anonymous_id()`) are fresh unique IDs each time.
- Token-tagged IDs (`meta.bind(&ctx, "S", payload)` or `meta.insert_token(payload)` + `ctx.id_with_token("S", tok)`) let two IDs share the same printed name `"S"` while remaining **distinct keys**.

```rust
use isl::{Context, IdMap};

let ctx = Context::new();
let stmt_a = String::from("A[i] = B[i]");
let stmt_b = String::from("B[i] = C[i]");

let mut meta: IdMap<&str> = IdMap::new();
let id1 = meta.bind(&ctx, "S", stmt_a.as_str());
let id2 = meta.bind(&ctx, "S", stmt_b.as_str());

assert_ne!(id1, id2); // Same printed name, distinct tokens!
assert_eq!(meta.get(&id1), Some(&"A[i] = B[i]"));
assert_eq!(meta.get(&id2), Some(&"B[i] = C[i]"));
assert_eq!(meta.get(&ctx.id("S")), None); // Plain name has no token
```

---

## 5. Dense Integer Storage & Tarjan SCCs

When you need exact integer linear algebra or dependency graphs outside of sets and maps, `isl` also exposes:

- **`IntVec`**: dense arbitrary-precision integer vector with `+`, `-`, unary `-`, `scale`, `scale_down`, `normalize`, `mul_matrix`, and element getters/setters.
- **`IntMat`**: dense matrix supporting `left_hermite`, `right_kernel`, `row_basis`, `rank`, `transpose`, `product`, and fallible `Result<_, MatrixError>` operations like `right_inverse`, `solve_vector`, `solve_matrix`, and `unimodular_complete`.
- **`sccs_by` / `component_sccs_by`** (and `try_*` variants): deterministic Tarjan strongly connected components matching C `isl_tarjan.c`.

> **Edge Direction Note:** In `sccs_by(items, |a, b| ...)`, returning `true` means **`a` follows/depends on `b`** (edge `b -> a`), so `b`'s component appears **before** `a`'s component in the output.

```rust
use isl::{sccs_by, Context, MatrixError};

let ctx = Context::new();
let m = ctx.int_mat(vec![vec![1, 2], vec![0, 1]]);
let inv = m.right_inverse().unwrap();
assert!(m.product(inv).is_equal(&isl::IntMat::identity(&ctx, 2)));

let singular = ctx.int_mat(vec![vec![1, 2], vec![2, 4]]);
assert_eq!(singular.right_inverse().unwrap_err(), MatrixError::RankDeficient);

// "step2" follows "step1" => step1 appears first
let comps = sccs_by(["step2", "step1"], |a, b| *a == "step2" && *b == "step1");
assert_eq!(comps, vec![vec!["step1"], vec!["step2"]]);
```

---

## Configuring `ContextOptions`

Create a context with custom options using the builder on `ContextOptions`, or update options live via `ctx.set_<opt>(val)` (live changes are visible to all clones of that `Context`):

```rust
use isl::{Context, ContextOptions, ScheduleAlgorithm};

let opts = ContextOptions::default()
    .with_schedule_algorithm(ScheduleAlgorithm::Feautrier)
    .with_ast_iterator_type("long")
    .with_ast_print_macro_once(true);
let ctx = Context::with_options(opts);
assert_eq!(ctx.schedule_algorithm(), ScheduleAlgorithm::Feautrier);
```

See [Appendix A — `ContextOptions` Tuning Guide](appendix-a-context-options.md) for all 40 options and their exact defaults.
