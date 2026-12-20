# Integer Set Library for Rust

The [`isl` crate](rust-v3/) models integer sets, relations and affine
expressions. It can parse isl text, analyze dependences, compute schedules
and generate C loops. Run the [complete example](rust-v3/examples/minimal.rs)
from the repository root.

```sh
cargo run --manifest-path rust-v3/Cargo.toml --example minimal
cargo doc --manifest-path rust-v3/Cargo.toml --no-deps --open
```

For a local dependency, adjust the path relative to your application's manifest.

```toml
[dependencies]
isl = { path = "rust-v3" }
```

Both features are enabled by default. `polynomial` adds quasi-polynomials,
folds and bounds. `stream` exposes incremental text and YAML reading. Ordinary
context readers work with `default-features = false`.

## Read, intersect and enumerate

```rust
use isl::{Context, IslResult};

fn main() -> IslResult<()> {
    let ctx = Context::new();
    let range = ctx.read_set("{ S[i] : 0 <= i < 10 }")?;
    let even = ctx.read_set("{ S[i] : i mod 2 = 0 }")?;
    let selected = ctx.with_max_operations(100_000, |_| range.intersect(&even))?;

    for part in &selected {
        println!("{}", part.to_str()?);
    }
    let points = selected.points()?.collect::<Result<Vec<_>, _>>()?;
    assert_eq!(points.len(), 5);
    Ok(())
}
```

A `BasicSet` is a conjunction of constraints. A `Set` combines basic sets
in one space. A `UnionSet` can span several spaces. The same distinction
applies to `BasicMap`, `Map` and `UnionMap` for relations.

Borrowed handles implement `IntoIterator` for their components. For example,
`&Set` yields basic sets, `&UnionMap` yields maps and `&PwAff` yields
domain-expression pairs. `points()` first checks boundedness, then lazily
yields `LimitResult<Point>`. Use a loop instead of collecting when you only
need a prefix.

## Ownership and identity

A `Context` and its model handles are owned and `'static`. Store a `Set`
directly in a struct or return one from `Context::with`. Handles retain their
context. Cloning a shared handle is cheap. Many transforms consume the
receiver and reuse uniquely owned storage. Clone before calling when you
need the original value.

Keep handles on their creating thread. To cancel work from another thread,
pass it a `ctx.cancel_token()` and call `cancel()` on the token. Use
`Context::same_context` before combining independently sourced handles.
Mixing contexts in arithmetic or set operations panics.

## Typed spaces, coefficients and constraints

`set_space(parameters, dimensions)` returns a `SetSpace`.
`map_space(parameters, inputs, outputs)` returns a `MapSpace`.
A `LocalSpace` also tracks integer divisions. Use parameter IDs consistently
when assembling unions so that parameter alignment can identify shared axes.

```rust
use isl::{Aff, BasicSet, Constraint, Context, LocalSpace, MapSpace, SetDim, SetSpace};

let ctx = Context::new();
let space: SetSpace = ctx.set_space(1, 1).set_param_id(0, ctx.id("n"));
let relation: MapSpace = ctx.map_space(1, 1, 2);
let local = LocalSpace::from(space);
let i = Aff::var_on_domain(local.clone(), SetDim::Set, 0);
let n = Aff::var_on_domain(local.clone(), SetDim::Param, 0);
let lower = Constraint::inequality_from_aff(2 * &i + &n - 1);
let upper = Constraint::inequality_from_aff(&n - &i - 1);
let region = BasicSet::from_constraints(local, vec![lower, upper]);

let answer = ctx.val(40) + ctx.val_fraction(4, 2);
assert_eq!(answer.to_i64(), Some(42));
let a = ctx.int_vec([5, 2]);
let b = ctx.int_vec([3, -4]);
assert!((&a - &b).is_equal(&ctx.int_vec([2, 6])));
```

An inequality requires its affine expression to be nonnegative. Here
`n - i - 1 >= 0` encodes the strict integer bound `i < n`. Use
`MultiAff` for multiple outputs and `PwAff` for different formulas on
different parts of a domain.

## Schedule construction and metadata

Use `ScheduleConstraints::on_domain` and `compute_schedule()` to derive an
order from dependences. The [minimal example](rust-v3/examples/minimal.rs)
uses `UnionAccessInfo` to find the validity relation and `AstBuild` to
generate a loop. When you already know the tree, describe it directly.

```rust
use isl::{Context, IdMap, IslResult, Schedule, ScheduleNodeKind, ScheduleSpec};

fn main() -> IslResult<()> {
    let ctx = Context::new();
    let domain = ctx.read_union_set("{ S[i] : 0 <= i < 8 }")?;
    let mut labels = IdMap::default();
    let mark = labels.bind(&ctx, "kernel", "vectorize here");
    let spec = ScheduleSpec::mark(&mark, ScheduleSpec::leaf());
    let schedule = Schedule::from_spec(&domain, spec)?;
    assert_eq!(schedule.at([0]).kind(), ScheduleNodeKind::Mark);
    assert_eq!(labels.get(&mark), Some(&"vectorize here"));
    Ok(())
}
```

`IdMap<V>` keeps metadata in the application. Lookup uses the ID token,
so a fresh name-only ID with the same spelling does not retrieve the value.
`Schedule::at` follows zero-based child indices from the root.
`ScheduleNode::at` starts at the current node. Invalid indices panic.
For a search, use `walk_top_down` with `ControlFlow::Continue(Walk::Descend)`,
`ControlFlow::Continue(Walk::SkipChildren)` or `ControlFlow::Break(value)`.

## Choose a printer sink

```rust
use isl::{Context, IslResult, Printer};

fn main() -> IslResult<()> {
    let ctx = Context::new();
    let set = ctx.read_set("{ S[0] }")?;
    let mut text = Printer::to_str(&ctx);
    text.print_set(&set)?;
    let expected = text.into_string();

    let mut bytes = Vec::new();
    Printer::to_writer(&ctx, &mut bytes).print_set(&set)?;
    assert_eq!(bytes, expected.as_bytes());
    Ok(())
}
```

`Printer<String>` supports `as_str()` for a view, `get_str()` for a copy
and `into_string()` for ownership. `Printer<IoWriter<W>>` writes to any
`std::io::Write`, including a non-`'static` borrow. Use `into_writer()` to
recover the writer. String extraction is available only on the string sink.

## Errors and operation budgets

| Tier | Typical work | Contract |
| --- | --- | --- |
| 1 | Handle clones, space edits, arithmetic on `Val`, `MultiVal`, `IntVec`, `Aff`, `MultiAff` and constraint construction | Direct values. Invalid dimensions, incompatible spaces and other broken preconditions panic. `#[track_caller]` points to the call site. |
| 2 | Solver-backed Presburger operations | `LimitResult<T>` carries only `LimitError::Aborted` or `LimitError::QuotaExceeded`. The error needs no heap allocation. |
| 3 | I/O and operations with domain-specific failure modes | `ParseError`, `PrintError`, `MatrixError`, `LexOptError`, `ScanError`, `ScheduleError` or `CodegenError`. For example, an unbounded optimum is a recoverable error. |

Use the narrow return type when handling one operation. For a pipeline,
`IslResult<T>` lets `?` convert these errors to `IslError`. Preconditions
still apply to fallible methods.

Simple structural operations typically take constant or dimension-linear
work, aside from arbitrary-precision arithmetic. They record work without
checking the limit. Solver work can be much more expensive.
`with_max_operations` starts a fresh count and restores the previous limit
on exit, adding the scoped work to the caller's count. Zero means unlimited.
