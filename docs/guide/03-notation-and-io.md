# Chapter 3 — Reading & Writing ISL Notation

Almost every interaction with `isl` starts by parsing a set, map, or expression—and ends by printing a result for a user, a compiler backend, or a debugger. This chapter gives you a practical tour of ISL's text syntax, `Printer<S>`, and incremental streaming.

---

## 1. Reading ISL Text Syntax

An ISL expression has up to three parts: optional **parameters**, one or more **tuples**, and optional **constraints**.

```text
  parameters    tuple name & dims       constraints
  ──────────    ─────────────────    ─────────────────
    [N, M]   ->   { S[i, j]      :   0 <= i < N and 0 <= j <= i }
```

### Common Shapes at a Glance

| Shape | Example |
|---|---|
| Anonymous set | `{ [i, j] : 0 <= i < 10 and 0 <= j < 10 }` |
| Named (statement) set | `{ S[i] : 0 <= i < N }` |
| Parameter-only set | `[N] -> { : N >= 1 }` |
| Map (relation) | `[N] -> { S[i] -> A[2*i + 1] : 0 <= i < N }` |
| Nested (wrapped) tuple | `{ [A[i] -> B[j]] -> C[i + j] }` |
| Union (semicolon-separated) | `{ S[i] : 0 <= i < 4; T[j] : 0 <= j < 8 }` |
| Piecewise affine expression | `{ [i] -> [(i + 1)] : i >= 0; [i] -> [(0)] : i < 0 }` |

### Operators You Can Use in Constraints

- **Comparisons:** `=`, `==`, `!=`, `<`, `<=`, `>`, `>=`
- **Lexicographic orders:** `<<`, `<<=`, `>>`, `>>=`
- **Boolean logic:** `and` (`&`, `&&`), `or` (`|`, `||`), `not` (`!`), `implies`
- **Existentials:** `exists (k : i = 2*k)`
- **Arithmetic:** `+`, `-`, `*`, `/`, `floor(...)`, `ceil(...)`, `floord(a, d)`, `ceild(a, d)`, `mod` (`%`), `min(...)`, `max(...)`
- **Constants:** integers, fractions (`3/4`), `infty`, `-infty`, `NaN`

> **Common Pitfall (Automatic GCD Tightening):** On parse, ISL automatically tightens integer inequalities whose variable coefficients share a GCD greater than 1. For example, `{ [x, y] : 2*x + 2*y <= 3 }` is immediately simplified to `{ [x, y] : x + y <= 1 }`.

> **Compatibility Bonus:** The `BasicSet`, `Set`, `BasicMap`, and `Map` parsers also accept **PolyLib** constraint matrices and **Omega** calculator syntax automatically. Objects like `Schedule`, `ScheduleConstraints`, `UnionAccessInfo`, `AstNode`, `AstExpr`, and `FixedBox` use **YAML** (both block and flow style).

---

## 2. Three Ways to Parse

Choose the parsing entry point that matches your input source:

| API | Trailing Tokens | Feature Required | Best For |
|---|---|---|---|
| `ctx.read_<type>(s)` | Rejected (`ParseError::Syntax`) | Always | Quick parsing of common types from `&str` |
| `T::read_from_str(&ctx, s)` | Rejected (`ParseError::Syntax`) | Always | All 34 readable types (including `Point`, `AstNode`, `FixedBox`, `IntVec`) |
| `T::read_from(&ctx, buf_read)` | Stops after 1 object | Always | Reading one object from a `BufRead` (e.g. `BufReader<File>`) |
| `Stream` (`ctx.stream_str(...)`) | Incremental multi-object | `feature = "stream"` (default) | Custom DSLs, multi-object files, unknown-type `read_obj()` |

```rust
use isl::{Context, ParseError, Point, SpaceTuple};

let ctx = Context::new();
let s = ctx.read_set("[N] -> { S[i] : 0 <= i < N }")?;
assert_eq!(s.space().tuple_name(SpaceTuple::Set), Some("S"));

// Any readable type also supports T::read_from_str:
let pt = Point::read_from_str(&ctx, "{ [3, 7] }")?;
assert!(!pt.is_void());

// Trailing garbage is rejected cleanly:
let err = ctx.read_set("{ [i] : i >= 0 } trailing").unwrap_err();
assert!(matches!(err, ParseError::Syntax { .. }));
# Ok::<(), isl::IslError>(())
```

*(If you compile with `--no-default-features` and try to parse a polynomial, `ParseError::DisabledFeature` tells you which feature is missing.)*

---

## 3. Printing with `Display` and `Printer<S>`

Every printable ISL type implements `Display` for quick debugging output in canonical ISL syntax. When you need control over format, indentation, C macros, YAML style, or streaming to a writer, use **`Printer<S>`**:

- **`Printer::to_str(&ctx)`** buffers into an owned `String` (`.as_str()`, `.into_string()`).
- **`Printer::to_writer(&ctx, writer)`** writes to **any `W: std::io::Write`**, including borrowed `&mut Vec<u8>` or `&mut File`—no `'static` lifetime required.

### Supported Output Formats

| `OutputFormat` | Works On | Notes |
|---|---|---|
| `Isl` (default) | All printable types | Canonical round-trippable ISL text (YAML for trees/ASTs) |
| `C` | `AstNode`, `AstExpr`, `Aff`, `PwAff`, `PwMultiAff`, `QPolynomial*`, `PwQPolynomial*` | Valid C code; empty piecewise objects return `UnsupportedFormat` |
| `Latex` | `BasicSet`, `BasicMap`, `Set`, `Map` | LaTeX math notation |
| `Omega` | `BasicSet`, `BasicMap`, `Set`, `Map`, `Space` | Omega calculator syntax |
| `Polylib` / `ExtPolylib` | `BasicSet`, `BasicMap`, `Set`, `Map` | Matrix constraint format (`ExtPolylib` adds names) |
| `PolylibConstraints` | `BasicSet`, `Set` | PolyLib constraint matrix only |

Unsupported format/object combinations return `Err(PrintError::UnsupportedFormat { format, object })`.

```rust
use isl::{Context, OutputFormat, Printer, YamlStyle};

let ctx = Context::new();
let set = ctx.read_set("[n] -> { [i] : 0 <= i < n }")?;

// Write LaTeX directly into a borrowed &mut Vec<u8>:
let mut buf = Vec::new();
{
    let mut p = Printer::to_writer(&ctx, &mut buf);
    p.set_output_format(OutputFormat::Latex)
        .print_set(&set)?
        .flush()?;
}
let latex = String::from_utf8(buf).unwrap();
assert!(latex.contains("i"));

// Emit structured YAML in flow style:
let mut p = Printer::to_str(&ctx);
p.set_yaml_style(YamlStyle::Flow)
    .yaml_start_mapping()?
    .print_str("domain")?
    .yaml_next()?
    .print_set(&set)?
    .yaml_end_mapping()?;
assert!(p.as_str().contains("domain:"));
# Ok::<(), Box<dyn std::error::Error>>(())
```

---

## 4. Incremental Parsing with `Stream` (`feature = "stream"`)

When your tool reads a custom input file that mixes keywords, multiple ISL objects, or YAML documents, `Stream` gives you both **token-level control** and **type-inferred object reading** (`stream.read_obj()? -> StreamObj`):

- Construct via `ctx.stream_str(input)`, `Stream::new_str`, `Stream::new_buf_read`, or `Stream::new_reader`.
- Register custom keywords with `stream.register_keyword("domain")`.
- `Token` coordinates use **1-based** `line()` and `col()`, and a **0-based** byte `offset()`.
- `StreamObj` variants cover `Val`, `Set`, `Map`, `UnionSet`, `UnionMap`, `PwMultiAff`, `Schedule`, and (with `feature = "polynomial"`) `PwQPolynomial`, `UnionPwQPolynomial`, `PwQPolynomialFold`, `UnionPwQPolynomialFold`.

```rust
use isl::{Context, StreamObj, TokenKind};

let ctx = Context::new();
let mut stream = ctx.stream_str("domain: { S[i] : 0 <= i < 4 }\n{ S[i] -> [i] }\n");

let kw = stream.register_keyword("domain");
stream.eat(kw)?;
stream.eat(TokenKind::Char(':'))?;

let dom = stream.read_union_set()?;
assert_eq!(dom.len(), 1);

match stream.read_obj()? {
    StreamObj::Map(m) => assert!(!m.is_empty()?),
    StreamObj::UnionMap(um) => assert!(!um.is_empty()?),
    other => panic!("unexpected object: {other:?}"),
}
assert!(stream.is_empty()?);
# Ok::<(), isl::IslError>(())
```
