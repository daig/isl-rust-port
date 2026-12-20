# 10. Polyhedral AST Code Generation, Printing & Parsing

Polyhedral code generation lowers a `Schedule` (tree) or `UnionMap` (schedule map) into an imperative loop nest (`AstNode` / `AstExpr`), which can then be inspected, rewritten, or formatted as C, YAML, LaTeX, Omega, or PolyLib text via `Printer<S>`. Input parsing uses `Context::read_*`, `T::read_from_str`, `T::read_from`, or the incremental `Stream` lexer/parser (`feature = "stream"`).

---

## 1. `AstBuild`: Configuring Code Generation

### Construction & Context Invariant

| Constructor / Mutator | Signature | Notes |
|---|---|---|
| `AstBuild::new(&ctx)` | `-> AstBuild` | Universal 0-D parameter context. |
| `AstBuild::from_context(&set)` | `-> AstBuild` | Parameter/outer-iterator domain constraints known to hold before codegen. |
| `set_context(&set)` | `self -> Self` | Replaces context and regenerates outer iterator prefix; preserves options & inner iterators. |
| `restrict(&set)` | `self -> LimitResult<Self>` | Intersects current generated context with `set` (used inside callbacks or nested builds). |
| `set_iterators(iter)` | `self -> Self` | Replaces **inner** iterator `Id`s while preserving the outer iterator prefix. |
| `set_options(&union_map)` | `self -> Self` | Sets codegen options (see §2 mini-DSL). |
| `schedule()` / `schedule_space()` | `&self -> LimitResult<UnionMap / Space>` | Inside callbacks (`at_each_domain`, `create_leaf`, `before/after_each_for`, `before/after_each_mark`), returns the current partial schedule or its space. |

> **Gotcha (Unknown Local Divs in Context):** `AstBuild::from_context` and `set_context` call `compute_divs()` and **panic** if the context set still contains an unknown existential division (`local_space().divs_known() == false`). Ensure the context is affine or has explicit floor-div definitions.

> **Default Iterator Names:** Outer iterators come from named set dimensions of the context set, or default to `c0`, `c1`, ... (automatically disambiguated as `c0_0`, ... if a parameter is already named `c0`).

### Entry Points

| Method | Input | Return |
|---|---|---|
| `build.node_from_schedule(&schedule)` | `Schedule` (schedule tree) | `CodegenResult<AstNode>` |
| `build.node_from_schedule_map(&map)` | `UnionMap` (flat schedule map) | `CodegenResult<AstNode>` |

Prefer `node_from_schedule` whenever you have a `Schedule` tree: schedule trees encode per-band loop types (`AstLoopType`), `isolate` options, sequence/set ordering, guards, extensions, and marks directly, whereas `node_from_schedule_map` only sees flat timestamps + `AstBuild::set_options`.

### `CodegenError`

| Variant | Meaning |
|---|---|
| `CodegenError::CyclicOverlappingRegions` | Generated regions have a cyclic ordering dependency and cannot be linearized without further separation or schedule adjustment. |
| `CodegenError::Callback(String)` | User callback returned an error. |
| `CodegenError::Limit(LimitError)` | Quota exceeded or `CancelToken` aborted. |

---

## 2. Codegen Option-Map Mini-DSL (`AstBuild::set_options` & `BandSpec`)

ISL controls loop unrolling, separation, atomicity, separation classes, and full-tile isolation using **naming conventions on spaces** rather than typed enums for every region. Getting the exact tuple names and arities right is critical.

### A. Options Passed to `AstBuild::set_options(UnionMap)`

Used with `node_from_schedule_map` (or global options on `AstBuild`). Let `S` be the schedule domain space of the current band (dimensions `[d_0, ..., d_{k-1}]`) and `pos` be the **0-based dimension index within the current band** (`0 <= pos < k`):

| Option Name | Map Shape in `UnionMap` | Meaning |
|---|---|---|
| `"atomic"` | `{ [d_0, ..., d_{k-1}] -> atomic[pos] : cond }` | Force dimension `pos` to produce at most a single loop (no splitting) over `cond`. |
| `"unroll"` | `{ [d_0, ..., d_{k-1}] -> unroll[pos] : cond }` | Unroll dimension `pos` over `cond` (requires bounded iteration count). |
| `"separate"` | `{ [d_0, ..., d_{k-1}] -> separate[pos] : cond }` | Split dimension `pos` so every statement subset has its own branchless loop piece. |
| `"separation_class"` | `{ [d_0, ..., d_{k-1}] -> separation_class[pos, class_id] : cond }` | Partition `cond` into ordered classes indexed by finite integer `class_id`; codegen separates each class cleanly. |

**Exact Precedence Rules (inside each separation class):**
1. **`atomic`** wins over `unroll` and `separate` (`unroll` subtracts `atomic`).
2. **`unroll`** wins over `separate` (`separate` subtracts `atomic` and `unroll`).
3. **`separate`** applies to the remaining subset.
4. Any uncovered remainder uses default (coalesced) bounds.

For `"separation_class"`, the range of `class_id` (output dim 1) is enumerated via `points()`, so `class_id` **must be bounded** (otherwise codegen fails).

### B. Band-Level Isolation on Schedule Trees (`isolate`)

On a `Schedule` band node, set per-member loop types via `ScheduleNode::band_member_set_ast_loop_type(pos, AstLoopType)` (or `BandSpec::ast_loop_types`) and isolation via `ScheduleNode::band_set_ast_build_options(UnionSet)` (or `BandSpec::ast_build_options`):

- **Option shape:** A set in the band's `UnionSet` whose outer set tuple name is `"isolate"` and whose flattened dimension equals `outer_schedule_dims + current_band_dims`.
- In schedule-tree ISL syntax, this is written as a wrapped relation:
  `{ isolate[[outer_0, ...] -> [band_0, ...]] : full_tile_constraints }`
  (or `{ isolate[band_0, ...] : ... }` when there are no outer bands).
- Codegen partitions the band into up to four ordered regions: `before`, `isolated`, `after`, and `other`.
- The `isolated` region uses `band_member_isolate_ast_loop_type(pos)` (configured via `BandSpec::isolate_ast_loop_types` or `band_member_set_isolate_ast_loop_type`), allowing e.g. `AstLoopType::Atomic` on full tiles while keeping default/separated loops on boundary tiles.

---

## 3. `AstBuild` Expression Builders & Callbacks

### Building `AstExpr` Inside Callbacks (or Standalone)

These methods express an affine function or set in terms of the **current `AstBuild` loop iterators** and simplify it against the build's known context:

| Method | Input | Output `AstExpr` |
|---|---|---|
| `expr_from_pw_aff(&pa)` | `PwAff` (domain = current schedule space) | Arithmetic/conditional expression in loop iterators. |
| `expr_from_pw_multi_aff(&pma)` | `PwMultiAff` | Call/tuple expression. |
| `expr_from_set(&set)` | `Set` | Boolean guard expression (`&&`, `||`, `<=`, `==`, ...). |
| `access_from_pw_multi_aff(&pma)` / `access_from_multi_pw_aff(&mpa)` | `PwMultiAff` / `MultiPwAff` with named output tuple `A[i, j]` | `AstOp::Access` expression `A[i][j]`. |
| `call_from_pw_multi_aff(&pma)` / `call_from_multi_pw_aff(&mpa)` | `PwMultiAff` / `MultiPwAff` with named output tuple `S[i, j]` | `AstOp::Call` expression `S(i, j)`. |

### Codegen Callbacks (`'static`, `Rc`-backed inside `AstBuild`)

| Setter | Signature | Purpose |
|---|---|---|
| `set_at_each_domain` | `Fn(AstNode, &AstBuild) -> CodegenResult<AstNode>` | Transform each leaf `User` statement node (e.g. attach annotations or rewrite call arguments using `build.schedule()`). Clear with `clear_at_each_domain()`. |
| `set_create_leaf` | `Fn(AstBuild) -> CodegenResult<AstNode>` | Completely override leaf node creation at schedule leaves. |
| `set_before_each_for` | `Fn(&AstBuild) -> CodegenResult<Id>` | Return an annotation `Id` attached before generating a `For` node (e.g. tag parallel loops via `IdToken` / `IdMap`). |
| `set_after_each_for` | `Fn(AstNode, &AstBuild) -> CodegenResult<AstNode>` | Post-process each generated `For` node (receives the node with its annotation). |
| `set_before_each_mark` | `Fn(&Id, &AstBuild) -> CodegenResult<()>` | Observe entry into a schedule `Mark` node. |
| `set_after_each_mark` | `Fn(AstNode, &AstBuild) -> CodegenResult<AstNode>` | Post-process the generated `Mark` node. |

---

## 4. Inspecting & Transforming `AstNode` and `AstExpr`

### `AstNode` & `AstNodeView<'_>`

Use `node.view()` for zero-copy pattern matching:

```rust,ignore
pub enum AstNodeView<'a> {
    Block { children: &'a [AstNode] },
    If { guard: &'a AstExpr, then_node: &'a AstNode, else_node: Option<&'a AstNode> },
    For {
        iterator: &'a Id,
        init: &'a AstExpr,
        condition: Option<&'a AstExpr>,   // None if degenerate (single iteration)
        increment: Option<&'a AstExpr>,   // None if degenerate
        body: &'a AstNode,
        is_degenerate: bool,
    },
    User { expr: &'a AstExpr },
    Mark { id: &'a Id, node: &'a AstNode },
}
```

- **Degenerate `For`:** When a loop executes at most once for a fixed value of outer iterators, `is_degenerate == true`, `condition` and `increment` are `None`, and C printing emits `int c0 = <init>;` instead of `for (...)`.
- **Traversal & rewriting:**
  - `node.walk_top_down(|n| ControlFlow::Continue(Walk::Descend))` (infallible) or `node.try_walk_top_down(...)` (fallible, `E: From<LimitError>`).
  - `node.map_descendant_bottom_up(|n| Ok(n))` (`LimitResult<AstNode>`).
  - `node.ops()` returns an iterator over all `AstOp`s appearing anywhere in the AST (useful for checking whether `FloorDivQ`, `Min`, `Max` macros are needed).
- **Annotations:** `node.annotation() -> Option<&Id>` and `node.set_annotation(Option<Id>)` pair with `IdToken`/`IdMap<V>` to attach arbitrary typed metadata (like OpenMP pragma descriptors) to loops or statements.

### `AstExpr` & `AstExprView<'_>`

`expr.view()` yields:
- `AstExprView::Integer(&Val)`
- `AstExprView::Identifier(&Id)`
- `AstExprView::Operation { op: AstOp, arguments: &[AstExpr] }`

Key `AstOp` variants and C semantics:
- **Short-circuit vs eager booleans:** `And` / `AndThen` (both print `&&`), `Or` / `OrElse` (both print `||`).
- **Division variants:**
  - `Div`: exact integer division (`/`).
  - `FloorDivQ`: floor division (`floord(n, d)`, requires macro).
  - `PositiveDivQ` / `PositiveDivR`: division/remainder with non-negative numerator (`/` and `%`, no macro needed — preferred when `ast_build_prefer_pdiv` is true).
  - `ZeroDivR`: truncating remainder (`%`).
- **Macros:** Only `AstOp::Min`, `AstOp::Max`, and `AstOp::FloorDivQ` emit C `#define` macros via `print_macros` / `Printer::print_ast_op_macro`.
- **Construction & rewriting:** `AstExpr::integer`, `AstExpr::identifier`, `AstExpr::operation`, `add`/`sub`/`mul`/`div`/`pdiv_q`/`pdiv_r`/`neg`/`le`/`lt`/`ge`/`gt`/`eq`/`and`/`and_then`/`or`/`or_else`/`call`/`access`/`address_of`, `replace_argument(pos, arg)`, and `substitute_ids(iter_of_id_expr_pairs)`.

---

## 5. Printing C Code & Customizing `AstPrintOptions`

### Quick C Printing & Macros

- `node.to_c_str() -> PrintResult<String>` and `expr.to_c_str() -> PrintResult<String>`.
- `node.to_str() -> LimitResult<String>` prints the **ISL YAML** representation, NOT C! Use `to_c_str()` or `Printer` with `OutputFormat::C` for C code.
- **Gotcha (`PrintError::UnnamedIdentifier`):** C printing requires every `Id` in the AST (loop iterators, call targets, mark names) to have a name (`id.name().is_some()`). Anonymous `Id`s return `Err(PrintError::UnnamedIdentifier)`.
- **Emitting helper macros:** Call `node.print_macros(&mut printer)?` before `node.print(&mut printer, &opts)?` (or `printer.print_ast_op_macro(op)?`). Enable `ctx.set_ast_print_macro_once(true)` to avoid duplicate `#define`s across multiple ASTs printed to the same `Printer`. Rename macro/operator spellings with `printer.set_ast_op_print_name(AstOp::FloorDivQ, "my_floord")`.

### Custom C Callbacks (`AstPrintOptions`)

Callbacks receive `&mut DynPrinter<'_>` (a type-erased view of any `Printer<S>`, whether printing to `String` or an `io::Write` sink):

- `AstPrintOptions::new(&ctx).set_print_for(|p, opts, node| { ... })`
- `AstPrintOptions::new(&ctx).set_print_user(|p, opts, node| { ... })`

> **CRITICAL PATTERN (Avoid Infinite Recursion in `set_print_for`):**
> Inside a `set_print_for` callback, call **`node.for_print(p, opts)?`** (NOT `node.print(p, opts)?`) to emit the loop itself! `for_print` prints the `for (...)` header and body while **bypassing** the `print_for` callback on `node` itself, yet still dispatching `print_for` on inner loops and `print_user` on statements.

### Context Options Controlling AST Build & Print

| Context Option | Default | Effect |
|---|---|---|
| `ast_build_atomic_upper_bound` | `true` | Prefer a single upper bound expression over splitting loops. |
| `ast_build_prefer_pdiv` | `true` | Emit `PositiveDivQ`/`PositiveDivR` (`/`, `%`) instead of `FloorDivQ` (`floord`) when numerator is known non-negative. |
| `ast_build_detect_min_max` | `false` | Recognize `min`/`max` expressions in loop bounds. |
| `ast_build_allow_else` / `ast_build_allow_or` | `true` / `true` | Permit `else` branches and `||` conditions in generated `If` nodes. |
| `ast_build_exploit_nested_bounds` | `false` | Reuse bounds implied by outer loops to simplify inner bounds. |
| `ast_build_group_coscheduled` | `false` | Group co-scheduled statements into single loops when possible. |
| `ast_build_scale_strides` | `true` | Scale non-unit loop strides into the `+= stride` increment rather than multiplying inside the body. |
| `ast_build_separation_bounds` | `Explicit` | `Explicit` vs `Implicit` bounds during `separate` region splitting. |
| `ast_iterator_type` | `"int"` | C type emitted in `for (<type> c0 = ...; ...)`. |
| `ast_always_print_block` | `false` | Always wrap loop/`if` bodies in `{ ... }`. |
| `ast_print_outermost_block` | `false` | Wrap top-level `Block` nodes in outer `{ ... }`. |
| `ast_print_macro_once` | `false` | Deduplicate `#define` emissions per `Printer` instance. |

### Runnable Example: End-to-End Codegen, Annotations, C Macros & Custom `AstPrintOptions`

```rust
use isl::{
    AstBuild, AstNode, AstPrintOptions, Context, IdMap, OutputFormat, Printer,
    Schedule, ScheduleSpec, SpaceDim,
};

let ctx = Context::new();
ctx.set_ast_iterator_type("long");
ctx.set_ast_print_macro_once(true);

let domain = ctx.read_union_set("{ S[i, j] : 0 <= i < 8 and 0 <= j < 8 }")?;
let band = ctx.read_multi_union_pw_aff("[{ S[i, j] -> [(i)] }, { S[i, j] -> [(j)] }]")?;
let sched = Schedule::from_spec(domain, ScheduleSpec::band(band, ScheduleSpec::leaf()))?;

// Tag outer loop using IdMap::insert_token (type-safe replacement for C void* user)
let mut pragmas: IdMap<&'static str> = IdMap::new();
let outer_tok = pragmas.insert_token("#pragma omp parallel for");

let build = AstBuild::new(&ctx).set_before_each_for(move |b| {
    let depth = b.schedule_space()?.dim(SpaceDim::Set);
    if depth == Some(1) {
        Ok(b.ctx().id_with_token("parallel", outer_tok))
    } else {
        Ok(b.ctx().id("seq"))
    }
});

let ast: AstNode = build.node_from_schedule(&sched)?;

let opts = AstPrintOptions::new(&ctx).set_print_for(move |p, opts, node| {
    if let Some(ann) = node.annotation() {
        if let Some(pragma) = pragmas.get(ann) {
            p.start_line()?.print_str(pragma)?.end_line()?;
        }
    }
    // Use for_print (NOT print) to avoid recursing back into this callback!
    node.for_print(p, opts)?;
    Ok(())
});

let mut p = Printer::to_str(&ctx);
p.set_output_format(OutputFormat::C);
ast.print_macros(&mut p)?;
ast.print(&mut p, &opts)?;
let code = p.into_string();

assert!(code.contains("#pragma omp parallel for"));
assert!(code.contains("for (long c0 = 0; c0 <= 7; c0 += 1)"));
assert!(code.contains("S(c0, c1);"));
# Ok::<(), isl::IslError>(())
```

---

## 6. `Printer<S>`: Formats, Borrowed Writers & YAML

### Constructors & Sinks

- `Printer::to_str(&ctx) -> Printer<String>`: buffers into an owned `String`; read via `as_str()`, `get_str()` (clones), or `into_string()` (consumes).
- `Printer::to_writer(&ctx, writer) -> Printer<IoWriter<W>>` for **any `W: std::io::Write`** (including borrowed `&mut Vec<u8>` or `&mut File` — no `'static` bound needed!). Access the sink via `writer()`, `writer_mut()`, `into_writer()`.
- All formatting methods take `&mut self` and return `PrintResult<&mut Self>` (or `&mut Self` for configuration setters), enabling fluent chaining without moving ownership.

### `OutputFormat` Support Matrix

| `OutputFormat` | Supported Object Families | Notes |
|---|---|---|
| `Isl` (default) | **All** printable ISL types | Canonical round-trippable syntax (YAML for `Schedule`, `AstNode`, `AstExpr`, `ScheduleConstraints`, `UnionAccessInfo`, `FixedBox`). |
| `C` | `AstNode`, `AstExpr`, `Aff`, `PwAff`, `PwMultiAff`, `QPolynomial*`, `PwQPolynomial*` | Emits valid C expressions/statements; empty piecewise objects return `UnsupportedFormat`. |
| `Latex` | `BasicSet`, `BasicMap`, `Set`, `Map` | LaTeX math constraints. |
| `Omega` | `BasicSet`, `BasicMap`, `Set`, `Map`, `Space` | Omega calculator notation. |
| `Polylib` / `ExtPolylib` | `BasicSet`, `BasicMap`, `Set`, `Map` | Matrix constraint representation (`ExtPolylib` includes parameter/dim names). |
| `PolylibConstraints` | `BasicSet`, `Set` | PolyLib constraint matrix only (sets only). |

Unsupported combinations return `Err(PrintError::UnsupportedFormat { format, object })`.

### Formatting Controls & Manual YAML

- Indentation/wrapping: `set_indent(usize)`, `indent(i32)`, `set_indent_prefix(Option<&str>)`, `set_prefix(Option<&str>)`, `set_suffix(Option<&str>)`, `set_int_width(usize)`, `start_line()`, `end_line()`, `flush()`.
- YAML output: `set_yaml_style(YamlStyle::Block | YamlStyle::Flow)` plus low-level `yaml_start_mapping`, `yaml_end_mapping`, `yaml_start_sequence`, `yaml_end_sequence`, `yaml_next`. Misordered YAML calls return `PrintError::InvalidYamlState`.
- Printer notes: `set_note(id, note)`, `has_note(&id)`, `get_note(&id)` attach key-value `Id` notes scoped to a `Printer` instance (useful for passing state across print callbacks).

```rust
use isl::{Context, OutputFormat, Printer, YamlStyle};

let ctx = Context::new();
let set = ctx.read_set("[n] -> { [i] : 0 <= i < n }")?;

// Borrowed writer (&mut Vec<u8>) works directly without 'static!
let mut buf = Vec::new();
{
    let mut p = Printer::to_writer(&ctx, &mut buf);
    p.set_output_format(OutputFormat::Latex)
        .print_set(&set)?
        .flush()?;
}
let latex = String::from_utf8(buf).unwrap();
assert!(latex.contains("i"));

// Manual YAML flow output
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

## 7. Parsing, Input Grammar & Incremental `Stream` (`feature = "stream"`)

### Three Levels of Parsing

| API | Trailing Tokens | Feature Required | Best For |
|---|---|---|---|
| `ctx.read_<type>(input)` | **Rejected** (`ParseError::Syntax`) | Always available | Quick parsing of 24 common types from `&str`. |
| `T::read_from_str(&ctx, input)` | **Rejected** (`ParseError::Syntax`) | Always available | All 34 readable types (includes `AstNode`, `AstExpr`, `FixedBox`, `Point`, `IntVec`, `MultiId`, `MultiVal`, `Id`). |
| `T::read_from(&ctx, buf_read)` | Stops after 1 object | Always available | Reading one object from a `BufRead` (e.g. `BufReader<File>`). |
| `Stream::new_str` / `new_buf_read` / `new_reader` | Incremental multi-object | `feature = "stream"` (default) | Custom DSLs, multi-object files, YAML documents, unknown-type `read_obj()`. |

> **Note:** `ParseError` carries `Syntax { message, offset: Option<usize> }`, `Io(String)`, `DisabledFeature(&'static str)` (e.g., reading a polynomial when compiled with `--no-default-features`), or `Limit(LimitError)`.

### ISL Text Input Syntax Quick Reference

- **Parameters prefix:** `[N, M] -> ...` (optional; undeclared names inside constraints fail to parse).
- **Sets & maps:**
  - Named tuple: `{ S[i, j] : 0 <= i < N and 0 <= j <= i }`
  - Anonymous tuple: `{ [i, j] : ... }`
  - Map: `{ S[i] -> T[i + 1] : 0 <= i < N }`
  - Nested (wrapped) tuple: `{ [A[i] -> B[j]] -> C[i + j] }`
  - Union: semicolon-separated `{ S[i] : 0 <= i < 4; T[j] : 0 <= j < 8 }`
- **Constraints & operators:**
  - Comparisons: `=`, `==`, `!=`, `<`, `<=`, `>`, `>=`, lex orders `<<`, `<<=`, `>>`, `>>=`.
  - Logic: `and` (`&`, `&&`), `or` (`|`, `||`), `not` (`!`), `implies`, `exists (e : ...)`.
  - Arithmetic: `+`, `-`, `*`, `/`, `floor(...)`, `ceil(...)`, `floord(a, d)`, `ceild(a, d)`, `mod` (`%`), `min(...)`, `max(...)`.
  - Values: integers, fractions `3/4`, `infty`, `-infty`, `NaN`.
- **Piecewise expressions:** `{ [i] -> [(i + 1)] : i >= 0; [i] -> [(0)] : i < 0 }`.
- **PolyLib & Omega inputs:** `BasicSet`/`Set`/`BasicMap`/`Map` parsers automatically accept ISL notation, PolyLib constraint matrices, and Omega format.
- **YAML inputs:** `Schedule`, `ScheduleConstraints`, `UnionAccessInfo`, `AstNode`, `AstExpr`, `FixedBox` use YAML mapping/sequence syntax (both block and flow styles).

### Incremental `Stream` & `StreamObj`

With `feature = "stream"` (enabled by default):
- Construct with `ctx.stream_str(input)`, `Stream::new_str(&ctx, input)`, `Stream::new_buf_read(&ctx, reader)`, or `Stream::new_reader(&ctx, reader)`.
- **Type-inferred parsing:** `stream.read_obj() -> ParseResult<StreamObj>` inspects the syntax and returns `Val`, `Set`, `Map`, `UnionSet`, `UnionMap`, `PwMultiAff`, `Schedule`, or (with `feature = "polynomial"`) `PwQPolynomial`, `UnionPwQPolynomial`, `PwQPolynomialFold`, `UnionPwQPolynomialFold`.
- **Token-level control:** `next_token()`, `next_token_on_same_line()`, `push_token(tok)`, `eat(kind)`, `eat_if_available(kind)`, `next_token_is(kind)`, `read_ident_if_available()`, `register_keyword("my_kw") -> TokenKind::Keyword(id)`, `skip_line()`, `is_empty()`.
- **`Token` coordinates:** `line()` and `col()` are **1-based**; `offset()` is a 0-based byte offset.
- **YAML helpers:** `yaml_read_start_mapping()`, `yaml_read_end_mapping()`, `yaml_read_start_sequence()`, `yaml_read_end_sequence()`, `yaml_next() -> ParseResult<bool>`.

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
