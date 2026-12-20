# Chapter 12 — Code Generation & Custom C Printing

The final stage of a polyhedral compiler lowers a **`Schedule`** tree (or flat `UnionMap`) into an imperative loop nest (**`AstNode`** / **`AstExpr`**) and formats it as C code.

---

## 1. Lowering a Schedule to an AST (`AstBuild`)

Start with `AstBuild::new(&ctx)`—or `AstBuild::from_context(&param_set)` if you already know constraints on your parameters (like `N >= 1`):

- **`build.node_from_schedule(&schedule)?`** — preferred! Preserves per-band loop types, `isolate` options, sequences, marks, and guards.
- **`build.node_from_schedule_map(&map)?`** — lowers a flat timestamp map; configured via `AstBuild::set_options` (see [Appendix B](appendix-b-codegen-options.md)).

> **Common Pitfall (Unknown Divs in Context):** `AstBuild::from_context(&set)` and `set_context(&set)` **panic** if `set` still contains unknown existential divisions (`!set.local_space().divs_known()`). Call `set.compute_divs()?` first if needed.

---

## 2. Inspecting `AstNode` & `AstExpr`

Pattern-match cleanly with zero-copy views:

- **`node.view()`** → `AstNodeView::{Block, If, For, User, Mark}`
  - On `For`, `is_degenerate == true` means the loop executes at most once (`condition` and `increment` are `None`), printing as `int c0 = <init>;` rather than `for (...)`.
- **`expr.view()`** → `AstExprView::{Integer, Identifier, Operation}`
  - Helper macros are only needed for `AstOp::Min`, `AstOp::Max`, and `AstOp::FloorDivQ`. Call `node.print_macros(&mut printer)?` before `node.print(&mut printer, &opts)?` to emit them (and set `ctx.set_ast_print_macro_once(true)` to deduplicate).

---

## 3. Printing C Code & Customizing with Callbacks

- **Quick C string:** `node.to_c_str()?` (remember: `node.to_str()` emits **YAML**, not C!).
- **Anonymous IDs fail C printing:** Every loop iterator, statement target, and mark `Id` must have a name, or C printing returns `Err(PrintError::UnnamedIdentifier)`.
- **Loop customization:** Combine `AstBuild::set_before_each_for` + `IdMap<V>` + `AstPrintOptions::set_print_for` to emit OpenMP pragmas, vectorization hints, or custom comments without `unsafe` or `void *user`.

> **Common Pitfall (Infinite Recursion in `set_print_for`):**
> Inside a `set_print_for` callback, call **`node.for_print(p, opts)?`**—**NEVER** `node.print(p, opts)?`! `for_print` prints the `for (...)` header and body while bypassing the `print_for` callback on *this* loop, yet still invoking callbacks on inner loops and statements.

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

// Attach typed pragma metadata to the outer loop using IdMap::insert_token:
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
    // Always use for_print (NOT print) inside set_print_for!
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

## 4. Further Control Over Code Generation

- **Per-dimension loop types on schedule trees:** `node.band_member_set_ast_loop_type(pos, AstLoopType::{Default, Atomic, Unroll, Separate})` (or `BandSpec::ast_loop_types`).
- **Full-tile isolation, separation classes & `AstBuild::set_options`:** See [Appendix B — Codegen Option-Map Mini-DSL](appendix-b-codegen-options.md).
- **Expression builders inside callbacks:** `expr_from_pw_aff`, `expr_from_set`, `access_from_pw_multi_aff`, `call_from_pw_multi_aff`.
- **Other callbacks:** `set_at_each_domain`, `set_create_leaf`, `set_after_each_for`, `set_before_each_mark`, `set_after_each_mark`.
