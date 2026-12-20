# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## Pure-Rust Port (`rust-v3/`) — Read Docs First

The safe, pure-Rust port of **isl 0.27** lives in `rust-v3/` (`#![forbid(unsafe_code)]`, default features `["polynomial", "stream"]`).

**Before reading `rust-v3/src/`, start with the 3-layer AI reference manual:**
1. **`rust-v3/docs/AI_INDEX.md`** — always-read overview: type lattice matrix, 3-tier complexity/error model, top 15 semantic gotchas, and task → chapter router.
2. **`rust-v3/docs/manual/01-*.md` … `11-*.md`** — deep task-oriented chapters (all Rust code examples are compiled & executed via `cargo test --doc`).
3. **`rust-v3/docs/api-ledger.md`** — complete machine-extracted public API signature catalog (120 items, 2,922 macro-expanded methods), locked against `rustdoc` by `rust-v3/tests/api_ledger.rs` (regenerate with `python3 rust-v3/scripts/gen_api_ledger.py` after any public API change).

Common `rust-v3` verification commands (run `--all-features` and `--no-default-features` sequentially, not in parallel, because oracle tests share a compiled C binary path):
```sh
cargo test --manifest-path rust-v3/Cargo.toml --all-features
cargo test --manifest-path rust-v3/Cargo.toml --doc --all-features
cargo test --manifest-path rust-v3/Cargo.toml --doc --no-default-features
cargo test --manifest-path rust-v3/Cargo.toml --test api_ledger
cargo clippy --manifest-path rust-v3/Cargo.toml --all-targets --all-features -- -D warnings
```

---

## Original C `isl 0.27` (Repository Root)

**isl** (Integer Set Library), version 0.27 — a thread-safe C library (one `isl_ctx` per thread) for manipulating sets
and relations of integer points bounded by affine (Presburger) constraints, with parameters
and existentially quantified variables. All computation is exact integer arithmetic. It is the
polyhedral engine used by compilers (GCC Graphite, LLVM/Polly, PPCG). C library built with GNU
autotools; optional auto-generated C++ and Python bindings.

The canonical reference for the API and concepts is `doc/user.pod` (huge). `doc/implementation.tex`
documents the internals.

## Build & test

The repository as checked out is **not configured** — there is no `configure`/`Makefile` until you
bootstrap autotools.

```sh
./autogen.sh          # = autoreconf -i; regenerates configure from configure.ac
./configure
make
make check            # run the test suite
```

Build facts worth knowing:
- **GMP is the default** multi-precision backend (needs libgmp + headers). Alternatives via
  `./configure --with-int=imath` or `--with-int=imath-32`. `imath` is a git **submodule**
  (`git submodule update --init` first; the vendored copy in `imath_wrap/` is separate).
  `imath-32` additionally enables the "small integer optimization" (`isl_int_sioimath.*`).
- `--prefix` may **not** equal the source dir or the build dir (configure will error). In-tree
  building is fine; only installation into those dirs is rejected.
- The C++/Python **bindings are generated but committed** (see the metaprogramming section). You only
  need `--with-clang=system` (clang + LLVM dev libraries) to *regenerate* them after changing the
  public API; a normal build reuses the checked-in copies.

### Running tests

`make check` runs the automake `TESTS`:
- **`isl_test`** — the primary C unit-test binary (`isl_test.c`, ~330k lines of test). It runs a
  fixed `tests[]` battery in order; there is **no per-test-name CLI selection**.
- **`isl_test_int`** — `isl_int` arithmetic tests.
- **Reference-diff script tests** — run a CLI tool over every fixture in `test_inputs/` and `diff`
  the output against a committed reference: `codegen_test.sh`, `pip_test.sh`, `bound_test.sh`,
  `flow_test.sh`, `schedule_test.sh`. (These need a `diff`; configure probes its options.)
- **C++ tests** (`isl_test2`, `isl_test_cpp*`, `isl_test_cpp17*`) when a C++11/17 compiler is present,
  and **`isl_test_python.py`** when Python is present.

To run just one component: `make check TESTS=isl_test` (automake), or after `make`, invoke the built
artifact directly, e.g. `./isl_test`, `./isl_test_int`, `./codegen_test.sh`. To regenerate a broken
reference, run the relevant CLI tool on the input and overwrite the `.c`/`.flow`/`.st` reference.

### CLI tools (also handy for manual repro)

Built as `noinst_PROGRAMS`, each wraps a library entry point and reads isl **textual format** on
stdin: `isl_cat` (parse + print), `isl_pip` (parametric ILP), `isl_codegen` (schedule → AST/C),
`isl_flow` (dataflow), `isl_schedule`, `isl_bound`, `isl_closure`, `isl_polyhedron_*`,
`isl_polytope_scan`. Great for reproducing a bug on a small input without writing C.

## Architecture

### Object model — orthogonal "disjunction" and "constructor" axes

isl's ~400 files mostly implement one large, regular type lattice. Understanding two axes explains
most of it.

**Disjunction axis** (how much non-convexity / multi-space is allowed), all sharing one struct shape:
- **`isl_basic_set` / `isl_basic_map`** — a *single* convex polyhedron: a system of affine equalities
  + inequalities over integer points, plus "div" (existential) variables. Defined in
  `isl_map_private.h`, implemented across `isl_map.c` (428k — the center of gravity).
- **`isl_set` / `isl_map`** — a *disjoint union* of basics (represents non-convex regions).
- **`isl_union_set` / `isl_union_map`** — a hash table keyed by `isl_space`, holding sets/maps that
  live in *different* spaces (`isl_union_map.c`).

A **set is a map with no domain** (`n_in == 0`); `isl_set`/`isl_basic_set` are structurally identical
to their map counterparts. The tiny files `set_to_map.c`, `bset_to_bmap.c`, `uset_to_umap.c` (and
`*_from_*`) are the inline up/down-cast wrappers between these views.

**Constructor axis** (function/expression wrappers), which compose combinatorially:
- **`isl_aff`** — one affine expression over an `isl_local_space` (`isl_aff.c`, 272k).
- **`multi_X`** — a tuple of `X` sharing a domain (`isl_multi_val`, `isl_multi_aff`, …).
- **`pw_X`** — *piecewise*: a list of `(cell set, X)` pieces (`isl_pw_aff`, …).
- **`union_X`** — a `pw_X` collection across multiple spaces.
- These stack: `pw_multi_aff`, `multi_pw_aff`, `union_pw_aff`, `union_pw_multi_aff`,
  `multi_union_pw_aff`, `pw_qpolynomial_fold`, … This explosion is *why* the template system
  (below) exists — one template file implements the method for every `X`.

**Supporting value/space types:** `isl_ctx` (context, below), `isl_space` (param/in/out tuple
signature) and `isl_local_space` (space + div definitions), `isl_val` (exact rational or ±∞/NaN),
`isl_id` (named/user-tagged identifier), `isl_point`, `isl_vec`, `isl_mat` (dense `isl_int`
matrix/vector), `isl_qpolynomial`/`isl_pw_qpolynomial` (`isl_polynomial.c`). Higher-level trees:
`isl_schedule` → `isl_schedule_tree`/`isl_schedule_node` (band/filter/domain/context/leaf nodes),
and `isl_ast_node`/`isl_ast_expr` for generated code.

### Everything hangs off `isl_ctx`

Nearly every function takes or derives an `isl_ctx` (`isl_ctx.c`). It holds options, caches, and the
current error state. **One ctx per thread**; an object must never be mixed with another ctx's objects.

### Memory management — reference counting + give/take/keep (read before editing any API)

isl objects are **reference counted** (`isl_*_copy` increments, `isl_*_free` decrements/frees).
Function signatures are annotated (semantics per `doc/user.pod`; macros defined in `include/isl/ctx.h`):

- **`__isl_give`** (return) — returns a *new* reference; caller must eventually pass it to exactly one
  `__isl_take` (or free it). For `char *`, free with `free()`.
- **`__isl_take`** (param) — the function *consumes* the argument; you may not use that pointer again.
  To keep using an object you pass to a `_take`, pass `isl_*_copy(obj)` instead.
- **`__isl_keep`** (param) — borrowed; caller retains ownership.
- **`__isl_null`** (return) — always returns NULL (e.g. `isl_*_free`).

Passing `NULL` to a `_take` is treated as an error but still releases the other `_take` arguments.
When adding functions, annotate them (older code predates this and may not).

### Error handling — NULL propagation, not exceptions

- Functions returning a pointer return **`NULL` on failure**; a `NULL` input propagates through
  (each function frees its `_take` args and returns NULL). This lets call chains defer error checks.
- Integer-ish returns use dedicated tri-state types (`include/isl/ctx.h`): **`isl_bool`**
  (`isl_bool_error=-1`/`false`/`true`), **`isl_stat`** (`isl_stat_error`/`isl_stat_ok`), **`isl_size`**
  (`isl_size_error`). Check for the error value, don't assume 0/1.
- Raise errors with `isl_die(ctx, isl_error_*, "msg", return_val)`. The ctx remembers the last error.

### Headers: public vs private vs type

- **`include/isl/*.h`** — the public API; types are **opaque** (forward-declared pointers). `*_type.h`
  headers hold just the typedefs so headers can reference types without cycles.
- **`*_private.h`** in the root (e.g. `isl_map_private.h`, `isl_aff_private.h`) — expose the actual
  struct layout and internal helpers. Include these when implementing library internals.

### The `isl_int` abstraction

`isl_int` is a macro-level integer type. `isl_int.h` includes exactly one backend based on the
`--with-int` build choice: `isl_int_gmp.h` (mpz), `isl_int_imath.h`, or `isl_int_sioimath.h`
(small-int-optimized imath). Code uses `isl_int_*` operations, never a backend directly, so the
library is backend-agnostic.

### Where the algorithms live (engine files)

| File | Algorithm |
|------|-----------|
| `isl_tab.c` / `isl_tab.h` | Dual simplex **tableau** — the workhorse for feasibility, redundancy, sampling |
| `isl_tab_pip.c` | **Parametric integer programming** (PIP) — lexmin/lexmax, `isl_map` from constraints |
| `isl_lp.c`, `isl_ilp.c` | LP / ILP optimization over a tableau |
| `isl_convex_hull.c` | Convex hull (double-description / Fourier-Motzkin) |
| `isl_coalesce.c` | Merge adjacent basic sets back into fewer disjuncts |
| `isl_map_simplify.c` | `gist` and constraint simplification (185k) |
| `isl_affine_hull.c`, `isl_equalities.c` | Affine hull; detect implicit equalities |
| `isl_sample.c`, `isl_scan.c` | Find an integer point; enumerate integer points |
| `isl_farkas.c`, `isl_morph.c` | Farkas-lemma dual; unimodular/lattice morphisms |
| `isl_transitive_closure.c` | (Approximate) transitive closure of relations |
| `isl_flow.c` | Dataflow / dependence analysis (may/must sources) |
| `isl_scheduler.c` (+ `_clustering`, `_scc`) | Polyhedral affine **scheduler** (179k) |
| `isl_ast_codegen.c`, `isl_ast_build*.c` | Schedule → AST **code generation** |
| `isl_vertices.c`, `isl_bernstein.c`, `isl_bound.c` | Parametric vertices; Bernstein bounds on polynomials |
| `isl_input.c` / `isl_output.c` / `isl_stream.c` / `isl_printer.c` | Textual-format parse / print / tokenize / output backends |

## Two metaprogramming systems — understand these before editing

isl has almost no runtime polymorphism. Genericity is achieved at two build stages, and both defeat
naive code navigation.

### 1. C-preprocessor "templates" (`*_templ.c`) — grep will not find token-pasted names

There are **~111 `*_templ.c`/`_templ.h` files**. A template is `#include`d multiple times, each time
after `#define`-ing macros like `BASE`, `TYPE`, `EL`, `DOMBASE`. Function names are built by token
pasting: helper macros (`isl_multi_macro.h`, `isl_list_macro.h`) define `FN(TYPE,NAME)` → `TYPE_NAME`,
`MULTI(BASE)` → `isl_multi_BASE`, etc. So one template body generates the method for many concrete
types.

Example: `isl_aff.c` includes `isl_multi_templ.c` three times with `#define BASE aff`, `pw_aff`,
`union_pw_aff` — producing `isl_multi_aff_*`, `isl_multi_pw_aff_*`, `isl_multi_union_pw_aff_*`.
`isl_val.c`, `isl_id.c`, `isl_polynomial.c`, `isl_fold.c` etc. are other instantiation drivers.

Consequences when editing:
- **Edit the template once → every instantiation changes.** Fixing `isl_multi_templ.c` fixes
  `isl_multi_aff`, `isl_multi_val`, … at once. Verify the change is valid for *all* `BASE`s.
- **Templates are not standalone-compilable**; they only make sense `#include`d in a driver.
- **`grep isl_multi_aff_scale` finds nothing** — the name is synthesized by `##`. Search for the
  method stem (e.g. `_scale`) inside the `*_templ.c` file, and trace `#include`/`#define BASE` to find
  which concrete types exist. The same pattern is used for tests (`isl_test_*_templ.c`, `check_*_templ.c`).

### 2. The `interface/` binding generator (clang-based)

`interface/extract_interface.cc` runs clang over the public headers and emits C++ and Python bindings.
The annotation macros (`__isl_export`, `__isl_constructor`, `__isl_overload`, `__isl_subclass`, plus
the `__isl_give/take/keep/null` above) are empty in normal C builds, but `extract_interface.cc`
redefines them as `__attribute__((annotate("isl_...")))` so clang's AST carries the ownership/export
metadata the generators read. `generator.cc` builds per-type class descriptors; `plain_cpp.cc`,
`template_cpp.cc`, `python.cc` emit the flavors.

Generated, **committed** outputs (regenerate only with `--with-clang=system`):
- `include/isl/cpp.h` (plain, throws), `include/isl/cpp-checked.h` (returns `isl_bool`/`isl_stat`),
  `include/isl/cpp-checked-conversion.h`, `include/isl/typed_cpp.h` (statically typed templates).
- `interface/isl.py.core` (ctypes Python; assembled with `python/isl.py.top` into `interface/isl.py`).

Practical rule: to expose a new C function in the bindings, annotate it (`__isl_export`, ownership
macros, etc.) in the public header — do not hand-edit the generated headers.

## Coding style (from `doc/CodingStyle`; enforced on new code)

Match surrounding code. Specifically: 80-column lines; **tabs** for indent (tab = 8); single spaces
around binary operators and after `,`/`;`/casts/control keywords; no space after unary ops or between
function name and `(`; opening brace on its **own line for functions**, same line for other blocks;
`else` on the closing-brace line; braces on both branches if either has them; no parens around `return`
operand. **C-style `/* */` comments only.** **No comments inside function bodies** — if a block needs
explaining, extract it into a named function. **No `#if` inside function bodies.** Declare variables at
the top of a block. Use `space`/specific names, not the legacy `dim` (an `isl_space` was once `isl_dim`).

## Contributing (from `doc/SubmittingPatches`)

Commits are logical units; first line is a short description **with no trailing period**; body wrapped
at ~76 cols explaining motivation vs. previous behavior. Run `git diff --check` for whitespace. Every
bug fix needs a test, and `make check` must pass. Contributions require a `Signed-off-by:` line
(`git commit -s`). Upstream review is by patch to `isl-development@googlegroups.com`, not GitHub PRs.
