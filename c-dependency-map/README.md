# Original isl C dependency map

This directory maps the original C implementation without using or modifying the
Rust port. It provides three extracted physical graphs and one explicitly
curated capability graph:

1. **Lexical/active include graph** — headers, C include fragments, and
   preprocessor templates.
2. **Translation-unit link graph** — configured object A has an unresolved
   symbol defined by object B.
3. **Function/symbol reference graph** — a function in A directly calls or
   references a symbol in B.
4. **Capability dependency graph** — source ownership, deliberate cycle cuts,
   and dependency-first layers.

Every edge is oriented **consumer → dependency**. An arrow points at the
prerequisite. These artifacts describe dependency structure, not implementation
status or the active milestone; those live only in
[`../rust-v3/README.md`](../rust-v3/README.md).

## Artifacts

| File | Purpose |
|---|---|
| `graph.json` | Canonical aggregate: provenance, counts, include/TU/component graphs, SCCs, dependency layers, and limitations. |
| `translation-unit-edges.tsv` | All 836 configured object-to-object edges, including the 6,809 referenced symbols that justify them. |
| `symbol-nodes.tsv` | Function/data symbol ownership, linkage, SCC, dependency-first layer, and cyclic status. |
| `symbol-edges.tsv` | 32,168 direct call/address/data-reference edges with relocation counts. |
| `include-edges.tsv` | Aggregated lexical includes, source lines, configured-GMP activity, and active translation units. |
| `include-occurrences.tsv` | Every one of the 1,736 literal include sites before aggregation. |
| `translation-units.dot` | Full configured translation-unit graph. |
| `observed-components.dot` | Extracted 17-component graph; red edges cross forward into a later declared layer, while orange edges stay within one layer. |
| `capability-layers.dot` | Curated capability DAG and dependency-layer ranks. |
| `components.json` | Human-reviewed source ownership, logical dependencies, layer contracts, and cycle-cut policies. |
| `analyze.py` | Reproducible extractor and consistency checks. |

Regenerate from the current C sources and a default optimized GMP build. From
the repository root:

```sh
test -x configure || ./autogen.sh
build=.rust-port-completion/reference-build
mkdir -p "$build/install"
(cd "$build" && ../../configure --with-int=gmp --prefix="$PWD/install")
make -C "$build" gitversion.h
make -C "$build" -j libisl.la
python3 c-dependency-map/analyze.py
```

If GMP is outside the compiler's default search paths, pass its include and
library directories through `CPPFLAGS` and `LDFLAGS` on the `configure`
invocation. The build directory is ignored; only the analyzer outputs are
checked in.

The extractor fails rather than emitting a misleading graph if any of these invariants break:

- a configured object is absent;
- two objects define the same global symbol;
- logical ownership does not cover every possible `libisl` translation unit exactly once;
- a logical dependency points to the same or a later declared layer;
- the active preprocessor trace contains an edge absent from the lexical graph;
- a translation-unit symbol edge is absent from the relocation-level graph; or
- a source file differs from the source snapshot used to build the reference objects.

## Scope and provenance

The `Makefile.am` library manifest contains **89 possible C translation units** across all integer
backend configurations. The configured reference is the default optimized GMP build and contains
**81 translation units**. The eight mutually exclusive/inactive units are:

- `imath_wrap/gmp_compat.c`
- `imath_wrap/imath.c`
- `imath_wrap/imrat.c`
- `isl_imath.c`
- `isl_int_sioimath.c`
- `isl_val_imath.c`
- `isl_val_sioimath.c`
- `mp_get_memory_functions.c`

The all-variant include walk reaches **363 local implementation files**:

| Kind | Count |
|---|---:|
| Manifest translation units | 89 |
| C include fragments | 30 |
| C/header templates | 111 |
| Source headers | 130 |
| Generated configured headers | 3 |

This distinction matters: the implementation is not just the 89 manifest `.c` files. Template and
fragment inclusion composes another 141 C implementation units into those translation units.
`print.c → print_templ.c` alone has 28 instantiations; `isl_input.c →
 isl_read_from_str_templ.c` has 19.

The lexical graph has **1,538 direct edges / 1,736 include sites**. The configured preprocessor trace
selects **1,205 project-local edges** plus **54 direct system-header edges**. The lexical graph covers
all backends and conditional branches; `active_default_gmp` identifies the selected GMP subgraph.

The object files were built from the current root sources in
`.rust-port-completion/reference-build`. The extractor compared all **360
reachable non-generated source files** byte-for-byte: no mismatches. The
analyzed source fingerprint is recorded in `graph.json`.

## Extracted physical graph

### Translation-unit level

The configured build defines **4,979 global symbols**. Resolving every internal undefined symbol to
its unique defining object yields:

- **81 nodes**
- **836 object edges**
- **6,809 distinct edge-symbol references**
- **19 SCCs**, of which **4 are cyclic**
- **66 translation units in cyclic SCCs**
- **6 dependency-first condensation layers**

The cyclic SCC sizes are 56, 5, 3, and 2. The 56-unit SCC contains most representations,
polyhedral algorithms, affine/polynomial types, schedule model, and I/O. Therefore, a whole-file
translation is not meaningfully topologically sortable.

The dependency-first SCC layers are:

| Layer | SCCs/nodes |
|---:|---|
| 0 | `isl_ffs`, `isl_gmp`, `isl_sort`, `isl_version` |
| 1 | `{isl_arg, isl_blk, isl_ctx, isl_hash, isl_options}`, `isl_seq` |
| 2 | `isl_tarjan` |
| 3 | the 56-unit core SCC |
| 4 | `{isl_ast_graft, isl_set_to_ast_graft_list}`, `isl_box`, `isl_deprecated`, `isl_flow`, `isl_id_to_pw_aff`, `isl_map_to_basic_set`, `isl_schedule_constraints`, `isl_transitive_closure`, `isl_val_gmp` |
| 5 | `{isl_scheduler, isl_scheduler_clustering, isl_scheduler_scc}`, `isl_ast_codegen` |

Direct dependency hubs by number of consuming translation units:

| Provider | Direct consumers |
|---|---:|
| `isl_ctx` | 72 |
| `isl_map` | 55 |
| `isl_space` | 44 |
| `isl_val` | 34 |
| `isl_seq` | 33 |
| `isl_aff` | 33 |
| `isl_vec` | 31 |
| `isl_map_simplify` | 28 |
| `isl_printer` | 28 |
| `isl_id` | 27 |

These are risk multipliers: changing their contracts affects broad portions of the port.

### Function/symbol level

Mach-O text relocations assigned to `nm` function boundaries produce a much more useful fine-grained
graph:

- **6,469 function/data nodes**
- **32,168 direct call/reference edges**
- **6,278 SCCs**
- **54 cyclic SCCs containing 245 nodes**
- largest cyclic SCC: **22 nodes**
- **65 dependency-first condensation layers**

This is the graph to use for detailed topological work. Only a small fraction of symbols require an
atomic cyclic implementation. The largest cycles also identify coherent implementation kernels:

| Size | Kernel |
|---:|---|
| 22 | recursive AST/code-generation traversal |
| 19 | div computation, map equality/subset, and tableau partial lexicographic optimization |
| 17 | generic input plus union/set/schedule-tree parsing |
| 10 | Bernstein and quasi-polynomial bounds |
| 9 | scheduler component decomposition and band construction |

Static symbols are qualified as `translation_unit::symbol`; global symbols retain their linker name.
`symbol-nodes.tsv` supplies each SCC and topological layer, so no name heuristics are required.

Limits of this graph are explicit:

- it describes the optimized configured GMP objects, not inactive imath objects;
- it resolves direct calls and address/data references, but not runtime targets of indirect function
  pointers; and
- same-translation-unit calls removed by optimization are absent.

The translation-unit graph remains the conservative cross-object backstop, and the include graph
captures inline/template dependencies.

## Observed logical coupling

`components.json` assigns every possible translation unit one primary logical owner. Collapsing the
configured symbol edges over those 17 owners produces **118 observed component edges** and a
**13-component SCC**. The C organization mixes storage, algorithms, cross-type conveniences, and
I/O methods too heavily for those observed components to form a DAG without deliberate cuts.

Against the declared dependency layers:

| Observed edge class | Component edges | Referenced symbols |
|---|---:|---:|
| Earlier prerequisite | 93 | 3,448 |
| Same-layer solver cycle | 2 | 56 |
| Deferred back-edge | 23 | 531 |

Largest deferred back-edges:

| Consumer → later dependency | Symbols | Interpretation |
|---|---:|---|
| `local-affine → polyhedron-core` | 147 | affine/set conversions and domain operations embedded in affine drivers |
| `local-affine → containers` | 46 | piecewise/union conveniences generated in affine drivers |
| `ast-codegen → io` | 45 | AST read/print helpers embedded with the AST model |
| `schedule-model → io` | 42 | schedule read/print helpers embedded with schedule types |
| `analyses → io` | 34 | dump/print adapters used by analysis code |
| `polyhedron-core → polyhedron-algorithms` | 23 | high-level map methods implemented beside representation code |
| `polyhedron-core → io` | 22 | parse/print conveniences beside core types |
| `polyhedron-core → containers` | 20 | list/union-returning core convenience methods |
| `local-affine → polyhedron-algorithms` | 18 | gist/optimization and other algorithm-backed affine methods |
| `polyhedron-algorithms → containers` | 18 | union/list convenience surfaces around algorithms |

The two same-layer edges are the real tableau/normalization cycle:

- `polyhedron-algorithms → tableau-optimization`: 38 symbols
- `tableau-optimization → polyhedron-algorithms`: 18 symbols

Within that layer, use the function SCCs rather than imposing a false component
order.

## Curated capability dependency DAG

This is a capability order, not a prescription to translate C files wholesale.
Methods physically located in a lower-layer C translation unit but requiring a
higher-layer representation belong with the capability that owns their real
prerequisites.

| Layer | Components | Capability boundary |
|---:|---|---|
| 0 | `runtime`, `integer-backend` | Context/error/runtime contracts and one exact-integer backend work independently. |
| 1 | `identity-space` | IDs, tuples, dimensions, and parameter alignment; value/map conveniences wait for their owning capabilities. |
| 2 | `value` | Scalar/special values and multi-value storage. |
| 3 | `linear-algebra` | Sequences, vectors, matrices; polyhedron-returning matrix helpers belong with polyhedral capabilities. |
| 4 | `local-affine` | Local-space and affine representations and intrinsic arithmetic. |
| 5 | `polyhedron-core` | Basic/non-basic set/map storage, constraints, points, and structural operations. |
| 6 | `tableau-optimization`, `polyhedron-algorithms` | Solver/normalization kernel, landed by function SCC. |
| 7 | `containers` | Lists, typed maps, union set/map, and operations over the required completed core. |
| 8 | `polynomial`, `schedule-model` | Independent high-level polynomial/fold and schedule-tree capabilities. |
| 9 | `analyses`, `scheduler` | Independent dependence/closure/stride/box analyses and affine scheduling engines. |
| 10 | `ast-codegen` | AST representation, build/graft state, and schedule-to-AST generation. |
| 11 | `io` | Textual parsing, printing, serialization, and type adapters. |
| 12 | `compatibility` | Deprecated C adapter ownership for source coverage; excluded from the native Rust target. |

The DAG has **13 dependency-first layers** and no cycles. Layer numbers are
topological ranks, not project milestones or completion states. Components
sharing a layer may proceed independently once their own prerequisites exist,
except where an explicit function SCC makes an atomic landing unit.

Its cycle cuts are rules rather than stubs or fake dependencies:

1. **Data model before convenience methods.** Add a cross-type method only when
   both representations and its algorithm exist.
2. **I/O adapters stay separate.** `read_from_str`, printing, YAML, and dump
   functions do not make core models depend on parser/printer implementation.
3. **Solver/normalization SCCs atomically.** Dependency layer 6 is co-owned; use
   the 54 cyclic function SCCs to choose real atomic landing units.
4. **Template capabilities, not driver files.** A template instantiation is
   assigned by the capability it generates, even when its C driver also contains
   lower-layer storage code.
5. **No whole-file parity milestones.** File parity would recreate the 56-unit
   SCC and the coupling that made the first port hard to control.

`capability-layers.dot` is the curated DAG. `observed-components.dot` overlays
the real configured symbol coupling and marks every deliberate cut, so revisions
can distinguish extracted fact from architectural judgment.
