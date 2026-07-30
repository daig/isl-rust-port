#!/usr/bin/env python3
"""Extract the physical and logical dependency graphs of the original isl C library.

Edges consistently point from a consumer to its dependency.  The configured
translation-unit and symbol graphs come from compiled objects.  The include
graph contains every literal local include in every libisl backend variant and
an exact active subgraph traced through the configured preprocessor.
"""

import argparse
import bisect
import collections
import csv
import hashlib
import json
import os
import re
import shlex
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path


SCRIPT_DIR = Path(__file__).resolve().parent
DEFAULT_SOURCE_ROOT = SCRIPT_DIR.parent
DEFAULT_BUILD_DIR = DEFAULT_SOURCE_ROOT / ".rust-port-completion/reference-build"


def fail(message):
    raise RuntimeError(message)


def read_make_variables(path):
    variables = {}
    logical_lines = []
    current = ""
    for raw in path.read_text(errors="replace").splitlines():
        line = raw.rstrip()
        current = current + line.lstrip() if current else line
        if current.endswith("\\"):
            current = current[:-1] + " "
            continue
        logical_lines.append(current)
        current = ""
    if current:
        logical_lines.append(current)

    for line in logical_lines:
        if line.lstrip().startswith("#"):
            continue
        match = re.match(r"^\s*([A-Za-z_][A-Za-z0-9_]*)\s*(\+?=)\s*(.*)$", line)
        if not match:
            continue
        name, operation, value = match.groups()
        if operation == "+=":
            variables[name] = (variables.get(name, "") + " " + value).strip()
        else:
            variables[name] = value.strip()
    return variables


def expand_make(value, variables, stack=()):
    pattern = re.compile(r"\$\(([^)]+)\)")

    def replace(match):
        name = match.group(1)
        if name in stack:
            fail("recursive make variable: " + " -> ".join(stack + (name,)))
        return expand_make(variables.get(name, ""), variables, stack + (name,))

    previous = None
    while previous != value and pattern.search(value):
        previous = value
        value = pattern.sub(replace, value)
    return value


def parse_configured_objects(build_makefile):
    variables = read_make_variables(build_makefile)
    expanded = expand_make(variables.get("am_libisl_la_OBJECTS", ""), variables)
    objects = []
    for token in expanded.split():
        if token.endswith(".lo"):
            object_id = token[:-3]
            if object_id not in objects:
                objects.append(object_id)
    if not objects:
        fail("could not resolve am_libisl_la_OBJECTS from " + str(build_makefile))
    return objects, variables


def parse_manifest_sources(source_root):
    text = (source_root / "Makefile.am").read_text(errors="replace")
    start = text.find("if IMATH_FOR_MP")
    end = text.find("libisl_la_LIBADD")
    if start < 0 or end < start:
        fail("could not locate the libisl source manifest in Makefile.am")
    sources = []
    for source in re.findall(r"(?<![A-Za-z0-9_./-])([A-Za-z0-9_./-]+\.c)\b", text[start:end]):
        if source not in sources:
            sources.append(source)
    return sources


def find_object(build_dir, object_id):
    object_path = Path(object_id)
    candidates = [
        build_dir / ".libs" / (object_id + ".o"),
        build_dir / (object_id + ".o"),
        build_dir / object_path.parent / ".libs" / (object_path.name + ".o"),
    ]
    for candidate in candidates:
        if candidate.is_file():
            return candidate
    fail("missing object for {} (tried {})".format(object_id, ", ".join(map(str, candidates))))


def normalize_object_symbol(symbol):
    if sys.platform == "darwin" and symbol.startswith("_"):
        return symbol[1:]
    return symbol


def run_command(command, cwd=None):
    result = subprocess.run(command, cwd=cwd, text=True, capture_output=True)
    if result.returncode:
        fail("command failed ({}):\n{}".format(" ".join(map(str, command)), result.stderr[-4000:]))
    return result


def parse_global_symbols(object_path, nm):
    result = run_command([nm, "-g", str(object_path)])
    definitions = {}
    undefined = set()
    for line in result.stdout.splitlines():
        parts = line.split()
        if len(parts) == 2 and parts[0].upper() == "U":
            undefined.add(normalize_object_symbol(parts[1]))
        elif len(parts) >= 3 and len(parts[-2]) == 1:
            symbol_type = parts[-2]
            symbol = normalize_object_symbol(parts[-1])
            if symbol_type.upper() == "U":
                undefined.add(symbol)
            else:
                definitions[symbol] = symbol_type
    return definitions, undefined


def tarjan_scc(nodes, edges):
    sys.setrecursionlimit(max(20000, len(nodes) * 2 + 100))
    index = 0
    stack = []
    on_stack = set()
    indices = {}
    lowlinks = {}
    components = []

    def visit(node):
        nonlocal index
        indices[node] = index
        lowlinks[node] = index
        index += 1
        stack.append(node)
        on_stack.add(node)
        for dependency in sorted(edges.get(node, ())):
            if dependency not in indices:
                visit(dependency)
                lowlinks[node] = min(lowlinks[node], lowlinks[dependency])
            elif dependency in on_stack:
                lowlinks[node] = min(lowlinks[node], indices[dependency])
        if lowlinks[node] == indices[node]:
            component = []
            while True:
                member = stack.pop()
                on_stack.remove(member)
                component.append(member)
                if member == node:
                    break
            components.append(sorted(component))

    for node in sorted(nodes):
        if node not in indices:
            visit(node)
    return sorted(components, key=lambda members: (members[0], len(members), members))


def analyze_graph(nodes, edges):
    components = tarjan_scc(set(nodes), edges)
    component_of = {node: index for index, members in enumerate(components) for node in members}
    dependencies = {index: set() for index in range(len(components))}
    for consumer, consumer_dependencies in edges.items():
        for dependency in consumer_dependencies:
            left = component_of[consumer]
            right = component_of[dependency]
            if left != right:
                dependencies[left].add(right)

    remaining = set(dependencies)
    completed = set()
    layers = []
    while remaining:
        layer = sorted(index for index in remaining if dependencies[index] <= completed)
        if not layer:
            fail("SCC condensation graph unexpectedly contains a cycle")
        layers.append(layer)
        completed.update(layer)
        remaining.difference_update(layer)
    layer_of = {index: layer for layer, members in enumerate(layers) for index in members}

    records = []
    node_records = {}
    for index, members in enumerate(components):
        identifier = "scc-{:04d}".format(index)
        cyclic = len(members) > 1 or any(member in edges.get(member, set()) for member in members)
        record = {
            "id": identifier,
            "members": members,
            "cyclic": cyclic,
            "layer": layer_of[index],
            "dependencies": ["scc-{:04d}".format(i) for i in sorted(dependencies[index])],
        }
        records.append(record)
        for member in members:
            node_records[member] = {
                "scc": identifier,
                "layer": layer_of[index],
                "cyclic": cyclic,
            }
    return records, node_records, len(layers)


def load_component_model(path, manifest_sources, configured_objects):
    model = json.loads(path.read_text())
    components = model.get("components", [])
    component_ids = [component["id"] for component in components]
    if len(component_ids) != len(set(component_ids)):
        fail("duplicate component id in components.json")
    known = set(component_ids)
    owner = {}
    for component in components:
        for source in component["translation_units"]:
            object_id = source[:-2] if source.endswith(".c") else source
            if object_id in owner:
                fail("{} belongs to both {} and {}".format(source, owner[object_id], component["id"]))
            owner[object_id] = component["id"]
        for dependency in component["logical_dependencies"]:
            if dependency not in known:
                fail("{} has unknown logical dependency {}".format(component["id"], dependency))

    manifest_objects = {source[:-2] for source in manifest_sources}
    if set(owner) != manifest_objects:
        fail("component coverage mismatch; missing={}, extra={}".format(
            sorted(manifest_objects - set(owner)), sorted(set(owner) - manifest_objects)))
    if not set(configured_objects) <= set(owner):
        fail("configured objects missing component ownership")

    layer_by_component = {
        component["id"]: component["dependency_layer"] for component in components
    }
    logical_edges = {
        component["id"]: set(component["logical_dependencies"])
        for component in components
    }
    logical_sccs = tarjan_scc(known, logical_edges)
    if any(len(component) != 1 for component in logical_sccs):
        fail("logical component graph is not acyclic: " + repr(logical_sccs))
    for consumer, dependencies in logical_edges.items():
        for dependency in dependencies:
            if layer_by_component[dependency] >= layer_by_component[consumer]:
                fail("logical dependency {} -> {} does not point to an earlier dependency layer".format(
                    consumer, dependency))
    return model, owner, logical_edges, layer_by_component


def node_name(path, source_root, build_dir):
    path = Path(path).resolve()
    try:
        return "@build/" + path.relative_to(build_dir).as_posix()
    except ValueError:
        pass
    try:
        return path.relative_to(source_root).as_posix()
    except ValueError:
        return str(path)


def resolve_local_include(includer, target, source_root, build_dir, quoted):
    candidates = []
    if quoted:
        candidates.append(includer.parent / target)
    candidates.extend([
        source_root / target,
        source_root / "include" / target,
        source_root / "imath_wrap" / target,
        build_dir / target,
        build_dir / "include" / target,
    ])
    for candidate in candidates:
        if candidate.is_file():
            return candidate.resolve()
    return None


def extract_lexical_includes(source_root, build_dir, manifest_sources):
    starts = [source_root / source for source in manifest_sources]
    missing = [str(path) for path in starts if not path.is_file()]
    if missing:
        fail("manifest sources are missing: " + ", ".join(missing))

    queue = collections.deque(path.resolve() for path in starts)
    seen = set()
    occurrences = []
    include_pattern = re.compile(r'^\s*#\s*include\s*([<"])([^>"]+)[>"]')
    while queue:
        path = queue.popleft()
        if path in seen:
            continue
        seen.add(path)
        for line_number, line in enumerate(path.read_text(errors="replace").splitlines(), 1):
            match = include_pattern.match(line)
            if not match:
                continue
            delimiter, target = match.groups()
            resolved = resolve_local_include(
                path, target, source_root, build_dir, delimiter == "\"")
            record = {
                "from": node_name(path, source_root, build_dir),
                "target": target,
                "line": line_number,
                "delimiter": "angle" if delimiter == "<" else "quote",
            }
            if resolved:
                record["to"] = node_name(resolved, source_root, build_dir)
                record["resolution"] = "local"
                if resolved not in seen:
                    queue.append(resolved)
            else:
                record["to"] = "@external/" + target
                record["resolution"] = "submodule" if target.startswith("../imath/") else "system"
            occurrences.append(record)
    return seen, occurrences


def normalize_trace_path(raw, source_root, build_dir):
    if raw.endswith(" (framework directory)"):
        raw = raw[:-22]
    path = Path(raw)
    if not path.is_absolute():
        path = build_dir / path
    path = path.resolve()
    try:
        return "@build/" + path.relative_to(build_dir).as_posix()
    except ValueError:
        pass
    try:
        return path.relative_to(source_root).as_posix()
    except ValueError:
        return "@system/" + path.name


def trace_translation_unit_includes(object_id, source_root, build_dir, make_variables):
    cc = shlex.split(make_variables.get("CC", "cc"))
    flags = shlex.split(expand_make(make_variables.get("DEFS", ""), make_variables))
    flags.extend([
        "-I.",
        "-I" + str(source_root),
        "-I" + str(source_root / "include"),
        "-I" + str(source_root / "imath_wrap"),
        "-I" + str(build_dir / "include"),
    ])
    for variable in ("MP_CPPFLAGS", "CPPFLAGS"):
        flags.extend(shlex.split(expand_make(make_variables.get(variable, ""), make_variables)))
    source = source_root / (object_id + ".c")
    command = cc + flags + ["-H", "-E", str(source), "-o", os.devnull]
    result = run_command(command, cwd=build_dir)
    stack = {0: object_id + ".c"}
    edges = []
    for line in result.stderr.splitlines():
        match = re.match(r"^(\.+)\s+(.*)$", line)
        if not match:
            continue
        depth = len(match.group(1))
        child = normalize_trace_path(match.group(2).strip(), source_root, build_dir)
        parent = stack.get(depth - 1)
        if parent is not None and not (parent.startswith("@system/") and child.startswith("@system/")):
            edges.append((parent, child))
        stack[depth] = child
        for old_depth in [item for item in stack if item > depth]:
            del stack[old_depth]
    return edges


def extract_active_includes(objects, source_root, build_dir, make_variables, jobs):
    results = {}
    with ThreadPoolExecutor(max_workers=jobs) as executor:
        futures = {
            executor.submit(trace_translation_unit_includes, object_id, source_root, build_dir, make_variables): object_id
            for object_id in objects
        }
        for future in as_completed(futures):
            results[futures[future]] = future.result()

    aggregate = {}
    for object_id, edges in results.items():
        for edge in edges:
            record = aggregate.setdefault(edge, {"occurrences": 0, "translation_units": set()})
            record["occurrences"] += 1
            record["translation_units"].add(object_id)
    return aggregate


def parse_object_references(object_id, object_path, nm, otool, global_definitions):
    nm_result = run_command([nm, "-n", str(object_path)])
    functions_at = collections.defaultdict(list)
    local_functions = {}
    node_info = {}
    for line in nm_result.stdout.splitlines():
        parts = line.split()
        if len(parts) < 3 or parts[-2] not in ("T", "t"):
            continue
        try:
            address = int(parts[0], 16)
        except ValueError:
            continue
        raw_name = normalize_object_symbol(parts[-1])
        if raw_name.startswith("ltmp"):
            continue
        if parts[-2] == "T":
            identifier = raw_name
            linkage = "global"
        else:
            identifier = object_id + "::" + raw_name
            linkage = "static"
            local_functions[raw_name] = identifier
        functions_at[address].append((linkage == "global", identifier))
        node_info[identifier] = {"kind": "function", "object": object_id, "linkage": linkage}

    starts = sorted(functions_at)
    primary_functions = []
    for address in starts:
        choices = sorted(functions_at[address], key=lambda item: (not item[0], item[1]))
        primary_functions.append(choices[0][1])

    otool_result = run_command([otool, "-rv", str(object_path)])
    references = []
    in_text = False
    for line in otool_result.stdout.splitlines():
        if line.startswith("Relocation information "):
            in_text = line.startswith("Relocation information (__TEXT,__text)")
            continue
        if not in_text:
            continue
        parts = line.split()
        if len(parts) < 7 or not re.fullmatch(r"[0-9A-Fa-f]+", parts[0]):
            continue
        address = int(parts[0], 16)
        relocation_type = parts[4]
        raw_target = parts[6]
        if raw_target.startswith(("(", "l_.str", "ltmp")):
            continue
        target = normalize_object_symbol(raw_target.split("+")[0])
        position = bisect.bisect_right(starts, address) - 1
        if position < 0:
            continue
        consumer = primary_functions[position]
        if target in local_functions:
            dependency = local_functions[target]
        elif target in global_definitions:
            dependency = target
        else:
            continue
        kind = "call" if relocation_type in ("BR26", "BRANCH", "PLT32") else "reference"
        references.append((consumer, dependency, kind))
    return node_info, references


def extract_symbol_reference_graph(objects, object_paths, nm, otool, global_types, provider, jobs):
    node_info = {}
    raw_references = {}
    with ThreadPoolExecutor(max_workers=jobs) as executor:
        futures = {
            executor.submit(
                parse_object_references,
                object_id,
                object_paths[object_id],
                nm,
                otool,
                global_types,
            ): object_id
            for object_id in objects
        }
        for future in as_completed(futures):
            object_id = futures[future]
            info, references = future.result()
            node_info.update(info)
            raw_references[object_id] = references

    edges = {}
    for object_id, references in raw_references.items():
        for consumer, dependency, kind in references:
            record = edges.setdefault((consumer, dependency), {"kinds": set(), "relocations": 0})
            record["kinds"].add(kind)
            record["relocations"] += 1
            if dependency not in node_info:
                symbol_type = global_types[dependency]
                node_info[dependency] = {
                    "kind": "function" if symbol_type.upper() == "T" else "data",
                    "object": provider[dependency],
                    "linkage": "global",
                }
    adjacency = collections.defaultdict(set)
    for consumer, dependency in edges:
        adjacency[consumer].add(dependency)
    return node_info, edges, adjacency


def write_tsv(path, header, rows):
    with path.open("w", newline="") as output:
        writer = csv.writer(output, delimiter="\t", lineterminator="\n")
        writer.writerow(header)
        writer.writerows(rows)


def dot_quote(value):
    return json.dumps(str(value))


def write_translation_unit_dot(path, objects, source_edges, source_sccs, source_node_analysis, owner):
    cyclic_members = {
        member
        for component in source_sccs
        if component["cyclic"]
        for member in component["members"]
    }
    lines = [
        "digraph translation_units {",
        "  // Edges point from consumer to dependency.",
        "  graph [rankdir=RL, label=\"Configured libisl translation-unit dependencies\", labelloc=t];",
        "  node [shape=box, fontsize=9];",
        "  edge [fontsize=7, color=gray45];",
    ]
    for object_id in sorted(objects):
        attributes = ["label=" + dot_quote(object_id + "\\n" + owner[object_id])]
        if object_id in cyclic_members:
            attributes.extend(["style=filled", "fillcolor=mistyrose"])
        lines.append("  {} [{}];".format(dot_quote(object_id), ", ".join(attributes)))
    for (consumer, dependency), symbols in sorted(source_edges.items()):
        lines.append("  {} -> {} [label={}];".format(
            dot_quote(consumer), dot_quote(dependency), dot_quote(len(symbols))))
    lines.append("}")
    path.write_text("\n".join(lines) + "\n")


def write_observed_component_dot(path, components, observed_edges, layer_by_component):
    lines = [
        "digraph observed_components {",
        "  // Edges point from consumer to dependency. Red edges cross forward into a later declared layer.",
        "  graph [rankdir=RL, label=\"Observed component dependencies (configured GMP build)\", labelloc=t];",
        "  node [shape=box, style=filled, fillcolor=lightgoldenrod1];",
    ]
    for component in sorted(components):
        label = "{}\\nlayer {}".format(component, layer_by_component[component])
        lines.append("  {} [label={}];".format(dot_quote(component), dot_quote(label)))
    for (consumer, dependency), record in sorted(observed_edges.items()):
        relation = record["layer_relation"]
        color = {"prerequisite": "gray45", "co-layer": "darkorange3", "deferred-back-edge": "red3"}[relation]
        label = "{} symbols / {} TU edges".format(len(record["symbols"]), len(record["translation_unit_edges"]))
        lines.append("  {} -> {} [color={}, label={}];".format(
            dot_quote(consumer), dot_quote(dependency), color, dot_quote(label)))
    lines.append("}")
    path.write_text("\n".join(lines) + "\n")


def write_capability_layer_dot(path, model):
    components = {component["id"]: component for component in model["components"]}
    lines = [
        "digraph capability_layers {",
        "  // Logical edges point from consumer to prerequisite.",
        "  graph [rankdir=RL, label=\"Curated capability dependency DAG\", labelloc=t, nodesep=0.3, ranksep=0.8];",
        "  node [shape=box, style=filled, fillcolor=lightcyan];",
    ]
    for component_id, component in sorted(components.items()):
        label = "{}\\nlayer {}".format(component_id, component["dependency_layer"])
        lines.append("  {} [label={}];".format(dot_quote(component_id), dot_quote(label)))
    for component_id, component in sorted(components.items()):
        for dependency in sorted(component["logical_dependencies"]):
            lines.append("  {} -> {};".format(dot_quote(component_id), dot_quote(dependency)))
    for layer in model["dependency_layers"]:
        members = sorted(
            component_id for component_id, component in components.items()
            if component["dependency_layer"] == layer["id"]
        )
        if members:
            lines.append("  { rank=same; " + "; ".join(dot_quote(member) for member in members) + "; }")
    lines.append("}")
    path.write_text("\n".join(lines) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-root", type=Path, default=DEFAULT_SOURCE_ROOT)
    parser.add_argument("--build-dir", type=Path, default=DEFAULT_BUILD_DIR)
    parser.add_argument("--components", type=Path, default=SCRIPT_DIR / "components.json")
    parser.add_argument("--output-dir", type=Path, default=SCRIPT_DIR)
    parser.add_argument("--nm", default="nm")
    parser.add_argument("--otool", default="otool")
    parser.add_argument("--jobs", type=int, default=min(12, os.cpu_count() or 1))
    parser.add_argument("--skip-function-graph", action="store_true")
    parser.add_argument("--skip-active-includes", action="store_true")
    args = parser.parse_args()

    source_root = args.source_root.resolve()
    build_dir = args.build_dir.resolve()
    output_dir = args.output_dir.resolve()
    output_dir.mkdir(parents=True, exist_ok=True)
    build_makefile = build_dir / "Makefile"
    if not build_makefile.is_file():
        fail("configured build Makefile not found: " + str(build_makefile))

    objects, make_variables = parse_configured_objects(build_makefile)
    manifest_sources = parse_manifest_sources(source_root)
    model, owner, logical_edges, layer_by_component = load_component_model(
        args.components.resolve(), manifest_sources, objects)
    object_paths = {object_id: find_object(build_dir, object_id) for object_id in objects}

    global_results = {}
    with ThreadPoolExecutor(max_workers=args.jobs) as executor:
        futures = {
            executor.submit(parse_global_symbols, path, args.nm): object_id
            for object_id, path in object_paths.items()
        }
        for future in as_completed(futures):
            global_results[futures[future]] = future.result()

    provider_sets = collections.defaultdict(set)
    global_types = {}
    for object_id, (definitions, unused) in global_results.items():
        for symbol, symbol_type in definitions.items():
            provider_sets[symbol].add(object_id)
            global_types[symbol] = symbol_type
    duplicates = {symbol: sorted(items) for symbol, items in provider_sets.items() if len(items) > 1}
    if duplicates:
        fail("multiple providers for global symbols: " + repr(duplicates))
    provider = {symbol: next(iter(items)) for symbol, items in provider_sets.items()}

    source_edge_symbols = collections.defaultdict(set)
    external_by_object = collections.defaultdict(set)
    for consumer, (unused, undefined) in global_results.items():
        for symbol in undefined:
            dependency = provider.get(symbol)
            if dependency is not None and dependency != consumer:
                source_edge_symbols[(consumer, dependency)].add(symbol)
            elif dependency is None:
                external_by_object[consumer].add(symbol)
    source_adjacency = collections.defaultdict(set)
    for consumer, dependency in source_edge_symbols:
        source_adjacency[consumer].add(dependency)
    source_sccs, source_node_analysis, source_layer_count = analyze_graph(objects, source_adjacency)

    seen_include_files, include_occurrences = extract_lexical_includes(
        source_root, build_dir, manifest_sources)
    lexical_include_edges = {}
    for occurrence in include_occurrences:
        key = (occurrence["from"], occurrence["to"])
        record = lexical_include_edges.setdefault(key, {
            "resolution": occurrence["resolution"],
            "occurrences": 0,
            "lines": collections.defaultdict(list),
        })
        record["occurrences"] += 1
        record["lines"][occurrence["from"]].append(occurrence["line"])

    active_include_edges = {}
    if not args.skip_active_includes:
        active_include_edges = extract_active_includes(
            objects, source_root, build_dir, make_variables, args.jobs)
        normalized_active_edges = {}
        for (consumer, dependency), active in active_include_edges.items():
            edge = (consumer, dependency)
            if dependency.startswith("@system/"):
                basename = dependency[len("@system/"):]
                candidates = [
                    lexical_edge
                    for lexical_edge, lexical in lexical_include_edges.items()
                    if lexical_edge[0] == consumer
                    and lexical["resolution"] == "system"
                    and Path(lexical_edge[1][len("@external/"):]).name == basename
                ]
                if len(candidates) == 1:
                    edge = candidates[0]
            record = normalized_active_edges.setdefault(
                edge, {"occurrences": 0, "translation_units": set()})
            record["occurrences"] += active["occurrences"]
            record["translation_units"].update(active["translation_units"])
        active_include_edges = normalized_active_edges
        unmatched_active_pairs = set(active_include_edges) - set(lexical_include_edges)
        if unmatched_active_pairs:
            fail("active include trace contains non-lexical edges: " +
                 repr(sorted(unmatched_active_pairs)[:20]))

    configured_source_root = Path(make_variables.get("abs_srcdir", source_root)).resolve()
    compared = 0
    source_mismatches = []
    fingerprint = hashlib.sha256()
    include_file_names = sorted(
        node_name(path, source_root, build_dir)
        for path in seen_include_files
        if not node_name(path, source_root, build_dir).startswith("@build/")
    )
    for name in include_file_names:
        source_path = source_root / name
        fingerprint.update(name.encode("utf-8") + b"\0")
        fingerprint.update(source_path.read_bytes())
        configured_path = configured_source_root / name
        if configured_path.is_file():
            compared += 1
            if hashlib.sha256(source_path.read_bytes()).digest() != hashlib.sha256(configured_path.read_bytes()).digest():
                source_mismatches.append(name)
    if source_mismatches:
        fail("configured objects were built from different source files: " + ", ".join(source_mismatches))

    component_observed_edges = {}
    for (consumer, dependency), symbols in source_edge_symbols.items():
        consumer_component = owner[consumer]
        dependency_component = owner[dependency]
        if consumer_component == dependency_component:
            continue
        key = (consumer_component, dependency_component)
        record = component_observed_edges.setdefault(key, {
            "symbols": set(),
            "translation_unit_edges": set(),
        })
        record["symbols"].update(symbols)
        record["translation_unit_edges"].add((consumer, dependency))
    component_adjacency = collections.defaultdict(set)
    for (consumer, dependency), record in component_observed_edges.items():
        component_adjacency[consumer].add(dependency)
        consumer_layer = layer_by_component[consumer]
        dependency_layer = layer_by_component[dependency]
        record["layer_relation"] = (
            "prerequisite" if dependency_layer < consumer_layer
            else "co-layer" if dependency_layer == consumer_layer
            else "deferred-back-edge"
        )
    component_ids = [component["id"] for component in model["components"]]
    component_sccs, component_node_analysis, component_layer_count = analyze_graph(
        component_ids, component_adjacency)
    logical_sccs, logical_node_analysis, logical_layer_count = analyze_graph(
        component_ids, logical_edges)
    if any(component["cyclic"] for component in logical_sccs):
        fail("logical graph unexpectedly contains a cycle")

    symbol_node_info = {}
    symbol_edges = {}
    symbol_sccs = []
    symbol_node_analysis = {}
    symbol_layer_count = 0
    represented_source_edges = set()
    if not args.skip_function_graph:
        symbol_node_info, symbol_edges, symbol_adjacency = extract_symbol_reference_graph(
            objects, object_paths, args.nm, args.otool, global_types, provider, args.jobs)
        symbol_sccs, symbol_node_analysis, symbol_layer_count = analyze_graph(
            symbol_node_info, symbol_adjacency)
        for consumer, dependency in symbol_edges:
            consumer_object = symbol_node_info[consumer]["object"]
            dependency_object = symbol_node_info[dependency]["object"]
            if consumer_object != dependency_object:
                represented_source_edges.add((consumer_object, dependency_object))
        missing_source_edges = set(source_edge_symbols) - represented_source_edges
        if missing_source_edges:
            fail("symbol reference graph misses translation-unit edges: " +
                 repr(sorted(missing_source_edges)[:20]))

    translation_rows = []
    for (consumer, dependency), symbols in sorted(source_edge_symbols.items()):
        translation_rows.append([
            consumer,
            dependency,
            len(symbols),
            ";".join(sorted(symbols)),
            owner[consumer],
            owner[dependency],
            source_node_analysis[consumer]["scc"],
            source_node_analysis[dependency]["scc"],
        ])
    write_tsv(
        output_dir / "translation-unit-edges.tsv",
        ["consumer", "dependency", "symbol_count", "symbols", "consumer_component", "dependency_component", "consumer_scc", "dependency_scc"],
        translation_rows,
    )

    include_rows = []
    for (consumer, dependency), record in sorted(lexical_include_edges.items()):
        active = active_include_edges.get((consumer, dependency), {})
        lines = ";".join(
            "{}:{}".format(name, ",".join(map(str, sorted(numbers))))
            for name, numbers in sorted(record["lines"].items())
        )
        include_rows.append([
            consumer,
            dependency,
            record["resolution"],
            record["occurrences"],
            lines,
            "yes" if active else "no",
            active.get("occurrences", 0),
            ";".join(sorted(active.get("translation_units", set()))),
        ])
    write_tsv(
        output_dir / "include-edges.tsv",
        ["includer", "includee", "resolution", "lexical_occurrences", "source_lines", "active_default_gmp", "preprocessor_occurrences", "active_translation_units"],
        include_rows,
    )

    occurrence_rows = []
    for occurrence in sorted(include_occurrences, key=lambda item: (item["from"], item["line"], item["to"])):
        occurrence_rows.append([
            occurrence["from"],
            occurrence["line"],
            occurrence["target"],
            occurrence["to"],
            occurrence["delimiter"],
            occurrence["resolution"],
            "yes" if (occurrence["from"], occurrence["to"]) in active_include_edges else "no",
        ])
    write_tsv(
        output_dir / "include-occurrences.tsv",
        ["includer", "line", "spelling", "includee", "delimiter", "resolution", "edge_active_default_gmp"],
        occurrence_rows,
    )

    if symbol_node_info:
        symbol_node_rows = []
        for identifier, info in sorted(symbol_node_info.items()):
            analysis = symbol_node_analysis[identifier]
            symbol_node_rows.append([
                identifier,
                info["kind"],
                info["object"],
                info["linkage"],
                analysis["scc"],
                analysis["layer"],
                "yes" if analysis["cyclic"] else "no",
            ])
        write_tsv(
            output_dir / "symbol-nodes.tsv",
            ["symbol", "kind", "translation_unit", "linkage", "scc", "topological_layer", "cyclic_scc"],
            symbol_node_rows,
        )
        symbol_edge_rows = []
        for (consumer, dependency), record in sorted(symbol_edges.items()):
            symbol_edge_rows.append([
                consumer,
                dependency,
                ";".join(sorted(record["kinds"])),
                record["relocations"],
                symbol_node_info[consumer]["object"],
                symbol_node_info[dependency]["object"],
                symbol_node_analysis[consumer]["scc"],
                symbol_node_analysis[dependency]["scc"],
            ])
        write_tsv(
            output_dir / "symbol-edges.tsv",
            ["consumer", "dependency", "kinds", "relocations", "consumer_translation_unit", "dependency_translation_unit", "consumer_scc", "dependency_scc"],
            symbol_edge_rows,
        )

    source_nodes_json = []
    for object_id in sorted(objects):
        definitions, undefined = global_results[object_id]
        internal_undefined = {
            symbol for symbol in undefined
            if symbol in provider and provider[symbol] != object_id
        }
        source_nodes_json.append({
            "id": object_id,
            "source": object_id + ".c",
            "component": owner[object_id],
            "defined_global_symbols": len(definitions),
            "undefined_internal_symbols": len(internal_undefined),
            "undefined_external_symbols": len(external_by_object[object_id]),
            **source_node_analysis[object_id],
        })
    source_edges_json = [
        {
            "consumer": consumer,
            "dependency": dependency,
            "symbol_count": len(symbols),
            "symbols": sorted(symbols),
        }
        for (consumer, dependency), symbols in sorted(source_edge_symbols.items())
    ]

    manifest_set = set(manifest_sources)
    include_nodes = []
    all_include_node_names = {
        name for edge in lexical_include_edges for name in edge
    }
    for name in sorted(all_include_node_names):
        if name.startswith("@external/"):
            kind = "external"
        elif name.startswith("@build/"):
            kind = "generated-header"
        elif name in manifest_set:
            kind = "translation-unit"
        elif "_templ." in name:
            kind = "template"
        elif name.endswith(".c"):
            kind = "include-fragment"
        else:
            kind = "header"
        include_nodes.append({"id": name, "kind": kind})
    include_edges_json = []
    for (consumer, dependency), record in sorted(lexical_include_edges.items()):
        active = active_include_edges.get((consumer, dependency), {})
        include_edges_json.append({
            "consumer": consumer,
            "dependency": dependency,
            "resolution": record["resolution"],
            "lexical_occurrences": record["occurrences"],
            "active_default_gmp": bool(active),
            "preprocessor_occurrences": active.get("occurrences", 0),
            "active_translation_units": sorted(active.get("translation_units", set())),
        })

    component_nodes_json = []
    for component in sorted(model["components"], key=lambda item: item["id"]):
        all_objects = sorted(source[:-2] for source in component["translation_units"])
        active_objects = sorted(set(all_objects) & set(objects))
        component_nodes_json.append({
            **component,
            "configured_translation_units": active_objects,
            "observed_scc": component_node_analysis[component["id"]]["scc"],
            "observed_topological_layer": component_node_analysis[component["id"]]["layer"],
            "logical_topological_layer": logical_node_analysis[component["id"]]["layer"],
        })
    component_edges_json = []
    for (consumer, dependency), record in sorted(component_observed_edges.items()):
        component_edges_json.append({
            "consumer": consumer,
            "dependency": dependency,
            "symbol_count": len(record["symbols"]),
            "translation_unit_edge_count": len(record["translation_unit_edges"]),
            "layer_relation": record["layer_relation"],
            "symbols": sorted(record["symbols"]),
            "translation_unit_edges": [list(edge) for edge in sorted(record["translation_unit_edges"])],
        })

    external_symbols = sorted({symbol for symbols in external_by_object.values() for symbol in symbols})
    external_groups = {
        "gmp": [symbol for symbol in external_symbols if symbol.startswith("__gmp")],
        "c-runtime-and-platform": [symbol for symbol in external_symbols if not symbol.startswith("__gmp")],
    }
    cyclic_symbol_sccs = [component for component in symbol_sccs if component["cyclic"]]
    graph = {
        "schema_version": 2,
        "edge_direction": "consumer -> dependency",
        "provenance": {
            "source_fingerprint_sha256": fingerprint.hexdigest(),
            "configured_build_source_match_files": compared,
            "configured_build_source_mismatches": source_mismatches,
            "configured_build": str(build_dir.relative_to(source_root)) if build_dir.is_relative_to(source_root) else str(build_dir),
            "configured_source": str(configured_source_root.relative_to(source_root)) if configured_source_root.is_relative_to(source_root) else str(configured_source_root),
            "integer_backend": "gmp" if "isl_gmp" in objects else "imath",
            "object_graph_source": "nm undefined-to-defined global symbol resolution",
            "symbol_graph_source": "Mach-O text relocations assigned to nm function boundaries" if symbol_node_info else "skipped",
            "lexical_include_graph_source": "literal #include directives in all Makefile.am libisl source variants",
            "active_include_graph_source": "compiler -H preprocessor trace" if active_include_edges else "skipped",
        },
        "counts": {
            "manifest_translation_units_all_variants": len(manifest_sources),
            "configured_translation_units": len(objects),
            "configured_defined_global_symbols": len(provider),
            "translation_unit_edges": len(source_edge_symbols),
            "translation_unit_edge_symbol_references": sum(len(symbols) for symbols in source_edge_symbols.values()),
            "translation_unit_sccs": len(source_sccs),
            "translation_unit_cyclic_sccs": sum(component["cyclic"] for component in source_sccs),
            "translation_unit_nodes_in_cyclic_sccs": sum(len(component["members"]) for component in source_sccs if component["cyclic"]),
            "translation_unit_topological_layers": source_layer_count,
            "reachable_local_implementation_files_all_variants": len(seen_include_files),
            "lexical_include_occurrences": len(include_occurrences),
            "lexical_include_edges": len(lexical_include_edges),
            "active_default_include_edges": len(active_include_edges),
            "active_default_project_include_edges": sum(
                not dependency.startswith(("@system/", "@external/"))
                for consumer, dependency in active_include_edges),
            "active_default_external_include_edges": sum(
                dependency.startswith(("@system/", "@external/"))
                for consumer, dependency in active_include_edges),
            "symbol_nodes": len(symbol_node_info),
            "symbol_edges": len(symbol_edges),
            "symbol_sccs": len(symbol_sccs),
            "symbol_cyclic_sccs": len(cyclic_symbol_sccs),
            "symbol_nodes_in_cyclic_sccs": sum(len(component["members"]) for component in cyclic_symbol_sccs),
            "symbol_topological_layers": symbol_layer_count,
            "logical_components": len(component_nodes_json),
            "observed_component_edges": len(component_observed_edges),
            "observed_component_sccs": len(component_sccs),
            "logical_topological_layers": logical_layer_count,
            "declared_dependency_layers": len(model["dependency_layers"]),
            "deferred_observed_component_edges": sum(
                record["layer_relation"] == "deferred-back-edge"
                for record in component_observed_edges.values()),
        },
        "translation_unit_graph": {
            "nodes": source_nodes_json,
            "edges": source_edges_json,
            "sccs": source_sccs,
        },
        "include_graph": {
            "nodes": include_nodes,
            "edges": include_edges_json,
            "occurrences_file": "include-occurrences.tsv",
        },
        "symbol_graph": {
            "nodes_file": "symbol-nodes.tsv" if symbol_node_info else None,
            "edges_file": "symbol-edges.tsv" if symbol_node_info else None,
            "cyclic_sccs": cyclic_symbol_sccs,
        },
        "component_graph": {
            "nodes": component_nodes_json,
            "observed_edges": component_edges_json,
            "observed_sccs": component_sccs,
            "logical_edges": [
                {"consumer": consumer, "dependency": dependency}
                for consumer, dependencies in sorted(logical_edges.items())
                for dependency in sorted(dependencies)
            ],
            "dependency_layers": model["dependency_layers"],
            "deferred_edge_policies": model["deferred_edge_policies"],
        },
        "external_link_symbols": external_groups,
        "limitations": [
            "The configured link and symbol graphs describe the default optimized GMP build; mutually exclusive imath translation units are represented in the lexical include and logical graphs only.",
            "Relocation extraction resolves direct calls and address/data references, but cannot recover runtime targets of indirect function-pointer calls.",
            "Compiler optimization may inline same-translation-unit calls, so the symbol graph is the dependency graph of the compiled object rather than an unoptimized source call graph.",
            "Primary logical ownership is intentionally coarser than the C template output; a C translation unit can contain methods belonging to later capability layers.",
        ],
    }
    graph_path = output_dir / "graph.json"
    graph_path.write_text(json.dumps(graph, indent=2, sort_keys=True) + "\n")

    write_translation_unit_dot(
        output_dir / "translation-units.dot",
        objects,
        source_edge_symbols,
        source_sccs,
        source_node_analysis,
        owner,
    )
    write_observed_component_dot(
        output_dir / "observed-components.dot",
        component_ids,
        component_observed_edges,
        layer_by_component,
    )
    write_capability_layer_dot(output_dir / "capability-layers.dot", model)

    summary = {
        "manifest_translation_units": len(manifest_sources),
        "configured_translation_units": len(objects),
        "translation_unit_edges": len(source_edge_symbols),
        "largest_translation_unit_scc": max(len(component["members"]) for component in source_sccs),
        "symbol_nodes": len(symbol_node_info),
        "symbol_edges": len(symbol_edges),
        "cyclic_symbol_sccs": len(cyclic_symbol_sccs),
        "largest_symbol_scc": max([len(component["members"]) for component in symbol_sccs] or [0]),
        "logical_components": len(component_ids),
        "deferred_component_edges": graph["counts"]["deferred_observed_component_edges"],
        "output": str(graph_path),
    }
    print(json.dumps(summary, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
