#[cfg(any(feature = "stream", feature = "polynomial"))]
use super::run_oracle;
use isl::{
    Aff, AstExpr, AstNode, BasicMap, BasicSet, Context, FixedBox, Id, IntVec, Map, MultiAff,
    MultiId, MultiPwAff, MultiUnionPwAff, MultiVal, ParseError, Point, Printer, PwAff, PwMultiAff,
    Schedule, ScheduleConstraints, Set, Space, UnionAccessInfo, UnionMap, UnionPwAff,
    UnionPwMultiAff, UnionSet, Val, YamlStyle,
};
use std::io::{BufReader, Cursor};
use std::path::{Path, PathBuf};

fn source() -> PathBuf {
    std::env::var_os("ISL_SOURCE_ROOT").map_or_else(
        || PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(".."),
        PathBuf::from,
    )
}

fn fixtures(directory: &str, extension: &str) -> Vec<PathBuf> {
    let mut paths = std::fs::read_dir(source().join("test_inputs").join(directory))
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|ext| ext == extension))
        .collect::<Vec<_>>();
    paths.sort();
    paths
}

fn at<T>(path: &Path, result: Result<T, impl std::fmt::Display>) -> T {
    result.unwrap_or_else(|err| panic!("{}: {err}", path.display()))
}

#[cfg(feature = "stream")]
fn codegen(ctx: &Context, input: &str) -> isl::IslResult<AstNode> {
    use isl::{AstBuild, Stream, StreamObj};
    let mut stream = Stream::new_str(ctx, input);
    let schedule = match stream.read_obj()? {
        StreamObj::Schedule(schedule) => {
            return AstBuild::new(ctx)
                .node_from_schedule(schedule)
                .map_err(Into::into);
        }
        StreamObj::Map(map) => UnionMap::empty(map.space().clone().params()).add_map(map),
        StreamObj::UnionMap(map) => map,
        other => panic!("unexpected codegen input {other:?}"),
    };
    AstBuild::from_context(stream.read_set()?)
        .set_options(stream.read_union_map()?)
        .node_from_schedule_map(schedule)
        .map_err(Into::into)
}

#[cfg(feature = "stream")]
fn c_text(line: &str) -> Vec<u8> {
    let bytes = line.strip_prefix('+').unwrap().as_bytes();
    bytes
        .as_chunks::<2>()
        .0
        .iter()
        .map(|pair| u8::from_str_radix(std::str::from_utf8(pair).unwrap(), 16).unwrap())
        .collect()
}

#[cfg(feature = "stream")]
#[test]
fn upstream_codegen_and_ast_yaml() {
    use isl::{ContextOptions, OutputFormat};
    let mut paths = Vec::new();
    super::stage4d::collect_paths(&source().join("test_inputs/codegen"), &mut paths);
    paths.sort();
    assert_eq!(paths.len(), 350);
    assert_eq!(
        paths
            .iter()
            .filter(|path| path.extension().unwrap() == "st")
            .count(),
        177
    );
    let ctx = Context::with_options(
        ContextOptions::default()
            .with_ast_build_detect_min_max(true)
            .with_ast_print_outermost_block(false),
    );
    let mut goldens = std::collections::BTreeSet::new();
    let mut failures = Vec::new();
    for batch in paths.chunks(35) {
        let mut args = vec!["STAGE5B".to_owned(), "codegen".to_owned()];
        args.extend(batch.iter().map(|path| path.to_str().unwrap().to_owned()));
        let output = run_oracle(&args);
        assert_eq!(output.lines().count(), batch.len());
        for (path, line) in batch.iter().zip(output.lines()) {
            let input = std::fs::read_to_string(path).unwrap();
            let reference = path.with_extension("c");
            if reference.is_file() {
                goldens.insert(reference.clone());
            }
            let node = match codegen(&ctx, &input) {
                Ok(node) => node,
                Err(err) => {
                    failures.push(format!("{}: {err}", path.display()));
                    continue;
                }
            };
            let c = |node: &AstNode| {
                Printer::to_str(&ctx)
                    .set_output_format(OutputFormat::C)
                    .print_ast_node(node)
                    .unwrap()
                    .get_str()
            };
            let actual = c(&node);
            let expected = c_text(line);
            if actual.as_bytes() != expected {
                let expected = String::from_utf8(expected).unwrap();
                let difference = actual
                    .lines()
                    .zip(expected.lines())
                    .enumerate()
                    .find(|(_, (a, b))| a != b);
                failures.push(format!(
                    "{}: C output differs at {difference:?}",
                    path.display()
                ));
            }
            if reference.is_file() && actual.as_bytes() != std::fs::read(&reference).unwrap() {
                failures.push(format!(
                    "{}: checked-in C output differs",
                    reference.display()
                ));
            }
            for style in [YamlStyle::Flow, YamlStyle::Block] {
                let yaml = |node| {
                    Printer::to_str(&ctx)
                        .set_yaml_style(style)
                        .print_ast_node(node)
                        .unwrap()
                        .get_str()
                };
                let printed = yaml(&node);
                match AstNode::read_from_str(&ctx, &printed) {
                    Ok(parsed) if c(&parsed) == actual && yaml(&parsed) == printed => {}
                    Ok(_) => failures.push(format!(
                        "{}: {style:?} AST round-trip differs",
                        path.display()
                    )),
                    Err(err) => failures.push(format!("{}: {style:?} {err}", path.display())),
                }
            }
        }
    }
    assert_eq!(goldens.len(), 347);
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn upstream_flows() {
    let paths = fixtures("flow", "ai");
    assert_eq!(paths.len(), 35);
    for path in paths {
        let ctx = Context::new();
        let input = std::fs::read_to_string(&path).unwrap();
        let access = at(&path, UnionAccessInfo::read_from_str(&ctx, &input));
        let flow = at(&path, access.clone().compute_flow());
        let expected = std::fs::read_to_string(path.with_extension("flow")).unwrap();
        let expected = flow_fields(&ctx, &expected);
        for (key, actual) in [
            ("must_dependence", flow.full_must_dependence()),
            ("may_dependence", flow.full_may_dependence()),
            ("must_no_source", flow.must_no_source()),
            ("may_no_source", flow.may_no_source()),
        ] {
            assert!(
                actual.is_equal(&expected[key]).unwrap(),
                "{} {key}",
                path.display()
            );
        }
        for style in [YamlStyle::Flow, YamlStyle::Block] {
            let print = |access| {
                Printer::to_str(&ctx)
                    .set_yaml_style(style)
                    .print_union_access_info(access)
                    .unwrap()
                    .get_str()
            };
            let printed = print(&access);
            let parsed = at(&path, UnionAccessInfo::read_from_str(&ctx, &printed));
            assert_eq!(print(&parsed), printed, "{}", path.display());
        }
    }
}

#[cfg(feature = "stream")]
fn flow_fields(ctx: &Context, input: &str) -> std::collections::HashMap<String, UnionMap> {
    let mut stream = isl::Stream::new_str(ctx, input);
    let mut result = std::collections::HashMap::new();
    stream.yaml_read_start_mapping().unwrap();
    while stream.yaml_next().unwrap() {
        let key = stream.next_token().unwrap().unwrap();
        assert!(stream.yaml_next().unwrap());
        let value = if stream.next_token_is(isl::TokenKind::String).unwrap() {
            let token = stream.next_token().unwrap().unwrap();
            UnionMap::read_from_str(ctx, token.as_str().unwrap()).unwrap()
        } else {
            stream.read_union_map().unwrap()
        };
        result.insert(key.as_str().unwrap().to_owned(), value);
    }
    stream.yaml_read_end_mapping().unwrap();
    assert!(stream.is_empty().unwrap());
    assert_eq!(result.len(), 4);
    result
}

#[cfg(not(feature = "stream"))]
fn flow_fields(ctx: &Context, input: &str) -> std::collections::HashMap<String, UnionMap> {
    input
        .lines()
        .map(|line| {
            let (key, value) = line.split_once(':').unwrap();
            (
                key.to_owned(),
                UnionMap::read_from_str(ctx, value.trim().trim_matches('"')).unwrap(),
            )
        })
        .collect()
}

#[test]
fn upstream_schedules() {
    let paths = fixtures("schedule", "sc");
    assert_eq!(paths.len(), 21);
    let mut mismatches = Vec::new();
    for path in paths {
        let ctx = Context::new();
        let input = std::fs::read_to_string(&path).unwrap();
        for option in input
            .lines()
            .filter_map(|line| line.split_once("OPTIONS:"))
            .flat_map(|(_, flags)| flags.split_whitespace())
        {
            super::stage4c::configure(&ctx, option);
        }
        let constraints = at(&path, ScheduleConstraints::read_from_str(&ctx, &input));
        let reference = path.with_extension("st");
        let expected = at(
            &reference,
            Schedule::read_from_str(&ctx, &std::fs::read_to_string(&reference).unwrap()),
        );
        let schedule = at(&path, constraints.clone().compute_schedule());
        if !schedule.plain_is_equal(&expected).unwrap() {
            mismatches.push(format!(
                "{}\nRust {schedule}\nExpected {expected}",
                path.display()
            ));
        }
        for style in [YamlStyle::Flow, YamlStyle::Block] {
            let print = |schedule| {
                Printer::to_str(&ctx)
                    .set_yaml_style(style)
                    .print_schedule(schedule)
                    .unwrap()
                    .get_str()
            };
            let printed = print(&expected);
            let parsed = at(&path, Schedule::read_from_str(&ctx, &printed));
            assert!(
                parsed.plain_is_equal(&expected).unwrap(),
                "{}",
                path.display()
            );
            let print = |constraints| {
                Printer::to_str(&ctx)
                    .set_yaml_style(style)
                    .print_schedule_constraints(constraints)
                    .unwrap()
                    .get_str()
            };
            let printed = print(&constraints);
            assert_eq!(
                print(&at(
                    &path,
                    ScheduleConstraints::read_from_str(&ctx, &printed)
                )),
                printed
            );
        }
    }
    assert!(mismatches.is_empty(), "{}", mismatches.join("\n"));
}

fn check_hull(path: &Path, mut set: impl FnMut() -> BasicSet) {
    let first = set();
    let actual = if path
        .file_stem()
        .unwrap()
        .to_string_lossy()
        .starts_with("affine")
    {
        first.affine_hull()
    } else {
        Set::from_basic_set(first)
            .union(Set::from_basic_set(set()))
            .unwrap()
            .convex_hull()
    };
    assert!(
        actual.unwrap().is_equal(set()).unwrap(),
        "{}",
        path.display()
    );
}

#[test]
fn upstream_streaming_files() {
    let ctx = Context::new();
    let poly = fixtures("", "polylib");
    assert_eq!(poly.len(), 19);
    for path in poly {
        let file = std::fs::File::open(&path).unwrap();
        let mut reader = BufReader::with_capacity(1, file);
        check_hull(&path, || at(&path, BasicSet::read_from(&ctx, &mut reader)));
        #[cfg(feature = "stream")]
        {
            let file = std::fs::File::open(&path).unwrap();
            let mut stream = isl::Stream::new_buf_read(&ctx, BufReader::new(file));
            check_hull(&path, || at(&path, stream.read_basic_set()));
            assert!(stream.is_empty().unwrap());
        }
    }
    let omega = fixtures("", "omega");
    assert_eq!(omega.len(), 3);
    for path in omega {
        let input = std::fs::read_to_string(&path).unwrap();
        let mut reader = BufReader::with_capacity(1, Cursor::new(&input));
        let set = at(&path, BasicSet::read_from(&ctx, &mut reader));
        if path.file_stem().unwrap() == "set" {
            assert!(
                set.is_equal(BasicSet::read_from_str(&ctx, "{ [y] : y mod 2 = 0 }").unwrap())
                    .unwrap()
            );
        } else {
            let map = at(&path, BasicMap::read_from(&ctx, &mut reader));
            let expected = at(&path, BasicSet::read_from(&ctx, &mut reader));
            assert!(
                set.apply(map).unwrap().is_equal(&expected).unwrap(),
                "{}",
                path.display()
            );
        }
        #[cfg(feature = "stream")]
        {
            let mut stream = isl::Stream::new_str(&ctx, &input);
            let set = at(&path, stream.read_basic_set());
            if path.file_stem().unwrap() != "set" {
                let map = at(&path, stream.read_basic_map());
                let expected = at(&path, stream.read_basic_set());
                assert!(
                    set.apply(map).unwrap().is_equal(&expected).unwrap(),
                    "{}",
                    path.display()
                );
            }
            assert!(stream.is_empty().unwrap());
        }
    }
}

#[cfg(feature = "polynomial")]
#[test]
fn upstream_polynomials() {
    use isl::{PwQPolynomial, UnionPwQPolynomial};
    let ctx = Context::new();
    for expression in [
        "{ [i] -> i + [ (i + [i/3])/2 ] }",
        "{ [x] -> ([(x)/2] * [(x)/3]) }",
        "{ [i] -> 1/2^2 * i^2 | 0 <= i <= 10 }",
    ] {
        assert!(PwQPolynomial::read_from_str(&ctx, expression).is_ok());
    }
    let paths = fixtures("", "pwqp");
    assert_eq!(paths.len(), 24);
    for path in paths {
        let input = std::fs::read_to_string(&path).unwrap();
        let pw = at(&path, PwQPolynomial::read_from_str(&ctx, &input));
        let union = at(&path, UnionPwQPolynomial::read_from_str(&ctx, &input));
        assert!(pw.to_union_pw_qpolynomial().plain_is_equal(&union));
        let printed = union.to_string();
        let reparsed = at(&path, UnionPwQPolynomial::read_from_str(&ctx, &printed));
        assert_eq!(union.len(), reparsed.len(), "{}", path.display());
        for (expected, actual) in union.entries().zip(reparsed.entries()) {
            assert_eq!(expected.len(), actual.len(), "{}", path.display());
            for ((expected_domain, expected_poly), (actual_domain, actual_poly)) in
                expected.pieces().zip(actual.pieces())
            {
                assert!(
                    expected_domain.is_equal(&actual_domain).unwrap(),
                    "{}",
                    path.display()
                );
                assert!(
                    expected_poly.plain_is_equal(&actual_poly),
                    "{}",
                    path.display()
                );
            }
        }
        assert_eq!(
            run_oracle(&["STAGE5B", "polynomial", &input, &printed].map(str::to_owned)).trim(),
            "1",
            "{}",
            path.display()
        );
    }
}

// Parser fixtures from isl 0.27 isl_test.c (MIT).
const MAP_EQUAL: &[(&str, &str)] = &[
    (
        "{ [x,y]  : [([x/2]+y)/3] >= 1 }",
        "{ [x, y] : 2y >= 6 - x }",
    ),
    (
        "{ [x,y] : x <= min(y, 2*y+3) }",
        "{ [x,y] : x <= y, 2*y + 3 }",
    ),
    (
        "{ [x,y] : x >= min(y, 2*y+3) }",
        "{ [x, y] : (y <= x and y >= -3) or (2y <= -3 + x and y <= -4) }",
    ),
    (
        "[n] -> { [c1] : c1>=0 and c1<=floord(n-4,3) }",
        "[n] -> { [c1] : c1 >= 0 and 3c1 <= -4 + n }",
    ),
    (
        "{ [i,j] -> [i] : i < j; [i,j] -> [j] : j <= i }",
        "{ [i,j] -> [min(i,j)] }",
    ),
    ("{ [i,j] : i != j }", "{ [i,j] : i < j or i > j }"),
    ("{ [i,j] : (i+1)*2 >= j }", "{ [i, j] : j <= 2 + 2i }"),
    (
        "{ [i] -> [i > 0 ? 4 : 5] }",
        "{ [i] -> [5] : i <= 0; [i] -> [4] : i >= 1 }",
    ),
    (
        "[N=2,M] -> { [i=[(M+N)/4]] }",
        "[N, M] -> { [i] : N = 2 and 4i <= 2 + M and 4i >= -1 + M }",
    ),
    ("{ [x] : x >= 0 }", "{ [x] : x-0 >= 0 }"),
    ("{ [i] : ((i > 10)) }", "{ [i] : i >= 11 }"),
    ("{ [i] -> [0] }", "{ [i] -> [0 * i] }"),
    ("{ [a] -> [b] : (not false) }", "{ [a] -> [b] : true }"),
    ("{ [i] : i/2 <= 5 }", "{ [i] : i <= 10 }"),
    ("{Sym=[n] [i] : i <= n }", "[n] -> { [i] : i <= n }"),
    ("{ [*] }", "{ [a] }"),
    ("{ [i] : 2*floor(i/2) = i }", "{ [i] : exists a : i = 2 a }"),
    (
        "{ [a] -> [b] : a = 5 implies b = 5 }",
        "{ [a] -> [b] : a != 5 or b = 5 }",
    ),
    ("{ [a] -> [a - 1 : a > 0] }", "{ [a] -> [a - 1] : a > 0 }"),
    (
        "{ [a] -> [a - 1 : a > 0; a : a <= 0] }",
        "{ [a] -> [a - 1] : a > 0; [a] -> [a] : a <= 0 }",
    ),
    (
        "{ [a] -> [(a) * 2 : a >= 0; 0 : a < 0] }",
        "{ [a] -> [2a] : a >= 0; [a] -> [0] : a < 0 }",
    ),
    (
        "{ [a] -> [(a * 2) : a >= 0; 0 : a < 0] }",
        "{ [a] -> [2a] : a >= 0; [a] -> [0] : a < 0 }",
    ),
    (
        "{ [a] -> [(a * 2 : a >= 0); 0 : a < 0] }",
        "{ [a] -> [2a] : a >= 0; [a] -> [0] : a < 0 }",
    ),
    (
        "{ [a] -> [(a * 2 : a >= 0; 0 : a < 0)] }",
        "{ [a] -> [2a] : a >= 0; [a] -> [0] : a < 0 }",
    ),
    (
        "{ [a,b] -> [i,j] : a,b << i,j }",
        "{ [a,b] -> [i,j] : a < i or (a = i and b < j) }",
    ),
    (
        "{ [a,b] -> [i,j] : a,b <<= i,j }",
        "{ [a,b] -> [i,j] : a < i or (a = i and b <= j) }",
    ),
    (
        "{ [a,b] -> [i,j] : a,b >> i,j }",
        "{ [a,b] -> [i,j] : a > i or (a = i and b > j) }",
    ),
    (
        "{ [a,b] -> [i,j] : a,b >>= i,j }",
        "{ [a,b] -> [i,j] : a > i or (a = i and b >= j) }",
    ),
    (
        "{ [n] -> [i] : exists (a, b, c: 8b <= i - 32a and 8b >= -7 + i - 32 a and b >= 0 and b <= 3 and 8c < n - 32a and i < n and c >= 0 and c <= 3 and c >= -4a) }",
        "{ [n] -> [i] : 0 <= i < n }",
    ),
    (
        "{ [x] -> [] : exists (a, b: 0 <= a <= 1 and 0 <= b <= 3 and 2b <= x - 8a and 2b >= -1 + x - 8a) }",
        "{ [x] -> [] : 0 <= x <= 15 }",
    ),
    ("{ [x] -> [x] : }", "{ [x] -> [x] }"),
    ("{ [x=4:5] -> [x + 1] }", "{ [x] -> [x + 1] : 4 <= x <= 5 }"),
    ("{ [x=4:5] -> [x + 1 : x + 1] }", "{ [x=4:5] -> [x + 1] }"),
    (
        "{ [x] -> [x - 1 : x + 1] }",
        "{ [x] -> [y] : x - 1 <= y <= x + 1 }",
    ),
    ("{ [x=4:] -> [x + 1] }", "{ [x] -> [x + 1] : 4 <= x }"),
    ("{ [x=:5] -> [x + 1] }", "{ [x] -> [x + 1] : x <= 5 }"),
    ("{ [x=:] -> [x + 1] }", "{ [x] -> [x + 1] }"),
    ("{ [:] -> [:] }", "{ [x] -> [y] }"),
    ("{ [x, x//4] }", "{ [x, floor(x/4)] }"),
    ("{ [10//4] }", "{ [2] }"),
    ("{ [-1//4] }", "{ [-1] }"),
    ("{ [0-1//4] }", "{ [0] }"),
    ("{ [- 1//4] }", "{ [-1] }"),
    ("{ [0 - 1//4] }", "{ [0] }"),
    ("{ [0--1//4] }", "{ [1] }"),
    ("{ [0 - -1//4] }", "{ [1] }"),
    ("{ [-2^2:2^2-1] }", "{ [-4:3] }"),
    ("{ [2*-2] }", "{ [-4] }"),
    ("{ [i,i*-2] }", "{ [i,-2i] }"),
    (
        "{ [a = 0:3, b = 0:15, c = 0:15, d] : 256*floor((-1 - (256a + 16b + c))/256) >= d }",
        "{ [a = 0:3, b = 0:15, c = 0:15, d] : 256a <= -256 - d }",
    ),
    (
        "[a, b, c, d] -> { [max(a,b,c,d)] }",
        "[a, b, c, d] -> { [a] : b < a and c < a and d < a; [b] : b >= a and c < b and d < b; [c] : c >= a and c >= b and d < c; [d] : d >= a and d >= b and d >= c }",
    ),
    (
        "[a, b, c, d] -> { [min(a,b,c,d)] }",
        "[a, b, c, d] -> { [a] : b >= a and c >= a and d >= a; [b] : b < a and c >= b and d >= b; [c] : c < b and c < a and d >= c; [d] : d < c and d < b and d < a }",
    ),
];
const MULTI_PW_AFF: &[&str] = &[
    "{ A[x, y] -> [] : x + y >= 0 }",
    "{ A[x, y] -> B[] : x + y >= 0 }",
    "{ A[x, y] -> [x] : x + y >= 0 }",
    "[N] -> { A[x, y] -> [x] : x + y <= N }",
    "{ A[x, y] -> [x, y] : x + y >= 0 }",
    "{ A[x, y] -> [(x : x >= 0), (y : y >= 0)] : x + y >= 0 }",
    "[N] -> { [] : N >= 0 }",
    "[N] -> { [] : N >= 0 }",
    "[N] -> { [N] : N >= 0 }",
    "[N] -> { [N, N + 1] : N >= 0 }",
    "[N, M] -> { [(N : N >= 0), (M : M >= 0)] : N + M >= 0 }",
    "{ [a] -> [b = a] }",
    "{ [a] -> [b = a] : a >= 0 }",
];
const MULTI_PW_AFF_INVALID: &[&str] = &["{ [a] -> [b] : b = a }", "{ [a] -> [b = a] : b >= 0 }"];
const PW_MULTI_AFF: &[&str] = &[
    "{ [x] -> [x] }",
    "{ [x] -> [x % 4] }",
    "{ [x] -> [x % 4] : x mod 3 = 1 }",
    "{ [x, x] -> [x % 4] }",
    "{ [x, x + 1] -> [x % 4] : x mod 3 = 1 }",
    "{ [x, x mod 2] -> [x % 4] }",
    "{ [a] -> [a//2] : exists (e0: 8*floor((-a + e0)/8) <= -8 - a + 8e0) }",
    "{ [a, b] -> [(2*floor((a)/8) + floor((b)/6))] }",
    "{ [] : false }",
    "{ A[*,*] -> B[0,0] : false }",
];
const UNION_PW_MULTI_AFF_INVALID: &[&str] =
    &["{ [a] -> [b] : b = a }", "{ [a] -> [b = a] : b >= 0 }"];
const MULTI_UNION_PW_AFF: &[&str] = &[
    "[]",
    "A[]",
    "A[B[] -> C[]]",
    "(A[] : { S[x] : x > 0; T[y] : y >= 0 })",
    "(A[] : { })",
    "[N] -> (A[] : { })",
    "[N] -> (A[] : { : N >= 0 })",
    "[N] -> (A[] : { S[x] : x > N; T[y] : y >= 0 })",
    "(A[] : [N] -> { S[x] : x > N; T[y] : y >= 0 })",
    "A[{ S[x] -> [x + 1]; T[x] -> [x] }]",
    "(A[{ S[x] -> [x + 1]; T[x] -> [x] }] : { S[x] : x > 0; T[y] : y >= 0 })",
    "A[{ }]",
    "A[{ }, { S[x] -> [x + 1]; T[x] -> [x] }]",
];
const OUTPUT: &[&str] = &[
    "{ [1, y] : 0 <= y <= 1; [x, -x] : 0 <= x <= 1 }",
    "{ [x] : 1 = 0 }",
    "{ [x] : false }",
    "{ [x] : x mod 2 = 0 }",
    "{ [x] : x mod 2 = 1 }",
    "{ [x, y] : x mod 2 = 0 and 3*floor(y/2) < x }",
    "{ [y, x] : x mod 2 = 0 and 3*floor(y/2) < x }",
    "{ [x, y] : x mod 2 = 0 and 3*floor(y/2) = x + y }",
    "{ [y, x] : x mod 2 = 0 and 3*floor(y/2) = x + y }",
    "[n] -> { [y, x] : 2*((x + 2y) mod 3) = n }",
    "{ [x, y] : (2*floor(x/3) + 3*floor(y/4)) mod 5 = x }",
];

#[test]
fn upstream_parser_suites() {
    let ctx = Context::new();
    let case = |left, right| {
        let a = Map::read_from_str(&ctx, left).unwrap();
        let b = Map::read_from_str(&ctx, right).unwrap();
        assert!(a.is_equal(&b).unwrap(), "{left} produced {a}, expected {b}");
    };
    for &(left, right) in MAP_EQUAL {
        case(left, right);
    }
    case(
        "{[new,old] -> [new+1-2*[(new+1)/2],old+1-2*[(old+1)/2]]}",
        "{[new,old] -> [(new+1)%2,(old+1)%2]}",
    );
    case(
        "{[new,old] -> [new+1-2*[(new+1)/2],old+1-2*[(old+1)/2]]}",
        "{ [new, old] -> [o0, o1] : exists (e0 = [(-1 - new + o0)/2], e1 = [(-1 - old + o1)/2]: 2e0 = -1 - new + o0 and 2e1 = -1 - old + o1 and o0 >= 0 and o0 <= 1 and o1 >= 0 and o1 <= 1) }",
    );
    case(
        "{ [i] : i >= 0 and exists a : i = 2a and a >= 1 }",
        "{ [i] : i >= 2 and i mod 2 = 0 }",
    );
    case(
        "{ [i] -> [i >= 0 ? i > 1 ? 3 : 2 : 1] }",
        "{ [i] -> [1] : i < 0; [i] -> [2] : 0 <= i <= 1; [i] -> [3] : i > 1 }",
    );
    for input in OUTPUT {
        let a = Set::read_from_str(&ctx, input).unwrap();
        let b = Set::read_from_str(&ctx, &a.to_string()).unwrap();
        assert!(a.is_equal(&b).unwrap(), "{input}");
    }
    for input in MULTI_PW_AFF {
        let a = MultiPwAff::read_from_str(&ctx, input).unwrap();
        let b = MultiPwAff::read_from_str(&ctx, &a.to_string()).unwrap();
        assert!(a.is_equal(&b).unwrap(), "{input}");
    }
    for input in PW_MULTI_AFF {
        let a = PwMultiAff::read_from_str(&ctx, input).unwrap();
        let b = PwMultiAff::read_from_str(&ctx, &a.to_string()).unwrap();
        assert!(a.is_equal(&b).unwrap(), "{input}");
    }
    for input in MULTI_UNION_PW_AFF {
        let a = MultiUnionPwAff::read_from_str(&ctx, input).unwrap();
        let b = MultiUnionPwAff::read_from_str(&ctx, &a.to_string()).unwrap();
        assert!(a.plain_is_equal(&b), "{input}");
    }
    for input in MULTI_PW_AFF_INVALID {
        assert!(matches!(
            MultiPwAff::read_from_str(&ctx, input),
            Err(isl::ParseError::Syntax {
                offset: Some(_),
                ..
            })
        ));
    }
    for input in UNION_PW_MULTI_AFF_INVALID {
        assert!(matches!(
            UnionPwMultiAff::read_from_str(&ctx, input),
            Err(isl::ParseError::Syntax {
                offset: Some(_),
                ..
            })
        ));
    }
    for input in [
        "{ A[B[2] -> C[5, 7]] }",
        "[n] -> { [2] }",
        "{ A[4, infty, NaN, -1/2, 2/3] }",
    ] {
        let a = MultiVal::read_from_str(&ctx, input).unwrap().to_string();
        assert_eq!(MultiVal::read_from_str(&ctx, &a).unwrap().to_string(), a);
    }
    for input in [
        "{ [i] -> [-i] }",
        "{ A[i] -> L[([i/3])] }",
        "{[[s] -> A[i]] -> [[s+1] -> A[i]]}",
        "{ [p1, y1, y2] -> [2, y1, y2] : p1 = 1 && (y1 <= y2 || y2 = 0) }",
        "{ S1[i] -> [([i/10]),i%10] : 0 <= i <= 45 }",
    ] {
        Map::read_from_str(&ctx, input).unwrap();
    }
    for input in [
        "{ [i] -> [i + 1] : i > 0; [a] -> [a] : a < 0 }",
        "{ [] -> [(100)] }",
    ] {
        PwAff::read_from_str(&ctx, input).unwrap();
    }
}

#[test]
fn reader_type_matrix() {
    let ctx = Context::new();
    macro_rules! roundtrip {
        ($ty:ty, $input:expr) => {{
            let object = <$ty>::read_from_str(&ctx, $input)
                .unwrap_or_else(|err| panic!("{} {}: {err}", stringify!($ty), $input));
            let printed = object.to_string();
            let parsed = <$ty>::read_from_str(&ctx, &printed)
                .unwrap_or_else(|err| panic!("{} {printed}: {err}", stringify!($ty)));
            assert_eq!(parsed.to_string(), printed, "{}", stringify!($ty));
        }};
    }
    roundtrip!(Id, "example");
    roundtrip!(Val, "-42/5");
    roundtrip!(Val, "-2^5/2^2");
    roundtrip!(IntVec, "3 1 -4 9");
    roundtrip!(Space, "[N] -> { A[i] -> B[j] }");
    roundtrip!(Point, "[p = 2] -> { rat: [1/2, -3/4] }");
    roundtrip!(Point, "{ [i] : false }");
    roundtrip!(Point, "{ [1 = 0] }");
    roundtrip!(BasicSet, "{ [x] : x mod 2 = 0 }");
    roundtrip!(BasicMap, "{ A[i] -> B[2i] }");
    roundtrip!(Set, "{ [i] : i < 0 or i > 10 }");
    roundtrip!(Map, "{ [a, a'] -> [i1 = a + 1] }");
    roundtrip!(UnionSet, "{ A[i]; B[j] }");
    roundtrip!(UnionMap, "{ A[i] -> B[2i]; B[i] -> C[i] }");
    roundtrip!(Aff, "{ A[i] -> [(i + 2)/3] }");
    roundtrip!(PwAff, "{ A[i] -> [i] : i >= 0; A[i] -> [-i] : i < 0 }");
    roundtrip!(MultiAff, "{ A[i] -> [i, i + 1] }");
    roundtrip!(PwMultiAff, "{ A[i] -> [i % 3, -i] : i >= 0 }");
    roundtrip!(MultiPwAff, "{ A[i] -> [(i : i >= 0; -i : i < 0), 10] }");
    roundtrip!(UnionPwAff, "{ A[i] -> [i]; B[j] -> [j - 5] }");
    roundtrip!(UnionPwMultiAff, "{ A[i] -> [i, 0]; B[j] -> [-j] }");
    roundtrip!(MultiUnionPwAff, "( [] : { : ; A[i] } )");
    roundtrip!(MultiUnionPwAff, "[] -> [{ A[i] -> [(i)] }]");
    roundtrip!(MultiId, "{ A[a, b] }");
    roundtrip!(MultiVal, "{ A[7/3, infty] }");
    roundtrip!(
        FixedBox,
        "{ offset: \"{ A[i] -> B[i] }\", size: \"{ B[2] }\" }"
    );
    roundtrip!(
        FixedBox,
        "{ offset: \"{ A[i] -> B[NaN] }\", size: \"{ B[infty] }\" }"
    );
    roundtrip!(
        Schedule,
        "domain: \"{ A[i] }\"\nchild: { schedule: \"[{ A[i] -> [i] }]\" }"
    );
    roundtrip!(
        ScheduleConstraints,
        "domain: { A[i] }\nvalidity: { A[i] -> A[i+1] }"
    );
    roundtrip!(
        UnionAccessInfo,
        "sink: { S[] -> A[] }\nschedule_map: { S[] -> [] }"
    );
    roundtrip!(AstExpr, "{ op: add, args: [{ id: x }, { val: -7 }] }");
    roundtrip!(
        AstNode,
        "{ user: { op: call, args: [{ id: S }, { val: 7 }] } }"
    );
    #[cfg(feature = "polynomial")]
    {
        use isl::{
            PwQPolynomial, PwQPolynomialFold, QPolynomial, QPolynomialFold, UnionPwQPolynomial,
            UnionPwQPolynomialFold,
        };
        roundtrip!(QPolynomial, "{ [i] -> 1/3 * i^3 + floor(i/2) }");
        roundtrip!(QPolynomialFold, "max(2, 5)");
        roundtrip!(PwQPolynomial, "{ [i] -> i^2 : i >= 0; [i] -> -i : i < 0 }");
        roundtrip!(PwQPolynomialFold, "{ [i] -> min(i, 5) : i >= 0 }");
        roundtrip!(UnionPwQPolynomial, "[N] -> { }");
        roundtrip!(
            UnionPwQPolynomialFold,
            "{ A[i] -> max(i, 1); B[i] -> max(i^2) }"
        );
        roundtrip!(UnionPwQPolynomialFold, "{ }");
    }
}

#[test]
fn malformed_inputs_and_interruptions() {
    let ctx = Context::new();
    let is_parse = |error| {
        matches!(
            error,
            isl::ParseError::Syntax {
                offset: Some(_),
                ..
            }
        )
    };
    for input in [
        "{ [i] } trailing",
        "{ [i] : unknown > 0 }",
        "{ [i, i = 0] }",
        "{ [i] : i/0 > 0 }",
        "{ [i] : exists ( j, j : j = i ) }",
        "{ [i] : i > 0 ",
        "2 3\n1 0 1\n2 0 1\n",
        "1 6 0 0 0 0\n",
    ] {
        assert!(
            is_parse(Set::read_from_str(&ctx, input).unwrap_err()),
            "{input}"
        );
    }
    for input in [
        "domain: \"{ A[i] }",
        "{ domain: \"{ A[i] }\"",
        "domain: { A[i] }\n  child: { leaf }",
        "filter: { A[i] }",
        "domain: { A[i] }\nchild: { domain: { B[i] } }",
        "domain: { A[i] }\nchild: { sequence: [] }",
        "domain: { A[i] }\nchild: { sequence: [{ leaf }] }",
        "domain: { A[i] }\nchild: { mark: test }",
        "domain: { A[i] }\nchild: { schedule: \"[{ A[i] -> [i] }]\", coincident: [1, 0] }",
    ] {
        assert!(
            is_parse(Schedule::read_from_str(&ctx, input).unwrap_err()),
            "{input}"
        );
    }
    assert!(matches!(
        Schedule::read_from_str(&ctx, "{ child: { leaf } }"),
        Err(isl::ParseError::Syntax { .. })
    ));
    assert!(is_parse(
        AstExpr::read_from_str(&ctx, "{ op: add, args: [{ val: 0 }] }").unwrap_err()
    ));
    assert!(is_parse(
        AstExpr::read_from_str(&ctx, "{ val: 1/2 }").unwrap_err()
    ));
    assert!(is_parse(
        AstNode::read_from_str(&ctx, "{ iterator: {val: 0}, value: {val: 1} }").unwrap_err()
    ));
    assert!(is_parse(
        FixedBox::read_from_str(&ctx, "{ offset: { [0] }, size: { [1, 2] } }").unwrap_err()
    ));
    for input in ["]", "1/]", "0^}", "3/0"] {
        assert!(
            is_parse(Val::read_from_str(&ctx, input).unwrap_err()),
            "{input}"
        );
    }
    assert!(is_parse(
        AstExpr::read_from_str(&ctx, "{ val: }").unwrap_err()
    ));
    let input = "{ [i] : 1 <= i <= 50 and i % 2 = 0 }";
    assert!(matches!(
        ctx.with_max_operations(10, |ctx| Set::read_from_str(ctx, input)),
        Err(ParseError::Limit(isl::LimitError::QuotaExceeded { .. }))
    ));
    ctx.cancel_token().cancel();
    assert!(matches!(
        Set::read_from_str(&ctx, input),
        Err(ParseError::Limit(isl::LimitError::Aborted))
    ));
    ctx.resume();
    assert!(Set::read_from_str(&ctx, input).is_ok());
}

#[cfg(feature = "stream")]
#[test]
fn lexer_positions_and_keywords() {
    use isl::{Stream, TokenKind};
    let ctx = Context::new();
    let mut stream = Stream::new_str(&ctx, "a\\\n\\\n' # comment\nAND Again again 42");
    let registered = stream.register_keyword("Again");
    let id = stream.next_token().unwrap().unwrap();
    assert_eq!(
        (id.kind(), id.line(), id.col(), id.offset(), id.as_str()),
        (TokenKind::Ident, 1, 1, 0, Some("a'"))
    );
    assert!(stream.next_token_on_same_line().unwrap().is_none());
    let and = stream.next_token().unwrap().unwrap();
    assert_eq!(
        (and.kind(), and.line(), and.col(), and.as_str()),
        (TokenKind::And, 4, 1, Some("AND"))
    );
    assert!(and.is_keyword());
    assert!(and.on_new_line());
    assert_eq!(stream.next_token().unwrap().unwrap().kind(), registered);
    assert_eq!(
        stream.read_ident_if_available().unwrap().as_deref(),
        Some("again")
    );
    let number = stream.next_token().unwrap().unwrap();
    assert_eq!(number.val(&ctx).unwrap().to_i64(), Some(42));
    stream.push_token(number);
    stream.flush_tokens();
    assert!(stream.is_empty().unwrap());
    assert!(Set::read_from_str(&ctx, "{ min[i] } # trailing comment").is_ok());

    let mut stream = Stream::new_str(&ctx, "{ domain[i] : false } { }");
    assert!(matches!(stream.read_obj(), Ok(isl::StreamObj::Set(set)) if set.is_empty().unwrap()));
    assert!(
        matches!(stream.read_obj(), Ok(isl::StreamObj::UnionSet(set)) if set.is_empty().unwrap())
    );
    assert!(stream.is_empty().unwrap());

    #[cfg(not(feature = "polynomial"))]
    assert!(matches!(
        Stream::new_str(&ctx, "{ [x] -> x^2 }").read_obj(),
        Err(isl::ParseError::DisabledFeature("polynomial"))
    ));
}
