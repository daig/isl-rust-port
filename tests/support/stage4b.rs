use super::{run_oracle, stage3_relation_rows, stage3c_space, stage3d_read_map, stage3d_space};
use isl::{
    AccessInfo, AccessRestriction, Context, ExecutionOrder, MapSpace, MultiUnionPwAff, Schedule,
    ScheduleError, ScheduleNode, ScheduleNodeKind, Set, SetSpace, UnionAccessInfo,
    UnionAccessInfoData, UnionFlow, UnionMap, UnionPwAff, UnionSet,
};
use std::path::Path;
use std::str::Lines;

fn oracle(args: &[&str]) -> String {
    let args = std::iter::once("STAGE4B").chain(args.iter().copied());
    run_oracle(&args.map(str::to_owned).collect::<Vec<_>>())
}

fn next<'a>(lines: &mut Lines<'a>) -> &'a str {
    lines.next().expect("Stage 4B oracle field")
}

fn number(lines: &mut Lines<'_>) -> usize {
    next(lines).parse().unwrap()
}

fn pair(line: &str) -> (usize, usize) {
    let (a, b) = line.split_once(' ').unwrap();
    (a.parse().unwrap(), b.parse().unwrap())
}

pub(super) fn union_map(ctx: &Context, lines: &mut Lines<'_>) -> UnionMap {
    let parameters = stage3c_space(ctx, next(lines));
    (0..number(lines)).fold(UnionMap::empty(parameters), |map, _| {
        map.add_map(stage3d_read_map(ctx, lines))
    })
}

fn oracle_map(ctx: &Context, text: &str) -> UnionMap {
    union_map(ctx, &mut oracle(&["map", text]).lines())
}

fn set_space(ctx: &Context, lines: &mut Lines<'_>) -> SetSpace {
    if number(lines) == 1 {
        let name = next(lines);
        let space = MapSpace::try_from_space(stage3d_space(ctx, lines))
            .unwrap()
            .wrap();
        if name == "-" {
            space
        } else {
            SetSpace::try_from_space(
                space
                    .into_space()
                    .set_tuple_name(isl::SpaceTuple::Set, name),
            )
            .unwrap()
        }
    } else {
        SetSpace::try_from_space(stage3c_space(ctx, next(lines))).unwrap()
    }
}

pub(super) fn set(ctx: &Context, lines: &mut Lines<'_>) -> Set {
    let space = set_space(ctx, lines);
    let rows = lines
        .take_while(|line| *line != "end")
        .collect::<Vec<_>>()
        .join("\n");
    let (_, _, pieces) = stage3_relation_rows(ctx, &rows, true, Some(space.as_space().clone()));
    pieces
        .into_iter()
        .fold(Set::empty(space), Set::add_basic_set)
}

pub(super) fn union_set(ctx: &Context, lines: &mut Lines<'_>) -> UnionSet {
    let parameters = stage3c_space(ctx, next(lines));
    (0..number(lines)).fold(UnionSet::empty(parameters), |union, _| {
        union.add_set(set(ctx, lines))
    })
}

pub(super) fn multi(ctx: &Context, lines: &mut Lines<'_>) -> MultiUnionPwAff {
    let space = set_space(ctx, lines);
    let len = number(lines);
    let components = (0..len)
        .map(|_| {
            let map = union_map(ctx, lines);
            if map.is_empty().unwrap() {
                UnionPwAff::empty(map.parameter_space().clone())
            } else {
                map.as_multi_union_pw_aff().unwrap().unwrap().at(0)
            }
        })
        .collect();
    let domain = (len == 0).then(|| union_set(ctx, lines));
    MultiUnionPwAff::new(space, components, domain)
}

enum Payload {
    Band(MultiUnionPwAff, bool, Vec<bool>, UnionSet),
    Context(Set),
    Domain(UnionSet),
    Expansion(UnionMap, UnionMap),
    Extension(UnionMap),
    Filter(UnionSet),
    Leaf,
    Guard(Set),
    Mark(String),
    Sequence,
    Set,
}

pub(super) struct Tree {
    payload: Payload,
    children: Vec<Tree>,
}

impl Tree {
    pub(super) fn read(ctx: &Context, lines: &mut Lines<'_>) -> Self {
        let (kind, count) = pair(next(lines));
        let payload = match kind {
            0 => {
                let schedule = multi(ctx, lines);
                let permutable = number(lines) != 0;
                let coincident = (0..schedule.len()).map(|_| number(lines) != 0).collect();
                Payload::Band(schedule, permutable, coincident, union_set(ctx, lines))
            }
            1 => Payload::Context(set(ctx, lines)),
            2 => Payload::Domain(union_set(ctx, lines)),
            3 => Payload::Expansion(union_map(ctx, lines), union_map(ctx, lines)),
            4 => Payload::Extension(union_map(ctx, lines)),
            5 => Payload::Filter(union_set(ctx, lines)),
            6 => Payload::Leaf,
            7 => Payload::Guard(set(ctx, lines)),
            8 => Payload::Mark(next(lines).to_owned()),
            9 => Payload::Sequence,
            10 => Payload::Set,
            _ => panic!("unrecognized C schedule node {kind}"),
        };
        let children = (0..count).map(|_| Self::read(ctx, lines)).collect();
        Self { payload, children }
    }

    pub(super) fn schedule(self) -> Schedule {
        let root = match self.payload {
            Payload::Domain(domain) => Schedule::from_domain(domain).root(),
            Payload::Extension(extension) => Schedule::from_extension(extension).root(),
            _ => panic!("expected schedule root"),
        };
        self.children
            .into_iter()
            .next()
            .unwrap()
            .insert(root.child(0))
            .schedule()
            .clone()
    }

    fn insert(self, node: ScheduleNode) -> ScheduleNode {
        let mut node = match self.payload {
            Payload::Band(schedule, permutable, coincident, options) => {
                let options = options.align_params(schedule.space());
                let mut band = node
                    .insert_partial_schedule(schedule)
                    .unwrap()
                    .band_set_permutable(permutable)
                    .band_set_ast_build_options(options);
                for (i, flag) in coincident.into_iter().enumerate() {
                    band = band.band_member_set_coincident(i, flag);
                }
                band
            }
            Payload::Context(context) => node.insert_context(context).unwrap(),
            Payload::Expansion(contraction, expansion) => node.insert_expansion(
                contraction.as_union_pw_multi_aff().unwrap().unwrap(),
                expansion,
            ),
            Payload::Extension(extension) => node.insert_extension(extension),
            Payload::Filter(filter) => node.insert_filter(filter).unwrap(),
            Payload::Leaf => return node,
            Payload::Guard(guard) => node.insert_guard(guard).unwrap(),
            Payload::Mark(mark) => {
                let id = node.ctx().id(&mark);
                node.insert_mark(id).unwrap()
            }
            Payload::Sequence | Payload::Set => {
                let filters = self.children.iter().map(|child| match &child.payload {
                    Payload::Filter(filter) => filter.clone(),
                    _ => panic!("expected filter branch"),
                });
                let mut branch = if matches!(self.payload, Payload::Sequence) {
                    node.insert_sequence(filters).unwrap()
                } else {
                    node.insert_set(filters).unwrap()
                };
                for (i, child) in self.children.into_iter().enumerate() {
                    let subtree = child.children.into_iter().next().unwrap();
                    branch = subtree.insert(branch.grandchild(i, 0)).grandparent();
                }
                return branch;
            }
            Payload::Domain(_) => panic!("nested domain"),
        };
        if let Some(child) = self.children.into_iter().next() {
            node = child.insert(node.child(0)).parent();
        }
        node
    }
}

pub(super) fn input(ctx: &Context, lines: &mut Lines<'_>) -> UnionAccessInfo {
    assert_eq!(next(lines), "sink");
    let sink = union_map(ctx, lines);
    let order = match next(lines) {
        "schedule" => ExecutionOrder::Schedule(Tree::read(ctx, lines).schedule()),
        "schedule_map" => ExecutionOrder::ScheduleMap(union_map(ctx, lines)),
        other => panic!("unrecognized schedule mode {other}"),
    };
    assert_eq!(next(lines), "sources");
    let parameters = match &order {
        ExecutionOrder::Schedule(tree) => tree.domain().parameter_space(),
        ExecutionOrder::ScheduleMap(map) => map.parameter_space(),
    };
    // The persistent builder requires a common parameter space.
    let sink = sink.align_params(parameters);
    let common = sink.parameter_space().clone();
    let must_source = union_map(ctx, lines).align_params(&common);
    let may_source = union_map(ctx, lines).align_params(&common);
    let kill = union_map(ctx, lines).align_params(&common);
    UnionAccessInfo::new(UnionAccessInfoData {
        sink,
        must_source,
        may_source,
        kill,
        order,
    })
}

fn same_union(actual: &UnionMap, expected: &UnionMap, name: &str) {
    assert!(
        actual.is_equal(expected).unwrap(),
        "{name}\nRust: {actual:#?}\nC: {expected:#?}"
    );
}

fn check_flow(ctx: &Context, flow: &UnionFlow, lines: &mut Lines<'_>, name: &str) {
    for (field, actual) in [
        ("full must", flow.full_must_dependence()),
        ("full may", flow.full_may_dependence()),
        ("must no source", flow.must_no_source()),
        ("may no source", flow.may_no_source()),
        ("must", flow.must_dependence()),
        ("may", flow.may_dependence()),
    ] {
        same_union(actual, &union_map(ctx, lines), &format!("{name}, {field}"));
    }
    assert!(lines.next().is_none());
}

#[test]
fn stage4b_upstream_flow_files() {
    let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/test_inputs/flow");
    let mut files: Vec<_> = directory
        .read_dir()
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "ai"))
        .collect();
    files.sort();
    assert_eq!(files.len(), 35);
    for file in files {
        let name = file.file_stem().unwrap().to_str().unwrap();
        let text = oracle(&[
            "file",
            file.to_str().unwrap(),
            file.with_extension("flow").to_str().unwrap(),
        ]);
        let ctx = Context::new();
        let mut lines = text.lines();
        let flow = input(&ctx, &mut lines)
            .compute_flow()
            .unwrap_or_else(|e| panic!("{name}: {e}"));
        check_flow(&ctx, &flow, &mut lines, name);
    }
}

fn kind(kind: ScheduleNodeKind) -> usize {
    match kind {
        ScheduleNodeKind::Band => 0,
        ScheduleNodeKind::Context => 1,
        ScheduleNodeKind::Domain => 2,
        ScheduleNodeKind::Expansion => 3,
        ScheduleNodeKind::Extension => 4,
        ScheduleNodeKind::Filter => 5,
        ScheduleNodeKind::Leaf => 6,
        ScheduleNodeKind::Guard => 7,
        ScheduleNodeKind::Mark => 8,
        ScheduleNodeKind::Sequence => 9,
        ScheduleNodeKind::Set => 10,
    }
}

fn check_query<T>(
    label: &str,
    lines: &mut Lines<'_>,
    result: Result<T, ScheduleError>,
    compare: impl FnOnce(T, &mut Lines<'_>),
) {
    match next(lines) {
        "ok" => compare(result.unwrap(), lines),
        "error cannot handle extension nodes" => {
            assert_eq!(
                result.err(),
                Some(ScheduleError::ExtensionSubtreeSchedule),
                "{label}"
            );
        }
        "error root node not a domain node" => {
            assert_eq!(
                result.err(),
                Some(ScheduleError::DomainRootRequired),
                "{label}"
            );
        }
        other => panic!("unexpected query status {other}"),
    }
}

const PREFIX_TREE: &str = r#"{ domain: "{ S1[i,j] : 0 <= i,j < 10; S2[i,j] : 0 <= i,j < 10 }",
    child: { sequence: [ { filter: "{ S1[i,j] : i > j }" },
                         { filter: "{ S1[i,j] : i <= j; S2[i,j] }" } ] } }"#;

const NESTED_TREE: &str = r#"{ domain: "{ S[i] : 0 <= i <= 4; U[i] : 0 <= i <= 4 }",
    child: { schedule: "outer[{ S[i] -> [(i)]; U[i] -> [(i)] }]",
    child: { context: "{ : }",
    child: { mark: "region",
    child: { set: [
        { filter: "{ S[i] : i >= 1 }",
          child: { contraction: "{ X[j] -> S[j - 1] }",
                   expansion: "{ S[i] -> X[i + 1] : i <= 3 }",
                   child: { schedule: "[{ X[j] -> [(j)] }]" } } },
        { filter: "{ U[i] }", child: { guard: "{ [i] : i >= 2 }" } }
    ] } } } } }"#;

const EXTENSION_TREE: &str = r#"{ domain: "{ S[i] : 0 <= i < 4 }",
    child: { schedule: "[{ S[i] -> [(i)] }]",
    child: { extension: "{ [i] -> E[i] : 1 <= i < 4 }",
    child: { sequence: [ { filter: "{ S[i] }" }, { filter: "{ E[i] }" } ] } } } }"#;

#[test]
fn stage4b_schedule_queries() {
    for (name, text) in [
        ("prefix", PREFIX_TREE),
        ("nested", NESTED_TREE),
        ("extension", EXTENSION_TREE),
        ("root extension", r#"{ extension: "{ [] -> E[] }" }"#),
    ] {
        let c = oracle(&["query", text]);
        let ctx = Context::new();
        let mut lines = c.lines();
        let schedule = Tree::read(&ctx, &mut lines).schedule();
        assert_eq!(next(&mut lines), "queries");
        let _ = schedule.walk_top_down::<()>(|node| {
            let position = (kind(node.kind()), node.depth());
            assert_eq!(pair(next(&mut lines)), position, "{name}");
            let label = format!("{name} {position:?}");
            check_query(
                &label,
                &mut lines,
                node.prefix_schedule_multi_union_pw_aff(),
                |actual, lines| {
                    let expected = multi(&ctx, lines);
                    assert_eq!(actual.space(), expected.space(), "{label}");
                    assert_eq!(actual.len(), expected.len(), "{label}");
                    if actual.is_empty() {
                        assert!(actual.plain_is_equal(&expected), "{label}");
                    } else {
                        same_union(
                            &UnionMap::from_multi_union_pw_aff(actual).unwrap(),
                            &UnionMap::from_multi_union_pw_aff(expected).unwrap(),
                            &label,
                        );
                    }
                },
            );
            check_query(
                &label,
                &mut lines,
                node.prefix_schedule_union_pw_multi_aff(),
                |actual, lines| {
                    same_union(
                        &UnionMap::from_union_pw_multi_aff(actual).unwrap(),
                        &union_map(&ctx, lines),
                        &label,
                    );
                },
            );
            for map in [
                node.prefix_schedule_union_map(),
                node.prefix_schedule_relation(),
            ] {
                check_query(&label, &mut lines, map, |actual, lines| {
                    same_union(&actual, &union_map(&ctx, lines), &label);
                });
            }
            for set in [node.domain(), node.universe_domain()] {
                check_query(&label, &mut lines, set, |actual, lines| {
                    let expected = union_set(&ctx, lines);
                    assert!(
                        actual.is_equal(&expected).unwrap(),
                        "{label}\nRust: {actual:?}\nC: {expected:?}"
                    );
                });
            }
            std::ops::ControlFlow::Continue(isl::Walk::Descend)
        });
        assert_eq!(next(&mut lines), "skip");
        let _ = schedule.root().walk_top_down::<()>(|node| {
            assert_eq!(
                pair(next(&mut lines)),
                (kind(node.kind()), node.depth()),
                "{name}"
            );
            std::ops::ControlFlow::Continue(if node.kind() == ScheduleNodeKind::Set {
                isl::Walk::SkipChildren
            } else {
                isl::Walk::Descend
            })
        });
        assert!(lines.next().is_none());
    }
}

const WRITE: &str = "{ W[i] -> A[] : 0 <= i <= 5 }";
const READ: &str = "{ R[i] -> A[] : 0 <= i <= 5 }";
const EMPTY: &str = "{ }";

struct AccessCase<'a> {
    depth: &'a str,
    sink: &'a str,
    sources: &'a [(&'a str, bool, &'a str)],
    restrict: &'a str,
}

#[test]
fn stage4b_access_flow() {
    const A: &str = "{ [0,i,0] -> [i] : 0 <= i <= 10 }";
    const B: &str = "{ [1,i,0] -> [5] : 0 <= i <= 10 }";
    const SINK: &str = "{ [2,i,0] -> [i] : 0 <= i <= 10 }";
    let mut cases = Vec::new();
    let source_pairs = [
        [("0", true, A), ("0", true, B)],
        [("0", true, A), ("0", false, B)],
        [("0", false, A), ("0", false, B)],
        [
            ("0", false, A),
            ("0", false, "{ [0,i,1] -> [5] : 0 <= i <= 10 }"),
        ],
        [
            ("0", false, A),
            ("0", false, "{ [0,i,2] -> [5] : 0 <= i <= 10 }"),
        ],
    ];
    for (sink, sources) in [
        SINK,
        SINK,
        SINK,
        "{ [0,i,2] -> [i] : 0 <= i <= 10 }",
        "{ [0,i,1] -> [i] : 0 <= i <= 10 }",
    ]
    .into_iter()
    .zip(&source_pairs)
    {
        cases.push(AccessCase {
            depth: "3",
            sink,
            sources,
            restrict: "unrestricted",
        });
    }
    cases.push(AccessCase {
        depth: "5",
        sink: "{ [1,i,0,0,0] -> [i,j] : 0 <= i,j <= 10 }",
        sources: &[("0", true, "{ [0,i,0,j,0] -> [i,j] : 0 <= i,j <= 10 }")],
        restrict: "unrestricted",
    });
    for restrict in ["unrestricted", "none", "empty", "input", "output"] {
        cases.push(AccessCase {
            depth: "1",
            sink: READ,
            sources: &[("-1", true, WRITE)],
            restrict,
        });
    }
    let tied = [
        ("0", true, "{ W[0,1] -> A[] }"),
        ("0", true, "{ T[0,2] -> A[] }"),
    ];
    let reversed = [tied[1], tied[0]];
    for sources in [&tied[..], &reversed[..]] {
        cases.push(AccessCase {
            depth: "1",
            sink: "{ R[1] -> A[] }",
            sources,
            restrict: "unrestricted",
        });
    }
    for (i, case) in cases.into_iter().enumerate() {
        check_access_case(i, &case);
    }
}

fn check_access_case(i: usize, case: &AccessCase<'_>) {
    let mut args = vec!["dep", case.restrict, case.depth, "0", case.sink];
    for &(position, must, map) in case.sources {
        args.extend([position, if must { "1" } else { "0" }, map]);
    }
    let c = oracle(&args);
    let mut lines = c.lines();
    let ctx = Context::new();
    let depth: usize = case.depth.parse().unwrap();
    let mut input = AccessInfo::new(stage3d_read_map(&ctx, &mut lines), (0, 0), move |a, b| {
        2 * depth + usize::from(a.1 < b.1)
    });
    for (j, &(position, must, _)) in case.sources.iter().enumerate() {
        input = input.add_source(
            stage3d_read_map(&ctx, &mut lines),
            must,
            (j + 1, position.parse::<i32>().unwrap()),
        );
    }
    if case.restrict != "unrestricted" {
        let w = oracle_map(&ctx, "{ W[i] -> [] : i <= 2 }")
            .domain()
            .unwrap()
            .as_set();
        let r = oracle_map(&ctx, "{ R[i] -> [] : i >= 2 }")
            .domain()
            .unwrap()
            .as_set();
        let restrict = case.restrict.to_owned();
        input = input.set_restrict(move |candidate, sink, _, must| {
            assert!(must);
            assert_eq!(candidate.space().tuple_name(isl::SpaceTuple::In), Some("R"));
            assert_eq!(sink.space().tuple_name(isl::SpaceTuple::Set), Some("R"));
            Ok(match restrict.as_str() {
                "input" => AccessRestriction::input(w.clone().unwrap(), r.clone().unwrap()),
                "output" => AccessRestriction::output(w.clone().unwrap()),
                "empty" => AccessRestriction::empty(),
                _ => AccessRestriction::none(),
            })
        });
    }
    let flow = input
        .compute_flow()
        .unwrap_or_else(|e| panic!("case {i}: {e}"));
    let mut actual = std::collections::BTreeMap::new();
    flow.foreach(|relation, must, (label, _)| {
        assert!(
            actual
                .insert((*label, usize::from(must)), relation)
                .is_none()
        );
        Ok(())
    })
    .unwrap();
    loop {
        let line = next(&mut lines);
        if line == "missing" {
            break;
        }
        let expected = stage3d_read_map(&ctx, &mut lines);
        let label = pair(line);
        let relation = actual
            .remove(&label)
            .unwrap_or_else(|| panic!("case {i} lacks {label:?}"));
        assert!(
            relation.is_equal(&expected).unwrap(),
            "case {i}, source {label:?}"
        );
    }
    assert!(actual.is_empty(), "case {i} produced extra dependences");
    for must in [true, false] {
        assert!(
            flow.no_source(must)
                .unwrap()
                .is_equal(stage3d_read_map(&ctx, &mut lines))
                .unwrap(),
            "case {i}, no source"
        );
    }
}

#[test]
fn stage4b_legacy_union_flow() {
    let access = "{ S0[j] -> i[]; S1[j,i] -> i[]; S2[] -> i[]; S3[] -> i[] }";
    for (sink, must, may, schedule) in [
        (
            access,
            access,
            access,
            "{ S0[j] -> [0,j,0,0] : 0 <= j < 10; S1[j,i] -> [0,j,1,i] : 0 <= j < i < 10; S2[] -> [1,0,0,0]; S3[] -> [-1,0,0,0] }",
        ),
        (READ, WRITE, EMPTY, "{ W[i] -> [i,0]; R[i] -> [i,1] }"),
        (WRITE, WRITE, READ, "{ W[i] -> [i,0]; R[i] -> [i,1] }"),
        (
            "[n] -> { R[i] -> A[i] : 0 <= i < n }",
            "[m] -> { W[i] -> A[i] : 0 <= i < m }",
            EMPTY,
            "[p] -> { W[i] -> [i,0] : i < p; R[i] -> [i,1] }",
        ),
    ] {
        let c = oracle(&["legacy", sink, must, may, "map", schedule]);
        let ctx = Context::new();
        let mut lines = c.lines();
        let sink = union_map(&ctx, &mut lines);
        let must = union_map(&ctx, &mut lines);
        let may = union_map(&ctx, &mut lines);
        let schedule = union_map(&ctx, &mut lines);
        let flow = sink.compute_flow(must, may, schedule).unwrap();
        for map in [
            flow.must_dependence(),
            flow.full_non_must_dependence(),
            flow.must_no_source(),
            flow.non_must_no_source(),
        ] {
            same_union(map, &union_map(&ctx, &mut lines), "legacy output");
        }
    }
}

#[test]
fn stage4b_tagged_accesses() {
    let ctx = Context::new();
    let tagged_sink = "{ [R[i] -> read[]] -> A[i] : 0 <= i < 5 }";
    let tagged_source = "{ [W[i] -> write[]] -> A[i] : 0 <= i < 5 }";
    let expected = oracle_map(
        &ctx,
        "{ [W[i] -> write[]] -> [[R[i] -> read[]] -> A[i]] : 0 <= i < 5 }",
    );

    let plain_schedule = "{ W[i] -> [i,0]; R[i] -> [i,1] }";
    let c_plain = oracle(&[
        "flow",
        tagged_sink,
        tagged_source,
        EMPTY,
        "map",
        plain_schedule,
    ]);
    let mut plain_lines = c_plain.lines();
    let plain_flow = input(&ctx, &mut plain_lines).compute_flow().unwrap();
    assert!(plain_flow.full_must_dependence().is_empty().unwrap());
    check_flow(
        &ctx,
        &plain_flow,
        &mut plain_lines,
        "unscheduled wrapped domains remain excluded as in C",
    );

    let tagged_schedule = "{ [W[i] -> write[]] -> [i,0]; [R[i] -> read[]] -> [i,1] }";
    let c = oracle(&[
        "flow",
        tagged_sink,
        tagged_source,
        EMPTY,
        "map",
        tagged_schedule,
    ]);
    let mut lines = c.lines();
    let flow = input(&ctx, &mut lines).compute_flow().unwrap();
    same_union(
        flow.full_must_dependence(),
        &expected,
        "tagged schedule map with tagged accesses",
    );
    check_flow(
        &ctx,
        &flow,
        &mut lines,
        "tagged schedule map with tagged accesses",
    );

    let tagged_tree = r#"{ domain: "{ [W[i] -> write[]]; [R[i] -> read[]] }",
        child: { schedule: "[{ [W[i] -> write[]] -> [(i)]; [R[i] -> read[]] -> [(i)] }]",
        child: { sequence: [{ filter: "{ [W[i] -> write[]] }" }, { filter: "{ [R[i] -> read[]] }" }] } } }"#;
    let c_tree = oracle(&[
        "flow",
        tagged_sink,
        tagged_source,
        EMPTY,
        "tree",
        tagged_tree,
    ]);
    let mut tree_lines = c_tree.lines();
    let tree_flow = input(&ctx, &mut tree_lines).compute_flow().unwrap();
    same_union(
        tree_flow.full_must_dependence(),
        &expected,
        "tagged schedule tree with tagged accesses",
    );
    check_flow(
        &ctx,
        &tree_flow,
        &mut tree_lines,
        "tagged schedule tree with tagged accesses",
    );
}

#[test]
fn stage4b_schedule_order_and_coscheduling() {
    let ctx = Context::new();
    for (tree, must) in [
        (
            r#"{ domain: "{ W[i]; R[i] }", child: { sequence: [{ filter: "{ W[i] }" }, { filter: "{ R[i] }" }] } }"#,
            true,
        ),
        (
            r#"{ domain: "{ W[i]; R[i] }", child: { set: [{ filter: "{ W[i] }" }, { filter: "{ R[i] }" }] } }"#,
            false,
        ),
    ] {
        let c = oracle(&["flow", READ, WRITE, EMPTY, "tree", tree]);
        let mut lines = c.lines();
        let flow = input(&ctx, &mut lines).compute_flow().unwrap();
        assert_eq!(!flow.must_dependence().is_empty().unwrap(), must);
        check_flow(&ctx, &flow, &mut lines, "sequence or set");
    }

    let w = "{ W[] -> A[] }";
    let t = "{ T[] -> A[] }";
    let r = "{ R[] -> A[] }";
    let schedule = r#"{ domain: "{ W[]; T[]; R[] }",
         child: { sequence: [{ filter: "{ W[]; T[] }" }, { filter: "{ R[] }" }] } }"#;
    let c = oracle(&[
        "flow",
        r,
        "{ W[] -> A[]; T[] -> A[] }",
        EMPTY,
        "tree",
        schedule,
    ]);
    let mut lines = c.lines();
    let expected_flow = input(&ctx, &mut lines).compute_flow().unwrap();
    check_flow(&ctx, &expected_flow, &mut lines, "same leaf coscheduling");
    let mut actual = UnionMap::empty(ctx.params_space(0));
    AccessInfo::new(oracle_map(&ctx, r).as_map().unwrap(), 1, |first, second| {
        usize::from(first < second)
    })
    .add_source(oracle_map(&ctx, w).as_map().unwrap(), true, 0)
    .add_source(oracle_map(&ctx, t).as_map().unwrap(), true, 0)
    .set_coscheduled(|a, b| a == b)
    .compute_flow()
    .unwrap()
    .foreach(|map, must, _| {
        assert!(!must);
        actual = actual.clone().add_map(map);
        Ok(())
    })
    .unwrap();
    same_union(
        &actual,
        expected_flow.may_dependence(),
        "access coscheduled callback",
    );
}
