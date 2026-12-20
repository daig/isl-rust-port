use super::{
    run_oracle,
    stage4b::{Tree, set, union_map, union_set},
};
use isl::{Context, ScheduleAlgorithm, ScheduleConstraints, ScheduleConstraintsData};
use std::path::{Path, PathBuf};

pub(super) fn configure(ctx: &Context, option: &str) {
    match option {
        "--schedule-whole-component" => ctx.set_schedule_whole_component(true),
        "--no-schedule-whole-component" => ctx.set_schedule_whole_component(false),
        "--schedule-maximize-coincidence" => ctx.set_schedule_maximize_coincidence(true),
        "--no-schedule-maximize-coincidence" => ctx.set_schedule_maximize_coincidence(false),
        "--schedule-outer-coincidence" => ctx.set_schedule_outer_coincidence(true),
        "--schedule-algorithm=feautrier" => {
            ctx.set_schedule_algorithm(ScheduleAlgorithm::Feautrier);
        }
        _ => {
            let (name, value) = option.split_once('=').expect("scheduler option");
            let value = value.parse().expect("scheduler value");
            match name {
                "--schedule-max-coefficient" => ctx.set_schedule_max_coefficient(value),
                "--schedule-max-constant-term" => ctx.set_schedule_max_constant_term(value),
                _ => panic!("unrecognized scheduler option {option}"),
            }
        }
    }
}

fn benchmark(path: &Path, options: &[&str]) -> Result<(), String> {
    let reference = path.with_extension("st");
    let arguments = [
        "STAGE4C",
        "benchmark",
        path.to_str().unwrap(),
        reference.to_str().unwrap(),
    ]
    .into_iter()
    .chain(options.iter().copied())
    .map(str::to_owned)
    .collect::<Vec<_>>();
    let result = run_oracle(&arguments);
    let ctx = Context::new();
    for option in options {
        configure(&ctx, option);
    }
    let mut lines = result.lines();
    let constraints = read_constraints(&ctx, &mut lines);
    let expected = Tree::read(&ctx, &mut lines).schedule();
    let expected_map = union_map(&ctx, &mut lines);
    assert!(lines.next().is_none());
    let schedule = constraints
        .clone()
        .compute_schedule()
        .map_err(|e| e.to_string())?;
    let map = schedule.map().map_err(|e| e.to_string())?;
    let domain = constraints
        .domain()
        .clone()
        .intersect_params(constraints.context().clone())
        .unwrap();
    let total = map.clone().intersect_domain(domain.clone()).unwrap();
    if !total.clone().domain().unwrap().is_equal(&domain).unwrap()
        || total
            .entries()
            .any(|statement| !statement.is_injective().unwrap())
    {
        return Err("schedule is incomplete or noninjective within a statement".into());
    }
    let validity = constraints
        .validity()
        .clone()
        .intersect_domain(domain.clone())
        .unwrap()
        .intersect_range(domain)
        .unwrap();
    let scheduled = validity
        .clone()
        .apply_domain(map.clone())
        .unwrap()
        .apply_range(map.clone())
        .unwrap();
    if !scheduled
        .is_subset(
            scheduled
                .clone()
                .domain()
                .unwrap()
                .lex_le_union_set(scheduled.clone().range().unwrap())
                .unwrap(),
        )
        .unwrap()
    {
        return Err("validity dependence is backward".into());
    }
    if !band_properties_hold(&schedule, &constraints, &validity) {
        return Err("band distances violate permutability or coincidence".into());
    }
    if !schedule.plain_is_equal(&expected).unwrap() || !map.is_equal(&expected_map).unwrap() {
        return Err(format!(
            "different schedule tree (maps equal: {})\nRust\n{}\nC\n{}",
            map.is_equal(&expected_map).unwrap(),
            shape(&schedule),
            shape(&expected)
        ));
    }
    Ok(())
}

fn band_properties_hold(
    schedule: &isl::Schedule,
    constraints: &ScheduleConstraints,
    validity: &isl::UnionMap,
) -> bool {
    schedule
        .root()
        .every_descendant(|node| {
            if node.kind() != isl::ScheduleNodeKind::Band || node.band_n_member() == 0 {
                return Ok(true);
            }
            let prefix = node.prefix_schedule_relation().unwrap();
            let same_prefix = prefix.clone().apply_range(prefix.reverse().unwrap());
            let band = node.band_partial_schedule_union_map().unwrap();
            let distances = |relation: isl::UnionMap| {
                relation
                    .intersect(same_prefix.clone().unwrap())
                    .unwrap()
                    .apply_domain(band.clone())
                    .unwrap()
                    .apply_range(band.clone())
                    .unwrap()
                    .deltas()
                    .unwrap()
            };
            let permutable = !node.band_is_permutable()
                || distances(validity.clone()).entries().all(|set| {
                    let mut nonnegative = isl::Set::universe(set.set_space());
                    for i in 0..node.band_n_member() {
                        nonnegative = nonnegative.lower_bound_val(isl::SetDim::Set, i, 0).unwrap();
                    }
                    set.is_subset(&nonnegative).unwrap()
                });
            Ok(permutable
                && distances(constraints.coincidence().clone())
                    .entries()
                    .all(|set| {
                        let mut equal = isl::Set::universe(set.set_space());
                        for i in 0..node.band_n_member() {
                            if node.band_member_is_coincident(i) {
                                equal = equal.fix_val(isl::SetDim::Set, i, 0).unwrap();
                            }
                        }
                        set.is_subset(&equal).unwrap()
                    }))
        })
        .unwrap()
}

fn shape(schedule: &isl::Schedule) -> String {
    let mut result = Vec::new();
    let _ = schedule.walk_top_down::<()>(|node| {
        let label = match node.kind() {
            isl::ScheduleNodeKind::Band => format!(
                "{:?} {:?}",
                node.band_is_permutable(),
                (0..node.band_n_member())
                    .map(|i| node.band_member_is_coincident(i))
                    .collect::<Vec<_>>(),
            ),
            isl::ScheduleNodeKind::Filter => format!(
                "{:?}",
                node.filter_set()
                    .entries()
                    .map(|s| s
                        .space()
                        .tuple_name(isl::SpaceTuple::Set)
                        .unwrap_or("_")
                        .to_owned())
                    .collect::<Vec<_>>()
            ),
            _ => String::new(),
        };
        result.push(format!(
            "{}{:?} {label}",
            " ".repeat(node.depth()),
            node.kind()
        ));
        std::ops::ControlFlow::Continue(isl::Walk::Descend)
    });
    result.join("\n")
}

#[test]
fn upstream_schedule_benchmarks() {
    let root = std::env::var_os("ISL_SOURCE_ROOT").map_or_else(
        || PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(".."),
        PathBuf::from,
    );
    let mut benchmarks = std::fs::read_dir(root.join("test_inputs/schedule"))
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "sc"))
        .collect::<Vec<_>>();
    benchmarks.sort();
    assert_eq!(benchmarks.len(), 21);
    let mut failures = Vec::new();
    for path in benchmarks {
        let text = std::fs::read_to_string(&path).unwrap();
        let flags = text
            .lines()
            .filter_map(|line| line.split_once("OPTIONS:"))
            .flat_map(|(_, options)| options.split_whitespace())
            .collect::<Vec<_>>();
        for whole in [
            "--schedule-whole-component",
            "--no-schedule-whole-component",
        ] {
            let options = std::iter::once(whole)
                .chain(flags.iter().copied())
                .collect::<Vec<_>>();
            if let Err(error) = benchmark(&path, &options) {
                failures.push(format!(
                    "{} {whole} {error}",
                    path.file_name().unwrap().to_string_lossy()
                ));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn upstream_scheduler_unit_fixtures() {
    let mut failures = Vec::new();
    for whole in ["0", "1"] {
        let output = run_oracle(&["STAGE4C", "upstream", whole].map(str::to_owned));
        let mut lines = output.lines();
        let mut count = 0;
        while let Some(case) = lines.next() {
            assert_eq!(case, "case");
            count += 1;
            let flags = lines
                .next()
                .unwrap()
                .split_whitespace()
                .map(|v| v.parse::<i32>().unwrap())
                .collect::<Vec<_>>();
            let ctx = Context::new();
            ctx.set_schedule_whole_component(flags[0] != 0);
            ctx.set_schedule_algorithm(if flags[1] == ScheduleAlgorithm::Feautrier as i32 {
                ScheduleAlgorithm::Feautrier
            } else {
                ScheduleAlgorithm::Isl
            });
            ctx.set_schedule_parametric(flags[2] != 0);
            ctx.set_schedule_maximize_coincidence(flags[3] != 0);
            ctx.set_schedule_outer_coincidence(flags[4] != 0);
            ctx.set_schedule_treat_coalescing(flags[5] != 0);
            ctx.set_schedule_separate_components(flags[6] != 0);
            let constraints = read_constraints(&ctx, &mut lines);
            let expected = Tree::read(&ctx, &mut lines).schedule();
            let expected_map = union_map(&ctx, &mut lines);
            let matched = constraints.compute_schedule().and_then(|schedule| {
                let matched = (
                    schedule.plain_is_equal(&expected).unwrap(),
                    schedule.map()?.is_equal(&expected_map)?,
                );
                if matched != (true, true) {
                    eprintln!("C\n{}\nRust\n{}", shape(&expected), shape(&schedule));
                    for (label, schedule) in [("C", &expected), ("Rust", &schedule)] {
                        let _ = schedule.walk_top_down::<()>(|node| {
                            if node.kind() == isl::ScheduleNodeKind::Band {
                                for coordinate in node.band_partial_schedule().iter() {
                                    for piece in coordinate.entries() {
                                        for (_, aff) in piece.pieces() {
                                            let row = aff.coefficients().unwrap();
                                            eprintln!(
                                                "{label} {:?} {:?}",
                                                aff.local_space()
                                                    .space()
                                                    .tuple_name(isl::SpaceTuple::Set),
                                                (0..row.len())
                                                    .map(|i| row.element(i).to_i64())
                                                    .collect::<Vec<_>>()
                                            );
                                        }
                                    }
                                }
                            }
                            std::ops::ControlFlow::Continue(isl::Walk::Descend)
                        });
                    }
                }
                Ok(matched)
            });
            if matched != Ok((true, true)) {
                failures.push(format!("whole={whole} case {count} {matched:?}"));
            }
        }
        assert!(count >= 20, "missing upstream scheduler fixtures");
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn upstream_grouping_fixtures() {
    let output = run_oracle(&["STAGE4C", "group"].map(str::to_owned));
    let mut lines = output.lines();
    let mut count = 0;
    while let Some(case) = lines.next() {
        assert_eq!(case, "group");
        count += 1;
        let ctx = Context::new();
        let id = ctx.id(lines.next().unwrap());
        let depth = lines.next().unwrap().parse().unwrap();
        let path: Vec<usize> = (0..depth)
            .map(|_| lines.next().unwrap().parse().unwrap())
            .collect();
        let schedule = Tree::read(&ctx, &mut lines).schedule();
        let expected = Tree::read(&ctx, &mut lines).schedule();
        let expected_map = union_map(&ctx, &mut lines);
        let expected_expansion = union_map(&ctx, &mut lines);
        let expected_contraction = union_map(&ctx, &mut lines);
        let node = path
            .into_iter()
            .fold(schedule.root(), isl::ScheduleNode::child)
            .group(id)
            .unwrap();
        let result = node.schedule();
        assert!(
            result.map().unwrap().is_equal(&expected_map).unwrap(),
            "group {count} map"
        );
        let subtree = result.root().first_child();
        assert!(
            subtree
                .subtree_expansion()
                .unwrap()
                .is_equal(&expected_expansion)
                .unwrap()
        );
        let contraction =
            isl::UnionMap::from_union_pw_multi_aff(subtree.subtree_contraction().unwrap());
        assert!(
            contraction
                .unwrap()
                .is_equal(&expected_contraction)
                .unwrap()
        );
        assert!(
            result.plain_is_equal(&expected).unwrap(),
            "group {count} tree"
        );
    }
    assert_eq!(count, 3);
}

#[test]
fn upstream_tiling_fixtures() {
    let output = run_oracle(&["STAGE4C", "tile"].map(str::to_owned));
    let mut lines = output.lines();
    for scale in [false, true, false, true] {
        let flags = lines.next().unwrap();
        let (c_scale, shift) = flags.split_once(' ').unwrap();
        assert_eq!(c_scale == "1", scale);
        let ctx = Context::new();
        ctx.set_tile_scale_tile_loops(scale);
        ctx.set_tile_shift_point_loops(shift == "1");
        let input = Tree::read(&ctx, &mut lines).schedule();
        let expected = Tree::read(&ctx, &mut lines).schedule();
        let expected_map = union_map(&ctx, &mut lines);
        let sizes = isl::MultiVal::from_iter(
            isl::SetSpace::anonymous(&ctx, 0, 2),
            [ctx.val(32), ctx.val(32)],
        );
        let result = input.root().first_child().band_tile(sizes).unwrap();
        assert!(
            result
                .schedule()
                .map()
                .unwrap()
                .is_equal(&expected_map)
                .unwrap(),
            "{flags} tile map"
        );
        assert!(
            result.schedule().plain_is_equal(&expected).unwrap(),
            "{flags} tile tree"
        );
    }
    assert!(lines.next().is_none());
}

const BAND: &str = r#"{ domain: "[n] -> { A[i,j] : 0 <= i < n and j = 2i; B[i] : 0 <= i < n }",
  child: { schedule: "[n] -> [{ A[i,j] -> [i]; B[i] -> [i] }, { A[i,j] -> [j]; B[i] -> [2i] }]",
    permutable: 1, coincident: [1, 0], options: "{ unroll[0]; atomic[1] }" } }"#;

const ISOLATED: &str = r#"{ domain: "{ A[i,j] : 0 <= i,j < 8 }",
  child: { schedule: "[{ A[i,j] -> [i] }, { A[i,j] -> [j] }]", options: 
    "{ isolate[[] -> [i,j]] : 0 <= i,j < 4; unroll[0]; [isolate[] -> atomic[1]] }" } }"#;

const BRANCHED: &str = r#"{ domain: "{ A[i]; B[i]; C[i] }", child: { sequence: [
  { filter: "{ A[i]; B[i] }", child: { sequence: [
    { filter: "{ A[i] }" }, { filter: "{ B[i] }" } ] } },
  { filter: "{ C[i] }" } ] } }"#;

const NESTED: &str = r#"{ domain: "{ A[i]; B[i] }", child: {
  schedule: "[{ A[i] -> [i]; B[i] -> [i] }]", child: { sequence: [
    { filter: "{ A[i] }" }, { filter: "{ B[i] }" } ] } } }"#;

const NO_BAND: &str = r#"{ domain: "{ A[i] : 0 <= i < 8 }" }"#;
const OTHER: &str =
    r#"{ domain: "{ D[i] : 0 <= i < 8 }", child: { schedule: "[{ D[i] -> [i] }]" } }"#;

#[test]
fn tree_and_band_transforms_match_c() {
    let group_expansion =
        r#"{ domain: "{ A[i,j] : 0 <= i,j < 8 }", child: { schedule: "[{ A[i,j] -> [j] }]" } }"#;
    let cases = [
        ("scale", BAND, "0", "{ [2,3] }", ""),
        ("scale-down", BAND, "0", "{ [2,3] }", ""),
        ("mod", BAND, "0", "{ [2,3] }", ""),
        (
            "shift",
            BAND,
            "0",
            "[n] -> [{ A[i,j] -> [1]; B[i] -> [1] }, { A[i,j] -> [2]; B[i] -> [2] }]",
            "",
        ),
        ("split", BAND, "0", "0", ""),
        ("split", BAND, "0", "1", ""),
        ("split", BAND, "0", "2", ""),
        ("split", ISOLATED, "0", "1", ""),
        ("tile-isolate", ISOLATED, "0", "{ [2,3] }", ""),
        ("sink", NESTED, "0", "", ""),
        ("gist", BAND, "0", "[n] -> { A[i,j] : j = 2i; B[i] }", ""),
        ("cut", NESTED, "0", "", ""),
        ("delete", NESTED, "0", "", ""),
        (
            "insert-filter",
            r#"{ domain: "{ A[i] : 0 <= i < 8 }", child: { filter: "{ A[i] : i >= 2 }" } }"#,
            "0",
            "{ A[i] : i < 6 }",
            "",
        ),
        (
            "insert-sequence",
            BAND,
            "0",
            "[n] -> { A[i,j] }",
            "[n] -> { B[i] }",
        ),
        ("insert-set", NESTED, "0", "{ A[i] }", "{ B[i] }"),
        ("order-before", BAND, "0", "[n] -> { A[i,j] }", ""),
        ("order-after", BAND, "0", "[n] -> { B[i] }", ""),
        ("order-before", BRANCHED, "000", "{ A[i] }", ""),
        ("graft-before", NO_BAND, "0", OTHER, ""),
        ("graft-after", NESTED, "0", OTHER, ""),
        ("splice", BRANCHED, "0", "0", ""),
        ("splice-all", BRANCHED, "0", "", ""),
        ("sequence", BRANCHED, "", OTHER, ""),
        ("set", BRANCHED, "", OTHER, ""),
        (
            "intersect",
            BRANCHED,
            "",
            "{ A[i] : i >= 0; B[i]; C[i] : false }",
            "",
        ),
        (
            "intersect",
            r#"{ domain: "{ A[i]; B[] }", child: { sequence:
              [{ filter: "{ A[i] }" }, { filter: "{ B[] }" }] } }"#,
            "",
            "[n] -> { A[i] : 0 <= i < n; B[] }",
            "",
        ),
        ("gist-params", BAND, "", "[n] -> { : n >= 0 }", ""),
        (
            "pullback",
            NESTED,
            "",
            "{ X[i] -> A[i + 1]; Y[i] -> B[2i] }",
            "",
        ),
        ("expand", NO_BAND, "", "{ A[i,j] -> A[i] }", group_expansion),
    ];
    for (op, tree, path, argument, extra) in cases {
        check_transform(op, tree, path, argument, extra);
    }
}

#[allow(
    clippy::too_many_lines,
    reason = "One dispatch table for all C oracle tree transforms"
)]
fn check_transform(op: &str, tree: &str, path: &str, argument: &str, extra: &str) {
    let output =
        run_oracle(&["STAGE4C", "transform", op, tree, path, argument, extra].map(str::to_owned));
    let ctx = Context::new();
    let mut lines = output.lines();
    let input = Tree::read(&ctx, &mut lines).schedule();
    let mut node = input.root();
    for index in path.bytes() {
        node = node.child(usize::from(index - b'0'));
    }
    let factors = || {
        isl::MultiVal::from_iter(
            isl::SetSpace::anonymous(&ctx, 0, 2),
            [ctx.val(2), ctx.val(3)],
        )
    };
    let result = match op {
        "scale" => node.band_scale(factors()).unwrap(),
        "scale-down" => node.band_scale_down(factors()).unwrap(),
        "mod" => node.band_mod(factors()).unwrap(),
        "shift" => node
            .band_shift(super::stage4b::multi(&ctx, &mut lines))
            .unwrap(),
        "split" => node.band_split(argument.parse().unwrap()).unwrap(),
        "tile-isolate" => {
            assert_eq!(lines.next(), Some("rejected"));
            assert!(matches!(
                node.band_tile(factors()),
                Err(isl::ScheduleError::AnchoredBandTransform)
            ));
            return;
        }
        "sink" => node.band_sink().unwrap(),
        "gist" => node.band_gist(union_set(&ctx, &mut lines)).unwrap(),
        "cut" => node.cut().unwrap(),
        "delete" => node.delete().unwrap(),
        "insert-filter" => node.insert_filter(union_set(&ctx, &mut lines)).unwrap(),
        "insert-sequence" => {
            let first = union_set(&ctx, &mut lines);
            let second = union_set(&ctx, &mut lines);
            node.insert_sequence([first, second]).unwrap()
        }
        "insert-set" => {
            let first = union_set(&ctx, &mut lines);
            let second = union_set(&ctx, &mut lines);
            node.insert_set([first, second]).unwrap()
        }
        "splice" => node
            .sequence_splice_child(argument.parse().unwrap())
            .unwrap(),
        "splice-all" => node.sequence_splice_children().unwrap(),
        "order-before" => node.order_before(union_set(&ctx, &mut lines)).unwrap(),
        "order-after" => node.order_after(union_set(&ctx, &mut lines)).unwrap(),
        "graft-before" => node
            .graft_before(Tree::read(&ctx, &mut lines).schedule().root())
            .unwrap(),
        "graft-after" => node
            .graft_after(Tree::read(&ctx, &mut lines).schedule().root())
            .unwrap(),
        "sequence" => input
            .sequence(Tree::read(&ctx, &mut lines).schedule())
            .unwrap()
            .root(),
        "set" => input
            .set(Tree::read(&ctx, &mut lines).schedule())
            .unwrap()
            .root(),
        "intersect" => input
            .intersect_domain(union_set(&ctx, &mut lines))
            .unwrap()
            .root(),
        "gist-params" => input
            .gist_domain_params(set(&ctx, &mut lines))
            .unwrap()
            .root(),
        "pullback" => input
            .pullback_union_pw_multi_aff(
                union_map(&ctx, &mut lines)
                    .as_union_pw_multi_aff()
                    .unwrap()
                    .unwrap(),
            )
            .unwrap()
            .root(),
        "expand" => input
            .expand(
                union_map(&ctx, &mut lines)
                    .as_union_pw_multi_aff()
                    .unwrap()
                    .unwrap(),
                Tree::read(&ctx, &mut lines).schedule(),
            )
            .unwrap()
            .root(),
        _ => unreachable!("supported C transform"),
    };
    let expected = Tree::read(&ctx, &mut lines).schedule();
    let result = result.schedule();
    assert!(
        result.plain_is_equal(&expected).unwrap(),
        "{op} {path} {argument}\nRust\n{}\nC\n{}",
        shape(result),
        shape(&expected)
    );
    if !op.starts_with("graft-") {
        assert!(
            result
                .map()
                .unwrap()
                .is_equal(union_map(&ctx, &mut lines))
                .unwrap(),
            "{op} map"
        );
    }
    assert!(lines.next().is_none());
}

#[test]
fn schedule_constraints_apply_preserves_tags() {
    let text = r#"{
        domain: "[n] -> { S[i] : 0 <= i <= n; T[j] : 0 <= j <= n }",
        context: "[n] -> { : n >= 0 }",
        validity: "[n] -> { S[i] -> T[i] : i < n }",
        proximity: "{ S[i] -> S[i+1] }",
        coincidence: "{ S[i] -> T[i] }",
        condition: "{ [S[i] -> A[]] -> [T[i] -> B[]]; T[i] -> T[i+1] }",
        conditional_validity: "{ [T[i] -> B[]] -> [S[i+1] -> A[]]; T[i] -> S[i+1] }" }"#;
    let mapping = "[p] -> { S[i] -> X[i+p]; T[i] -> Y[2i] }";
    let output = run_oracle(&["STAGE4C", "constraints-apply", text, mapping].map(str::to_owned));
    let ctx = Context::new();
    let mut lines = output.lines();
    let input = read_constraints(&ctx, &mut lines);
    let mapping = union_map(&ctx, &mut lines);
    let expected = read_constraints(&ctx, &mut lines);
    let applied = input.apply(mapping).unwrap();
    assert!(applied.domain().is_equal(expected.domain()).unwrap());
    assert_eq!(applied.context().space(), expected.context().space());
    assert!(applied.context().is_equal(expected.context()).unwrap());
    for (a, b) in [
        (applied.validity(), expected.validity()),
        (applied.proximity(), expected.proximity()),
        (applied.coincidence(), expected.coincidence()),
        (applied.condition(), expected.condition()),
        (
            applied.conditional_validity(),
            expected.conditional_validity(),
        ),
    ] {
        assert!(a.is_equal(b).unwrap());
    }
    assert!(lines.next().is_none());
}

pub(super) fn read_constraints(
    ctx: &Context,
    lines: &mut std::str::Lines<'_>,
) -> ScheduleConstraints {
    ScheduleConstraints::new(ScheduleConstraintsData {
        domain: union_set(ctx, lines),
        context: set(ctx, lines),
        validity: union_map(ctx, lines),
        proximity: union_map(ctx, lines),
        coincidence: union_map(ctx, lines),
        condition: union_map(ctx, lines),
        conditional_validity: union_map(ctx, lines),
    })
}
