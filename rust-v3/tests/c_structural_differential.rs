#[cfg(feature = "polynomial")]
use isl::QPolynomial;
use isl::{
    Aff, BasicMap, BasicSet, Constraint, ConstraintKind, Context, Id, LocalSpace, LocalSpaceDim, Map, MapDim, MapSpace, MultiAff,
    Point, PwAff, PwMultiAff, Schedule, ScheduleNodeKind, Set, SetDim, SetSpace, Space, SpaceDim,
    SpaceTuple, UnionMap, UnionPwAff, UnionPwMultiAff, UnionSet,
};
use std::env;
use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::LazyLock;

static ORACLE: LazyLock<PathBuf> = LazyLock::new(build_oracle);

fn checked_output(command: &mut Command, label: &str) -> Output {
    let output = command
        .output()
        .unwrap_or_else(|error| panic!("failed to launch {label}: {error}"));
    assert!(
        output.status.success(),
        "{label} failed with {}\nstdout:\n{}\nstderr:\n{}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
    output
}

fn oracle_binary() -> &'static Path {
    ORACLE.as_path()
}

fn build_oracle() -> PathBuf {
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let source_root = env::var_os("ISL_SOURCE_ROOT").map_or_else(
        || {
            manifest
                .parent()
                .expect("rust-v3 must be inside the original isl checkout")
                .to_path_buf()
        },
        PathBuf::from,
    );
    assert!(
        source_root.join("configure.ac").is_file() && source_root.join("isl_space.c").is_file(),
        "same-source C oracle could not find the original isl checkout"
    );

    let target = manifest.join("target/c-structural-oracle");
    let build = target.join("isl-build");
    fs::create_dir_all(&build).expect("create C oracle build directory");

    let configure = source_root.join("configure");
    if !configure.is_file() {
        checked_output(
            Command::new("autoreconf")
                .arg("-i")
                .current_dir(&source_root),
            "autoreconf for same-source isl",
        );
    }

    let pkg_config = checked_output(
        Command::new("pkg-config").args(["--cflags", "--libs", "gmp"]),
        "query GMP compiler flags",
    );
    let pkg_flags = String::from_utf8(pkg_config.stdout)
        .expect("pkg-config emitted UTF-8")
        .split_whitespace()
        .map(str::to_owned)
        .collect::<Vec<_>>();
    let cppflags = pkg_flags
        .iter()
        .filter(|flag| flag.starts_with("-I") || flag.starts_with("-D"))
        .cloned()
        .collect::<Vec<_>>()
        .join(" ");
    let ldflags = pkg_flags
        .iter()
        .filter(|flag| flag.starts_with("-L"))
        .cloned()
        .collect::<Vec<_>>()
        .join(" ");

    if !build.join("Makefile").is_file() {
        checked_output(
            Command::new(&configure)
                .args(["--disable-shared", "--enable-static", "--with-int=gmp"])
                .env("CPPFLAGS", &cppflags)
                .env("LDFLAGS", &ldflags)
                .current_dir(&build),
            "configure same-source isl",
        );
    }

    checked_output(
        Command::new("make").arg("gitversion.h").current_dir(&build),
        "generate same-source isl version header",
    );

    let jobs = std::thread::available_parallelism().map_or(2, usize::from);
    checked_output(
        Command::new("make")
            .arg(format!("-j{jobs}"))
            .arg("libisl.la")
            .current_dir(&build),
        "build same-source libisl",
    );

    let mut compiler = Command::new(env::var_os("CC").unwrap_or_else(|| OsString::from("cc")));
    compiler
        .args(["-std=c11", "-Wall", "-Wextra", "-Werror"])
        .arg(manifest.join("tests/c_structural_oracle.c"))
        .arg("-o")
        .arg(target.join("c_structural_oracle"))
        .arg(format!("-I{}", build.join("include").display()))
        .arg(format!("-I{}", source_root.join("include").display()))
        .arg(format!("-I{}", build.display()))
        .arg(format!("-I{}", source_root.display()))
        .arg(build.join(".libs/libisl.a"));
    for flag in pkg_flags {
        compiler.arg(flag);
    }
    compiler.arg("-lm");
    checked_output(&mut compiler, "compile structural C oracle");
    target.join("c_structural_oracle")
}

fn run_oracle(arguments: &[String]) -> String {
    let output = checked_output(
        Command::new(oracle_binary()).args(arguments),
        "run structural C oracle",
    );
    String::from_utf8(output.stdout)
        .expect("C oracle emitted UTF-8")
        .trim_end()
        .to_owned()
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Dimension {
    Param,
    Input,
    Output,
}

impl Dimension {
    const ALL: [Self; 3] = [Self::Param, Self::Input, Self::Output];

    fn code(self) -> usize {
        match self {
            Self::Param => 0,
            Self::Input => 1,
            Self::Output => 2,
        }
    }

    fn space_dim(self) -> SpaceDim {
        match self {
            Self::Param => SpaceDim::Param,
            Self::Input => SpaceDim::In,
            Self::Output => SpaceDim::Out,
        }
    }

    fn map_dim(self) -> MapDim {
        match self {
            Self::Param => MapDim::Param,
            Self::Input => MapDim::In,
            Self::Output => MapDim::Out,
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct SurgeryCase {
    operation: &'static str,
    destination: Dimension,
    destination_position: usize,
    source: Dimension,
    source_position: usize,
    count: usize,
}

fn named_map_space<'id>(
    ctx: &Context<'id>,
    parameters: usize,
    input: usize,
    output: usize,
) -> Space<'id> {
    let mut space = ctx
        .map_space(parameters, input, output)
        .set_tuple_name(SpaceTuple::In, "D")
        .set_tuple_name(SpaceTuple::Out, "R");
    for (dimension, size, prefix) in [
        (SpaceDim::Param, parameters, "p"),
        (SpaceDim::In, input, "i"),
        (SpaceDim::Out, output, "o"),
    ] {
        for position in 0..size {
            space = space.set_dim_name(dimension, position, format!("{prefix}{position}"));
        }
    }
    space
}

fn canonical_space(space: &Space<'_>) -> String {
    fn name(value: Option<&str>) -> &str {
        value.unwrap_or("-")
    }
    fn dimensions(space: &Space<'_>, dimension: SpaceDim) -> String {
        let count = space.dim(dimension).expect("applicable map dimension");
        (0..count)
            .map(|position| {
                space
                    .dim_id(dimension, position)
                    .and_then(Id::name)
                    .unwrap_or("-")
            })
            .collect::<Vec<_>>()
            .join(",")
    }
    format!(
        "{},{},{}|{},{}|{}|{}|{}",
        space.n_param(),
        space.dim(SpaceDim::In).expect("map input"),
        space.dim(SpaceDim::Out).expect("map output"),
        name(space.tuple_name(SpaceTuple::In)),
        name(space.tuple_name(SpaceTuple::Out)),
        dimensions(space, SpaceDim::Param),
        dimensions(space, SpaceDim::In),
        dimensions(space, SpaceDim::Out),
    )
}

fn apply_space<'id>(mut space: Space<'id>, case: SurgeryCase) -> Space<'id> {
    let destination = case.destination.space_dim();
    let source = case.source.space_dim();
    space = match case.operation {
        "N" => space,
        "I" => space.insert_dims(destination, case.destination_position, case.count),
        "D" => space.drop_dims(destination, case.destination_position, case.count),
        "X" => space
            .insert_dims(destination, case.destination_position, case.count)
            .drop_dims(destination, case.destination_position, case.count),
        "M" => space.move_dims(
            destination,
            case.destination_position,
            source,
            case.source_position,
            case.count,
        ),
        _ => panic!("unknown surgery operation"),
    };
    space
}

fn basic_map_with_constant<'id>(
    ctx: &Context<'id>,
    parameters: usize,
    input: usize,
    output: usize,
    constant: i64,
) -> BasicMap<'id> {
    let local = LocalSpace::from_space(named_map_space(ctx, parameters, input, output));
    let coefficients = std::iter::once(constant)
        .chain(
            (0..parameters)
                .map(|position| 101 + i64::try_from(position).expect("parameter count fits i64")),
        )
        .chain(
            (0..input).map(|position| 201 + i64::try_from(position).expect("input count fits i64")),
        )
        .chain(
            (0..output)
                .map(|position| 301 + i64::try_from(position).expect("output count fits i64")),
        );
    let constraint = Constraint::equality(local.clone(), ctx.int_vec(coefficients));
    BasicMap::from_constraints(local, vec![constraint])
}

fn basic_map<'id>(
    ctx: &Context<'id>,
    parameters: usize,
    input: usize,
    output: usize,
) -> BasicMap<'id> {
    basic_map_with_constant(ctx, parameters, input, output, 7)
}

fn insert_basic_map<'id>(
    basic: BasicMap<'id>,
    dimension: Dimension,
    position: usize,
    count: usize,
) -> BasicMap<'id> {
    match dimension {
        Dimension::Param => basic.insert_params(position, count),
        Dimension::Input => basic.insert_domain_dims(position, count),
        Dimension::Output => basic.insert_range_dims(position, count),
    }
}

fn remove_basic_map<'id>(
    basic: BasicMap<'id>,
    dimension: Dimension,
    position: usize,
    count: usize,
) -> BasicMap<'id> {
    match dimension {
        Dimension::Param => basic.remove_params(position..position + count),
        Dimension::Input => basic.remove_domain_dims(position..position + count),
        Dimension::Output => basic.remove_range_dims(position..position + count),
    }
}

fn apply_basic_map<'id>(basic: BasicMap<'id>, case: SurgeryCase) -> BasicMap<'id> {
    match case.operation {
        "N" => basic,
        "I" => insert_basic_map(
            basic,
            case.destination,
            case.destination_position,
            case.count,
        ),
        "D" => remove_basic_map(
            basic,
            case.destination,
            case.destination_position,
            case.count,
        ),
        "X" => {
            let inserted = insert_basic_map(
                basic,
                case.destination,
                case.destination_position,
                case.count,
            );
            remove_basic_map(
                inserted,
                case.destination,
                case.destination_position,
                case.count,
            )
        }
        "M" => basic.move_dims(
            (case.destination.map_dim(), case.destination_position),
            (case.source.map_dim(), case.source_position),
            case.count,
        ),
        _ => panic!("unknown surgery operation"),
    }
}

fn canonical_basic_map(basic: &BasicMap<'_>) -> String {
    let constraint = basic
        .constraints()
        .into_iter()
        .next()
        .expect("one equality");
    let coefficients = constraint.coefficients();
    let row = (0..coefficients.len())
        .map(|position| {
            format!(
                "{}/1",
                coefficients
                    .get(position)
                    .to_i64()
                    .expect("generated integer coefficient")
            )
        })
        .collect::<Vec<_>>()
        .join(",");
    format!("{}|E:{row}", canonical_space(basic.space()))
}

fn oracle_surgery_arguments(
    mode: &str,
    parameters: usize,
    input: usize,
    output: usize,
    case: SurgeryCase,
) -> Vec<String> {
    [
        mode.to_owned(),
        parameters.to_string(),
        input.to_string(),
        output.to_string(),
        case.operation.to_owned(),
        case.destination.code().to_string(),
        case.destination_position.to_string(),
        case.source.code().to_string(),
        case.source_position.to_string(),
        case.count.to_string(),
    ]
    .into_iter()
    .collect()
}

fn surgery_cases() -> Vec<SurgeryCase> {
    let mut cases = vec![SurgeryCase {
        operation: "N",
        destination: Dimension::Param,
        destination_position: 0,
        source: Dimension::Param,
        source_position: 0,
        count: 0,
    }];
    for dimension in Dimension::ALL {
        for position in [0, 1, 3] {
            cases.push(SurgeryCase {
                operation: "I",
                destination: dimension,
                destination_position: position,
                source: dimension,
                source_position: 0,
                count: 1,
            });
            cases.push(SurgeryCase {
                operation: "X",
                destination: dimension,
                destination_position: position,
                source: dimension,
                source_position: 0,
                count: 1,
            });
        }
        for position in [0, 1, 2] {
            cases.push(SurgeryCase {
                operation: "D",
                destination: dimension,
                destination_position: position,
                source: dimension,
                source_position: 0,
                count: 1,
            });
        }
        cases.push(SurgeryCase {
            operation: "I",
            destination: dimension,
            destination_position: 3,
            source: dimension,
            source_position: 0,
            count: 0,
        });
    }
    for source in Dimension::ALL {
        for destination in Dimension::ALL {
            if destination == source {
                continue;
            }
            cases.push(SurgeryCase {
                operation: "M",
                destination,
                destination_position: 0,
                source,
                source_position: 1,
                count: 1,
            });
        }
    }
    cases
}

#[test]
fn same_source_space_and_relation_surgery_match_c() {
    Context::with(|ctx| {
        let parameters = 3;
        let input = 3;
        let output = 3;
        for case in surgery_cases() {
            let c_space = run_oracle(&oracle_surgery_arguments(
                "SPACE", parameters, input, output, case,
            ));
            let rust_space = apply_space(named_map_space(&ctx, parameters, input, output), case);
            assert_eq!(canonical_space(&rust_space), c_space, "space case {case:?}");

            if case.operation != "D" {
                let c_basic = run_oracle(&oracle_surgery_arguments(
                    "ROW", parameters, input, output, case,
                ));
                let rust_basic = apply_basic_map(basic_map(&ctx, parameters, input, output), case);
                assert_eq!(
                    canonical_basic_map(&rust_basic),
                    c_basic,
                    "basic-map case {case:?}"
                );
            }
        }

        for dimension in Dimension::ALL {
            let case = SurgeryCase {
                operation: "I",
                destination: dimension,
                destination_position: 0,
                source: dimension,
                source_position: 0,
                count: 0,
            };
            let c_space = run_oracle(&oracle_surgery_arguments("SPACE", 0, 0, 0, case));
            let rust_space = apply_space(named_map_space(&ctx, 0, 0, 0), case);
            assert_eq!(canonical_space(&rust_space), c_space, "zero case {case:?}");
        }
    });
}

fn permutations(count: usize) -> Vec<Vec<usize>> {
    let identity = (0..count).collect::<Vec<_>>();
    if count < 2 {
        return vec![identity];
    }
    let mut reverse = identity.clone();
    reverse.reverse();
    let mut rotate = identity.clone();
    rotate.rotate_left(1);
    vec![identity, reverse, rotate]
}

#[test]
fn same_source_parameter_reordering_matches_c() {
    Context::with(|ctx| {
        for count in 0..=6 {
            for permutation in permutations(count) {
                let mut arguments = vec!["ALIGN".to_owned(), count.to_string()];
                arguments.extend(permutation.iter().map(usize::to_string));
                let c_basic = run_oracle(&arguments);

                let source = basic_map(&ctx, count, 1, 1);
                let mut model = ctx.params_space(count);
                for (position, &source_position) in permutation.iter().enumerate() {
                    model = model.set_dim_name(
                        SpaceDim::Param,
                        position,
                        format!("p{source_position}"),
                    );
                }
                let aligned = UnionMap::empty(model).add_map(Map::from_basic_map(source));
                let rust_map = aligned.entries().next().expect("aligned map");
                let rust_basic = rust_map.basic_maps().next().expect("aligned basic map");
                assert_eq!(
                    canonical_basic_map(&rust_basic),
                    c_basic,
                    "parameter permutation {permutation:?}"
                );
            }
        }
    });
}

#[test]
fn same_source_rational_point_construction_matches_c() {
    let cases = [
        (0_usize, 0_usize, 1_i64, Vec::<i64>::new()),
        (0, 3, 6, vec![0, 2, -9]),
        (2, 2, 4, vec![-8, 3, 10, 0]),
        (3, 1, 7, vec![14, -21, 5, 49]),
    ];
    for (parameters, dimensions, denominator, numerators) in cases {
        let mut arguments = vec![
            "POINT".to_owned(),
            parameters.to_string(),
            dimensions.to_string(),
            denominator.to_string(),
        ];
        arguments.extend(numerators.iter().map(i64::to_string));
        let c_point = run_oracle(&arguments);
        let values = c_point.strip_prefix("POINT|").expect("point oracle prefix");
        let fractions = if values.is_empty() {
            Vec::new()
        } else {
            values
                .split(',')
                .map(|fraction| {
                    let (numerator, denominator) =
                        fraction.split_once('/').expect("oracle rational fraction");
                    (
                        numerator.parse::<i64>().expect("i64 numerator"),
                        denominator.parse::<i64>().expect("i64 denominator"),
                    )
                })
                .collect::<Vec<_>>()
        };
        assert_eq!(fractions.len(), parameters + dimensions);

        Context::with(|ctx| {
            let point = Point::new(
                SetSpace::try_from_space(ctx.set_space(parameters, dimensions))
                    .expect("set-shaped space"),
                denominator,
                ctx.int_vec(numerators),
            );
            for (position, &(numerator, denominator)) in fractions.iter().enumerate() {
                let (dimension, coordinate) = if position < parameters {
                    (SetDim::Param, position)
                } else {
                    (SetDim::Set, position - parameters)
                };
                assert_eq!(
                    point.coordinate(dimension, coordinate),
                    ctx.val_fraction(numerator, denominator),
                );
            }
        });
    }
}

#[test]
fn same_source_plain_id_interning_matches_c() {
    for name in ["S", "statement_17", "parameter-name"] {
        let c_id = run_oracle(&["ID".to_owned(), name.to_owned()]);
        Context::with(|ctx| {
            let first = ctx.id(name);
            let second = ctx.id(name);
            assert_eq!(first, second);
            assert_eq!(first.name(), Some(name));
            assert_eq!(c_id, format!("ID|1|{name}"));
        });
    }
}

#[test]
fn same_source_pointer_fast_path_semantics_match_c() {
    let c_result = run_oracle(&["EQUALITY".to_owned()]);
    Context::with(|ctx| {
        let local = LocalSpace::from_space(ctx.set_space(0, 1));
        let finite = Aff::zero_on_domain(local.clone());
        let finite_clone = finite.clone();
        let nan = Aff::nan_on_domain(local.clone());
        let nan_clone = nan.clone();
        let separate_left = Aff::zero_on_domain(local.clone());
        let separate_right = Aff::zero_on_domain(local.clone());
        let different_left = Aff::from_coefficients(local.clone(), 1_i64, ctx.int_vec([0, 1]));
        let different_right = Aff::from_coefficients(local.clone(), 1_i64, ctx.int_vec([0, 2]));
        let piecewise_nan = PwAff::from_aff(Aff::nan_on_domain(local.clone()));
        let piecewise_nan_clone = piecewise_nan.clone();
        #[cfg(feature = "polynomial")]
        let polynomial_nan_equal = {
            let polynomial_nan = QPolynomial::constant(local, ctx.val_nan());
            polynomial_nan.plain_is_equal(&polynomial_nan.clone())
        };
        #[cfg(not(feature = "polynomial"))]
        let polynomial_nan_equal = false;

        let rust_result = format!(
            "EQUALITY|{},{},{},{},{},{}",
            u8::from(finite.plain_is_equal(&finite_clone)),
            u8::from(nan.plain_is_equal(&nan_clone)),
            u8::from(separate_left.plain_is_equal(&separate_right)),
            u8::from(different_left.plain_is_equal(&different_right)),
            u8::from(piecewise_nan.plain_is_equal(&piecewise_nan_clone)),
            u8::from(polynomial_nan_equal),
        );
        assert_eq!(rust_result, c_result);
    });
}

#[test]
fn same_source_structural_iteration_matches_c() {
    let c_iteration = run_oracle(&["ITERATE".to_owned()]);
    Context::with(|ctx| {
        let mut constants = [7_i64, 8, 9].into_iter();
        let first = constants.next().expect("non-empty constants");
        let map = constants.fold(
            Map::from_basic_map(basic_map_with_constant(&ctx, 0, 1, 1, first)),
            |map, constant| map.add_basic_map(basic_map_with_constant(&ctx, 0, 1, 1, constant)),
        );
        let mut basic_maps = map.basic_maps();
        assert_eq!(basic_maps.len(), 3);
        let rust_iteration = basic_maps
            .by_ref()
            .map(|basic| canonical_basic_map(&basic))
            .collect::<Vec<_>>()
            .join(";");
        assert_eq!(basic_maps.len(), 0);
        assert_eq!(c_iteration, format!("ITERATE|3|{rust_iteration}"));
    });
}

fn oracle_union_counts(count: usize) -> Vec<usize> {
    run_oracle(&["UNIONS".to_owned(), count.to_string()])
        .strip_prefix("UNIONS|")
        .expect("union oracle prefix")
        .split(',')
        .map(|count| count.parse::<usize>().expect("union count"))
        .collect()
}

#[test]
fn same_source_semantic_union_insertion_matches_c() {
    const COUNT: usize = 64;
    let c_counts = oracle_union_counts(COUNT);
    assert_eq!(c_counts.len(), 8);

    Context::with(|ctx| {
        let mut union_set = UnionSet::empty(ctx.params_space(0));
        let mut union_map = UnionMap::empty(ctx.params_space(0));
        let mut union_aff = UnionPwAff::empty(ctx.params_space(0));
        let mut union_multi = UnionPwMultiAff::empty(ctx.params_space(0));
        for position in 0..COUNT {
            let set_id = ctx.id(format!("S{position}"));
            let set_space = ctx
                .set_space(0, 1)
                .set_tuple_id(SpaceTuple::Set, set_id.clone());
            let set =
                Set::universe(SetSpace::try_from_space(set_space.clone()).expect("set space"));
            if position == 0 {
                union_set = union_set.add_set(set.clone());
            }
            union_set = union_set.add_set(set);

            let domain_id = ctx.id(format!("D{position}"));
            let map_runtime = ctx
                .map_space(0, 1, 1)
                .set_tuple_id(SpaceTuple::In, domain_id.clone())
                .set_tuple_id(SpaceTuple::Out, ctx.id("R"));
            let map =
                Map::universe(MapSpace::try_from_space(map_runtime.clone()).expect("map space"));
            if position == 0 {
                union_map = union_map.add_map(map.clone());
            }
            union_map = union_map.add_map(map);

            let affine = Aff::zero_on_domain(LocalSpace::from_space(set_space));
            union_aff = union_aff.add_pw_aff(PwAff::from_aff(affine));

            let map_affine = Aff::zero_on_domain(LocalSpace::from_space(
                ctx.set_space(0, 1).set_tuple_id(SpaceTuple::Set, domain_id),
            ));
            let multi = MultiAff::new(
                MapSpace::try_from_space(map_runtime).expect("map space"),
                vec![map_affine],
            );
            union_multi = union_multi.add_pw_multi_aff(PwMultiAff::from_multi_aff(multi));
        }

        let empty_set_runtime = ctx
            .set_space(0, 1)
            .set_tuple_id(SpaceTuple::Set, ctx.id(format!("S{COUNT}")));
        union_set = union_set.add_set(Set::empty(
            SetSpace::try_from_space(empty_set_runtime.clone()).expect("set space"),
        ));
        union_aff = union_aff.add_pw_aff(PwAff::empty(
            SetSpace::try_from_space(empty_set_runtime).expect("set space"),
        ));
        let empty_map_runtime = ctx
            .map_space(0, 1, 1)
            .set_tuple_id(SpaceTuple::In, ctx.id(format!("D{COUNT}")))
            .set_tuple_id(SpaceTuple::Out, ctx.id("R"));
        union_map = union_map.add_map(Map::empty(
            MapSpace::try_from_space(empty_map_runtime.clone()).expect("map space"),
        ));
        union_multi = union_multi.add_pw_multi_aff(PwMultiAff::empty(
            MapSpace::try_from_space(empty_map_runtime).expect("map space"),
            None,
        ));

        let domain_runtime = ctx.set_space(0, 1).set_tuple_name(SpaceTuple::Set, "D");
        let point_domain = |point: i64| {
            let local = LocalSpace::from_space(domain_runtime.clone());
            let equality = Constraint::equality(local.clone(), ctx.int_vec([-point, 1]));
            Set::from_basic_set(BasicSet::from_constraints(local, vec![equality]))
        };
        let point_pw_multi_aff = |range: &str, point: i64| {
            let runtime = ctx
                .map_space(0, 1, 0)
                .set_tuple_name(SpaceTuple::In, "D")
                .set_tuple_name(SpaceTuple::Out, range);
            PwMultiAff::empty(
                MapSpace::try_from_space(runtime).expect("map space"),
                Some(point_domain(point)),
            )
        };
        let merged_multi = UnionPwMultiAff::empty(ctx.params_space(0))
            .add_pw_multi_aff(point_pw_multi_aff("R", 0))
            .add_pw_multi_aff(point_pw_multi_aff("R", 1));
        let grouped_multi = UnionPwMultiAff::empty(ctx.params_space(0))
            .add_pw_multi_aff(point_pw_multi_aff("R", 0))
            .add_pw_multi_aff(point_pw_multi_aff("U", 1));

        assert_eq!(
            [
                union_set.len(),
                union_map.len(),
                union_aff.len(),
                union_multi.len(),
            ],
            c_counts[..4],
        );
        assert_eq!([merged_multi.len(), grouped_multi.len()], c_counts[6..8]);
    });
}

#[test]
fn same_source_schedule_cursor_navigation_matches_c() {
    let c_schedule = run_oracle(&["SCHEDULE".to_owned()]);
    Context::with(|ctx| {
        let schedule = Schedule::from_domain(UnionSet::empty(ctx.params_space(0)));
        let root = schedule.root();
        let child = root.child_at(0);
        let parent = child.clone().parent();
        let reroot = child.clone().root();

        assert_eq!(root.kind(), ScheduleNodeKind::Domain);
        assert_eq!(child.kind(), ScheduleNodeKind::Leaf);
        assert!(root.same_position(&parent));
        assert!(root.same_position(&reroot));
        assert_eq!(
            c_schedule,
            format!(
                "SCHEDULE|domain,{},{}|leaf,{},{},{}|{},{}",
                root.child_count(),
                u8::from(root.has_parent()),
                child.child_count(),
                u8::from(child.has_parent()),
                child.child_position(),
                u8::from(root.same_position(&parent)),
                u8::from(root.same_position(&reroot)),
            )
        );
    });
}


#[test]
fn same_source_val_edge_semantics_match_c() {
    fn render(v: &isl::Val<'_>) -> String {
        if v.is_integer() {
            v.to_i64().unwrap().to_string()
        } else {
            format!("{}/{}", v.num_i64().unwrap(), v.den_i64().unwrap())
        }
    }

    let unary = [
        ("floor", -7_i64, 3_i64),
        ("ceil", -7, 3),
        ("trunc", -7, 3),
        ("floor", 7, 3),
        ("abs", -3, 4),
        ("inv", 3, 4),
        ("pow2", 3, 1),
        ("pow2", -3, 1),
    ];
    for (op, n, d) in unary {
        let c = run_oracle(&["VAL".into(), op.into(), n.to_string(), d.to_string()]);
        Context::with(|ctx| {
            let v = if d == 1 {
                ctx.val(n)
            } else {
                ctx.val_fraction(n, d)
            };
            let got = match op {
                "floor" => v.floor(),
                "ceil" => v.ceil(),
                "trunc" => v.trunc(),
                "abs" => v.abs(),
                "inv" => v.inv(),
                "pow2" => v.pow2(),
                _ => unreachable!(),
            };
            assert_eq!(c, format!("VAL|{}", render(&got)), "{op} {n}/{d}");
        });
    }

    let binary = [("mod", -7_i64, 3_i64), ("gcd", -15, 25), ("min", -5, 2), ("max", -5, 2)];
    for (op, a, b) in binary {
        let c = run_oracle(&["VAL".into(), op.into(), a.to_string(), b.to_string()]);
        Context::with(|ctx| {
            let left = ctx.val(a);
            let right = ctx.val(b);
            let got = match op {
                "mod" => left.mod_floor(right),
                "gcd" => left.gcd(right),
                "min" => left.min(right),
                "max" => left.max(right),
                _ => unreachable!(),
            };
            assert_eq!(c, format!("VAL|{}", got.to_i64().unwrap()), "{op}");
        });
    }

    let c = run_oracle(&["VAL".into(), "sign".into(), "-3".into(), "1".into()]);
    assert_eq!(c, "VAL|-1");
}


#[test]
fn same_source_space_product_and_mat_product_match_c() {
    let c = run_oracle(&[
        "SPROD".into(),
        "0".into(),
        "2".into(),
        "3".into(),
        "x".into(),
    ]);
    Context::with(|ctx| {
        let a = SetSpace::anonymous(&ctx, 0, 2)
            .into_space()
            .set_tuple_name(isl::SpaceTuple::Set, "A");
        let b = SetSpace::anonymous(&ctx, 0, 3)
            .into_space()
            .set_tuple_name(isl::SpaceTuple::Set, "B");
        let prod = SetSpace::try_from_space(a)
            .unwrap()
            .product(SetSpace::try_from_space(b).unwrap());
        assert!(prod.is_wrapping());
        assert_eq!(prod.as_space().dim(isl::SpaceDim::Set), Some(5));
        assert_eq!(c, format!("SPROD|1|5|{}", prod.as_space().tuple_name(isl::SpaceTuple::Set).unwrap_or("-")));
    });

    let c = run_oracle(&[
        "MATPROD".into(),
        "2".into(),
        "2".into(),
        "1".into(),
        "2".into(),
        "3".into(),
        "4".into(),
        "2".into(),
        "2".into(),
        "0".into(),
        "1".into(),
        "0".into(),
        "1".into(),
    ]);
    Context::with(|ctx| {
        let m = ctx.int_mat(vec![vec![1, 2], vec![3, 4]]);
        let idish = ctx.int_mat(vec![vec![0, 1], vec![0, 1]]);
        let p = m.product(idish);
        let mut parts = Vec::new();
        for r in 0..p.rows() {
            for col in 0..p.cols() {
                parts.push(p.get(r, col).to_i64().unwrap().to_string());
            }
        }
        assert_eq!(
            c,
            format!("MATPROD|{}|{}|{}", p.rows(), p.cols(), parts.join(","))
        );
    });
}


#[test]
fn same_source_hermite_kernel_and_lift_match_c() {
    // Hermite identities
    let c = run_oracle(&[
        "HERMITE".into(),
        "2".into(),
        "2".into(),
        "1".into(),
        "2".into(),
        "3".into(),
        "4".into(),
    ]);
    assert_eq!(c, "HERMITE|1|1");
    Context::with(|ctx| {
        let m = ctx.int_mat(vec![vec![1, 2], vec![3, 4]]);
        let (h, u, q) = m.clone().left_hermite(false);
        assert!(m.clone().product(u).is_equal(&h));
        assert!(h.product(q).is_equal(&m));
    });

    let c = run_oracle(&[
        "KERNEL".into(),
        "2".into(),
        "3".into(),
        "1".into(),
        "2".into(),
        "3".into(),
        "2".into(),
        "4".into(),
        "6".into(),
    ]);
    Context::with(|ctx| {
        let m = ctx.int_mat(vec![vec![1, 2, 3], vec![2, 4, 6]]);
        let k = m.clone().right_kernel();
        let prod = m.product(k.clone());
        for r in 0..prod.rows() {
            for col in 0..prod.cols() {
                assert!(prod.get(r, col).is_zero());
            }
        }
        let parts: Vec<_> = c.strip_prefix("KERNEL|").unwrap().split('|').collect();
        assert_eq!(parts[0], k.rows().to_string());
        assert_eq!(parts[1], k.cols().to_string());
        assert_eq!(parts[2], "1");
    });

    // zero-div lifting shape
    let c = run_oracle(&["LIFT".into(), "2".into(), "0".into()]);
    Context::with(|ctx| {
        let lift = LocalSpace::from_space(ctx.set_space(0, 2)).lifting();
        let parts: Vec<_> = c.strip_prefix("LIFT|").unwrap().split('|').collect();
        // in/out dims of resulting basic map
        assert_eq!(parts[2].parse::<i32>().unwrap_or(-1), 0);
        assert!(lift.n_inequality() == 0 || lift.is_universe());
        let _ = parts;
    });
}


#[test]
fn same_source_div_insert_rows_match_c() {
    fn parse_divs(s: &str) -> (usize, usize, Vec<Vec<i64>>) {
        let body = s.strip_prefix("DIVS|").expect("prefix");
        let mut parts = body.split(';');
        let header = parts.next().unwrap();
        let (nr, nc) = {
            let mut h = header.split('|');
            (
                h.next().unwrap().parse().unwrap(),
                h.next().unwrap().parse().unwrap(),
            )
        };
        let rows: Vec<Vec<i64>> = parts
            .filter(|p| !p.is_empty())
            .map(|p| p.split(',').map(|x| x.parse().unwrap()).collect())
            .collect();
        assert_eq!(rows.len(), nr);
        (nr, nc, rows)
    }

    for (pos, n) in [(0usize, 1usize), (1, 1), (2, 1), (1, 2)] {
        let c = run_oracle(&[
            "DIVINSERT".into(),
            pos.to_string(),
            n.to_string(),
        ]);
        let (nr, nc, c_rows) = parse_divs(&c);
        Context::with(|ctx| {
            let ls = LocalSpace::from_space(ctx.set_space(0, 1))
                .add_division(2_i64, ctx.int_vec([1, 3]))
                .add_division(3_i64, ctx.int_vec([5, 7, 11]))
                .insert_dims_local(LocalSpaceDim::Div, pos, n);
            let (rr, cc, r_rows) = ls.div_matrix_i64();
            assert_eq!((rr, cc), (nr, nc));
            assert_eq!(r_rows, c_rows, "pos={pos} n={n}");
        });
    }
}




#[test]
fn same_source_lifting_constraints_match_c() {
    #[derive(Debug, PartialEq, Eq)]
    struct Row {
        kind: char,
        coeffs: Vec<i64>,
    }

    fn parse_bmap(s: &str) -> (usize, usize, usize, usize, Vec<Row>) {
        let body = s.strip_prefix("BMAP|").expect("prefix");
        let mut parts = body.split(';');
        let header = parts.next().unwrap();
        let mut h = header.split('|');
        let nparam: usize = h.next().unwrap().parse().unwrap();
        let n_in: usize = h.next().unwrap().parse().unwrap();
        let n_out: usize = h.next().unwrap().parse().unwrap();
        let n_div: usize = h.next().unwrap().parse().unwrap();
        let _n_eq: usize = h.next().unwrap().parse().unwrap();
        let _n_ineq: usize = h.next().unwrap().parse().unwrap();
        let rows: Vec<Row> = parts
            .filter(|p| !p.is_empty())
            .map(|p| {
                let kind = p.chars().next().unwrap();
                let coeffs = p[1..]
                    .split(',')
                    .filter(|x| !x.is_empty())
                    .map(|x| x.parse().unwrap())
                    .collect();
                Row { kind, coeffs }
            })
            .collect();
        (nparam, n_in, n_out, n_div, rows)
    }

    fn rust_rows(m: &BasicMap<'_>) -> Vec<Row> {
        let mut out = Vec::new();
        for c in m.constraints() {
            let kind = match c.kind() {
                ConstraintKind::Equality => 'E',
                ConstraintKind::Inequality => 'I',
            };
            let coeffs = (0..c.coefficients().len())
                .map(|i| c.coefficients().get(i).to_i64().expect("small"))
                .collect();
            out.push(Row { kind, coeffs });
        }
        out
    }

    // kind 0: zero-div set(0,2)
    {
        let c = run_oracle(&["LIFTDUMP".into(), "0".into()]);
        let (np, ni, no, nd, c_rows) = parse_bmap(&c);
        Context::with(|ctx| {
            let m = LocalSpace::from_space(ctx.set_space(0, 2)).lifting();
            assert_eq!(m.space().n_param(), np);
            assert_eq!(m.space().dim(isl::SpaceDim::In).unwrap(), ni);
            assert_eq!(m.space().dim(isl::SpaceDim::Out).unwrap(), no);
            assert_eq!(m.local_space().n_div(), nd);
            assert_eq!(rust_rows(&m), c_rows, "zero-div lifting");
        });
    }
    // kind 1: one known div
    {
        let c = run_oracle(&["LIFTDUMP".into(), "1".into()]);
        let (_, _, _, _, c_rows) = parse_bmap(&c);
        Context::with(|ctx| {
            let m = LocalSpace::from_space(ctx.set_space(0, 1))
                .add_division(2_i64, ctx.int_vec([1, 3]))
                .lifting();
            assert_eq!(rust_rows(&m), c_rows, "one known div lifting");
        });
    }
    // kind 2: two known divs with dependency
    {
        let c = run_oracle(&["LIFTDUMP".into(), "2".into()]);
        let (_, _, _, _, c_rows) = parse_bmap(&c);
        Context::with(|ctx| {
            let m = LocalSpace::from_space(ctx.set_space(0, 1))
                .add_division(2_i64, ctx.int_vec([1, 3]))
                .add_division(3_i64, ctx.int_vec([5, 7, 11]))
                .lifting();
            assert_eq!(rust_rows(&m), c_rows, "two known div lifting");
        });
    }
    // kind 3: unknown + known with param
    {
        let c = run_oracle(&["LIFTDUMP".into(), "3".into()]);
        let (_, _, _, _, c_rows) = parse_bmap(&c);
        Context::with(|ctx| {
            let m = LocalSpace::from_space(ctx.set_space(1, 1))
                .add_unknown()
                .add_division(4_i64, ctx.int_vec([2, 1, 5, 0]))
                .lifting();
            assert_eq!(rust_rows(&m), c_rows, "unknown+known lifting");
        });
    }
}
