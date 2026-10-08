use isl::{
    Aff, AffCoeffDim, BasicMap, BasicSet, CompatibilityKind, Constraint, ConstraintKind, Context,
    Id, IdToken, IntVec, LocalSpace, LocalSpaceDim, Map, MapSpace, Point, Set, SetSpace, Space,
    SpaceDim, SpaceTuple, Val,
};
use sha2::{Digest as _, Sha256};
use std::env;
use std::ffi::OsString;
use std::fmt::Write as _;
use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::LazyLock;
const WIRE_MAGIC: &str = "ISL_RELATION_AFFINE_ORACLE";
const WIRE_VERSION: &str = "3";
const MAX_WIRE_COUNT: usize = 1_000_000;
const PATH_HELPER_ENV: &str = "ISL_RELATION_AFFINE_ORACLE_PATH_HELPER";
const PATH_MARKER: &str = "RELATION_AFFINE_ORACLE_PATH=";
const CHECKLIST_JSON: &str = include_str!("../relation-affine-checklist.json");
const CHECKLIST_EXPECTED_ROWS: usize = 282;
const CHECKLIST_SELECTION_SHA256: &str =
    "e41532104ae8de78977802224745dacb3452437679d87c1eca4f70fbd70d468c";
const CHECKLIST_INVENTORY_SHA256: &str =
    "268a333112ed58cf07c8a4a3f8e4b91c5ed01e5af91c82095462b4b90e1b6296";
const CHECKLIST_ORACLE_COVERAGE_SHA256: &str =
    "bdf1514bb9a611a357943f5379359e4bf61d6a9b631023964085b7eca85b2cd0";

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
        source_root.join("configure.ac").is_file() && source_root.join("isl_aff.c").is_file(),
        "same-source relation/affine C oracle could not find the original isl checkout"
    );

    let target = manifest.join("target/c-relation-affine-oracle");
    let build = target.join("isl-build");
    fs::create_dir_all(&build).expect("create relation/affine C oracle build directory");

    let configure = source_root.join("configure");
    if !configure.is_file() {
        checked_output(
            Command::new("autoreconf")
                .arg("-i")
                .current_dir(&source_root),
            "autoreconf for same-source relation/affine isl",
        );
    }

    let pkg_config = checked_output(
        Command::new("pkg-config").args(["--cflags", "--libs", "gmp"]),
        "query GMP compiler flags for relation/affine oracle",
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
            "configure same-source relation/affine isl",
        );
    }

    checked_output(
        Command::new("make").arg("gitversion.h").current_dir(&build),
        "generate same-source relation/affine isl version header",
    );

    let jobs = std::thread::available_parallelism().map_or(2, usize::from);
    checked_output(
        Command::new("make")
            .arg(format!("-j{jobs}"))
            .arg("libisl.la")
            .current_dir(&build),
        "build same-source relation/affine libisl",
    );

    // Cargo can launch this integration test concurrently for several feature sets.
    // A process-specific executable prevents one linker from replacing a binary
    // while another process is launching it.
    let oracle = target.join(format!("c_relation_affine_oracle-{}", std::process::id()));
    let mut compiler = Command::new(env::var_os("CC").unwrap_or_else(|| OsString::from("cc")));
    compiler
        .args(["-std=c11", "-Wall", "-Wextra", "-Werror"])
        .arg(manifest.join("tests/c_relation_affine_oracle.c"))
        .arg("-o")
        .arg(&oracle)
        .arg(format!("-I{}", build.join("include").display()))
        .arg(format!("-I{}", source_root.join("include").display()))
        .arg(format!("-I{}", build.display()))
        .arg(format!("-I{}", source_root.display()))
        .arg(build.join(".libs/libisl.a"));
    for flag in pkg_flags {
        compiler.arg(flag);
    }
    compiler.arg("-lm");
    checked_output(&mut compiler, "compile relation/affine C oracle");
    oracle
}

fn run_oracle_raw(input: &[u8]) -> Output {
    let executable = oracle_binary();
    let mut child = Command::new(executable)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|error| {
            panic!(
                "failed to launch relation/affine C oracle {}: {error}",
                executable.display()
            )
        });
    child
        .stdin
        .take()
        .expect("oracle stdin is piped")
        .write_all(input)
        .unwrap_or_else(|error| {
            panic!(
                "failed to write relation/affine C oracle request to {}: {error}",
                executable.display()
            )
        });
    child.wait_with_output().unwrap_or_else(|error| {
        panic!(
            "failed to wait for relation/affine C oracle {}: {error}",
            executable.display()
        )
    })
}

fn run_oracle(input: &[u8], operation: Operation) -> Vec<u8> {
    let output = run_oracle_raw(input);
    assert!(
        output.status.success(),
        "relation/affine C oracle {} for {} failed with {}\nstdout:\n{}\nstderr:\n{}",
        oracle_binary().display(),
        operation.token(),
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
    output.stdout
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Operation {
    ConstraintNegate,
    AffAdd,
    Checklist,
}

impl Operation {
    fn token(self) -> &'static str {
        match self {
            Self::ConstraintNegate => "CONSTRAINT_NEGATE",
            Self::AffAdd => "AFF_ADD",
            Self::Checklist => "CHECKLIST",
        }
    }

    fn parse(token: &[u8]) -> Result<Self, String> {
        match token {
            b"CONSTRAINT_NEGATE" => Ok(Self::ConstraintNegate),
            b"AFF_ADD" => Ok(Self::AffAdd),
            b"CHECKLIST" => Ok(Self::Checklist),
            _ => Err("unknown operation discriminator".to_owned()),
        }
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Packet1Case {
    symbol: &'static str,
    item: &'static str,
    scenario: usize,
}

impl Packet1Case {
    fn wire(self) -> ChecklistCaseWire {
        ChecklistCaseWire {
            packet: 1,
            symbol: self.symbol.to_owned(),
            item: self.item.to_owned(),
            scenario: self.scenario,
            fixture: ChecklistFixtureWire::None,
        }
    }
}

const PACKET1_CASES: &[Packet1Case] = &[
    Packet1Case {
        symbol: "isl_aff_add",
        item: "add",
        scenario: 0,
    },
    Packet1Case {
        symbol: "isl_aff_add_coefficient_val",
        item: "add_coefficient",
        scenario: 1,
    },
    Packet1Case {
        symbol: "isl_aff_add_constant_val",
        item: "add_constant",
        scenario: 2,
    },
    Packet1Case {
        symbol: "isl_aff_add_dims",
        item: "add_params",
        scenario: 3,
    },
    Packet1Case {
        symbol: "isl_aff_add_dims",
        item: "add_domain_dims",
        scenario: 4,
    },
    Packet1Case {
        symbol: "isl_aff_add_dims",
        item: "add_local_divs",
        scenario: 5,
    },
    Packet1Case {
        symbol: "isl_aff_align_params",
        item: "align_params",
        scenario: 6,
    },
    Packet1Case {
        symbol: "isl_aff_ceil",
        item: "ceil",
        scenario: 7,
    },
    Packet1Case {
        symbol: "isl_aff_coefficient_sgn",
        item: "coefficient_sign",
        scenario: 8,
    },
    Packet1Case {
        symbol: "isl_aff_dim",
        item: "dim",
        scenario: 9,
    },
    Packet1Case {
        symbol: "isl_aff_dim",
        item: "total_dim",
        scenario: 10,
    },
    Packet1Case {
        symbol: "isl_aff_div",
        item: "div",
        scenario: 11,
    },
    Packet1Case {
        symbol: "isl_aff_domain_reverse",
        item: "domain_reverse",
        scenario: 12,
    },
    Packet1Case {
        symbol: "isl_aff_drop_dims",
        item: "drop_params",
        scenario: 13,
    },
    Packet1Case {
        symbol: "isl_aff_drop_dims",
        item: "drop_domain_dims",
        scenario: 14,
    },
    Packet1Case {
        symbol: "isl_aff_drop_dims",
        item: "drop_local_divs",
        scenario: 15,
    },
    Packet1Case {
        symbol: "isl_aff_eq_set",
        item: "eq_set",
        scenario: 16,
    },
    Packet1Case {
        symbol: "isl_aff_eval",
        item: "eval",
        scenario: 17,
    },
    Packet1Case {
        symbol: "isl_aff_find_dim_by_name",
        item: "find_dim_by_name",
        scenario: 18,
    },
    Packet1Case {
        symbol: "isl_aff_floor",
        item: "floor",
        scenario: 19,
    },
    Packet1Case {
        symbol: "isl_aff_ge_set",
        item: "ge_set",
        scenario: 20,
    },
    Packet1Case {
        symbol: "isl_aff_get_coefficient_val",
        item: "coefficient",
        scenario: 21,
    },
    Packet1Case {
        symbol: "isl_aff_get_constant_val",
        item: "constant",
        scenario: 22,
    },
    Packet1Case {
        symbol: "isl_aff_get_ctx",
        item: "ctx",
        scenario: 23,
    },
    Packet1Case {
        symbol: "isl_aff_get_denominator_val",
        item: "denominator",
        scenario: 24,
    },
    Packet1Case {
        symbol: "isl_aff_get_dim_name",
        item: "dim_name",
        scenario: 25,
    },
    Packet1Case {
        symbol: "isl_aff_get_div",
        item: "local_div",
        scenario: 26,
    },
    Packet1Case {
        symbol: "isl_aff_get_domain_local_space",
        item: "local_space",
        scenario: 27,
    },
    Packet1Case {
        symbol: "isl_aff_get_domain_space",
        item: "domain_space",
        scenario: 28,
    },
    Packet1Case {
        symbol: "isl_aff_get_local_space",
        item: "function_local_space",
        scenario: 29,
    },
    Packet1Case {
        symbol: "isl_aff_get_space",
        item: "function_space",
        scenario: 30,
    },
    Packet1Case {
        symbol: "isl_aff_gt_set",
        item: "gt_set",
        scenario: 31,
    },
    Packet1Case {
        symbol: "isl_aff_insert_dims",
        item: "insert_params",
        scenario: 32,
    },
    Packet1Case {
        symbol: "isl_aff_insert_dims",
        item: "insert_domain_dims",
        scenario: 33,
    },
    Packet1Case {
        symbol: "isl_aff_insert_dims",
        item: "insert_local_divs",
        scenario: 34,
    },
    Packet1Case {
        symbol: "isl_aff_involves_dims",
        item: "involves_dims",
        scenario: 35,
    },
    Packet1Case {
        symbol: "isl_aff_involves_locals",
        item: "involves_locals",
        scenario: 36,
    },
    Packet1Case {
        symbol: "isl_aff_is_cst",
        item: "is_constant",
        scenario: 37,
    },
    Packet1Case {
        symbol: "isl_aff_is_nan",
        item: "is_nan",
        scenario: 38,
    },
    Packet1Case {
        symbol: "isl_aff_le_set",
        item: "le_set",
        scenario: 39,
    },
    Packet1Case {
        symbol: "isl_aff_lt_set",
        item: "lt_set",
        scenario: 40,
    },
    Packet1Case {
        symbol: "isl_aff_mod_val",
        item: "mod_floor",
        scenario: 41,
    },
    Packet1Case {
        symbol: "isl_aff_move_dims",
        item: "move_params_to_domain",
        scenario: 42,
    },
    Packet1Case {
        symbol: "isl_aff_move_dims",
        item: "move_domain_to_params",
        scenario: 43,
    },
    Packet1Case {
        symbol: "isl_aff_mul",
        item: "mul",
        scenario: 44,
    },
    Packet1Case {
        symbol: "isl_aff_nan_on_domain",
        item: "nan_on_domain",
        scenario: 45,
    },
    Packet1Case {
        symbol: "isl_aff_ne_set",
        item: "ne_set",
        scenario: 46,
    },
    Packet1Case {
        symbol: "isl_aff_neg",
        item: "neg",
        scenario: 47,
    },
    Packet1Case {
        symbol: "isl_aff_neg",
        item: "Neg::neg",
        scenario: 48,
    },
    Packet1Case {
        symbol: "isl_aff_param_on_domain_space_id",
        item: "param_on_domain",
        scenario: 49,
    },
    Packet1Case {
        symbol: "isl_aff_plain_is_equal",
        item: "plain_is_equal",
        scenario: 50,
    },
    Packet1Case {
        symbol: "isl_aff_plain_is_zero",
        item: "plain_is_zero",
        scenario: 51,
    },
    Packet1Case {
        symbol: "isl_aff_scale_down_val",
        item: "scale_down",
        scenario: 52,
    },
    Packet1Case {
        symbol: "isl_aff_scale_val",
        item: "scale",
        scenario: 53,
    },
    Packet1Case {
        symbol: "isl_aff_set_coefficient_val",
        item: "set_coefficient",
        scenario: 54,
    },
    Packet1Case {
        symbol: "isl_aff_set_constant_val",
        item: "set_constant",
        scenario: 55,
    },
    Packet1Case {
        symbol: "isl_aff_set_dim_id",
        item: "set_dim_id",
        scenario: 56,
    },
    Packet1Case {
        symbol: "isl_aff_set_dim_name",
        item: "set_dim_name",
        scenario: 57,
    },
    Packet1Case {
        symbol: "isl_aff_set_tuple_id",
        item: "set_domain_tuple_id",
        scenario: 58,
    },
    Packet1Case {
        symbol: "isl_aff_sub",
        item: "sub",
        scenario: 59,
    },
    Packet1Case {
        symbol: "isl_aff_val_on_domain",
        item: "constant_on_domain",
        scenario: 60,
    },
    Packet1Case {
        symbol: "isl_aff_var_on_domain",
        item: "variable_on_domain",
        scenario: 61,
    },
    Packet1Case {
        symbol: "isl_aff_zero_on_domain",
        item: "zero_on_domain",
        scenario: 62,
    },
    Packet1Case {
        symbol: "isl_basic_map_from_aff",
        item: "try_into_basic_map",
        scenario: 63,
    },
    Packet1Case {
        symbol: "isl_constraint_alloc_equality",
        item: "equality",
        scenario: 64,
    },
    Packet1Case {
        symbol: "isl_constraint_alloc_inequality",
        item: "inequality",
        scenario: 65,
    },
    Packet1Case {
        symbol: "isl_constraint_cmp_last_non_zero",
        item: "cmp_last_non_zero",
        scenario: 66,
    },
    Packet1Case {
        symbol: "isl_constraint_dim",
        item: "dim",
        scenario: 67,
    },
    Packet1Case {
        symbol: "isl_constraint_dim",
        item: "total_dim",
        scenario: 68,
    },
    Packet1Case {
        symbol: "isl_constraint_get_aff",
        item: "aff",
        scenario: 69,
    },
    Packet1Case {
        symbol: "isl_constraint_get_bound",
        item: "bound",
        scenario: 70,
    },
    Packet1Case {
        symbol: "isl_constraint_get_coefficient_val",
        item: "coefficient",
        scenario: 71,
    },
    Packet1Case {
        symbol: "isl_constraint_get_constant_val",
        item: "constant",
        scenario: 72,
    },
    Packet1Case {
        symbol: "isl_constraint_get_ctx",
        item: "ctx",
        scenario: 73,
    },
    Packet1Case {
        symbol: "isl_constraint_get_dim_name",
        item: "dim_name",
        scenario: 74,
    },
    Packet1Case {
        symbol: "isl_constraint_get_div",
        item: "local_div",
        scenario: 75,
    },
    Packet1Case {
        symbol: "isl_constraint_get_local_space",
        item: "local_space",
        scenario: 76,
    },
    Packet1Case {
        symbol: "isl_constraint_get_space",
        item: "space",
        scenario: 77,
    },
    Packet1Case {
        symbol: "isl_constraint_involves_dims",
        item: "involves_dims",
        scenario: 78,
    },
    Packet1Case {
        symbol: "isl_constraint_is_div_constraint",
        item: "is_div_constraint",
        scenario: 79,
    },
    Packet1Case {
        symbol: "isl_constraint_is_equal",
        item: "is_equal",
        scenario: 80,
    },
    Packet1Case {
        symbol: "isl_constraint_is_equality",
        item: "is_equality",
        scenario: 81,
    },
    Packet1Case {
        symbol: "isl_constraint_is_lower_bound",
        item: "is_lower_bound",
        scenario: 82,
    },
    Packet1Case {
        symbol: "isl_constraint_is_upper_bound",
        item: "is_upper_bound",
        scenario: 83,
    },
    Packet1Case {
        symbol: "isl_constraint_negate",
        item: "negate",
        scenario: 84,
    },
    Packet1Case {
        symbol: "isl_constraint_plain_cmp",
        item: "plain_cmp",
        scenario: 85,
    },
    Packet1Case {
        symbol: "isl_constraint_set_coefficient_val",
        item: "set_coefficient",
        scenario: 86,
    },
    Packet1Case {
        symbol: "isl_constraint_set_constant_val",
        item: "set_constant",
        scenario: 87,
    },
    Packet1Case {
        symbol: "isl_equality_from_aff",
        item: "equality_from_aff",
        scenario: 88,
    },
    Packet1Case {
        symbol: "isl_inequality_from_aff",
        item: "inequality_from_aff",
        scenario: 89,
    },
];

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Packet2Relation {
    Map,
    Set,
}

impl Packet2Relation {
    fn token(self) -> &'static str {
        match self {
            Self::Map => "MAP",
            Self::Set => "SET",
        }
    }

    fn parse(token: &[u8]) -> Result<Self, String> {
        match token {
            b"MAP" => Ok(Self::Map),
            b"SET" => Ok(Self::Set),
            _ => Err("invalid Packet 2 fixture relation kind".to_owned()),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Packet2FixtureKind {
    Zero,
    ParameterOnly,
    Metadata,
    Rows,
    Contradiction,
    Tautology,
    Equalities,
    Redundancies,
    KnownDivs,
    MixedDivs,
    ModuloDivs,
    ComputableDivs,
    NamedParams,
    UnusedParams,
    Rational,
    Union,
    Conflict,
    Asymmetric,
    PlainPair,
}

impl Packet2FixtureKind {
    fn token(self) -> &'static str {
        match self {
            Self::Zero => "ZERO",
            Self::ParameterOnly => "PARAMETER_ONLY",
            Self::Metadata => "METADATA",
            Self::Rows => "ROWS",
            Self::Contradiction => "CONTRADICTION",
            Self::Tautology => "TAUTOLOGY",
            Self::Equalities => "EQUALITIES",
            Self::Redundancies => "REDUNDANCIES",
            Self::KnownDivs => "KNOWN_DIVS",
            Self::MixedDivs => "MIXED_DIVS",
            Self::ModuloDivs => "MODULO_DIVS",
            Self::ComputableDivs => "COMPUTABLE_DIVS",
            Self::NamedParams => "NAMED_PARAMS",
            Self::UnusedParams => "UNUSED_PARAMS",
            Self::Rational => "RATIONAL",
            Self::Union => "UNION",
            Self::Conflict => "CONFLICT",
            Self::Asymmetric => "ASYMMETRIC",
            Self::PlainPair => "PLAIN_PAIR",
        }
    }

    fn parse(token: &[u8]) -> Result<Self, String> {
        match token {
            b"ZERO" => Ok(Self::Zero),
            b"PARAMETER_ONLY" => Ok(Self::ParameterOnly),
            b"METADATA" => Ok(Self::Metadata),
            b"ROWS" => Ok(Self::Rows),
            b"CONTRADICTION" => Ok(Self::Contradiction),
            b"TAUTOLOGY" => Ok(Self::Tautology),
            b"EQUALITIES" => Ok(Self::Equalities),
            b"REDUNDANCIES" => Ok(Self::Redundancies),
            b"KNOWN_DIVS" => Ok(Self::KnownDivs),
            b"MIXED_DIVS" => Ok(Self::MixedDivs),
            b"MODULO_DIVS" => Ok(Self::ModuloDivs),
            b"COMPUTABLE_DIVS" => Ok(Self::ComputableDivs),
            b"NAMED_PARAMS" => Ok(Self::NamedParams),
            b"UNUSED_PARAMS" => Ok(Self::UnusedParams),
            b"RATIONAL" => Ok(Self::Rational),
            b"UNION" => Ok(Self::Union),
            b"CONFLICT" => Ok(Self::Conflict),
            b"ASYMMETRIC" => Ok(Self::Asymmetric),
            b"PLAIN_PAIR" => Ok(Self::PlainPair),
            _ => Err("invalid Packet 2 fixture kind".to_owned()),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Packet2Fixture {
    relation: Packet2Relation,
    kind: Packet2FixtureKind,
}

impl Packet2Fixture {
    const fn map(kind: Packet2FixtureKind) -> Self {
        Self {
            relation: Packet2Relation::Map,
            kind,
        }
    }

    const fn set(kind: Packet2FixtureKind) -> Self {
        Self {
            relation: Packet2Relation::Set,
            kind,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Packet2Case {
    symbol: &'static str,
    item: &'static str,
    scenario: usize,
    fixture: Packet2Fixture,
}

impl Packet2Case {
    fn wire(self) -> ChecklistCaseWire {
        ChecklistCaseWire {
            packet: 2,
            symbol: self.symbol.to_owned(),
            item: self.item.to_owned(),
            scenario: self.scenario,
            fixture: ChecklistFixtureWire::Relation(self.fixture),
        }
    }
}
const PACKET2_MODULO_CASE: Packet2Case = Packet2Case {
    symbol: "isl_basic_set_remove_divs_involving_dims",
    item: "remove_local_divs_involving_set",
    scenario: 45,
    fixture: Packet2Fixture::set(Packet2FixtureKind::ModuloDivs),
};


const PACKET2_CASES: &[Packet2Case] = &[
    Packet2Case {
        symbol: "isl_basic_map_add_constraint",
        item: "add_constraint",
        scenario: 0,
        fixture: Packet2Fixture::map(Packet2FixtureKind::Rows),
    },
    Packet2Case {
        symbol: "isl_basic_map_align_params",
        item: "align_params",
        scenario: 1,
        fixture: Packet2Fixture::map(Packet2FixtureKind::NamedParams),
    },
    Packet2Case {
        symbol: "isl_basic_map_compute_divs",
        item: "compute_divs",
        scenario: 2,
        fixture: Packet2Fixture::map(Packet2FixtureKind::ComputableDivs),
    },
    Packet2Case {
        symbol: "isl_basic_map_detect_equalities",
        item: "detect_equalities",
        scenario: 3,
        fixture: Packet2Fixture::map(Packet2FixtureKind::Equalities),
    },
    Packet2Case {
        symbol: "isl_basic_map_domain",
        item: "domain",
        scenario: 4,
        fixture: Packet2Fixture::map(Packet2FixtureKind::KnownDivs),
    },
    Packet2Case {
        symbol: "isl_basic_map_drop_unused_params",
        item: "drop_unused_params",
        scenario: 5,
        fixture: Packet2Fixture::map(Packet2FixtureKind::UnusedParams),
    },
    Packet2Case {
        symbol: "isl_basic_map_empty",
        item: "empty",
        scenario: 6,
        fixture: Packet2Fixture::map(Packet2FixtureKind::Metadata),
    },
    Packet2Case {
        symbol: "isl_basic_map_foreach_constraint",
        item: "constraints",
        scenario: 7,
        fixture: Packet2Fixture::map(Packet2FixtureKind::Rows),
    },
    Packet2Case {
        symbol: "isl_basic_map_get_local_space",
        item: "local_space",
        scenario: 8,
        fixture: Packet2Fixture::map(Packet2FixtureKind::MixedDivs),
    },
    Packet2Case {
        symbol: "isl_basic_map_get_space",
        item: "space",
        scenario: 9,
        fixture: Packet2Fixture::map(Packet2FixtureKind::Metadata),
    },
    Packet2Case {
        symbol: "isl_basic_map_is_rational",
        item: "is_rational",
        scenario: 10,
        fixture: Packet2Fixture::map(Packet2FixtureKind::Rational),
    },
    Packet2Case {
        symbol: "isl_basic_map_plain_is_empty",
        item: "plain_is_empty",
        scenario: 11,
        fixture: Packet2Fixture::map(Packet2FixtureKind::Metadata),
    },
    Packet2Case {
        symbol: "isl_basic_map_plain_is_universe",
        item: "plain_is_universe",
        scenario: 12,
        fixture: Packet2Fixture::map(Packet2FixtureKind::Zero),
    },
    Packet2Case {
        symbol: "isl_basic_map_range",
        item: "range",
        scenario: 13,
        fixture: Packet2Fixture::map(Packet2FixtureKind::KnownDivs),
    },
    Packet2Case {
        symbol: "isl_basic_map_remove_divs",
        item: "remove_divs",
        scenario: 14,
        fixture: Packet2Fixture::map(Packet2FixtureKind::KnownDivs),
    },
    Packet2Case {
        symbol: "isl_basic_map_remove_divs_involving_dims",
        item: "remove_local_divs_involving_params",
        scenario: 15,
        fixture: Packet2Fixture::map(Packet2FixtureKind::MixedDivs),
    },
    Packet2Case {
        symbol: "isl_basic_map_remove_divs_involving_dims",
        item: "remove_local_divs_involving_domain",
        scenario: 16,
        fixture: Packet2Fixture::map(Packet2FixtureKind::MixedDivs),
    },
    Packet2Case {
        symbol: "isl_basic_map_remove_divs_involving_dims",
        item: "remove_local_divs_involving_range",
        scenario: 17,
        fixture: Packet2Fixture::map(Packet2FixtureKind::MixedDivs),
    },
    Packet2Case {
        symbol: "isl_basic_map_remove_divs_involving_dims",
        item: "remove_local_divs_involving_local_divs",
        scenario: 18,
        fixture: Packet2Fixture::map(Packet2FixtureKind::MixedDivs),
    },
    Packet2Case {
        symbol: "isl_basic_map_remove_redundancies",
        item: "remove_redundancies",
        scenario: 19,
        fixture: Packet2Fixture::map(Packet2FixtureKind::Redundancies),
    },
    Packet2Case {
        symbol: "isl_basic_map_reverse",
        item: "reverse",
        scenario: 20,
        fixture: Packet2Fixture::map(Packet2FixtureKind::Asymmetric),
    },
    Packet2Case {
        symbol: "isl_basic_map_union",
        item: "union",
        scenario: 21,
        fixture: Packet2Fixture::map(Packet2FixtureKind::Union),
    },
    Packet2Case {
        symbol: "isl_basic_map_universe",
        item: "universe",
        scenario: 22,
        fixture: Packet2Fixture::map(Packet2FixtureKind::Zero),
    },
    Packet2Case {
        symbol: "isl_basic_set_add_constraint",
        item: "add_constraint",
        scenario: 23,
        fixture: Packet2Fixture::set(Packet2FixtureKind::Rows),
    },
    Packet2Case {
        symbol: "isl_basic_set_align_params",
        item: "align_params",
        scenario: 24,
        fixture: Packet2Fixture::set(Packet2FixtureKind::NamedParams),
    },
    Packet2Case {
        symbol: "isl_basic_set_compute_divs",
        item: "compute_divs",
        scenario: 25,
        fixture: Packet2Fixture::set(Packet2FixtureKind::ComputableDivs),
    },
    Packet2Case {
        symbol: "isl_basic_set_detect_equalities",
        item: "detect_equalities",
        scenario: 26,
        fixture: Packet2Fixture::set(Packet2FixtureKind::Equalities),
    },
    Packet2Case {
        symbol: "isl_basic_set_drop_unused_params",
        item: "drop_unused_params",
        scenario: 27,
        fixture: Packet2Fixture::set(Packet2FixtureKind::UnusedParams),
    },
    Packet2Case {
        symbol: "isl_basic_set_empty",
        item: "empty",
        scenario: 28,
        fixture: Packet2Fixture::set(Packet2FixtureKind::ParameterOnly),
    },
    Packet2Case {
        symbol: "isl_basic_set_foreach_constraint",
        item: "constraints",
        scenario: 29,
        fixture: Packet2Fixture::set(Packet2FixtureKind::Rows),
    },
    Packet2Case {
        symbol: "isl_basic_set_get_div",
        item: "local_div",
        scenario: 30,
        fixture: Packet2Fixture::set(Packet2FixtureKind::KnownDivs),
    },
    Packet2Case {
        symbol: "isl_basic_set_get_local_space",
        item: "local_space",
        scenario: 31,
        fixture: Packet2Fixture::set(Packet2FixtureKind::MixedDivs),
    },
    Packet2Case {
        symbol: "isl_basic_set_get_space",
        item: "space",
        scenario: 32,
        fixture: Packet2Fixture::set(Packet2FixtureKind::Metadata),
    },
    Packet2Case {
        symbol: "isl_basic_set_is_rational",
        item: "is_rational",
        scenario: 33,
        fixture: Packet2Fixture::set(Packet2FixtureKind::Rational),
    },
    Packet2Case {
        symbol: "isl_basic_set_plain_is_empty",
        item: "plain_is_empty",
        scenario: 34,
        fixture: Packet2Fixture::set(Packet2FixtureKind::Contradiction),
    },
    Packet2Case {
        symbol: "isl_basic_set_plain_is_equal",
        item: "plain_is_equal",
        scenario: 35,
        fixture: Packet2Fixture::set(Packet2FixtureKind::PlainPair),
    },
    Packet2Case {
        symbol: "isl_basic_set_plain_is_universe",
        item: "plain_is_universe",
        scenario: 36,
        fixture: Packet2Fixture::set(Packet2FixtureKind::Tautology),
    },
    Packet2Case {
        symbol: "isl_basic_set_remove_divs",
        item: "remove_divs",
        scenario: 37,
        fixture: Packet2Fixture::set(Packet2FixtureKind::KnownDivs),
    },
    Packet2Case {
        symbol: "isl_basic_set_remove_divs_involving_dims",
        item: "remove_local_divs_involving_params",
        scenario: 38,
        fixture: Packet2Fixture::set(Packet2FixtureKind::MixedDivs),
    },
    Packet2Case {
        symbol: "isl_basic_set_remove_divs_involving_dims",
        item: "remove_local_divs_involving_set",
        scenario: 39,
        fixture: Packet2Fixture::set(Packet2FixtureKind::MixedDivs),
    },
    Packet2Case {
        symbol: "isl_basic_set_remove_divs_involving_dims",
        item: "remove_local_divs_involving_local_divs",
        scenario: 40,
        fixture: Packet2Fixture::set(Packet2FixtureKind::MixedDivs),
    },
    Packet2Case {
        symbol: "isl_basic_set_remove_redundancies",
        item: "remove_redundancies",
        scenario: 41,
        fixture: Packet2Fixture::set(Packet2FixtureKind::Redundancies),
    },
    Packet2Case {
        symbol: "isl_basic_set_remove_unknown_divs",
        item: "remove_unknown_divs",
        scenario: 42,
        fixture: Packet2Fixture::set(Packet2FixtureKind::MixedDivs),
    },
    Packet2Case {
        symbol: "isl_basic_set_union",
        item: "union",
        scenario: 43,
        fixture: Packet2Fixture::set(Packet2FixtureKind::Conflict),
    },
    Packet2Case {
        symbol: "isl_basic_set_universe",
        item: "universe",
        scenario: 44,
        fixture: Packet2Fixture::set(Packet2FixtureKind::ParameterOnly),
    },
];

const PACKET2_EXPECTED_SYMBOLS: &[&str] = &[
    "isl_basic_map_add_constraint",
    "isl_basic_map_align_params",
    "isl_basic_map_compute_divs",
    "isl_basic_map_detect_equalities",
    "isl_basic_map_domain",
    "isl_basic_map_drop_unused_params",
    "isl_basic_map_empty",
    "isl_basic_map_foreach_constraint",
    "isl_basic_map_get_local_space",
    "isl_basic_map_get_space",
    "isl_basic_map_is_rational",
    "isl_basic_map_plain_is_empty",
    "isl_basic_map_plain_is_universe",
    "isl_basic_map_range",
    "isl_basic_map_remove_divs",
    "isl_basic_map_remove_divs_involving_dims",
    "isl_basic_map_remove_redundancies",
    "isl_basic_map_reverse",
    "isl_basic_map_union",
    "isl_basic_map_universe",
    "isl_basic_set_add_constraint",
    "isl_basic_set_align_params",
    "isl_basic_set_compute_divs",
    "isl_basic_set_detect_equalities",
    "isl_basic_set_drop_unused_params",
    "isl_basic_set_empty",
    "isl_basic_set_foreach_constraint",
    "isl_basic_set_get_div",
    "isl_basic_set_get_local_space",
    "isl_basic_set_get_space",
    "isl_basic_set_is_rational",
    "isl_basic_set_plain_is_empty",
    "isl_basic_set_plain_is_equal",
    "isl_basic_set_plain_is_universe",
    "isl_basic_set_remove_divs",
    "isl_basic_set_remove_divs_involving_dims",
    "isl_basic_set_remove_redundancies",
    "isl_basic_set_remove_unknown_divs",
    "isl_basic_set_union",
    "isl_basic_set_universe",
];

const PACKET2_EXPECTED_PAIRS: &[(&str, &str)] = &[
    ("isl_basic_map_add_constraint", "add_constraint"),
    ("isl_basic_map_align_params", "align_params"),
    ("isl_basic_map_compute_divs", "compute_divs"),
    ("isl_basic_map_detect_equalities", "detect_equalities"),
    ("isl_basic_map_domain", "domain"),
    ("isl_basic_map_drop_unused_params", "drop_unused_params"),
    ("isl_basic_map_empty", "empty"),
    ("isl_basic_map_foreach_constraint", "constraints"),
    ("isl_basic_map_get_local_space", "local_space"),
    ("isl_basic_map_get_space", "space"),
    ("isl_basic_map_is_rational", "is_rational"),
    ("isl_basic_map_plain_is_empty", "plain_is_empty"),
    ("isl_basic_map_plain_is_universe", "plain_is_universe"),
    ("isl_basic_map_range", "range"),
    ("isl_basic_map_remove_divs", "remove_divs"),
    (
        "isl_basic_map_remove_divs_involving_dims",
        "remove_local_divs_involving_params",
    ),
    (
        "isl_basic_map_remove_divs_involving_dims",
        "remove_local_divs_involving_domain",
    ),
    (
        "isl_basic_map_remove_divs_involving_dims",
        "remove_local_divs_involving_range",
    ),
    (
        "isl_basic_map_remove_divs_involving_dims",
        "remove_local_divs_involving_local_divs",
    ),
    ("isl_basic_map_remove_redundancies", "remove_redundancies"),
    ("isl_basic_map_reverse", "reverse"),
    ("isl_basic_map_union", "union"),
    ("isl_basic_map_universe", "universe"),
    ("isl_basic_set_add_constraint", "add_constraint"),
    ("isl_basic_set_align_params", "align_params"),
    ("isl_basic_set_compute_divs", "compute_divs"),
    ("isl_basic_set_detect_equalities", "detect_equalities"),
    ("isl_basic_set_drop_unused_params", "drop_unused_params"),
    ("isl_basic_set_empty", "empty"),
    ("isl_basic_set_foreach_constraint", "constraints"),
    ("isl_basic_set_get_div", "local_div"),
    ("isl_basic_set_get_local_space", "local_space"),
    ("isl_basic_set_get_space", "space"),
    ("isl_basic_set_is_rational", "is_rational"),
    ("isl_basic_set_plain_is_empty", "plain_is_empty"),
    ("isl_basic_set_plain_is_equal", "plain_is_equal"),
    ("isl_basic_set_plain_is_universe", "plain_is_universe"),
    ("isl_basic_set_remove_divs", "remove_divs"),
    (
        "isl_basic_set_remove_divs_involving_dims",
        "remove_local_divs_involving_params",
    ),
    (
        "isl_basic_set_remove_divs_involving_dims",
        "remove_local_divs_involving_set",
    ),
    (
        "isl_basic_set_remove_divs_involving_dims",
        "remove_local_divs_involving_local_divs",
    ),
    ("isl_basic_set_remove_redundancies", "remove_redundancies"),
    ("isl_basic_set_remove_unknown_divs", "remove_unknown_divs"),
    ("isl_basic_set_union", "union"),
    ("isl_basic_set_universe", "universe"),
];

#[derive(Default)]
struct WireWriter {
    bytes: Vec<u8>,
}

impl WireWriter {
    fn token(&mut self, token: &str) {
        self.token_bytes(token.as_bytes());
    }

    fn token_bytes(&mut self, token: &[u8]) {
        self.bytes
            .extend_from_slice(token.len().to_string().as_bytes());
        self.bytes.push(b':');
        self.bytes.extend_from_slice(token);
        self.bytes.push(b'\n');
    }

    fn count(&mut self, count: usize) {
        self.token(&count.to_string());
    }

    fn finish(self) -> Vec<u8> {
        self.bytes
    }
}

struct WireReader<'a> {
    bytes: &'a [u8],
    position: usize,
}

impl<'a> WireReader<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, position: 0 }
    }

    fn next(&mut self) -> Result<&'a [u8], String> {
        if self.position >= self.bytes.len() {
            return Err("truncated token length".to_owned());
        }
        let start = self.position;
        if !self.bytes[self.position].is_ascii_digit() {
            return Err("token length is not decimal".to_owned());
        }
        let mut length = 0usize;
        while self.position < self.bytes.len() && self.bytes[self.position].is_ascii_digit() {
            let digit = usize::from(self.bytes[self.position] - b'0');
            length = length
                .checked_mul(10)
                .and_then(|value| value.checked_add(digit))
                .ok_or_else(|| "token length overflow".to_owned())?;
            self.position += 1;
        }
        if self.position - start > 1 && self.bytes[start] == b'0' {
            return Err("token length has a leading zero".to_owned());
        }
        if self.bytes.get(self.position) != Some(&b':') {
            return Err("token length is missing a colon".to_owned());
        }
        self.position += 1;
        let end = self
            .position
            .checked_add(length)
            .ok_or_else(|| "token payload length overflow".to_owned())?;
        let token = self
            .bytes
            .get(self.position..end)
            .ok_or_else(|| "truncated token payload".to_owned())?;
        self.position = end;
        if self.bytes.get(self.position) != Some(&b'\n') {
            return Err("token is missing its newline".to_owned());
        }
        self.position += 1;
        Ok(token)
    }

    fn expect(&mut self, expected: &str) -> Result<(), String> {
        let token = self.next()?;
        if token == expected.as_bytes() {
            Ok(())
        } else {
            Err(format!(
                "expected {expected} record, found {:?}",
                String::from_utf8_lossy(token)
            ))
        }
    }

    fn text(&mut self, field: &str) -> Result<String, String> {
        String::from_utf8(self.next()?.to_vec()).map_err(|_| format!("{field} is not UTF-8"))
    }

    fn count(&mut self) -> Result<usize, String> {
        let token = self.next()?;
        if token.is_empty() {
            return Err("empty count".to_owned());
        }
        if token.len() > 1 && token[0] == b'0' {
            return Err("count has a leading zero".to_owned());
        }
        let mut value = 0usize;
        for byte in token {
            if !byte.is_ascii_digit() {
                return Err("count is not canonical decimal".to_owned());
            }
            value = value
                .checked_mul(10)
                .and_then(|value| value.checked_add(usize::from(*byte - b'0')))
                .ok_or_else(|| "count overflow".to_owned())?;
        }
        if value > MAX_WIRE_COUNT {
            return Err("count exceeds protocol limit".to_owned());
        }
        Ok(value)
    }

    fn finish(&self) -> Result<(), String> {
        if self.position == self.bytes.len() {
            Ok(())
        } else {
            Err("trailing data after END record".to_owned())
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum IntegerSign {
    Negative,
    Zero,
    Positive,
}

impl IntegerSign {
    fn token(self) -> &'static str {
        match self {
            Self::Negative => "NEGATIVE",
            Self::Zero => "ZERO",
            Self::Positive => "POSITIVE",
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct IntegerWire {
    sign: IntegerSign,
    chunks: Vec<u8>,
}

impl IntegerWire {
    fn zero() -> Self {
        Self {
            sign: IntegerSign::Zero,
            chunks: vec![0],
        }
    }

    fn from_i64(value: i64) -> Self {
        if value == 0 {
            return Self::zero();
        }
        let mut chunks = value.unsigned_abs().to_le_bytes().to_vec();
        while chunks.last() == Some(&0) {
            chunks.pop();
        }
        Self {
            sign: if value < 0 {
                IntegerSign::Negative
            } else {
                IntegerSign::Positive
            },
            chunks,
        }
    }

    fn from_chunks(sign: IntegerSign, chunks: Vec<u8>) -> Self {
        let value = Self { sign, chunks };
        value.validate().expect("canonical test integer chunks");
        value
    }

    fn validate(&self) -> Result<(), String> {
        if self.chunks.is_empty() {
            return Err("integer has no chunks".to_owned());
        }
        match self.sign {
            IntegerSign::Zero => {
                if self.chunks != [0] {
                    return Err("zero integer has noncanonical chunks".to_owned());
                }
            }
            IntegerSign::Negative | IntegerSign::Positive => {
                if self.chunks.last() == Some(&0) {
                    return Err("nonzero integer has a zero high chunk".to_owned());
                }
            }
        }
        Ok(())
    }

    fn is_zero(&self) -> bool {
        self.sign == IntegerSign::Zero
    }

    fn is_positive(&self) -> bool {
        self.sign == IntegerSign::Positive
    }

    fn to_val<'id>(&self, ctx: &Context<'id>) -> Val<'id> {
        self.validate().expect("validated wire integer");
        let value = ctx.val_from_chunks(1, &self.chunks);
        match self.sign {
            IntegerSign::Negative => -value,
            IntegerSign::Zero | IntegerSign::Positive => value,
        }
    }

    fn from_val(value: &Val<'_>) -> Self {
        assert!(value.is_integer(), "wire integer must be integral");
        let sign = match value.sign().expect("wire integer is rational") {
            std::cmp::Ordering::Less => IntegerSign::Negative,
            std::cmp::Ordering::Equal => IntegerSign::Zero,
            std::cmp::Ordering::Greater => IntegerSign::Positive,
        };
        let result = Self {
            sign,
            chunks: value
                .abs_num_chunks(1)
                .expect("wire integer is finite rational"),
        };
        result
            .validate()
            .expect("Val exports canonical integer chunks");
        result
    }

    fn summary(&self) -> String {
        let mut chunks = String::with_capacity(self.chunks.len() * 2);
        for byte in &self.chunks {
            write!(&mut chunks, "{byte:02x}").expect("writing to String cannot fail");
        }
        format!("{}:{chunks}", self.sign.token())
    }
}

fn write_integer(writer: &mut WireWriter, value: &IntegerWire) {
    value.validate().expect("valid wire integer");
    writer.token("INT");
    writer.token("SIGN");
    writer.token(value.sign.token());
    writer.token("CHUNKS");
    let mut chunks = String::with_capacity(value.chunks.len() * 2);
    for byte in &value.chunks {
        write!(&mut chunks, "{byte:02x}").expect("writing to String cannot fail");
    }
    writer.token(&chunks);
}

fn hex_nibble(byte: u8) -> Result<u8, String> {
    match byte {
        b'0'..=b'9' => Ok(byte - b'0'),
        b'a'..=b'f' => Ok(byte - b'a' + 10),
        _ => Err("integer chunk payload is not lowercase hexadecimal".to_owned()),
    }
}

fn read_integer(reader: &mut WireReader<'_>) -> Result<IntegerWire, String> {
    reader.expect("INT")?;
    reader.expect("SIGN")?;
    let sign = match reader.next()? {
        b"NEGATIVE" => IntegerSign::Negative,
        b"ZERO" => IntegerSign::Zero,
        b"POSITIVE" => IntegerSign::Positive,
        _ => return Err("invalid integer sign".to_owned()),
    };
    reader.expect("CHUNKS")?;
    let encoded = reader.next()?;
    if encoded.len() < 2 || encoded.len() % 2 != 0 {
        return Err("integer chunk payload has invalid length".to_owned());
    }
    let mut chunks = Vec::with_capacity(encoded.len() / 2);
    for pair in encoded.chunks_exact(2) {
        chunks.push((hex_nibble(pair[0])? << 4) | hex_nibble(pair[1])?);
    }
    let value = IntegerWire { sign, chunks };
    value.validate()?;
    Ok(value)
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct IdWire {
    name: Option<String>,
}

fn write_ids(writer: &mut WireWriter, ids: &[IdWire]) {
    writer.token("IDS");
    writer.count(ids.len());
    for id in ids {
        writer.token("ID");
        writer.token("NAME");
        match &id.name {
            Some(name) => {
                assert!(!name.as_bytes().contains(&0), "ID name contains NUL");
                writer.token("SOME");
                writer.token(name);
            }
            None => writer.token("NONE"),
        }
    }
}

fn read_ids(reader: &mut WireReader<'_>) -> Result<Vec<IdWire>, String> {
    reader.expect("IDS")?;
    let count = reader.count()?;
    let mut ids = Vec::with_capacity(count);
    for _ in 0..count {
        reader.expect("ID")?;
        reader.expect("NAME")?;
        let name = match reader.next()? {
            b"NONE" => None,
            b"SOME" => {
                let name = reader.text("ID name")?;
                if name.as_bytes().contains(&0) {
                    return Err("ID name contains NUL".to_owned());
                }
                Some(name)
            }
            _ => return Err("invalid ID name presence marker".to_owned()),
        };
        ids.push(IdWire { name });
    }
    Ok(ids)
}

fn write_ref(writer: &mut WireWriter, reference: Option<usize>, id_count: usize) {
    writer.token("REF");
    match reference {
        Some(index) => {
            assert!(index < id_count, "ID reference is out of bounds");
            writer.token("SOME");
            writer.count(index);
        }
        None => writer.token("NONE"),
    }
}

fn read_ref(reader: &mut WireReader<'_>, id_count: usize) -> Result<Option<usize>, String> {
    reader.expect("REF")?;
    match reader.next()? {
        b"NONE" => Ok(None),
        b"SOME" => {
            let index = reader.count()?;
            if index >= id_count {
                return Err("ID reference is out of bounds".to_owned());
            }
            Ok(Some(index))
        }
        _ => Err("invalid ID reference presence marker".to_owned()),
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum SpaceShape {
    Params,
    Set,
    Map,
}

impl SpaceShape {
    fn token(self) -> &'static str {
        match self {
            Self::Params => "PARAMS",
            Self::Set => "SET",
            Self::Map => "MAP",
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct SpaceWire {
    shape: SpaceShape,
    params: Vec<Option<usize>>,
    domain_tuple: Option<usize>,
    range_tuple: Option<usize>,
    domain: Vec<Option<usize>>,
    range: Vec<Option<usize>>,
    domain_nested: Option<Box<SpaceWire>>,
    range_nested: Option<Box<SpaceWire>>,
}

impl SpaceWire {
    fn validate(&self, id_count: usize) -> Result<(), String> {
        self.validate_at_depth(id_count, 0)
    }

    fn validate_at_depth(&self, id_count: usize, depth: usize) -> Result<(), String> {
        if depth > 64 {
            return Err("space nesting depth exceeds wire limit".to_owned());
        }
        for reference in self
            .params
            .iter()
            .chain(self.domain.iter())
            .chain(self.range.iter())
            .copied()
            .chain([self.domain_tuple, self.range_tuple])
            .flatten()
        {
            if reference >= id_count {
                return Err("ID reference is out of bounds".to_owned());
            }
        }
        match self.shape {
            SpaceShape::Params => {
                if self.domain_tuple.is_some()
                    || self.range_tuple.is_some()
                    || !self.domain.is_empty()
                    || !self.range.is_empty()
                    || self.domain_nested.is_some()
                    || self.range_nested.is_some()
                {
                    return Err("parameter space contains tuple metadata".to_owned());
                }
            }
            SpaceShape::Set => {
                if self.range_tuple.is_some()
                    || !self.range.is_empty()
                    || self.range_nested.is_some()
                {
                    return Err("set space contains range metadata".to_owned());
                }
            }
            SpaceShape::Map => {}
        }
        for (nested, dimensions) in [
            (self.domain_nested.as_deref(), self.domain.len()),
            (self.range_nested.as_deref(), self.range.len()),
        ] {
            let Some(nested) = nested else {
                continue;
            };
            nested.validate_at_depth(id_count, depth + 1)?;
            if nested.shape != SpaceShape::Map {
                return Err("nested tuple does not contain a map space".to_owned());
            }
            if nested.params != self.params {
                return Err("nested tuple parameters differ from outer space".to_owned());
            }
            let nested_dimensions = nested
                .domain
                .len()
                .checked_add(nested.range.len())
                .ok_or_else(|| "nested tuple dimension count overflow".to_owned())?;
            if nested_dimensions != dimensions {
                return Err("nested tuple dimension count mismatch".to_owned());
            }
        }
        Ok(())
    }

    fn total_dim(&self) -> usize {
        self.params
            .len()
            .checked_add(self.domain.len())
            .and_then(|value| value.checked_add(self.range.len()))
            .expect("space dimension count overflow")
    }
}

fn write_refs(writer: &mut WireWriter, tag: &str, refs: &[Option<usize>], id_count: usize) {
    writer.token(tag);
    writer.count(refs.len());
    for reference in refs {
        write_ref(writer, *reference, id_count);
    }
}

fn write_space(writer: &mut WireWriter, space: &SpaceWire, id_count: usize) {
    space.validate(id_count).expect("valid wire space");
    write_space_at_depth(writer, space, id_count, 0);
}

fn write_space_at_depth(writer: &mut WireWriter, space: &SpaceWire, id_count: usize, depth: usize) {
    assert!(depth <= 64, "space nesting depth exceeds wire limit");
    writer.token("SPACE");
    writer.token(space.shape.token());
    write_refs(writer, "PARAMS", &space.params, id_count);
    writer.token("TUPLES");
    write_ref(writer, space.domain_tuple, id_count);
    write_ref(writer, space.range_tuple, id_count);
    write_refs(writer, "DOMAIN", &space.domain, id_count);
    write_refs(writer, "RANGE", &space.range, id_count);
    for (tag, nested) in [
        ("DOMAIN_NESTED", space.domain_nested.as_deref()),
        ("RANGE_NESTED", space.range_nested.as_deref()),
    ] {
        writer.token(tag);
        match nested {
            Some(nested) => {
                writer.token("SOME");
                write_space_at_depth(writer, nested, id_count, depth + 1);
            }
            None => writer.token("NONE"),
        }
    }
}

fn read_refs(
    reader: &mut WireReader<'_>,
    tag: &str,
    id_count: usize,
) -> Result<Vec<Option<usize>>, String> {
    reader.expect(tag)?;
    let count = reader.count()?;
    (0..count).map(|_| read_ref(reader, id_count)).collect()
}

fn read_space(reader: &mut WireReader<'_>, id_count: usize) -> Result<SpaceWire, String> {
    read_space_at_depth(reader, id_count, 0)
}

fn read_space_at_depth(
    reader: &mut WireReader<'_>,
    id_count: usize,
    depth: usize,
) -> Result<SpaceWire, String> {
    if depth > 64 {
        return Err("space nesting depth exceeds wire limit".to_owned());
    }
    reader.expect("SPACE")?;
    let shape = match reader.next()? {
        b"PARAMS" => SpaceShape::Params,
        b"SET" => SpaceShape::Set,
        b"MAP" => SpaceShape::Map,
        _ => return Err("invalid space shape".to_owned()),
    };
    let params = read_refs(reader, "PARAMS", id_count)?;
    reader.expect("TUPLES")?;
    let domain_tuple = read_ref(reader, id_count)?;
    let range_tuple = read_ref(reader, id_count)?;
    let domain = read_refs(reader, "DOMAIN", id_count)?;
    let range = read_refs(reader, "RANGE", id_count)?;
    let mut read_nested = |tag: &str| -> Result<Option<Box<SpaceWire>>, String> {
        reader.expect(tag)?;
        match reader.next()? {
            b"NONE" => Ok(None),
            b"SOME" => Ok(Some(Box::new(read_space_at_depth(
                reader,
                id_count,
                depth + 1,
            )?))),
            _ => Err("invalid nested-space state".to_owned()),
        }
    };
    let domain_nested = read_nested("DOMAIN_NESTED")?;
    let range_nested = read_nested("RANGE_NESTED")?;
    let space = SpaceWire {
        shape,
        params,
        domain_tuple,
        range_tuple,
        domain,
        range,
        domain_nested,
        range_nested,
    };
    space.validate_at_depth(id_count, depth)?;
    Ok(space)
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct DivisionWire {
    known: bool,
    denominator: IntegerWire,
    coefficients: Vec<IntegerWire>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct LocalSpaceWire {
    space: SpaceWire,
    divisions: Vec<DivisionWire>,
}

impl LocalSpaceWire {
    fn validate(&self, id_count: usize) -> Result<(), String> {
        self.space.validate(id_count)?;
        let count = self.divisions.len();
        let coefficient_count = self
            .space
            .total_dim()
            .checked_add(count)
            .ok_or_else(|| "local division width overflow".to_owned())?;
        for division in &self.divisions {
            if division.coefficients.len() != coefficient_count {
                return Err("local division coefficient count mismatch".to_owned());
            }
            if division.known {
                if !division.denominator.is_positive() {
                    return Err("known division denominator is not positive".to_owned());
                }
            } else if !division.denominator.is_zero()
                || division.coefficients.iter().any(|value| !value.is_zero())
            {
                return Err("unknown division has represented coefficients".to_owned());
            }
        }
        Ok(())
    }
}

fn write_local_space(writer: &mut WireWriter, local: &LocalSpaceWire, id_count: usize) {
    local.validate(id_count).expect("valid wire local space");
    writer.token("LOCAL");
    write_space(writer, &local.space, id_count);
    writer.token("DIVS");
    writer.count(local.divisions.len());
    for division in &local.divisions {
        writer.token("DIV");
        writer.token("STATE");
        writer.token(if division.known { "KNOWN" } else { "UNKNOWN" });
        write_integer(writer, &division.denominator);
        writer.token("COEFFS");
        writer.count(division.coefficients.len());
        for coefficient in &division.coefficients {
            write_integer(writer, coefficient);
        }
    }
}

fn read_local_space(
    reader: &mut WireReader<'_>,
    id_count: usize,
) -> Result<LocalSpaceWire, String> {
    reader.expect("LOCAL")?;
    let space = read_space(reader, id_count)?;
    reader.expect("DIVS")?;
    let count = reader.count()?;
    let expected = space
        .total_dim()
        .checked_add(count)
        .ok_or_else(|| "local division width overflow".to_owned())?;
    let mut divisions = Vec::with_capacity(count);
    for _ in 0..count {
        reader.expect("DIV")?;
        reader.expect("STATE")?;
        let known = match reader.next()? {
            b"KNOWN" => true,
            b"UNKNOWN" => false,
            _ => return Err("invalid local division state".to_owned()),
        };
        let denominator = read_integer(reader)?;
        reader.expect("COEFFS")?;
        let coefficient_count = reader.count()?;
        if coefficient_count != expected {
            return Err("local division coefficient count mismatch".to_owned());
        }
        let coefficients = (0..coefficient_count)
            .map(|_| read_integer(reader))
            .collect::<Result<Vec<_>, _>>()?;
        divisions.push(DivisionWire {
            known,
            denominator,
            coefficients,
        });
    }
    let local = LocalSpaceWire { space, divisions };
    local.validate(id_count)?;
    Ok(local)
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct ConstraintWire {
    kind: ConstraintKind,
    local_space: LocalSpaceWire,
    coefficients: Vec<IntegerWire>,
}

impl ConstraintWire {
    fn validate(&self, id_count: usize) -> Result<(), String> {
        self.local_space.validate(id_count)?;
        let expected = self
            .local_space
            .space
            .total_dim()
            .checked_add(self.local_space.divisions.len())
            .and_then(|value| value.checked_add(1))
            .ok_or_else(|| "constraint width overflow".to_owned())?;
        if self.coefficients.len() != expected {
            return Err("constraint coefficient count mismatch".to_owned());
        }
        Ok(())
    }
}

fn write_constraint(writer: &mut WireWriter, constraint: &ConstraintWire, id_count: usize) {
    constraint
        .validate(id_count)
        .expect("valid wire constraint");
    writer.token("CONSTRAINT");
    writer.token("KIND");
    writer.token(match constraint.kind {
        ConstraintKind::Equality => "EQUALITY",
        ConstraintKind::Inequality => "INEQUALITY",
    });
    write_local_space(writer, &constraint.local_space, id_count);
    writer.token("COEFFS");
    writer.count(constraint.coefficients.len());
    for coefficient in &constraint.coefficients {
        write_integer(writer, coefficient);
    }
}

fn read_constraint(reader: &mut WireReader<'_>, id_count: usize) -> Result<ConstraintWire, String> {
    reader.expect("CONSTRAINT")?;
    reader.expect("KIND")?;
    let kind = match reader.next()? {
        b"EQUALITY" => ConstraintKind::Equality,
        b"INEQUALITY" => ConstraintKind::Inequality,
        _ => return Err("invalid constraint kind".to_owned()),
    };
    let local_space = read_local_space(reader, id_count)?;
    reader.expect("COEFFS")?;
    let count = reader.count()?;
    let coefficients = (0..count)
        .map(|_| read_integer(reader))
        .collect::<Result<Vec<_>, _>>()?;
    let constraint = ConstraintWire {
        kind,
        local_space,
        coefficients,
    };
    constraint.validate(id_count)?;
    Ok(constraint)
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum AffineStateWire {
    NaN,
    Finite {
        denominator: IntegerWire,
        coefficients: Vec<IntegerWire>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct AffineInputWire {
    local_space: LocalSpaceWire,
    state: AffineStateWire,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct AffineResultWire {
    local_space: LocalSpaceWire,
    function_space: SpaceWire,
    state: AffineStateWire,
}

fn validate_affine_state(
    state: &AffineStateWire,
    local_space: &LocalSpaceWire,
) -> Result<(), String> {
    let AffineStateWire::Finite {
        denominator,
        coefficients,
    } = state
    else {
        return Ok(());
    };
    if !denominator.is_positive() {
        return Err("affine denominator is not positive".to_owned());
    }
    let expected = local_space
        .space
        .total_dim()
        .checked_add(local_space.divisions.len())
        .and_then(|value| value.checked_add(1))
        .ok_or_else(|| "affine width overflow".to_owned())?;
    if coefficients.len() != expected {
        return Err("affine coefficient count mismatch".to_owned());
    }
    Ok(())
}

fn write_affine_input(writer: &mut WireWriter, affine: &AffineInputWire, id_count: usize) {
    affine
        .local_space
        .validate(id_count)
        .expect("valid affine local space");
    validate_affine_state(&affine.state, &affine.local_space).expect("valid affine state");
    writer.token("AFF_INPUT");
    write_local_space(writer, &affine.local_space, id_count);
    write_affine_state(writer, &affine.state);
}

fn write_affine_state(writer: &mut WireWriter, state: &AffineStateWire) {
    writer.token("STATE");
    match state {
        AffineStateWire::NaN => writer.token("NAN"),
        AffineStateWire::Finite {
            denominator,
            coefficients,
        } => {
            writer.token("FINITE");
            write_integer(writer, denominator);
            writer.token("COEFFS");
            writer.count(coefficients.len());
            for coefficient in coefficients {
                write_integer(writer, coefficient);
            }
        }
    }
}

fn read_affine_state(
    reader: &mut WireReader<'_>,
    local_space: &LocalSpaceWire,
) -> Result<AffineStateWire, String> {
    reader.expect("STATE")?;
    let state = match reader.next()? {
        b"NAN" => AffineStateWire::NaN,
        b"FINITE" => {
            let denominator = read_integer(reader)?;
            reader.expect("COEFFS")?;
            let count = reader.count()?;
            let coefficients = (0..count)
                .map(|_| read_integer(reader))
                .collect::<Result<Vec<_>, _>>()?;
            AffineStateWire::Finite {
                denominator,
                coefficients,
            }
        }
        _ => return Err("invalid affine state".to_owned()),
    };
    validate_affine_state(&state, local_space)?;
    Ok(state)
}

fn read_affine_input(
    reader: &mut WireReader<'_>,
    id_count: usize,
) -> Result<AffineInputWire, String> {
    reader.expect("AFF_INPUT")?;
    let local_space = read_local_space(reader, id_count)?;
    let state = read_affine_state(reader, &local_space)?;
    Ok(AffineInputWire { local_space, state })
}

fn read_affine_result(
    reader: &mut WireReader<'_>,
    id_count: usize,
) -> Result<AffineResultWire, String> {
    reader.expect("AFF_RESULT")?;
    let local_space = read_local_space(reader, id_count)?;
    reader.expect("FUNCTION")?;
    let function_space = read_space(reader, id_count)?;
    let state = read_affine_state(reader, &local_space)?;
    Ok(AffineResultWire {
        local_space,
        function_space,
        state,
    })
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ChecklistFixtureWire {
    None,
    Relation(Packet2Fixture),
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct ChecklistCaseWire {
    packet: usize,
    symbol: String,
    item: String,
    scenario: usize,
    fixture: ChecklistFixtureWire,
}

fn write_checklist_case(writer: &mut WireWriter, case: &ChecklistCaseWire) {
    assert!(
        matches!(
            (case.packet, &case.fixture),
            (1, ChecklistFixtureWire::None) | (2, ChecklistFixtureWire::Relation(_))
        ),
        "checklist packet and typed fixture disagree"
    );
    assert!(!case.symbol.is_empty(), "checklist C symbol is empty");
    assert!(!case.item.is_empty(), "checklist Rust item is empty");
    assert!(
        case.scenario <= MAX_WIRE_COUNT,
        "checklist scenario exceeds wire limit"
    );
    writer.token("CASE");
    writer.token("PACKET");
    writer.count(case.packet);
    writer.token("SYMBOL");
    writer.token(&case.symbol);
    writer.token("ITEM");
    writer.token(&case.item);
    writer.token("SCENARIO");
    writer.count(case.scenario);
    writer.token("FIXTURE");
    match case.fixture {
        ChecklistFixtureWire::None => writer.token("NONE"),
        ChecklistFixtureWire::Relation(fixture) => {
            writer.token("RELATION");
            writer.token(fixture.relation.token());
            writer.token(fixture.kind.token());
        }
    }
}

fn read_checklist_case(reader: &mut WireReader<'_>) -> Result<ChecklistCaseWire, String> {
    reader.expect("CASE")?;
    reader.expect("PACKET")?;
    let packet = reader.count()?;
    reader.expect("SYMBOL")?;
    let symbol = reader.text("checklist C symbol")?;
    reader.expect("ITEM")?;
    let item = reader.text("checklist Rust item")?;
    reader.expect("SCENARIO")?;
    let scenario = reader.count()?;
    reader.expect("FIXTURE")?;
    let fixture = match reader.next()? {
        b"NONE" => ChecklistFixtureWire::None,
        b"RELATION" => ChecklistFixtureWire::Relation(Packet2Fixture {
            relation: Packet2Relation::parse(reader.next()?)?,
            kind: Packet2FixtureKind::parse(reader.next()?)?,
        }),
        _ => return Err("invalid checklist fixture kind".to_owned()),
    };
    if symbol.is_empty() || item.is_empty() {
        return Err("checklist case contains an empty discriminator".to_owned());
    }
    if !matches!(
        (packet, &fixture),
        (1, ChecklistFixtureWire::None) | (2, ChecklistFixtureWire::Relation(_))
    ) {
        return Err("checklist packet and typed fixture disagree".to_owned());
    }
    Ok(ChecklistCaseWire {
        packet,
        symbol,
        item,
        scenario,
        fixture,
    })
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum ValueWire {
    NaN,
    PositiveInfinity,
    NegativeInfinity,
    Rational {
        numerator: IntegerWire,
        denominator: IntegerWire,
    },
}

fn read_value(reader: &mut WireReader<'_>) -> Result<ValueWire, String> {
    reader.expect("VALUE")?;
    match reader.next()? {
        b"NAN" => Ok(ValueWire::NaN),
        b"POSITIVE_INFINITY" => Ok(ValueWire::PositiveInfinity),
        b"NEGATIVE_INFINITY" => Ok(ValueWire::NegativeInfinity),
        b"RATIONAL" => {
            let numerator = read_integer(reader)?;
            let denominator = read_integer(reader)?;
            if !denominator.is_positive() {
                return Err("wire rational denominator is not positive".to_owned());
            }
            Ok(ValueWire::Rational {
                numerator,
                denominator,
            })
        }
        _ => Err("invalid value classification".to_owned()),
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum FactWire {
    Bool(bool),
    Ordering(std::cmp::Ordering),
    Count(usize),
    Index(Option<usize>),
    Text(Option<String>),
    Integer(IntegerWire),
}

fn read_facts(reader: &mut WireReader<'_>) -> Result<Vec<FactWire>, String> {
    reader.expect("FACTS")?;
    let count = reader.count()?;
    let mut facts = Vec::with_capacity(count);
    for _ in 0..count {
        reader.expect("FACT")?;
        facts.push(match reader.next()? {
            b"BOOL" => FactWire::Bool(match reader.next()? {
                b"TRUE" => true,
                b"FALSE" => false,
                _ => return Err("invalid boolean fact".to_owned()),
            }),
            b"ORDERING" => FactWire::Ordering(match reader.next()? {
                b"LESS" => std::cmp::Ordering::Less,
                b"EQUAL" => std::cmp::Ordering::Equal,
                b"GREATER" => std::cmp::Ordering::Greater,
                _ => return Err("invalid ordering fact".to_owned()),
            }),
            b"COUNT" => FactWire::Count(reader.count()?),
            b"INDEX" => FactWire::Index(match reader.next()? {
                b"SOME" => Some(reader.count()?),
                b"NONE" => None,
                _ => return Err("invalid optional-index fact".to_owned()),
            }),
            b"TEXT" => FactWire::Text(match reader.next()? {
                b"SOME" => Some(reader.text("text fact")?),
                b"NONE" => None,
                _ => return Err("invalid optional-text fact".to_owned()),
            }),
            b"INTEGER" => FactWire::Integer(read_integer(reader)?),
            _ => return Err("invalid Packet 1 fact kind".to_owned()),
        });
    }
    Ok(facts)
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct ConstraintRowWire {
    kind: ConstraintKind,
    coefficients: Vec<IntegerWire>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct BasicRelationWire {
    local_space: LocalSpaceWire,
    rational: bool,
    constraints: Vec<ConstraintRowWire>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct RelationWire {
    space: SpaceWire,
    basics: Vec<BasicRelationWire>,
}

fn read_relation(reader: &mut WireReader<'_>, id_count: usize) -> Result<RelationWire, String> {
    reader.expect("RELATION")?;
    let space = read_space(reader, id_count)?;
    reader.expect("BASICS")?;
    let count = reader.count()?;
    let mut basics = Vec::with_capacity(count);
    for _ in 0..count {
        reader.expect("BASIC")?;
        reader.expect("RATIONAL")?;
        let rational = match reader.next()? {
            b"TRUE" => true,
            b"FALSE" => false,
            _ => return Err("invalid rational-relation flag".to_owned()),
        };
        let local_space = read_local_space(reader, id_count)?;
        reader.expect("ROWS")?;
        let row_count = reader.count()?;
        let width = local_space
            .space
            .total_dim()
            .checked_add(local_space.divisions.len())
            .and_then(|value| value.checked_add(1))
            .ok_or_else(|| "basic-relation constraint width overflow".to_owned())?;
        let mut constraints = Vec::with_capacity(row_count);
        for _ in 0..row_count {
            reader.expect("ROW")?;
            let kind = match reader.next()? {
                b"EQUALITY" => ConstraintKind::Equality,
                b"INEQUALITY" => ConstraintKind::Inequality,
                _ => return Err("invalid basic-relation constraint kind".to_owned()),
            };
            reader.expect("COEFFS")?;
            let coefficient_count = reader.count()?;
            if coefficient_count != width {
                return Err("basic-relation constraint width mismatch".to_owned());
            }
            let coefficients = (0..coefficient_count)
                .map(|_| read_integer(reader))
                .collect::<Result<Vec<_>, _>>()?;
            constraints.push(ConstraintRowWire { kind, coefficients });
        }
        basics.push(BasicRelationWire {
            local_space,
            rational,
            constraints,
        });
    }
    Ok(RelationWire { space, basics })
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum Packet1ResultWire {
    Affine(AffineResultWire),
    Constraint(ConstraintWire),
    Constraints(Vec<ConstraintWire>),
    Space(SpaceWire),
    LocalSpace(LocalSpaceWire),
    Value(ValueWire),
    Relation(RelationWire),
    RelationFacts(RelationWire, Vec<FactWire>),
    Facts(Vec<FactWire>),
}

fn read_packet1_result(
    reader: &mut WireReader<'_>,
    id_count: usize,
) -> Result<Packet1ResultWire, String> {
    reader.expect("RESULT")?;
    match reader.next()? {
        b"AFFINE" => Ok(Packet1ResultWire::Affine(read_affine_result(
            reader, id_count,
        )?)),
        b"CONSTRAINT" => Ok(Packet1ResultWire::Constraint(read_constraint(
            reader, id_count,
        )?)),
        b"CONSTRAINTS" => {
            reader.expect("COUNT")?;
            let count = reader.count()?;
            let constraints = (0..count)
                .map(|_| read_constraint(reader, id_count))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(Packet1ResultWire::Constraints(constraints))
        }
        b"SPACE" => Ok(Packet1ResultWire::Space(read_space(reader, id_count)?)),
        b"LOCAL_SPACE" => Ok(Packet1ResultWire::LocalSpace(read_local_space(
            reader, id_count,
        )?)),
        b"VALUE" => Ok(Packet1ResultWire::Value(read_value(reader)?)),
        b"RELATION" => Ok(Packet1ResultWire::Relation(read_relation(
            reader, id_count,
        )?)),
        b"RELATION_FACTS" => Ok(Packet1ResultWire::RelationFacts(
            read_relation(reader, id_count)?,
            read_facts(reader)?,
        )),
        b"FACTS" => Ok(Packet1ResultWire::Facts(read_facts(reader)?)),
        _ => Err("invalid Packet 1 result kind".to_owned()),
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum RequestPayload {
    Constraint(ConstraintWire),
    Affines(AffineInputWire, AffineInputWire),
    Checklist(ChecklistCaseWire),
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct RequestWire {
    operation: Operation,
    ids: Vec<IdWire>,
    payload: RequestPayload,
}

fn encode_request(request: &RequestWire) -> Vec<u8> {
    let mut writer = WireWriter::default();
    writer.token(WIRE_MAGIC);
    writer.token(WIRE_VERSION);
    writer.token("REQUEST");
    writer.token(request.operation.token());
    write_ids(&mut writer, &request.ids);
    match (&request.operation, &request.payload) {
        (Operation::ConstraintNegate, RequestPayload::Constraint(constraint)) => {
            write_constraint(&mut writer, constraint, request.ids.len());
        }
        (Operation::AffAdd, RequestPayload::Affines(left, right)) => {
            write_affine_input(&mut writer, left, request.ids.len());
            write_affine_input(&mut writer, right, request.ids.len());
        }
        (Operation::Checklist, RequestPayload::Checklist(case)) => {
            assert!(
                request.ids.is_empty(),
                "checklist cases use internal typed fixtures"
            );
            write_checklist_case(&mut writer, case);
        }
        _ => panic!("operation and request payload disagree"),
    }
    writer.token("END");
    writer.finish()
}

fn decode_request(bytes: &[u8]) -> Result<RequestWire, String> {
    let mut reader = WireReader::new(bytes);
    reader.expect(WIRE_MAGIC)?;
    reader.expect(WIRE_VERSION)?;
    reader.expect("REQUEST")?;
    let operation = Operation::parse(reader.next()?)?;
    let ids = read_ids(&mut reader)?;
    let payload = match operation {
        Operation::ConstraintNegate => {
            RequestPayload::Constraint(read_constraint(&mut reader, ids.len())?)
        }
        Operation::AffAdd => RequestPayload::Affines(
            read_affine_input(&mut reader, ids.len())?,
            read_affine_input(&mut reader, ids.len())?,
        ),
        Operation::Checklist => {
            if !ids.is_empty() {
                return Err("checklist request contains external IDs".to_owned());
            }
            RequestPayload::Checklist(read_checklist_case(&mut reader)?)
        }
    };
    reader.expect("END")?;
    reader.finish()?;
    Ok(RequestWire {
        operation,
        ids,
        payload,
    })
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum FailureKind {
    InvalidOperation,
    IncompatibleSpace,
    OracleError,
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum ResultPayload {
    Constraint(ConstraintWire),
    Affine(AffineResultWire),
    Checklist {
        case: ChecklistCaseWire,
        result: Packet1ResultWire,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum OutcomeWire {
    Ok(ResultPayload),
    Failure(FailureKind),
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct ResponseWire {
    operation: Operation,
    ids: Vec<IdWire>,
    outcome: OutcomeWire,
}

fn decode_response(bytes: &[u8]) -> Result<ResponseWire, String> {
    let mut reader = WireReader::new(bytes);
    reader.expect(WIRE_MAGIC)?;
    reader.expect(WIRE_VERSION)?;
    reader.expect("RESPONSE")?;
    let operation = Operation::parse(reader.next()?)?;
    reader.expect("OUTCOME")?;
    let outcome_token = reader.next()?;
    let (ids, outcome) = match outcome_token {
        b"OK" => {
            let checklist_case = if operation == Operation::Checklist {
                Some(read_checklist_case(&mut reader)?)
            } else {
                None
            };
            let ids = read_ids(&mut reader)?;
            let payload = match operation {
                Operation::ConstraintNegate => {
                    ResultPayload::Constraint(read_constraint(&mut reader, ids.len())?)
                }
                Operation::AffAdd => {
                    ResultPayload::Affine(read_affine_result(&mut reader, ids.len())?)
                }
                Operation::Checklist => ResultPayload::Checklist {
                    case: checklist_case.expect("checklist response case"),
                    result: read_packet1_result(&mut reader, ids.len())?,
                },
            };
            (ids, OutcomeWire::Ok(payload))
        }
        b"INVALID_OPERATION" => (
            Vec::new(),
            OutcomeWire::Failure(FailureKind::InvalidOperation),
        ),
        b"INCOMPATIBLE_SPACE" => (
            Vec::new(),
            OutcomeWire::Failure(FailureKind::IncompatibleSpace),
        ),
        b"ORACLE_ERROR" => (Vec::new(), OutcomeWire::Failure(FailureKind::OracleError)),
        _ => return Err("invalid outcome classification".to_owned()),
    };
    reader.expect("END")?;
    reader.finish()?;
    Ok(ResponseWire {
        operation,
        ids,
        outcome,
    })
}

fn build_ids<'id>(ctx: &Context<'id>, specs: &[IdWire]) -> Vec<Id<'id>> {
    specs
        .iter()
        .map(|spec| {
            let token = IdToken::fresh();
            match &spec.name {
                Some(name) => ctx.id_with_token(name.as_str(), token),
                None => ctx.anonymous_id_with_token(token),
            }
        })
        .collect()
}

fn set_space_dim_ids<'id>(
    mut space: Space<'id>,
    dimension: SpaceDim,
    refs: &[Option<usize>],
    ids: &[Id<'id>],
) -> Space<'id> {
    for (position, reference) in refs.iter().enumerate() {
        if let Some(index) = reference {
            space = space.set_dim_id(dimension, position, &ids[*index]);
        }
    }
    space
}

fn build_space<'id>(ctx: &Context<'id>, wire: &SpaceWire, ids: &[Id<'id>]) -> Space<'id> {
    wire.validate(ids.len()).expect("valid wire space");
    let mut space = match wire.shape {
        SpaceShape::Params => ctx.params_space(wire.params.len()),
        SpaceShape::Set => ctx.set_space(wire.params.len(), wire.domain.len()),
        SpaceShape::Map => ctx.map_space(wire.params.len(), wire.domain.len(), wire.range.len()),
    };
    space = set_space_dim_ids(space, SpaceDim::Param, &wire.params, ids);
    match wire.shape {
        SpaceShape::Params => {}
        SpaceShape::Set => {
            if let Some(index) = wire.domain_tuple {
                space = space.set_tuple_id(SpaceTuple::Set, &ids[index]);
            }
            space = set_space_dim_ids(space, SpaceDim::Set, &wire.domain, ids);
            if let Some(nested) = &wire.domain_nested {
                space = space.set_nested(SpaceTuple::Set, build_space(ctx, nested, ids));
            }
        }
        SpaceShape::Map => {
            if let Some(index) = wire.domain_tuple {
                space = space.set_tuple_id(SpaceTuple::In, &ids[index]);
            }
            if let Some(index) = wire.range_tuple {
                space = space.set_tuple_id(SpaceTuple::Out, &ids[index]);
            }
            space = set_space_dim_ids(space, SpaceDim::In, &wire.domain, ids);
            space = set_space_dim_ids(space, SpaceDim::Out, &wire.range, ids);
            if let Some(nested) = &wire.domain_nested {
                space = space.set_nested(SpaceTuple::In, build_space(ctx, nested, ids));
            }
            if let Some(nested) = &wire.range_nested {
                space = space.set_nested(SpaceTuple::Out, build_space(ctx, nested, ids));
            }
        }
    }
    space
}

fn vector_from_integers<'id>(ctx: &Context<'id>, values: &[IntegerWire]) -> IntVec<'id> {
    let mut vector = IntVec::zero(ctx, values.len());
    for (position, value) in values.iter().enumerate() {
        vector = vector.set_element(position, value.to_val(ctx));
    }
    vector
}

fn build_local_space<'id>(
    ctx: &Context<'id>,
    wire: &LocalSpaceWire,
    ids: &[Id<'id>],
) -> LocalSpace<'id> {
    wire.validate(ids.len()).expect("valid wire local space");
    let mut local = LocalSpace::from(build_space(ctx, &wire.space, ids));
    let base = wire
        .space
        .total_dim()
        .checked_add(1)
        .expect("local division base width overflow");
    for (position, division) in wire.divisions.iter().enumerate() {
        if !division.known {
            local = local.add_unknown();
            continue;
        }
        let prefix = base
            .checked_add(position)
            .expect("local division prefix overflow");
        assert!(
            division.coefficients[prefix..]
                .iter()
                .all(IntegerWire::is_zero),
            "input division references a later local"
        );
        let coefficients = vector_from_integers(ctx, &division.coefficients[..prefix]);
        local = local.add_division(division.denominator.to_val(ctx), coefficients);
    }
    local
}

fn build_constraint<'id>(
    ctx: &Context<'id>,
    wire: &ConstraintWire,
    ids: &[Id<'id>],
) -> Constraint<'id> {
    wire.validate(ids.len()).expect("valid wire constraint");
    Constraint::new(
        build_local_space(ctx, &wire.local_space, ids),
        wire.kind,
        vector_from_integers(ctx, &wire.coefficients),
    )
}

fn build_affine<'id>(ctx: &Context<'id>, wire: &AffineInputWire, ids: &[Id<'id>]) -> Aff<'id> {
    wire.local_space
        .validate(ids.len())
        .expect("valid affine local space");
    validate_affine_state(&wire.state, &wire.local_space).expect("valid affine state");
    let local = build_local_space(ctx, &wire.local_space, ids);
    match &wire.state {
        AffineStateWire::NaN => Aff::nan_on_domain(local),
        AffineStateWire::Finite {
            denominator,
            coefficients,
        } => Aff::from_coefficients(
            local,
            denominator.to_val(ctx),
            vector_from_integers(ctx, coefficients),
        ),
    }
}

struct IdCollector<'id> {
    ids: Vec<Id<'id>>,
}

impl<'id> IdCollector<'id> {
    fn new() -> Self {
        Self { ids: Vec::new() }
    }

    fn observe(&mut self, id: Option<&Id<'id>>) -> Option<usize> {
        let id = id?;
        if let Some(index) = self.ids.iter().position(|known| known == id) {
            return Some(index);
        }
        let index = self.ids.len();
        self.ids.push(id.clone());
        Some(index)
    }

    fn wire_ids(&self) -> Vec<IdWire> {
        self.ids
            .iter()
            .map(|id| IdWire {
                name: id.name().map(str::to_owned),
            })
            .collect()
    }
}

fn observe_space<'id>(space: &Space<'id>, ids: &mut IdCollector<'id>) -> SpaceWire {
    let shape = if space.is_params() {
        SpaceShape::Params
    } else if space.is_set() {
        SpaceShape::Set
    } else {
        assert!(space.is_map(), "unrecognized runtime space shape");
        SpaceShape::Map
    };
    let params = (0..space.dim(SpaceDim::Param).expect("parameter dimensions"))
        .map(|position| ids.observe(space.dim_id(SpaceDim::Param, position)))
        .collect::<Vec<_>>();
    let (domain_tuple, range_tuple) = match shape {
        SpaceShape::Params => (None, None),
        SpaceShape::Set => (ids.observe(space.tuple_id(SpaceTuple::Set)), None),
        SpaceShape::Map => (
            ids.observe(space.tuple_id(SpaceTuple::In)),
            ids.observe(space.tuple_id(SpaceTuple::Out)),
        ),
    };
    let domain_dimension = match shape {
        SpaceShape::Params => None,
        SpaceShape::Set => Some(SpaceDim::Set),
        SpaceShape::Map => Some(SpaceDim::In),
    };
    let domain = domain_dimension.map_or_else(Vec::new, |dimension| {
        (0..space.dim(dimension).expect("domain dimensions"))
            .map(|position| ids.observe(space.dim_id(dimension, position)))
            .collect()
    });
    let range = if shape == SpaceShape::Map {
        (0..space.dim(SpaceDim::Out).expect("range dimensions"))
            .map(|position| ids.observe(space.dim_id(SpaceDim::Out, position)))
            .collect()
    } else {
        Vec::new()
    };
    let domain_nested = match shape {
        SpaceShape::Params => None,
        SpaceShape::Set => space
            .nested(SpaceTuple::Set)
            .map(|nested| Box::new(observe_space(nested, ids))),
        SpaceShape::Map => space
            .nested(SpaceTuple::In)
            .map(|nested| Box::new(observe_space(nested, ids))),
    };
    let range_nested = (shape == SpaceShape::Map)
        .then(|| space.nested(SpaceTuple::Out))
        .flatten()
        .map(|nested| Box::new(observe_space(nested, ids)));
    SpaceWire {
        shape,
        params,
        domain_tuple,
        range_tuple,
        domain,
        range,
        domain_nested,
        range_nested,
    }
}

fn integers_from_vector(vector: &IntVec<'_>) -> Vec<IntegerWire> {
    (0..vector.len())
        .map(|position| IntegerWire::from_val(&vector.element(position)))
        .collect()
}

fn observe_local_space<'id>(local: &LocalSpace<'id>, ids: &mut IdCollector<'id>) -> LocalSpaceWire {
    let space = observe_space(local.space(), ids);
    let divisions = (0..local.n_div())
        .map(|position| {
            let (denominator, coefficients) = local.raw_division(position);
            DivisionWire {
                known: !denominator.is_zero(),
                denominator: IntegerWire::from_val(&denominator),
                coefficients: integers_from_vector(&coefficients),
            }
        })
        .collect();
    LocalSpaceWire { space, divisions }
}

fn observe_constraint<'id>(
    constraint: &Constraint<'id>,
    collector: &mut IdCollector<'id>,
) -> ConstraintWire {
    ConstraintWire {
        kind: constraint.kind(),
        local_space: observe_local_space(constraint.local_space(), collector),
        coefficients: integers_from_vector(&constraint.coefficients()),
    }
}

fn response_from_constraint(constraint: &Constraint<'_>) -> ResponseWire {
    let mut collector = IdCollector::new();
    let payload = observe_constraint(constraint, &mut collector);
    ResponseWire {
        operation: Operation::ConstraintNegate,
        ids: collector.wire_ids(),
        outcome: OutcomeWire::Ok(ResultPayload::Constraint(payload)),
    }
}

fn observe_affine<'id>(affine: &Aff<'id>, collector: &mut IdCollector<'id>) -> AffineResultWire {
    let local_space = observe_local_space(affine.local_space(), collector);
    let function_space = observe_space(&affine.function_space().into_space(), collector);
    let state = if affine.is_nan() {
        AffineStateWire::NaN
    } else {
        AffineStateWire::Finite {
            denominator: IntegerWire::from_val(&affine.denominator()),
            coefficients: integers_from_vector(
                &affine.coefficients().expect("finite affine coefficients"),
            ),
        }
    };
    AffineResultWire {
        local_space,
        function_space,
        state,
    }
}

fn response_from_affine(affine: &Aff<'_>) -> ResponseWire {
    let mut collector = IdCollector::new();
    let payload = observe_affine(affine, &mut collector);
    ResponseWire {
        operation: Operation::AffAdd,
        ids: collector.wire_ids(),
        outcome: OutcomeWire::Ok(ResultPayload::Affine(payload)),
    }
}

fn observe_value(value: &Val<'_>) -> ValueWire {
    if value.is_nan() {
        ValueWire::NaN
    } else if value.is_infinity() {
        if value.is_positive() {
            ValueWire::PositiveInfinity
        } else {
            ValueWire::NegativeInfinity
        }
    } else {
        ValueWire::Rational {
            numerator: IntegerWire::from_val(
                &value.numerator().expect("finite rational numerator"),
            ),
            denominator: IntegerWire::from_val(
                &value.denominator().expect("finite rational denominator"),
            ),
        }
    }
}

fn observe_basic_relation<'id>(
    local_space: &LocalSpace<'id>,
    rational: bool,
    constraints: Vec<Constraint<'id>>,
    collector: &mut IdCollector<'id>,
) -> BasicRelationWire {
    let local_space = observe_local_space(local_space, collector);
    let constraints = constraints
        .into_iter()
        .map(|constraint| ConstraintRowWire {
            kind: constraint.kind(),
            coefficients: integers_from_vector(&constraint.coefficients()),
        })
        .collect();
    BasicRelationWire {
        local_space,
        rational,
        constraints,
    }
}

fn observe_set<'id>(set: &Set<'id>, collector: &mut IdCollector<'id>) -> RelationWire {
    let space = observe_space(set.space(), collector);
    let basics = set
        .basic_sets()
        .map(|basic| {
            observe_basic_relation(
                basic.local_space(),
                basic.is_rational(),
                basic.constraints(),
                collector,
            )
        })
        .collect();
    RelationWire { space, basics }
}

fn observe_map<'id>(map: &Map<'id>, collector: &mut IdCollector<'id>) -> RelationWire {
    let space = observe_space(map.space(), collector);
    let basics = map
        .basic_maps()
        .map(|basic| {
            observe_basic_relation(
                basic.local_space(),
                basic.is_rational(),
                basic.constraints(),
                collector,
            )
        })
        .collect();
    RelationWire { space, basics }
}

fn observe_basic_map<'id>(basic: &BasicMap<'id>, collector: &mut IdCollector<'id>) -> RelationWire {
    let space = observe_space(basic.space(), collector);
    let basic = observe_basic_relation(
        basic.local_space(),
        basic.is_rational(),
        basic.constraints(),
        collector,
    );
    RelationWire {
        space,
        basics: vec![basic],
    }
}

fn checklist_response(
    case: &ChecklistCaseWire,
    collector: IdCollector<'_>,
    result: Packet1ResultWire,
) -> ResponseWire {
    ResponseWire {
        operation: Operation::Checklist,
        ids: collector.wire_ids(),
        outcome: OutcomeWire::Ok(ResultPayload::Checklist {
            case: case.clone(),
            result,
        }),
    }
}

fn checklist_failure(kind: FailureKind) -> ResponseWire {
    ResponseWire {
        operation: Operation::Checklist,
        ids: Vec::new(),
        outcome: OutcomeWire::Failure(kind),
    }
}

fn packet2_basic_map_result<'id>(
    basic: BasicMap<'id>,
    collector: &mut IdCollector<'id>,
) -> Packet1ResultWire {
    let facts = vec![
        FactWire::Bool(basic.plain_is_empty()),
        FactWire::Bool(basic.plain_is_universe()),
        FactWire::Bool(basic.is_empty()),
        FactWire::Bool(basic.is_universe()),
        FactWire::Bool(basic.is_rational()),
        FactWire::Count(basic.n_equality()),
        FactWire::Count(basic.n_inequality()),
    ];
    let relation = observe_map(&Map::from_basic_map(basic), collector);
    Packet1ResultWire::RelationFacts(relation, facts)
}

fn packet2_basic_set_result<'id>(
    basic: BasicSet<'id>,
    collector: &mut IdCollector<'id>,
) -> Packet1ResultWire {
    let facts = vec![
        FactWire::Bool(basic.plain_is_empty()),
        FactWire::Bool(basic.plain_is_universe()),
        FactWire::Bool(basic.is_empty()),
        FactWire::Bool(basic.is_universe()),
        FactWire::Bool(basic.is_rational()),
        FactWire::Count(basic.n_equality()),
        FactWire::Count(basic.n_inequality()),
    ];
    let relation = observe_set(&Set::from_basic_set(basic), collector);
    Packet1ResultWire::RelationFacts(relation, facts)
}

fn packet2_map_result<'id>(map: Map<'id>, collector: &mut IdCollector<'id>) -> Packet1ResultWire {
    let facts = vec![
        FactWire::Bool(map.plain_is_empty()),
        FactWire::Bool(map.plain_is_universe()),
        FactWire::Bool(map.is_empty()),
        FactWire::Bool(map.is_universe()),
        FactWire::Count(map.n_basic_map()),
    ];
    let relation = observe_map(&map, collector);
    Packet1ResultWire::RelationFacts(relation, facts)
}

fn packet2_set_result<'id>(set: Set<'id>, collector: &mut IdCollector<'id>) -> Packet1ResultWire {
    let facts = vec![
        FactWire::Bool(set.plain_is_empty()),
        FactWire::Bool(set.plain_is_universe()),
        FactWire::Bool(set.is_empty()),
        FactWire::Bool(set.is_universe()),
        FactWire::Count(set.n_basic_set()),
    ];
    let relation = observe_set(&set, collector);
    Packet1ResultWire::RelationFacts(relation, facts)
}

fn packet2_constraints_result<'id>(
    constraints: Vec<Constraint<'id>>,
    collector: &mut IdCollector<'id>,
) -> Packet1ResultWire {
    Packet1ResultWire::Constraints(
        constraints
            .iter()
            .map(|constraint| observe_constraint(constraint, collector))
            .collect(),
    )
}

struct Packet1Fixture<'id> {
    parameter: Id<'id>,
    replacement: Id<'id>,
    space: SetSpace<'id>,
    local_space: LocalSpace<'id>,
    left: Aff<'id>,
    right: Aff<'id>,
    constraint: Constraint<'id>,
    plain_left: Aff<'id>,
    plain_right: Aff<'id>,
}

fn packet1_fixture<'id>(ctx: &Context<'id>) -> Packet1Fixture<'id> {
    let parameter = ctx.id("p");
    let other_parameter = ctx.id("q");
    let tuple = ctx.id("S");
    let x = ctx.id("x");
    let y = ctx.id("y");
    let replacement = ctx.id("replacement");
    let runtime = ctx
        .set_space(2, 2)
        .set_dim_id(SpaceDim::Param, 0, &parameter)
        .set_dim_id(SpaceDim::Param, 1, &other_parameter)
        .set_tuple_id(SpaceTuple::Set, &tuple)
        .set_dim_id(SpaceDim::Set, 0, &x)
        .set_dim_id(SpaceDim::Set, 1, &y);
    let space = SetSpace::try_from_space(runtime.clone()).expect("set fixture space");
    let plain_local_space = LocalSpace::from(runtime.clone());
    let plain_left = Aff::from_coefficients(
        plain_local_space.clone(),
        ctx.val(6),
        ctx.int_vec([7, 3, -2, 5, -4]),
    );
    let plain_right = Aff::from_coefficients(
        plain_local_space,
        ctx.val(10),
        ctx.int_vec([-11, -1, 4, 2, 3]),
    );
    let local_space = LocalSpace::from(runtime)
        .add_division(ctx.val(5), ctx.int_vec([3, 2, -1, 4, -2]))
        .add_division(ctx.val(7), ctx.int_vec([-1, 1, 0, 0, 2, 3]));
    let left = Aff::from_coefficients(
        local_space.clone(),
        ctx.val(6),
        ctx.int_vec([7, 3, -2, 5, -4, 2, -3]),
    );
    let right = Aff::from_coefficients(
        local_space.clone(),
        ctx.val(10),
        ctx.int_vec([-11, -1, 4, 2, 3, -5, 1]),
    );
    let constraint =
        Constraint::inequality(local_space.clone(), ctx.int_vec([9, -2, 3, 4, -5, 6, -7]));
    Packet1Fixture {
        parameter,
        replacement,
        space,
        local_space,
        left,
        right,
        constraint,
        plain_left,
        plain_right,
    }
}

fn packet1_nested_affine<'id>(ctx: &Context<'id>) -> Aff<'id> {
    let p = ctx.id("p");
    let q = ctx.id("q");
    let domain = ctx.id("A");
    let range = ctx.id("B");
    let a = ctx.id("a");
    let b = ctx.id("b");
    let nested = ctx
        .map_space(2, 1, 1)
        .set_dim_id(SpaceDim::Param, 0, &p)
        .set_dim_id(SpaceDim::Param, 1, &q)
        .set_tuple_id(SpaceTuple::In, &domain)
        .set_tuple_id(SpaceTuple::Out, &range)
        .set_dim_id(SpaceDim::In, 0, &a)
        .set_dim_id(SpaceDim::Out, 0, &b);
    let wrapped = isl::MapSpace::try_from_space(nested)
        .expect("nested map")
        .wrap()
        .into_space();
    Aff::from_coefficients(
        LocalSpace::from(wrapped),
        ctx.val(3),
        ctx.int_vec([5, 2, -1, 7, -4]),
    )
}

fn run_rust_packet1<'id>(ctx: &Context<'id>, case: &ChecklistCaseWire) -> ResponseWire {
    assert_eq!(case.packet, 1, "Packet 1 dispatch received another packet");
    assert!(
        matches!(case.fixture, ChecklistFixtureWire::None),
        "Packet 1 dispatch received a typed fixture"
    );
    let fixture = packet1_fixture(ctx);
    let mut collector = IdCollector::new();
    macro_rules! affine {
        ($value:expr) => {{
            let value = $value;
            Packet1ResultWire::Affine(observe_affine(&value, &mut collector))
        }};
    }
    macro_rules! constraint {
        ($value:expr) => {{
            let value = $value;
            Packet1ResultWire::Constraint(observe_constraint(&value, &mut collector))
        }};
    }
    macro_rules! space {
        ($value:expr) => {{
            let value = $value;
            Packet1ResultWire::Space(observe_space(&value, &mut collector))
        }};
    }
    macro_rules! local_space {
        ($value:expr) => {{
            let value = $value;
            Packet1ResultWire::LocalSpace(observe_local_space(&value, &mut collector))
        }};
    }
    macro_rules! value {
        ($value:expr) => {{
            let value = $value;
            Packet1ResultWire::Value(observe_value(&value))
        }};
    }
    macro_rules! facts {
        ($($value:expr),* $(,)?) => {
            Packet1ResultWire::Facts(vec![$($value),*])
        };
    }
    macro_rules! set {
        ($value:expr) => {{
            let value = $value;
            Packet1ResultWire::Relation(observe_set(&value, &mut collector))
        }};
    }

    let result = match case.scenario {
        0 => affine!(fixture.left.add(fixture.right).expect("compatible affines")),
        1 => affine!(
            fixture
                .left
                .add_coefficient(AffCoeffDim::In, 1, ctx.val_fraction(-9, 13))
        ),
        2 => affine!(fixture.left.add_constant(ctx.val_fraction(5, 7))),
        3 => affine!(fixture.left.add_params(2)),
        4 => affine!(fixture.left.add_domain_dims(2)),
        5 => affine!(fixture.left.add_local_divs(2)),
        6 => {
            let r = ctx.id("r");
            let model = ctx
                .params_space(3)
                .set_dim_id(SpaceDim::Param, 0, ctx.id("q"))
                .set_dim_id(SpaceDim::Param, 1, &fixture.parameter)
                .set_dim_id(SpaceDim::Param, 2, r);
            affine!(fixture.left.align_params(&model).expect("named parameters"))
        }
        7 => affine!(fixture.left.ceil()),
        8 => facts!(FactWire::Ordering(
            fixture.left.coefficient_sign(AffCoeffDim::Param, 1)
        )),
        9 => facts!(FactWire::Count(fixture.left.dim(AffCoeffDim::Div))),
        10 => facts!(FactWire::Count(fixture.left.total_dim())),
        11 => {
            let divisor =
                Aff::constant_on_domain(fixture.local_space.clone(), ctx.val_fraction(-3, 4));
            affine!(fixture.left.div(divisor).expect("compatible divisor"))
        }
        12 => affine!(packet1_nested_affine(ctx).domain_reverse()),
        13 => affine!(fixture.left.drop_params(0..1)),
        14 => affine!(fixture.left.drop_domain_dims(0..1)),
        15 => affine!(fixture.left.drop_local_divs(0..1)),
        16 => set!(
            fixture
                .plain_left
                .eq_set(fixture.plain_right)
                .expect("compatible affines")
        ),
        17 => {
            let point = Point::new(
                fixture.space.clone(),
                ctx.val(2),
                ctx.int_vec([4, -2, 6, 10]),
            );
            value!(fixture.left.eval(&point).expect("compatible point"))
        }
        18 => facts!(FactWire::Index(
            fixture.left.find_dim_by_name(AffCoeffDim::In, "y")
        )),
        19 => affine!(fixture.left.floor()),
        20 => set!(
            fixture
                .plain_left
                .ge_set(fixture.plain_right)
                .expect("compatible affines")
        ),
        21 => value!(fixture.left.coefficient(AffCoeffDim::Div, 1)),
        22 => value!(fixture.left.constant()),
        23 => facts!(FactWire::Bool(
            fixture.left.ctx().id("ctx-probe") == ctx.id("ctx-probe")
        )),
        24 => value!(fixture.left.denominator()),
        25 => facts!(FactWire::Text(
            fixture.left.dim_name(AffCoeffDim::In, 0).map(str::to_owned)
        )),
        26 => affine!(fixture.left.local_div(1)),
        27 => local_space!(fixture.left.local_space().clone()),
        28 => space!(fixture.left.domain_space().into_space()),
        29 => local_space!(fixture.left.function_local_space()),
        30 => space!(fixture.left.function_space().into_space()),
        31 => set!(
            fixture
                .plain_left
                .gt_set(fixture.plain_right)
                .expect("compatible affines")
        ),
        32 => affine!(fixture.left.insert_params(1, 2)),
        33 => affine!(fixture.left.insert_domain_dims(1, 2)),
        34 => affine!(fixture.left.insert_local_divs(1, 2)),
        35 => facts!(FactWire::Bool(
            fixture.left.involves_dims(AffCoeffDim::In, 0..2)
        )),
        36 => facts!(FactWire::Bool(fixture.left.involves_locals())),
        37 => {
            let constant = Aff::constant_on_domain(fixture.local_space.clone(), 7);
            facts!(FactWire::Bool(constant.is_constant()))
        }
        38 => {
            let nan = Aff::nan_on_domain(fixture.local_space.clone());
            facts!(FactWire::Bool(nan.is_nan()))
        }
        39 => set!(
            fixture
                .plain_left
                .le_set(fixture.plain_right)
                .expect("compatible affines")
        ),
        40 => set!(
            fixture
                .plain_left
                .lt_set(fixture.plain_right)
                .expect("compatible affines")
        ),
        41 => affine!(fixture.left.mod_floor(5)),
        42 => affine!(fixture.left.move_params_to_domain(1, 0..1)),
        43 => affine!(fixture.left.move_domain_to_params(1, 0..1)),
        44 => {
            let factor =
                Aff::constant_on_domain(fixture.local_space.clone(), ctx.val_fraction(2, 3));
            affine!(fixture.left.mul(factor).expect("compatible factor"))
        }
        45 => affine!(Aff::nan_on_domain(fixture.local_space.clone())),
        46 => set!(
            fixture
                .plain_left
                .ne_set(fixture.plain_right)
                .expect("compatible affines")
        ),
        47 => affine!(fixture.left.neg()),
        48 => affine!(std::ops::Neg::neg(fixture.left)),
        49 => affine!(Aff::param_on_domain(
            fixture.space.clone(),
            &fixture.parameter
        )),
        50 => facts!(FactWire::Bool(
            fixture.left.plain_is_equal(&fixture.left.clone())
        )),
        51 => {
            let zero = Aff::zero_on_domain(fixture.local_space.clone());
            facts!(FactWire::Bool(zero.plain_is_zero()))
        }
        52 => affine!(fixture.left.scale_down(ctx.val_fraction(7, 11))),
        53 => affine!(fixture.left.scale(ctx.val_fraction(-7, 11))),
        54 => affine!(
            fixture
                .left
                .set_coefficient(AffCoeffDim::In, 1, ctx.val_fraction(-9, 13))
        ),
        55 => affine!(fixture.left.set_constant(ctx.val_fraction(5, 7))),
        56 => affine!(
            fixture
                .left
                .set_dim_id(AffCoeffDim::In, 0, &fixture.replacement)
        ),
        57 => affine!(fixture.left.set_dim_name(AffCoeffDim::In, 0, "renamed")),
        58 => affine!(fixture.left.set_domain_tuple_id(&fixture.replacement)),
        59 => affine!(fixture.left.sub(fixture.right).expect("compatible affines")),
        60 => affine!(Aff::constant_on_domain(
            fixture.local_space.clone(),
            ctx.val_fraction(-7, 11)
        )),
        61 => affine!(Aff::variable_on_domain(
            fixture.local_space.clone(),
            AffCoeffDim::Div,
            1
        )),
        62 => affine!(Aff::zero_on_domain(fixture.local_space.clone())),
        63 => {
            let basic = match fixture.plain_left.try_into_basic_map() {
                Ok(basic) => basic,
                Err(_) => panic!("finite affine converts to a basic map"),
            };
            Packet1ResultWire::Relation(observe_basic_map(&basic, &mut collector))
        }
        64 => constraint!(Constraint::equality(
            fixture.local_space.clone(),
            IntVec::zero(ctx, 7)
        )),
        65 => constraint!(Constraint::inequality(
            fixture.local_space.clone(),
            IntVec::zero(ctx, 7)
        )),
        66 => {
            let other = Constraint::inequality(
                fixture.local_space.clone(),
                ctx.int_vec([9, -2, 3, 4, -5, 6, 8]),
            );
            facts!(FactWire::Ordering(
                fixture.constraint.cmp_last_non_zero(&other)
            ))
        }
        67 => facts!(FactWire::Count(fixture.constraint.dim(LocalSpaceDim::Div))),
        68 => facts!(FactWire::Count(fixture.constraint.total_dim())),
        69 => affine!(fixture.constraint.aff()),
        70 => affine!(fixture.constraint.bound(LocalSpaceDim::Set, 0)),
        71 => value!(fixture.constraint.coefficient(LocalSpaceDim::Div, 1)),
        72 => value!(fixture.constraint.constant()),
        73 => facts!(FactWire::Bool(
            fixture.constraint.ctx().id("ctx-probe") == ctx.id("ctx-probe")
        )),
        74 => facts!(FactWire::Text(
            fixture
                .constraint
                .dim_name(LocalSpaceDim::Set, 0)
                .map(str::to_owned)
        )),
        75 => affine!(fixture.constraint.local_div(1)),
        76 => local_space!(fixture.constraint.local_space().clone()),
        77 => space!(fixture.constraint.space().clone()),
        78 => facts!(FactWire::Bool(
            fixture.constraint.involves_dims(LocalSpaceDim::Set, 0..2)
        )),
        79 => {
            let div_constraint = Constraint::inequality(
                fixture.local_space.clone(),
                ctx.int_vec([3, 2, -1, 4, -2, -5, 0]),
            );
            facts!(FactWire::Bool(div_constraint.is_div_constraint()))
        }
        80 => facts!(FactWire::Bool(
            fixture.constraint.is_equal(&fixture.constraint.clone())
        )),
        81 => {
            let equality = Constraint::equality(
                fixture.local_space.clone(),
                ctx.int_vec([9, -2, 3, 4, -5, 6, -7]),
            );
            facts!(FactWire::Bool(equality.is_equality()))
        }
        82 => facts!(FactWire::Bool(
            fixture.constraint.is_lower_bound(LocalSpaceDim::Set, 0)
        )),
        83 => facts!(FactWire::Bool(
            fixture.constraint.is_upper_bound(LocalSpaceDim::Set, 1)
        )),
        84 => constraint!(fixture.constraint.negate()),
        85 => {
            let other = Constraint::inequality(
                fixture.local_space.clone(),
                ctx.int_vec([9, -2, 3, 4, -5, 6, 8]),
            );
            facts!(FactWire::Ordering(fixture.constraint.plain_cmp(&other)))
        }
        86 => constraint!(
            fixture
                .constraint
                .set_coefficient(LocalSpaceDim::Set, 1, -13)
        ),
        87 => constraint!(fixture.constraint.set_constant(17)),
        88 => constraint!(Constraint::equality_from_aff(fixture.left)),
        89 => constraint!(Constraint::inequality_from_aff(fixture.left)),
        _ => panic!("unknown Packet 1 scenario {}", case.scenario),
    };
    checklist_response(case, collector, result)
}

fn packet2_equality<'id>(
    ctx: &Context<'id>,
    local: &LocalSpace<'id>,
    coefficients: &[i64],
) -> Constraint<'id> {
    Constraint::equality(local.clone(), ctx.int_vec(coefficients.iter().copied()))
}

fn packet2_inequality<'id>(
    ctx: &Context<'id>,
    local: &LocalSpace<'id>,
    coefficients: &[i64],
) -> Constraint<'id> {
    Constraint::inequality(local.clone(), ctx.int_vec(coefficients.iter().copied()))
}

fn packet2_map_space<'id>(ctx: &Context<'id>, kind: Packet2FixtureKind) -> MapSpace<'id> {
    let space = match kind {
        Packet2FixtureKind::Zero => ctx.map_space(0, 0, 0),
        Packet2FixtureKind::Metadata => ctx
            .map_space(1, 2, 3)
            .set_dim_id(SpaceDim::Param, 0, ctx.id("meta-p"))
            .set_tuple_name(SpaceTuple::In, "Input")
            .set_tuple_id(SpaceTuple::Out, ctx.id("OutputId"))
            .set_dim_name(SpaceDim::In, 0, "i")
            .set_dim_id(SpaceDim::In, 1, ctx.id("j-id"))
            .set_dim_name(SpaceDim::Out, 0, "o0")
            .set_dim_id(SpaceDim::Out, 1, ctx.id("o1-id")),
        Packet2FixtureKind::NamedParams => ctx
            .map_space(2, 1, 2)
            .set_dim_id(SpaceDim::Param, 0, ctx.id("align-b"))
            .set_dim_id(SpaceDim::Param, 1, ctx.id("align-a"))
            .set_tuple_name(SpaceTuple::In, "NamedInput")
            .set_tuple_name(SpaceTuple::Out, "NamedOutput"),
        Packet2FixtureKind::UnusedParams => ctx
            .map_space(2, 1, 1)
            .set_dim_id(SpaceDim::Param, 0, ctx.id("unused"))
            .set_dim_id(SpaceDim::Param, 1, ctx.id("used")),
        Packet2FixtureKind::KnownDivs
        | Packet2FixtureKind::MixedDivs
        | Packet2FixtureKind::ComputableDivs => ctx
            .map_space(1, 2, 1)
            .set_dim_id(SpaceDim::Param, 0, ctx.id("div-p"))
            .set_dim_name(SpaceDim::In, 0, "div-i0")
            .set_dim_name(SpaceDim::In, 1, "div-i1")
            .set_dim_name(SpaceDim::Out, 0, "div-o"),
        Packet2FixtureKind::Asymmetric => ctx
            .map_space(1, 1, 2)
            .set_dim_id(SpaceDim::Param, 0, ctx.id("asym-p"))
            .set_tuple_id(SpaceTuple::In, ctx.id("AsymDomain"))
            .set_tuple_name(SpaceTuple::Out, "AsymRange")
            .set_dim_name(SpaceDim::In, 0, "source")
            .set_dim_name(SpaceDim::Out, 0, "first")
            .set_dim_id(SpaceDim::Out, 1, ctx.id("second-id")),
        Packet2FixtureKind::Rows
        | Packet2FixtureKind::Equalities
        | Packet2FixtureKind::Redundancies
        | Packet2FixtureKind::Rational
        | Packet2FixtureKind::Union => ctx.map_space(0, 1, 1),
        _ => panic!("fixture {kind:?} is not map-shaped"),
    };
    MapSpace::try_from_space(space).expect("Packet 2 map fixture space")
}

fn packet2_set_space<'id>(ctx: &Context<'id>, kind: Packet2FixtureKind) -> SetSpace<'id> {
    let space = match kind {
        Packet2FixtureKind::ModuloDivs => ctx.set_space(0, 3),
        Packet2FixtureKind::Zero => ctx.set_space(0, 0),
        Packet2FixtureKind::ParameterOnly => ctx
            .set_space(2, 0)
            .set_dim_id(SpaceDim::Param, 0, ctx.id("only-p"))
            .set_dim_id(SpaceDim::Param, 1, ctx.id("only-q"))
            .set_tuple_name(SpaceTuple::Set, "ParameterOnly"),
        Packet2FixtureKind::Metadata => ctx
            .set_space(1, 2)
            .set_dim_id(SpaceDim::Param, 0, ctx.id("set-meta-p"))
            .set_tuple_id(SpaceTuple::Set, ctx.id("SetMetadata"))
            .set_dim_name(SpaceDim::Set, 0, "sx")
            .set_dim_id(SpaceDim::Set, 1, ctx.id("sy-id")),
        Packet2FixtureKind::NamedParams => ctx
            .set_space(2, 1)
            .set_dim_id(SpaceDim::Param, 0, ctx.id("align-b"))
            .set_dim_id(SpaceDim::Param, 1, ctx.id("align-a"))
            .set_tuple_name(SpaceTuple::Set, "NamedSet"),
        Packet2FixtureKind::UnusedParams => ctx
            .set_space(2, 1)
            .set_dim_id(SpaceDim::Param, 0, ctx.id("unused"))
            .set_dim_id(SpaceDim::Param, 1, ctx.id("used")),
        Packet2FixtureKind::KnownDivs
        | Packet2FixtureKind::MixedDivs
        | Packet2FixtureKind::ComputableDivs => ctx
            .set_space(1, 2)
            .set_dim_id(SpaceDim::Param, 0, ctx.id("div-p"))
            .set_dim_name(SpaceDim::Set, 0, "div-s0")
            .set_dim_name(SpaceDim::Set, 1, "div-s1"),
        Packet2FixtureKind::Rows
        | Packet2FixtureKind::Contradiction
        | Packet2FixtureKind::Tautology
        | Packet2FixtureKind::Equalities
        | Packet2FixtureKind::Redundancies
        | Packet2FixtureKind::Rational
        | Packet2FixtureKind::PlainPair => ctx.set_space(0, 1),
        _ => panic!("fixture {kind:?} is not set-shaped"),
    };
    SetSpace::try_from_space(space).expect("Packet 2 set fixture space")
}

fn packet2_map_fixture<'id>(ctx: &Context<'id>, kind: Packet2FixtureKind) -> BasicMap<'id> {
    let space = packet2_map_space(ctx, kind);
    let local = LocalSpace::from(space.clone().into_space());
    match kind {
        Packet2FixtureKind::Zero | Packet2FixtureKind::Metadata => BasicMap::universe(space),
        Packet2FixtureKind::Rows => BasicMap::universe(space)
            .add_constraint(packet2_equality(ctx, &local, &[-1, -1, 1]))
            .add_constraint(packet2_inequality(ctx, &local, &[0, 1, 0]))
            .add_constraint(packet2_inequality(ctx, &local, &[0, 1, 0]))
            .add_constraint(packet2_inequality(ctx, &local, &[0, 0, 0])),
        Packet2FixtureKind::Equalities => BasicMap::universe(space)
            .add_constraint(packet2_inequality(ctx, &local, &[0, -1, 1]))
            .add_constraint(packet2_inequality(ctx, &local, &[0, 1, -1]))
            .add_constraint(packet2_inequality(ctx, &local, &[0, -1, 1]))
            .add_constraint(packet2_inequality(ctx, &local, &[0, 0, 0])),
        Packet2FixtureKind::Redundancies => BasicMap::universe(space)
            .add_constraint(packet2_equality(ctx, &local, &[0, -1, 1]))
            .add_constraint(packet2_equality(ctx, &local, &[0, -1, 1]))
            .add_constraint(packet2_inequality(ctx, &local, &[0, 1, 0]))
            .add_constraint(packet2_inequality(ctx, &local, &[-1, 1, 0]))
            .add_constraint(packet2_inequality(ctx, &local, &[-1, 1, 0]))
            .add_constraint(packet2_inequality(ctx, &local, &[0, 0, 0])),
        Packet2FixtureKind::KnownDivs
        | Packet2FixtureKind::MixedDivs
        | Packet2FixtureKind::ComputableDivs => {
            let mut local = local
                .add_division(2_i64, ctx.int_vec([0_i64, 1, 1, 0, 1]))
                .add_division(3_i64, ctx.int_vec([1_i64, 0, 0, 1, 0, 1]));
            if kind != Packet2FixtureKind::KnownDivs {
                local = local.add_unknown();
            }
            let (coefficients, equality) = match kind {
                Packet2FixtureKind::KnownDivs => (vec![0_i64, 0, 0, 0, 0, 1, -1], false),
                Packet2FixtureKind::MixedDivs => (vec![0_i64, 0, 0, 0, 0, 1, -1, 0], false),
                Packet2FixtureKind::ComputableDivs => (vec![0_i64, 0, 0, 0, 0, 0, -1, 1], true),
                _ => unreachable!("matched Packet 2 division fixtures"),
            };
            let constraint = if equality {
                Constraint::equality(local, ctx.int_vec(coefficients))
            } else {
                Constraint::inequality(local, ctx.int_vec(coefficients))
            };
            BasicMap::from_local_space(constraint.local_space().clone()).add_constraint(constraint)
        }
        Packet2FixtureKind::NamedParams => BasicMap::universe(space)
            .add_constraint(packet2_inequality(ctx, &local, &[0, 2, -3, 4, -5, 6])),
        Packet2FixtureKind::UnusedParams => BasicMap::universe(space)
            .add_constraint(packet2_inequality(ctx, &local, &[0, 0, 3, 1, -1])),
        Packet2FixtureKind::Rational => BasicMap::universe(space)
            .set_rational(true)
            .add_constraint(packet2_equality(ctx, &local, &[-1, -2, 2])),
        Packet2FixtureKind::Union => {
            BasicMap::universe(space).add_constraint(packet2_equality(ctx, &local, &[0, -1, 1]))
        }
        Packet2FixtureKind::Asymmetric => BasicMap::universe(space)
            .add_constraint(packet2_equality(ctx, &local, &[-1, 0, -1, 1, 0]))
            .add_constraint(packet2_inequality(ctx, &local, &[0, 0, 0, 0, 1])),
        _ => panic!("fixture {kind:?} has no map value"),
    }
}

fn packet2_set_fixture<'id>(ctx: &Context<'id>, kind: Packet2FixtureKind) -> BasicSet<'id> {
    let space = packet2_set_space(ctx, kind);
    let local = LocalSpace::from(space.clone().into_space());
    match kind {
        Packet2FixtureKind::Zero
        | Packet2FixtureKind::ParameterOnly
        | Packet2FixtureKind::Metadata => BasicSet::universe(space),
        Packet2FixtureKind::Rows => BasicSet::universe(space)
            .add_constraint(packet2_equality(ctx, &local, &[0, 1]))
            .add_constraint(packet2_inequality(ctx, &local, &[0, 1]))
            .add_constraint(packet2_inequality(ctx, &local, &[0, 1]))
            .add_constraint(packet2_inequality(ctx, &local, &[0, 0])),
        Packet2FixtureKind::Contradiction => {
            BasicSet::universe(space).add_constraint(packet2_inequality(ctx, &local, &[-1, 0]))
        }
        Packet2FixtureKind::Tautology => {
            BasicSet::universe(space).add_constraint(packet2_inequality(ctx, &local, &[0, 0]))
        }
        Packet2FixtureKind::Equalities => BasicSet::universe(space)
            .set_rational(true)
            .add_constraint(packet2_equality(ctx, &local, &[-1, 2]))
            .set_rational(false),
        Packet2FixtureKind::Redundancies => BasicSet::universe(space)
            .add_constraint(packet2_equality(ctx, &local, &[0, 1]))
            .add_constraint(packet2_equality(ctx, &local, &[0, 1]))
            .add_constraint(packet2_inequality(ctx, &local, &[0, 1]))
            .add_constraint(packet2_inequality(ctx, &local, &[-1, 1]))
            .add_constraint(packet2_inequality(ctx, &local, &[-1, 1]))
            .add_constraint(packet2_inequality(ctx, &local, &[0, 0])),
        Packet2FixtureKind::ModuloDivs => {
            let local = local.add_division(2_i64, ctx.int_vec([0_i64, 0, 1, 1]));
            BasicSet::from_local_space(local.clone())
                .add_constraint(packet2_inequality(ctx, &local, &[0, -1, 2, 0, -4]))
                .add_constraint(packet2_inequality(ctx, &local, &[1, 1, -2, 0, 4]))
                .add_constraint(packet2_inequality(ctx, &local, &[0, 0, 1, 0, 0]))
                .add_constraint(packet2_inequality(ctx, &local, &[1, 0, -1, 0, 0]))
        }
        Packet2FixtureKind::KnownDivs
        | Packet2FixtureKind::MixedDivs
        | Packet2FixtureKind::ComputableDivs => {
            let mut local = local
                .add_division(2_i64, ctx.int_vec([0_i64, 1, 1, 0]))
                .add_division(3_i64, ctx.int_vec([1_i64, 0, 0, 1, 1]));
            if kind != Packet2FixtureKind::KnownDivs {
                local = local.add_unknown();
            }
            let (coefficients, equality) = match kind {
                Packet2FixtureKind::KnownDivs => (vec![0_i64, 0, 0, 0, 1, -1], false),
                Packet2FixtureKind::MixedDivs => (vec![0_i64, 0, 0, 0, 1, -1, 0], false),
                Packet2FixtureKind::ComputableDivs => (vec![0_i64, 0, 0, 0, 0, -1, 1], true),
                _ => unreachable!("matched Packet 2 division fixtures"),
            };
            let constraint = if equality {
                Constraint::equality(local, ctx.int_vec(coefficients))
            } else {
                Constraint::inequality(local, ctx.int_vec(coefficients))
            };
            let result = BasicSet::from_local_space(constraint.local_space().clone())
                .add_constraint(constraint);
            if kind == Packet2FixtureKind::KnownDivs {
                result.set_rational(true)
            } else {
                result
            }
        }
        Packet2FixtureKind::NamedParams => BasicSet::universe(space)
            .add_constraint(packet2_inequality(ctx, &local, &[0, 2, -3, 4])),
        Packet2FixtureKind::UnusedParams => {
            BasicSet::universe(space).add_constraint(packet2_inequality(ctx, &local, &[0, 0, 3, 1]))
        }
        Packet2FixtureKind::Rational => BasicSet::universe(space)
            .set_rational(true)
            .add_constraint(packet2_equality(ctx, &local, &[-1, 2])),
        Packet2FixtureKind::PlainPair => BasicSet::universe(space)
            .add_constraint(packet2_inequality(ctx, &local, &[0, 1]))
            .add_constraint(packet2_inequality(ctx, &local, &[0, 1])),
        _ => panic!("fixture {kind:?} has no set value"),
    }
}

fn packet2_alignment_model<'id>(ctx: &Context<'id>, space: &Space<'id>) -> Space<'id> {
    let b = space
        .dim_id(SpaceDim::Param, 0)
        .expect("named Packet 2 parameter")
        .clone();
    let a = space
        .dim_id(SpaceDim::Param, 1)
        .expect("named Packet 2 parameter")
        .clone();
    ctx.params_space(3)
        .set_dim_id(SpaceDim::Param, 0, a)
        .set_dim_id(SpaceDim::Param, 1, ctx.id("align-c"))
        .set_dim_id(SpaceDim::Param, 2, b)
}

fn packet2_map_union_pair<'id>(ctx: &Context<'id>) -> (BasicMap<'id>, BasicMap<'id>) {
    let space = packet2_map_space(ctx, Packet2FixtureKind::Union);
    let local = LocalSpace::from(space.clone().into_space());
    let left = BasicMap::universe(space.clone()).add_constraint(packet2_equality(
        ctx,
        &local,
        &[0, -1, 1],
    ));
    let right =
        BasicMap::universe(space).add_constraint(packet2_equality(ctx, &local, &[-1, -1, 1]));
    (left, right)
}

fn packet2_set_plain_pair<'id>(ctx: &Context<'id>) -> (BasicSet<'id>, BasicSet<'id>) {
    let left = packet2_set_fixture(ctx, Packet2FixtureKind::PlainPair);
    let space =
        SetSpace::try_from_space(left.space().clone()).expect("Packet 2 plain-pair set space");
    let local = LocalSpace::from(space.clone().into_space());
    let right = BasicSet::universe(space).add_constraint(packet2_inequality(ctx, &local, &[0, 1]));
    (left, right)
}

fn packet2_set_conflict_pair<'id>(ctx: &Context<'id>) -> (BasicSet<'id>, BasicSet<'id>) {
    let tuple = ctx.id("ConflictSet");
    let dimension = ctx.id("conflict-x");
    let repeated = ctx.id("conflict-p");
    let left_space = SetSpace::try_from_space(
        ctx.set_space(2, 1)
            .set_dim_id(SpaceDim::Param, 0, &repeated)
            .set_dim_id(SpaceDim::Param, 1, &repeated)
            .set_tuple_id(SpaceTuple::Set, &tuple)
            .set_dim_id(SpaceDim::Set, 0, &dimension),
    )
    .expect("left Packet 2 conflict space");
    let right_space = SetSpace::try_from_space(
        ctx.set_space(2, 1)
            .set_dim_id(SpaceDim::Param, 0, repeated)
            .set_dim_id(SpaceDim::Param, 1, ctx.id("conflict-q"))
            .set_tuple_id(SpaceTuple::Set, tuple)
            .set_dim_id(SpaceDim::Set, 0, dimension),
    )
    .expect("right Packet 2 conflict space");
    let left_local = LocalSpace::from(left_space.clone().into_space());
    let right_local = LocalSpace::from(right_space.clone().into_space());
    (
        BasicSet::universe(left_space).add_constraint(packet2_inequality(
            ctx,
            &left_local,
            &[0, 0, 0, 1],
        )),
        BasicSet::universe(right_space).add_constraint(packet2_inequality(
            ctx,
            &right_local,
            &[0, 0, 0, 1],
        )),
    )
}

fn run_rust_packet2<'id>(ctx: &Context<'id>, case: &ChecklistCaseWire) -> ResponseWire {
    assert_eq!(case.packet, 2, "Packet 2 dispatch received another packet");
    let ChecklistFixtureWire::Relation(fixture) = case.fixture else {
        panic!("Packet 2 dispatch requires a typed relation fixture");
    };
    let expected = PACKET2_CASES
        .get(case.scenario)
        .copied()
        .or_else(|| (case.scenario == PACKET2_MODULO_CASE.scenario).then_some(PACKET2_MODULO_CASE))
        .unwrap_or_else(|| panic!("unknown Packet 2 scenario {}", case.scenario));
    assert_eq!(case.symbol, expected.symbol, "Packet 2 C symbol mismatch");
    assert_eq!(case.item, expected.item, "Packet 2 Rust item mismatch");
    assert_eq!(fixture, expected.fixture, "Packet 2 typed fixture mismatch");

    let mut collector = IdCollector::new();
    let result = match case.scenario {
        0 => {
            let map = packet2_map_fixture(ctx, Packet2FixtureKind::Rows);
            let local = map.local_space().clone();
            packet2_basic_map_result(
                map.add_constraint(packet2_inequality(ctx, &local, &[-1, 0, 0])),
                &mut collector,
            )
        }
        1 => {
            let map = packet2_map_fixture(ctx, Packet2FixtureKind::NamedParams);
            let model = packet2_alignment_model(ctx, map.space());
            packet2_basic_map_result(
                map.align_params(&model)
                    .expect("named map parameters align"),
                &mut collector,
            )
        }
        2 => packet2_map_result(
            packet2_map_fixture(ctx, Packet2FixtureKind::ComputableDivs).compute_divs(),
            &mut collector,
        ),
        3 => packet2_basic_map_result(
            packet2_map_fixture(ctx, Packet2FixtureKind::Equalities).detect_equalities(),
            &mut collector,
        ),
        4 => packet2_basic_set_result(
            packet2_map_fixture(ctx, Packet2FixtureKind::KnownDivs).domain(),
            &mut collector,
        ),
        5 => packet2_basic_map_result(
            packet2_map_fixture(ctx, Packet2FixtureKind::UnusedParams).drop_unused_params(),
            &mut collector,
        ),
        6 => packet2_basic_map_result(
            BasicMap::empty(packet2_map_space(ctx, Packet2FixtureKind::Metadata)),
            &mut collector,
        ),
        7 => packet2_constraints_result(
            packet2_map_fixture(ctx, Packet2FixtureKind::Rows).constraints(),
            &mut collector,
        ),
        8 => {
            let map = packet2_map_fixture(ctx, Packet2FixtureKind::MixedDivs);
            Packet1ResultWire::LocalSpace(observe_local_space(map.local_space(), &mut collector))
        }
        9 => {
            let map = packet2_map_fixture(ctx, Packet2FixtureKind::Metadata);
            Packet1ResultWire::Space(observe_space(map.space(), &mut collector))
        }
        10 => Packet1ResultWire::Facts(vec![FactWire::Bool(
            packet2_map_fixture(ctx, Packet2FixtureKind::Rational).is_rational(),
        )]),
        11 => Packet1ResultWire::Facts(vec![FactWire::Bool(
            BasicMap::empty(packet2_map_space(ctx, Packet2FixtureKind::Metadata)).plain_is_empty(),
        )]),
        12 => Packet1ResultWire::Facts(vec![FactWire::Bool(
            packet2_map_fixture(ctx, Packet2FixtureKind::Zero).plain_is_universe(),
        )]),
        13 => packet2_basic_set_result(
            packet2_map_fixture(ctx, Packet2FixtureKind::KnownDivs).range(),
            &mut collector,
        ),
        14 => packet2_basic_map_result(
            packet2_map_fixture(ctx, Packet2FixtureKind::KnownDivs).remove_divs(),
            &mut collector,
        ),
        15 => packet2_basic_map_result(
            packet2_map_fixture(ctx, Packet2FixtureKind::MixedDivs)
                .remove_local_divs_involving_params(0..1),
            &mut collector,
        ),
        16 => packet2_basic_map_result(
            packet2_map_fixture(ctx, Packet2FixtureKind::MixedDivs)
                .remove_local_divs_involving_domain(0..1),
            &mut collector,
        ),
        17 => packet2_basic_map_result(
            packet2_map_fixture(ctx, Packet2FixtureKind::MixedDivs)
                .remove_local_divs_involving_range(0..1),
            &mut collector,
        ),
        18 => packet2_basic_map_result(
            packet2_map_fixture(ctx, Packet2FixtureKind::MixedDivs)
                .remove_local_divs_involving_local_divs(0..1),
            &mut collector,
        ),
        19 => packet2_basic_map_result(
            packet2_map_fixture(ctx, Packet2FixtureKind::Redundancies).remove_redundancies(),
            &mut collector,
        ),
        20 => packet2_basic_map_result(
            packet2_map_fixture(ctx, Packet2FixtureKind::Asymmetric).reverse(),
            &mut collector,
        ),
        21 => {
            let (left, right) = packet2_map_union_pair(ctx);
            packet2_map_result(
                left.union(right).expect("compatible Packet 2 map union"),
                &mut collector,
            )
        }
        22 => packet2_basic_map_result(
            BasicMap::universe(packet2_map_space(ctx, Packet2FixtureKind::Zero)),
            &mut collector,
        ),
        23 => {
            let set = packet2_set_fixture(ctx, Packet2FixtureKind::Rows);
            let local = set.local_space().clone();
            packet2_basic_set_result(
                set.add_constraint(packet2_equality(ctx, &local, &[0, 0])),
                &mut collector,
            )
        }
        24 => {
            let set = packet2_set_fixture(ctx, Packet2FixtureKind::NamedParams);
            let model = packet2_alignment_model(ctx, set.space());
            packet2_basic_set_result(
                set.align_params(&model)
                    .expect("named set parameters align"),
                &mut collector,
            )
        }
        25 => packet2_set_result(
            packet2_set_fixture(ctx, Packet2FixtureKind::ComputableDivs).compute_divs(),
            &mut collector,
        ),
        26 => packet2_basic_set_result(
            packet2_set_fixture(ctx, Packet2FixtureKind::Equalities).detect_equalities(),
            &mut collector,
        ),
        27 => packet2_basic_set_result(
            packet2_set_fixture(ctx, Packet2FixtureKind::UnusedParams).drop_unused_params(),
            &mut collector,
        ),
        28 => packet2_basic_set_result(
            BasicSet::empty(packet2_set_space(ctx, Packet2FixtureKind::ParameterOnly)),
            &mut collector,
        ),
        29 => packet2_constraints_result(
            packet2_set_fixture(ctx, Packet2FixtureKind::Rows).constraints(),
            &mut collector,
        ),
        30 => {
            let set = packet2_set_fixture(ctx, Packet2FixtureKind::KnownDivs);
            let affine = set.local_div(0);
            Packet1ResultWire::Affine(observe_affine(&affine, &mut collector))
        }
        31 => {
            let set = packet2_set_fixture(ctx, Packet2FixtureKind::MixedDivs);
            Packet1ResultWire::LocalSpace(observe_local_space(set.local_space(), &mut collector))
        }
        32 => {
            let set = packet2_set_fixture(ctx, Packet2FixtureKind::Metadata);
            Packet1ResultWire::Space(observe_space(set.space(), &mut collector))
        }
        33 => Packet1ResultWire::Facts(vec![FactWire::Bool(
            packet2_set_fixture(ctx, Packet2FixtureKind::Rational).is_rational(),
        )]),
        34 => Packet1ResultWire::Facts(vec![FactWire::Bool(
            packet2_set_fixture(ctx, Packet2FixtureKind::Contradiction).plain_is_empty(),
        )]),
        35 => {
            let (left, right) = packet2_set_plain_pair(ctx);
            Packet1ResultWire::Facts(vec![FactWire::Bool(left.plain_is_equal(&right))])
        }
        36 => Packet1ResultWire::Facts(vec![FactWire::Bool(
            packet2_set_fixture(ctx, Packet2FixtureKind::Tautology).plain_is_universe(),
        )]),
        37 => packet2_basic_set_result(
            packet2_set_fixture(ctx, Packet2FixtureKind::KnownDivs).remove_divs(),
            &mut collector,
        ),
        38 => packet2_basic_set_result(
            packet2_set_fixture(ctx, Packet2FixtureKind::MixedDivs)
                .remove_local_divs_involving_params(0..1),
            &mut collector,
        ),
        39 => packet2_basic_set_result(
            packet2_set_fixture(ctx, Packet2FixtureKind::MixedDivs)
                .remove_local_divs_involving_set(0..1),
            &mut collector,
        ),
        40 => packet2_basic_set_result(
            packet2_set_fixture(ctx, Packet2FixtureKind::MixedDivs)
                .remove_local_divs_involving_local_divs(0..1),
            &mut collector,
        ),
        41 => packet2_basic_set_result(
            packet2_set_fixture(ctx, Packet2FixtureKind::Redundancies).remove_redundancies(),
            &mut collector,
        ),
        42 => packet2_basic_set_result(
            packet2_set_fixture(ctx, Packet2FixtureKind::MixedDivs).remove_unknown_divs(),
            &mut collector,
        ),
        43 => {
            let (left, right) = packet2_set_conflict_pair(ctx);
            return match left.union(right) {
                Ok(set) => {
                    let result = packet2_set_result(set, &mut collector);
                    checklist_response(case, collector, result)
                }
                Err(_) => checklist_failure(FailureKind::IncompatibleSpace),
            };
        }
        44 => packet2_basic_set_result(
            BasicSet::universe(packet2_set_space(ctx, Packet2FixtureKind::ParameterOnly)),
            &mut collector,
        ),
        45 => {
            let basic = packet2_set_fixture(ctx, Packet2FixtureKind::ModuloDivs)
                .remove_local_divs_involving_set(1..2);
            Packet1ResultWire::Relation(observe_set(
                &Set::from_basic_set(basic),
                &mut collector,
            ))
        }
        _ => unreachable!("Packet 2 registry validated the scenario"),
    };
    checklist_response(case, collector, result)
}

fn run_rust(request: &RequestWire) -> ResponseWire {
    Context::with(|ctx| {
        let ids = build_ids(&ctx, &request.ids);
        match (&request.operation, &request.payload) {
            (Operation::ConstraintNegate, RequestPayload::Constraint(wire)) => {
                response_from_constraint(&build_constraint(&ctx, wire, &ids).negate())
            }
            (Operation::AffAdd, RequestPayload::Affines(left, right)) => {
                let left = build_affine(&ctx, left, &ids);
                let right = build_affine(&ctx, right, &ids);
                match left.add(right) {
                    Ok(result) => response_from_affine(&result),
                    Err(error) => ResponseWire {
                        operation: Operation::AffAdd,
                        ids: Vec::new(),
                        outcome: OutcomeWire::Failure(match error.kind() {
                            CompatibilityKind::ParameterAlignment
                            | CompatibilityKind::Space
                            | CompatibilityKind::LocalSpace => FailureKind::IncompatibleSpace,
                        }),
                    },
                }
            }
            (Operation::Checklist, RequestPayload::Checklist(case)) => {
                assert!(ids.is_empty(), "checklist fixture IDs are internal");
                match case.packet {
                    1 => run_rust_packet1(&ctx, case),
                    2 => run_rust_packet2(&ctx, case),
                    _ => unreachable!("checklist grammar rejected unknown packet"),
                }
            }
            _ => panic!("operation and request payload disagree"),
        }
    })
}

fn compare_value<T: std::fmt::Debug + PartialEq>(
    path: &str,
    expected: &T,
    actual: &T,
) -> Result<(), String> {
    if expected == actual {
        Ok(())
    } else {
        Err(format!("{path}: expected {expected:?}, actual {actual:?}"))
    }
}

fn compare_integer(path: &str, expected: &IntegerWire, actual: &IntegerWire) -> Result<(), String> {
    if expected == actual {
        Ok(())
    } else {
        Err(format!(
            "{path}: expected {}, actual {}",
            expected.summary(),
            actual.summary()
        ))
    }
}

fn compare_refs(
    path: &str,
    expected: &[Option<usize>],
    actual: &[Option<usize>],
) -> Result<(), String> {
    compare_value(&format!("{path}.len"), &expected.len(), &actual.len())?;
    for (index, (expected, actual)) in expected.iter().zip(actual).enumerate() {
        compare_value(&format!("{path}[{index}]"), expected, actual)?;
    }
    Ok(())
}

fn compare_space(path: &str, expected: &SpaceWire, actual: &SpaceWire) -> Result<(), String> {
    compare_value(&format!("{path}.shape"), &expected.shape, &actual.shape)?;
    compare_refs(&format!("{path}.params"), &expected.params, &actual.params)?;
    compare_value(
        &format!("{path}.domain_tuple"),
        &expected.domain_tuple,
        &actual.domain_tuple,
    )?;
    compare_value(
        &format!("{path}.range_tuple"),
        &expected.range_tuple,
        &actual.range_tuple,
    )?;
    compare_refs(&format!("{path}.domain"), &expected.domain, &actual.domain)?;
    compare_refs(&format!("{path}.range"), &expected.range, &actual.range)?;
    for (name, expected, actual) in [
        (
            "domain_nested",
            expected.domain_nested.as_deref(),
            actual.domain_nested.as_deref(),
        ),
        (
            "range_nested",
            expected.range_nested.as_deref(),
            actual.range_nested.as_deref(),
        ),
    ] {
        match (expected, actual) {
            (Some(expected), Some(actual)) => {
                compare_space(&format!("{path}.{name}"), expected, actual)?;
            }
            (None, None) => {}
            _ => {
                return Err(format!(
                    "{path}.{name}: expected {expected:?}, actual {actual:?}"
                ));
            }
        }
    }
    Ok(())
}

fn compare_integers(
    path: &str,
    expected: &[IntegerWire],
    actual: &[IntegerWire],
) -> Result<(), String> {
    compare_value(&format!("{path}.len"), &expected.len(), &actual.len())?;
    for (index, (expected, actual)) in expected.iter().zip(actual).enumerate() {
        compare_integer(&format!("{path}[{index}]"), expected, actual)?;
    }
    Ok(())
}

fn compare_local_space(
    path: &str,
    expected: &LocalSpaceWire,
    actual: &LocalSpaceWire,
) -> Result<(), String> {
    compare_space(&format!("{path}.space"), &expected.space, &actual.space)?;
    compare_value(
        &format!("{path}.divisions.len"),
        &expected.divisions.len(),
        &actual.divisions.len(),
    )?;
    for (index, (expected, actual)) in expected.divisions.iter().zip(&actual.divisions).enumerate()
    {
        let division_path = format!("{path}.divisions[{index}]");
        compare_value(
            &format!("{division_path}.known"),
            &expected.known,
            &actual.known,
        )?;
        compare_integer(
            &format!("{division_path}.denominator"),
            &expected.denominator,
            &actual.denominator,
        )?;
        compare_integers(
            &format!("{division_path}.coefficients"),
            &expected.coefficients,
            &actual.coefficients,
        )?;
    }
    Ok(())
}

fn compare_constraint(
    path: &str,
    expected: &ConstraintWire,
    actual: &ConstraintWire,
) -> Result<(), String> {
    compare_value(&format!("{path}.kind"), &expected.kind, &actual.kind)?;
    compare_local_space(
        &format!("{path}.local_space"),
        &expected.local_space,
        &actual.local_space,
    )?;
    compare_integers(
        &format!("{path}.coefficients"),
        &expected.coefficients,
        &actual.coefficients,
    )
}

fn compare_affine_state(
    path: &str,
    expected: &AffineStateWire,
    actual: &AffineStateWire,
) -> Result<(), String> {
    match (expected, actual) {
        (AffineStateWire::NaN, AffineStateWire::NaN) => Ok(()),
        (
            AffineStateWire::Finite {
                denominator: expected_denominator,
                coefficients: expected_coefficients,
            },
            AffineStateWire::Finite {
                denominator: actual_denominator,
                coefficients: actual_coefficients,
            },
        ) => {
            compare_integer(
                &format!("{path}.denominator"),
                expected_denominator,
                actual_denominator,
            )?;
            compare_integers(
                &format!("{path}.coefficients"),
                expected_coefficients,
                actual_coefficients,
            )
        }
        _ => Err(format!(
            "{path}.kind: expected {expected:?}, actual {actual:?}"
        )),
    }
}

fn compare_affine(
    path: &str,
    expected: &AffineResultWire,
    actual: &AffineResultWire,
) -> Result<(), String> {
    compare_local_space(
        &format!("{path}.local_space"),
        &expected.local_space,
        &actual.local_space,
    )?;
    compare_space(
        &format!("{path}.function_space"),
        &expected.function_space,
        &actual.function_space,
    )?;
    compare_affine_state(path, &expected.state, &actual.state)
}
fn canonical_equality_coefficients(values: &[IntegerWire]) -> Vec<IntegerWire> {
    let negate = values
        .iter()
        .find(|value| value.sign != IntegerSign::Zero)
        .is_some_and(|value| value.sign == IntegerSign::Negative);
    values
        .iter()
        .cloned()
        .map(|mut value| {
            if negate {
                value.sign = match value.sign {
                    IntegerSign::Negative => IntegerSign::Positive,
                    IntegerSign::Positive => IntegerSign::Negative,
                    IntegerSign::Zero => IntegerSign::Zero,
                };
            }
            value
        })
        .collect()
}

fn compare_relation(
    path: &str,
    expected: &RelationWire,
    actual: &RelationWire,
) -> Result<(), String> {
    compare_space(&format!("{path}.space"), &expected.space, &actual.space)?;
    compare_value(
        &format!("{path}.basics.len"),
        &expected.basics.len(),
        &actual.basics.len(),
    )?;
    for (basic_index, (expected, actual)) in expected.basics.iter().zip(&actual.basics).enumerate()
    {
        let basic_path = format!("{path}.basics[{basic_index}]");
        compare_local_space(
            &format!("{basic_path}.local_space"),
            &expected.local_space,
            &actual.local_space,
        )?;
        compare_value(
            &format!("{basic_path}.rational"),
            &expected.rational,
            &actual.rational,
        )?;
        compare_value(
            &format!("{basic_path}.constraints.len"),
            &expected.constraints.len(),
            &actual.constraints.len(),
        )?;
        for (row_index, (expected, actual)) in expected
            .constraints
            .iter()
            .zip(&actual.constraints)
            .enumerate()
        {
            let row_path = format!("{basic_path}.constraints[{row_index}]");
            compare_value(&format!("{row_path}.kind"), &expected.kind, &actual.kind)?;
            if expected.kind == ConstraintKind::Equality {
                compare_integers(
                    &format!("{row_path}.coefficients"),
                    &canonical_equality_coefficients(&expected.coefficients),
                    &canonical_equality_coefficients(&actual.coefficients),
                )?;
            } else {
                compare_integers(
                    &format!("{row_path}.coefficients"),
                    &expected.coefficients,
                    &actual.coefficients,
                )?;
            }
        }
    }
    Ok(())
}

fn compare_packet1_result(
    path: &str,
    expected: &Packet1ResultWire,
    actual: &Packet1ResultWire,
) -> Result<(), String> {
    match (expected, actual) {
        (Packet1ResultWire::Affine(expected), Packet1ResultWire::Affine(actual)) => {
            compare_affine(&format!("{path}.affine"), expected, actual)
        }
        (Packet1ResultWire::Constraint(expected), Packet1ResultWire::Constraint(actual)) => {
            compare_constraint(&format!("{path}.constraint"), expected, actual)
        }
        (Packet1ResultWire::Constraints(expected), Packet1ResultWire::Constraints(actual)) => {
            compare_value(
                &format!("{path}.constraints.len"),
                &expected.len(),
                &actual.len(),
            )?;
            for (index, (expected, actual)) in expected.iter().zip(actual).enumerate() {
                compare_constraint(&format!("{path}.constraints[{index}]"), expected, actual)?;
            }
            Ok(())
        }
        (Packet1ResultWire::Space(expected), Packet1ResultWire::Space(actual)) => {
            compare_space(&format!("{path}.space"), expected, actual)
        }
        (Packet1ResultWire::LocalSpace(expected), Packet1ResultWire::LocalSpace(actual)) => {
            compare_local_space(&format!("{path}.local_space"), expected, actual)
        }
        (Packet1ResultWire::Value(expected), Packet1ResultWire::Value(actual)) => {
            compare_value(&format!("{path}.value"), expected, actual)
        }
        (Packet1ResultWire::Relation(expected), Packet1ResultWire::Relation(actual)) => {
            compare_relation(&format!("{path}.relation"), expected, actual)
        }
        (
            Packet1ResultWire::RelationFacts(expected_relation, expected_facts),
            Packet1ResultWire::RelationFacts(actual_relation, actual_facts),
        ) => {
            compare_relation(
                &format!("{path}.relation"),
                expected_relation,
                actual_relation,
            )?;
            compare_value(
                &format!("{path}.facts.len"),
                &expected_facts.len(),
                &actual_facts.len(),
            )?;
            for (index, (expected, actual)) in expected_facts.iter().zip(actual_facts).enumerate() {
                compare_value(&format!("{path}.facts[{index}]"), expected, actual)?;
            }
            Ok(())
        }
        (Packet1ResultWire::Facts(expected), Packet1ResultWire::Facts(actual)) => {
            compare_value(&format!("{path}.facts.len"), &expected.len(), &actual.len())?;
            for (index, (expected, actual)) in expected.iter().zip(actual).enumerate() {
                compare_value(&format!("{path}.facts[{index}]"), expected, actual)?;
            }
            Ok(())
        }
        _ => Err(format!(
            "{path}.kind: expected {expected:?}, actual {actual:?}"
        )),
    }
}

fn compare_responses(expected: &ResponseWire, actual: &ResponseWire) -> Result<(), String> {
    compare_value("operation", &expected.operation, &actual.operation)?;
    compare_value("ids.len", &expected.ids.len(), &actual.ids.len())?;
    for (index, (expected, actual)) in expected.ids.iter().zip(&actual.ids).enumerate() {
        compare_value(&format!("ids[{index}].name"), &expected.name, &actual.name)?;
    }
    match (&expected.outcome, &actual.outcome) {
        (OutcomeWire::Failure(expected), OutcomeWire::Failure(actual)) => {
            compare_value("outcome", expected, actual)
        }
        (
            OutcomeWire::Ok(ResultPayload::Constraint(expected)),
            OutcomeWire::Ok(ResultPayload::Constraint(actual)),
        ) => compare_constraint("result.constraint", expected, actual),
        (
            OutcomeWire::Ok(ResultPayload::Affine(expected)),
            OutcomeWire::Ok(ResultPayload::Affine(actual)),
        ) => compare_affine("result.aff", expected, actual),
        (
            OutcomeWire::Ok(ResultPayload::Checklist {
                case: expected_case,
                result: expected_result,
            }),
            OutcomeWire::Ok(ResultPayload::Checklist {
                case: actual_case,
                result: actual_result,
            }),
        ) => {
            compare_value(
                "result.checklist.case.packet",
                &expected_case.packet,
                &actual_case.packet,
            )?;
            compare_value(
                "result.checklist.case.symbol",
                &expected_case.symbol,
                &actual_case.symbol,
            )?;
            compare_value(
                "result.checklist.case.item",
                &expected_case.item,
                &actual_case.item,
            )?;
            compare_value(
                "result.checklist.case.scenario",
                &expected_case.scenario,
                &actual_case.scenario,
            )?;
            compare_value(
                "result.checklist.case.fixture",
                &expected_case.fixture,
                &actual_case.fixture,
            )?;
            compare_packet1_result("result.checklist", expected_result, actual_result)
        }
        _ => Err(format!(
            "outcome.kind: expected {:?}, actual {:?}",
            expected.outcome, actual.outcome
        )),
    }
}

fn set_space(ids: &[Option<usize>], tuple: Option<usize>) -> SpaceWire {
    SpaceWire {
        shape: SpaceShape::Set,
        params: vec![ids[0]],
        domain_tuple: tuple,
        range_tuple: None,
        domain: vec![ids[1]],
        range: Vec::new(),
        domain_nested: None,
        range_nested: None,
    }
}

fn known_division(denominator: i64, coefficients: impl IntoIterator<Item = i64>) -> DivisionWire {
    DivisionWire {
        known: true,
        denominator: IntegerWire::from_i64(denominator),
        coefficients: coefficients
            .into_iter()
            .map(IntegerWire::from_i64)
            .collect(),
    }
}

fn constraint_request() -> RequestWire {
    let ids = vec![
        IdWire {
            name: Some("S".to_owned()),
        },
        IdWire {
            name: Some("coord".to_owned()),
        },
    ];
    let local_space = LocalSpaceWire {
        space: set_space(&[Some(1), Some(1)], Some(0)),
        divisions: vec![known_division(5, [2, 1, 3])],
    };
    let large = IntegerWire::from_chunks(
        IntegerSign::Positive,
        vec![0x7b, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    );
    RequestWire {
        operation: Operation::ConstraintNegate,
        ids,
        payload: RequestPayload::Constraint(ConstraintWire {
            kind: ConstraintKind::Inequality,
            local_space,
            coefficients: vec![
                IntegerWire::from_i64(7),
                large,
                IntegerWire::from_i64(-5),
                IntegerWire::from_i64(9),
            ],
        }),
    }
}

fn affine_request() -> RequestWire {
    let ids = vec![
        IdWire {
            name: Some("A".to_owned()),
        },
        IdWire {
            name: Some("p".to_owned()),
        },
        IdWire {
            name: Some("i".to_owned()),
        },
    ];
    let space = set_space(&[Some(1), Some(2)], Some(0));
    let left = AffineInputWire {
        local_space: LocalSpaceWire {
            space: space.clone(),
            divisions: vec![known_division(5, [1, 1, 2])],
        },
        state: AffineStateWire::Finite {
            denominator: IntegerWire::from_i64(6),
            coefficients: vec![
                IntegerWire::from_chunks(
                    IntegerSign::Positive,
                    vec![0x7b, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
                ),
                IntegerWire::from_i64(7),
                IntegerWire::from_i64(-5),
                IntegerWire::from_i64(11),
            ],
        },
    };
    let right = AffineInputWire {
        local_space: LocalSpaceWire {
            space,
            divisions: vec![known_division(7, [3, 2, -1])],
        },
        state: AffineStateWire::Finite {
            denominator: IntegerWire::from_i64(10),
            coefficients: vec![
                IntegerWire::from_chunks(
                    IntegerSign::Negative,
                    vec![0x13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2],
                ),
                IntegerWire::from_i64(-4),
                IntegerWire::from_i64(13),
                IntegerWire::from_i64(-9),
            ],
        },
    };
    RequestWire {
        operation: Operation::AffAdd,
        ids,
        payload: RequestPayload::Affines(left, right),
    }
}
fn checklist_request(case: ChecklistCaseWire) -> RequestWire {
    RequestWire {
        operation: Operation::Checklist,
        ids: Vec::new(),
        payload: RequestPayload::Checklist(case),
    }
}

fn packet1_request(case: Packet1Case) -> RequestWire {
    checklist_request(case.wire())
}

fn packet2_request(case: Packet2Case) -> RequestWire {
    checklist_request(case.wire())
}

fn run_rust_from_wire(request: &RequestWire) -> ResponseWire {
    let encoded = encode_request(request);
    let decoded = decode_request(&encoded)
        .unwrap_or_else(|error| panic!("failed to decode Rust oracle request: {error}"));
    run_rust(&decoded)
}

fn run_c(request: &RequestWire) -> ResponseWire {
    let encoded = encode_request(request);
    decode_response(&run_oracle(&encoded, request.operation))
        .unwrap_or_else(|error| panic!("failed to decode C oracle response: {error}"))
}

#[test]
fn constraint_negation_matches_same_source_c() {
    let request = constraint_request();
    let RequestPayload::Constraint(input) = &request.payload else {
        unreachable!();
    };
    assert!(
        input.coefficients[1].chunks.len() > std::mem::size_of::<i64>(),
        "probe coefficient must exceed i64"
    );
    let rust = run_rust_from_wire(&request);
    let c = run_c(&request);
    compare_responses(&rust, &c).unwrap_or_else(|mismatch| panic!("{mismatch}"));

    let OutcomeWire::Ok(ResultPayload::Constraint(result)) = rust.outcome else {
        panic!("constraint negation did not succeed");
    };
    assert_eq!(result.coefficients[0], IntegerWire::from_i64(-8));
    assert_eq!(result.local_space.divisions.len(), 1);
    assert_eq!(
        result.local_space.space.params[0], result.local_space.space.domain[0],
        "metadata alias pattern must survive negation"
    );
}

#[test]
fn affine_addition_matches_same_source_c() {
    let request = affine_request();
    let RequestPayload::Affines(left, right) = &request.payload else {
        unreachable!();
    };
    let AffineStateWire::Finite {
        denominator: left_denominator,
        coefficients: left_coefficients,
    } = &left.state
    else {
        unreachable!();
    };
    let AffineStateWire::Finite {
        denominator: right_denominator,
        coefficients: right_coefficients,
    } = &right.state
    else {
        unreachable!();
    };
    assert!(left_coefficients[0].chunks.len() > std::mem::size_of::<i64>());
    assert!(right_coefficients[0].chunks.len() > std::mem::size_of::<i64>());
    assert_eq!(left_denominator, &IntegerWire::from_i64(6));
    assert_eq!(right_denominator, &IntegerWire::from_i64(10));

    let rust = run_rust_from_wire(&request);
    let c = run_c(&request);
    compare_responses(&rust, &c).unwrap_or_else(|mismatch| panic!("{mismatch}"));

    let OutcomeWire::Ok(ResultPayload::Affine(result)) = rust.outcome else {
        panic!("affine addition did not succeed");
    };
    let AffineStateWire::Finite { denominator, .. } = result.state else {
        panic!("affine addition returned NaN");
    };
    assert_eq!(denominator, IntegerWire::from_i64(30));
    assert_eq!(result.local_space.divisions.len(), 2);
    assert_eq!(result.function_space.shape, SpaceShape::Map);
    assert_eq!(result.function_space.range.len(), 1);
}

#[test]
fn affine_nan_addition_matches_same_source_c_in_either_operand() {
    for nan_left in [true, false] {
        let mut request = affine_request();
        let RequestPayload::Affines(left, right) = &mut request.payload else {
            unreachable!();
        };
        if nan_left {
            left.state = AffineStateWire::NaN;
        } else {
            right.state = AffineStateWire::NaN;
        }

        let rust = run_rust_from_wire(&request);
        let c = run_c(&request);
        compare_responses(&rust, &c).unwrap_or_else(|mismatch| panic!("{mismatch}"));
        assert!(matches!(
            rust.outcome,
            OutcomeWire::Ok(ResultPayload::Affine(AffineResultWire {
                state: AffineStateWire::NaN,
                ..
            }))
        ));
    }
}

#[test]
fn affine_incompatible_tuple_metadata_matches_same_source_c_failure() {
    let mut request = affine_request();
    let distinct_tuple = request.ids.len();
    request.ids.push(IdWire {
        name: Some("distinct-domain".to_owned()),
    });
    let RequestPayload::Affines(_, right) = &mut request.payload else {
        unreachable!();
    };
    right.local_space.space.domain_tuple = Some(distinct_tuple);

    let rust = run_rust_from_wire(&request);
    let c = run_c(&request);
    compare_responses(&rust, &c).unwrap_or_else(|mismatch| panic!("{mismatch}"));
    assert!(matches!(
        rust.outcome,
        OutcomeWire::Failure(FailureKind::IncompatibleSpace)
    ));
}
fn json_values(value: &serde_json::Value) -> &[serde_json::Value] {
    value.as_array().expect("checklist field must be an array")
}

fn json_text(value: &serde_json::Value) -> &str {
    value.as_str().expect("checklist field must be a string")
}

fn json_usize(value: &serde_json::Value) -> usize {
    value
        .as_u64()
        .and_then(|value| usize::try_from(value).ok())
        .expect("checklist field must be a usize")
}

fn canonical_json_rows(rows: &[serde_json::Value], width: usize) -> String {
    let mut canonical = String::new();
    for (row_index, row) in rows.iter().enumerate() {
        if row_index != 0 {
            canonical.push('\n');
        }
        let values = json_values(row);
        assert!(
            values.len() >= width,
            "checklist row {row_index} has {} fields, expected at least {width}",
            values.len()
        );
        for (column, value) in values[..width].iter().enumerate() {
            if column != 0 {
                canonical.push('\t');
            }
            match value {
                serde_json::Value::String(value) => canonical.push_str(value),
                serde_json::Value::Number(value) => {
                    write!(canonical, "{value}").expect("writing to a String cannot fail");
                }
                _ => panic!("checklist row {row_index} field {column} is not a string or integer"),
            }
        }
    }
    canonical
}

fn sha256_hex(value: &str) -> String {
    format!("{:x}", Sha256::digest(value.as_bytes()))
}

#[test]
fn checklist_inventory_and_oracle_registry_are_exact() {
    let manifest: serde_json::Value =
        serde_json::from_str(CHECKLIST_JSON).expect("valid relation-affine checklist JSON");
    let rows = json_values(&manifest["rows"]);
    assert_eq!(
        json_usize(&manifest["expected_rows"]),
        CHECKLIST_EXPECTED_ROWS
    );
    assert_eq!(rows.len(), CHECKLIST_EXPECTED_ROWS);
    assert_eq!(
        json_values(&manifest["fields"])
            .iter()
            .map(json_text)
            .collect::<Vec<_>>(),
        [
            "packet",
            "c_symbol",
            "rust_type",
            "rust_item",
            "proof",
            "status"
        ]
    );

    let selection = rows
        .iter()
        .map(|row| json_text(&json_values(row)[1]))
        .collect::<Vec<_>>()
        .join("\n");
    assert_eq!(
        json_text(&manifest["selection_sha256"]),
        CHECKLIST_SELECTION_SHA256
    );
    assert_eq!(sha256_hex(&selection), CHECKLIST_SELECTION_SHA256);
    assert_eq!(
        json_text(&manifest["inventory_sha256"]),
        CHECKLIST_INVENTORY_SHA256
    );
    assert_eq!(
        sha256_hex(&canonical_json_rows(rows, 5)),
        CHECKLIST_INVENTORY_SHA256
    );

    let mut packet1_rows = 0;
    let mut packet2_rows = 0;
    let mut checklist_pairs = Vec::new();
    for row in rows {
        let values = json_values(row);
        let packet = json_usize(&values[0]);
        if packet != 1 && packet != 2 {
            continue;
        }
        assert_eq!(
            json_text(&values[5]),
            "done",
            "covered checklist row is not closed: {}",
            json_text(&values[1])
        );
        match packet {
            1 => packet1_rows += 1,
            2 => packet2_rows += 1,
            _ => unreachable!(),
        }
        for item in json_text(&values[3]).split("; ") {
            checklist_pairs.push((packet, json_text(&values[1]), item));
        }
    }
    assert_eq!(packet1_rows, 80, "Packet 1 checklist row count drift");
    assert_eq!(packet2_rows, 40, "Packet 2 checklist row count drift");

    let registry = &manifest["oracle_registry"];
    assert_eq!(json_usize(&registry["schema_version"]), 1);
    assert_eq!(
        json_values(&registry["covered_packets"])
            .iter()
            .map(json_usize)
            .collect::<Vec<_>>(),
        [1, 2]
    );
    assert_eq!(
        json_values(&registry["fields"])
            .iter()
            .map(json_text)
            .collect::<Vec<_>>(),
        [
            "packet",
            "c_symbol",
            "rust_item",
            "scenario",
            "fixture_relation",
            "fixture_kind",
        ]
    );
    let cases = json_values(&registry["cases"]);
    assert_eq!(json_usize(&registry["expected_cases"]), cases.len());
    assert_eq!(cases.len(), PACKET1_CASES.len() + PACKET2_CASES.len());
    assert_eq!(
        json_text(&registry["coverage_sha256"]),
        CHECKLIST_ORACLE_COVERAGE_SHA256
    );
    assert_eq!(
        sha256_hex(&canonical_json_rows(cases, 6)),
        CHECKLIST_ORACLE_COVERAGE_SHA256
    );

    for (actual, expected) in cases.iter().zip(PACKET1_CASES) {
        let actual = json_values(actual);
        assert_eq!(json_usize(&actual[0]), 1);
        assert_eq!(json_text(&actual[1]), expected.symbol);
        assert_eq!(json_text(&actual[2]), expected.item);
        assert_eq!(json_usize(&actual[3]), expected.scenario);
        assert_eq!(json_text(&actual[4]), "NONE");
        assert_eq!(json_text(&actual[5]), "NONE");
    }
    for (actual, expected) in cases.iter().skip(PACKET1_CASES.len()).zip(PACKET2_CASES) {
        let actual = json_values(actual);
        assert_eq!(json_usize(&actual[0]), 2);
        assert_eq!(json_text(&actual[1]), expected.symbol);
        assert_eq!(json_text(&actual[2]), expected.item);
        assert_eq!(json_usize(&actual[3]), expected.scenario);
        assert_eq!(json_text(&actual[4]), expected.fixture.relation.token());
        assert_eq!(json_text(&actual[5]), expected.fixture.kind.token());
    }

    let registry_pairs = cases
        .iter()
        .map(|case| {
            let values = json_values(case);
            (
                json_usize(&values[0]),
                json_text(&values[1]),
                json_text(&values[2]),
            )
        })
        .collect::<Vec<_>>();
    assert_eq!(
        registry_pairs, checklist_pairs,
        "each covered checklist item must map to exactly one typed oracle scenario"
    );
}

#[test]
fn packet1_surface_matches_same_source_c() {
    assert_eq!(PACKET1_CASES.len(), 90, "Packet 1 Rust item registry drift");
    for &case in PACKET1_CASES {
        let request = packet1_request(case);
        let rust = run_rust_from_wire(&request);
        let c = run_c(&request);
        compare_responses(&rust, &c).unwrap_or_else(|mismatch| {
            panic!(
                "{} / {} (scenario {}): {mismatch}\nRust:\n{rust:#?}\nC:\n{c:#?}",
                case.symbol, case.item, case.scenario
            )
        });
    }
}

#[test]
fn packet2_registry_is_exact_and_duplicate_free() {
    assert_eq!(
        PACKET2_EXPECTED_SYMBOLS.len(),
        40,
        "Packet 2 C symbol contract drift"
    );
    assert_eq!(
        PACKET2_EXPECTED_PAIRS.len(),
        45,
        "Packet 2 Rust mapping contract drift"
    );
    assert_eq!(
        PACKET2_CASES.len(),
        PACKET2_EXPECTED_PAIRS.len(),
        "Packet 2 registry item count drift"
    );
    for (scenario, case) in PACKET2_CASES.iter().enumerate() {
        assert_eq!(
            case.scenario, scenario,
            "Packet 2 scenario numbering must be exact and contiguous"
        );
    }

    let mut actual_pairs = PACKET2_CASES
        .iter()
        .map(|case| (case.symbol, case.item))
        .collect::<Vec<_>>();
    actual_pairs.sort_unstable();
    assert!(
        actual_pairs.windows(2).all(|pair| pair[0] != pair[1]),
        "Packet 2 registry contains a duplicate C-symbol/Rust-item pair"
    );
    let mut expected_pairs = PACKET2_EXPECTED_PAIRS.to_vec();
    expected_pairs.sort_unstable();
    assert_eq!(
        actual_pairs, expected_pairs,
        "Packet 2 registry has a missing or unexpected exact mapping"
    );

    let mut actual_symbols = PACKET2_CASES
        .iter()
        .map(|case| case.symbol)
        .collect::<Vec<_>>();
    actual_symbols.sort_unstable();
    actual_symbols.dedup();
    let mut expected_symbols = PACKET2_EXPECTED_SYMBOLS.to_vec();
    expected_symbols.sort_unstable();
    assert_eq!(
        actual_symbols, expected_symbols,
        "Packet 2 registry has a missing or unexpected C symbol"
    );
}

#[test]
fn packet2_surface_matches_same_source_c() {
    for &case in PACKET2_CASES {
        let request = packet2_request(case);
        let rust = run_rust_from_wire(&request);
        let c = run_c(&request);
        compare_responses(&rust, &c).unwrap_or_else(|mismatch| {
            panic!(
                "{} / {} (scenario {}, {:?}): {mismatch}\nRust:\n{rust:#?}\nC:\n{c:#?}",
                case.symbol, case.item, case.scenario, case.fixture
            )
        });
    }
}

#[test]
fn detected_modulo_removal_matches_c_canonical_structure() {
    let case = PACKET2_MODULO_CASE;
    let request = packet2_request(case);
    let rust = run_rust_from_wire(&request);
    let c = run_c(&request);
    compare_responses(&rust, &c).unwrap_or_else(|mismatch| {
        panic!("detected-modulo removal diverged from C: {mismatch}\nRust:\n{rust:#?}\nC:\n{c:#?}")
    });
}

#[test]
fn structural_comparator_names_the_changed_nested_field() {
    let request = affine_request();
    let expected = run_c(&request);
    let mut actual = expected.clone();
    let OutcomeWire::Ok(ResultPayload::Affine(affine)) = &mut actual.outcome else {
        panic!("valid affine oracle record expected");
    };
    let AffineStateWire::Finite { coefficients, .. } = &mut affine.state else {
        panic!("finite affine oracle record expected");
    };
    coefficients[2] = IntegerWire::from_i64(999);
    let mismatch = compare_responses(&expected, &actual).expect_err("mutation must be detected");
    assert!(
        mismatch.starts_with("result.aff.coefficients[2]:"),
        "unexpected mismatch path: {mismatch}"
    );
}

fn decode_tokens(bytes: &[u8]) -> Vec<Vec<u8>> {
    let mut reader = WireReader::new(bytes);
    let mut tokens = Vec::new();
    while reader.position < bytes.len() {
        tokens.push(reader.next().expect("valid token stream").to_vec());
    }
    tokens
}

fn encode_tokens(tokens: &[Vec<u8>]) -> Vec<u8> {
    let mut writer = WireWriter::default();
    for token in tokens {
        writer.token_bytes(token);
    }
    writer.finish()
}

fn replace_token_after(tokens: &mut [Vec<u8>], marker: &[u8], replacement: &[u8]) {
    let position = tokens
        .iter()
        .position(|token| token == marker)
        .expect("marker token exists");
    tokens[position + 1] = replacement.to_vec();
}

#[test]
fn c_oracle_rejects_malformed_protocol_records() {
    let valid = encode_request(&constraint_request());
    let valid_tokens = decode_tokens(&valid);
    let mut cases = Vec::<(&str, Vec<u8>)>::new();

    let mut tokens = valid_tokens.clone();
    tokens[1] = b"999".to_vec();
    cases.push(("version", encode_tokens(&tokens)));
    let mut tokens = valid_tokens.clone();
    tokens[1] = b"2".to_vec();
    cases.push(("stale version", encode_tokens(&tokens)));

    let mut tokens = valid_tokens.clone();
    tokens[2] = b"BOGUS".to_vec();
    cases.push(("tag", encode_tokens(&tokens)));

    let mut tokens = valid_tokens.clone();
    tokens[3] = b"UNKNOWN_OPERATION".to_vec();
    cases.push(("operation", encode_tokens(&tokens)));

    let mut tokens = valid_tokens.clone();
    replace_token_after(&mut tokens, b"IDS", b"99999999999999999999999999999999");
    cases.push(("count", encode_tokens(&tokens)));

    let mut tokens = valid_tokens.clone();
    replace_token_after(&mut tokens, b"SIGN", b"SIDEWAYS");
    cases.push(("sign", encode_tokens(&tokens)));

    let mut tokens = valid_tokens.clone();
    replace_token_after(&mut tokens, b"CHUNKS", b"0g");
    cases.push(("chunks", encode_tokens(&tokens)));

    let mut trailing = valid.clone();
    trailing.extend_from_slice(b"1:x\n");
    cases.push(("trailing", trailing));
    cases.push(("length", b"01:X\n".to_vec()));
    cases.push(("truncated", b"5:abc".to_vec()));

    let checklist_tokens = decode_tokens(&encode_request(&packet2_request(PACKET2_CASES[0])));
    let mut tokens = checklist_tokens.clone();
    replace_token_after(&mut tokens, b"PACKET", b"3");
    cases.push(("checklist packet", encode_tokens(&tokens)));

    let mut tokens = checklist_tokens;
    replace_token_after(&mut tokens, b"FIXTURE", b"NONE");
    cases.push(("checklist fixture", encode_tokens(&tokens)));

    for (case, input) in cases {
        let rust_error =
            decode_request(&input).expect_err("malformed request must be rejected in Rust");
        assert!(
            !rust_error.is_empty(),
            "malformed {case} request had no Rust diagnostic"
        );
        let output = run_oracle_raw(&input);
        assert_eq!(
            output.status.code(),
            Some(2),
            "malformed {case} record was not classified as a protocol error\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr),
        );
        assert!(
            String::from_utf8_lossy(&output.stderr).contains("wire protocol error"),
            "malformed {case} record lacked useful diagnostics: {}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
}

#[test]
fn rust_decoder_rejects_malformed_protocol_records() {
    let valid = run_oracle(
        &encode_request(&constraint_request()),
        Operation::ConstraintNegate,
    );
    let valid_tokens = decode_tokens(&valid);
    let mut cases = Vec::<(&str, Vec<u8>)>::new();

    let mut tokens = valid_tokens.clone();
    tokens[1] = b"999".to_vec();
    cases.push(("version", encode_tokens(&tokens)));
    let mut tokens = valid_tokens.clone();
    tokens[1] = b"2".to_vec();
    cases.push(("stale version", encode_tokens(&tokens)));

    let mut tokens = valid_tokens.clone();
    tokens[2] = b"BOGUS".to_vec();
    cases.push(("tag", encode_tokens(&tokens)));

    let mut tokens = valid_tokens.clone();
    replace_token_after(&mut tokens, b"IDS", b"99999999999999999999999999999999");
    cases.push(("count", encode_tokens(&tokens)));

    let mut tokens = valid_tokens.clone();
    replace_token_after(&mut tokens, b"SIGN", b"SIDEWAYS");
    cases.push(("sign", encode_tokens(&tokens)));

    let mut tokens = valid_tokens.clone();
    replace_token_after(&mut tokens, b"CHUNKS", b"0g");
    cases.push(("chunks", encode_tokens(&tokens)));

    let mut trailing = valid.clone();
    trailing.extend_from_slice(b"1:x\n");
    cases.push(("trailing", trailing));
    cases.push(("length", b"01:X\n".to_vec()));
    cases.push(("truncated", b"5:abc".to_vec()));

    for (case, input) in cases {
        let error = decode_response(&input)
            .expect_err("malformed response must be rejected by the Rust decoder");
        assert!(
            !error.is_empty(),
            "malformed {case} record had no diagnostic"
        );
    }
}

fn helper_oracle_path(output: &Output) -> PathBuf {
    assert!(
        output.status.success(),
        "oracle path helper failed with {}\nstdout:\n{}\nstderr:\n{}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
    let stdout = String::from_utf8(output.stdout.clone()).expect("helper stdout is UTF-8");
    let path = stdout
        .lines()
        .find_map(|line| line.split_once(PATH_MARKER).map(|(_, path)| path.trim()))
        .expect("helper printed its oracle path");
    PathBuf::from(path)
}

#[test]
fn concurrent_test_processes_use_distinct_oracle_executables() {
    let _ = oracle_binary();
    let current_exe = env::current_exe().expect("current integration test executable");
    let launch = || {
        Command::new(&current_exe)
            .args([
                "--exact",
                "relation_affine_oracle_path_process_helper",
                "--nocapture",
                "--test-threads=1",
            ])
            .env(PATH_HELPER_ENV, "1")
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("launch oracle path helper process")
    };
    let first = launch();
    let second = launch();
    let first = helper_oracle_path(&first.wait_with_output().expect("wait for first helper"));
    let second = helper_oracle_path(&second.wait_with_output().expect("wait for second helper"));
    assert_ne!(
        first, second,
        "fresh processes reused one oracle executable"
    );
    assert!(first.is_file(), "first process oracle does not exist");
    assert!(second.is_file(), "second process oracle does not exist");
}

#[test]
fn relation_affine_oracle_path_process_helper() {
    if env::var_os(PATH_HELPER_ENV).is_some() {
        println!("{PATH_MARKER}{}", oracle_binary().display());
    }
}
