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

pub(crate) fn oracle_binary() -> &'static Path {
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

    // Replay the checked-in scheduler and grouping fixtures against the oracle
    // so updates to the upstream fixture data cannot silently diverge from Rust.
    let upstream_tests = fs::read_to_string(source_root.join("isl_test.c"))
        .expect("read upstream scheduler fixtures");
    let schedule_start = upstream_tests
        .find("static isl_stat check_injective(")
        .expect("upstream scheduler fixture start");
    let schedule_end = upstream_tests
        .find("int test_plain_injective(")
        .expect("upstream scheduler fixture end");
    let group_start = upstream_tests
        .find("static int test_schedule_tree(isl_ctx")
        .expect("upstream schedule tree fixture start");
    let group_end = upstream_tests[group_start..]
        .find("} coef_tests[]")
        .map(|offset| group_start + offset)
        .expect("upstream schedule tree fixture end");
    let group_end = upstream_tests[..group_end]
        .rfind("struct {")
        .expect("start of coefficient fixtures");
    let tile_start = upstream_tests[group_end..]
        .find("int scale_tile;")
        .map(|offset| group_end + offset)
        .expect("start of upstream tile fixtures");
    let tile_start = upstream_tests[..tile_start]
        .rfind("struct {")
        .expect("start of tile fixture definition");
    let tile_end = upstream_tests[tile_start..]
        .find("/* Check that the domain hash")
        .map(|offset| tile_start + offset)
        .expect("end of upstream tile fixtures");
    fs::write(
        target.join("stage4c_upstream.inc"),
        format!(
            "{}\n{}\n{}",
            &upstream_tests[schedule_start..schedule_end],
            &upstream_tests[group_start..group_end],
            &upstream_tests[tile_start..tile_end]
        ),
    )
    .expect("write upstream fixture excerpt");

    let ast_start = upstream_tests
        .find("static int test_ast_build(isl_ctx")
        .expect("upstream AST fixtures start");
    let ast_end = upstream_tests[ast_start..]
        .find("/* Check if dropping output dimensions")
        .map(|offset| ast_start + offset)
        .expect("upstream AST fixtures end");
    fs::write(
        target.join("stage4d_upstream.inc"),
        &upstream_tests[ast_start..ast_end],
    )
    .expect("write upstream AST fixtures");

    let output_start = upstream_tests.find("const char *output_tests[]").unwrap();
    let output_end = upstream_tests.find("int test_sample(isl_ctx").unwrap();
    let ast_print_start = upstream_tests.find("static int test_ast(isl_ctx").unwrap();
    let ast_print_end = upstream_tests
        .find("static int test_ast_build(isl_ctx")
        .unwrap();
    fs::write(
        target.join("stage5a_upstream.inc"),
        format!(
            "{}\n{}",
            &upstream_tests[output_start..output_end],
            &upstream_tests[ast_print_start..ast_print_end]
        ),
    )
    .expect("write upstream printer fixtures");

    let mut compiler = Command::new(env::var_os("CC").unwrap_or_else(|| OsString::from("cc")));
    compiler
        .args(["-std=c11", "-Wall", "-Wextra", "-Werror"])
        .arg(manifest.join("tests/c_structural_oracle.c"))
        .arg("-o")
        .arg(target.join("c_structural_oracle"))
        .arg(format!("-I{}", target.display()))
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

pub(crate) fn run_oracle(arguments: &[String]) -> String {
    let label = format!("run structural C oracle: {}", arguments.join(" "));
    let output = checked_output(Command::new(oracle_binary()).args(arguments), &label);
    String::from_utf8(output.stdout)
        .expect("C oracle emitted UTF-8")
        .trim_end()
        .to_owned()
}
