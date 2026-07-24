use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

const MANIFEST: &str = include_str!("../../symbol-coverage.tsv");
const EXPORT_ANNOTATION: &str = "annotate(\"isl_export\")))";

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Category {
    Mapped,
    LowLevel,
    Omitted,
    Missing,
}

impl Category {
    fn parse(value: &str) -> Result<Self, String> {
        match value {
            "mapped" => Ok(Self::Mapped),
            "low_level" => Ok(Self::LowLevel),
            "omitted" => Ok(Self::Omitted),
            "missing" => Ok(Self::Missing),
            _ => Err(format!("unknown category {value:?}")),
        }
    }

    fn label(self) -> &'static str {
        match self {
            Self::Mapped => "mapped to Rust API",
            Self::LowLevel => "intentionally low-level",
            Self::Omitted => "intentionally omitted/deprecated",
            Self::Missing => "still missing",
        }
    }
}

#[derive(Debug)]
struct Entry<'a> {
    category: Category,
    rationale: &'a str,
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("symbol_coverage: {error}");
            ExitCode::FAILURE
        }
    }
}

fn run() -> Result<(), String> {
    let repository = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .ok_or_else(|| "crate directory has no repository parent".to_owned())?;
    let curated = extract_curated_symbols(repository)?;
    let inventory = parse_manifest()?;

    let unclassified = curated
        .iter()
        .filter(|symbol| !inventory.contains_key(symbol.as_str()))
        .collect::<Vec<_>>();
    let stale = inventory
        .keys()
        .filter(|symbol| !curated.contains(**symbol))
        .collect::<Vec<_>>();
    if !unclassified.is_empty() || !stale.is_empty() {
        let mut message = String::new();
        if !unclassified.is_empty() {
            message.push_str("unclassified curated symbols:\n");
            for symbol in unclassified {
                message.push_str("  ");
                message.push_str(symbol);
                message.push('\n');
            }
        }
        if !stale.is_empty() {
            message.push_str("manifest symbols no longer in the curated headers:\n");
            for symbol in stale {
                message.push_str("  ");
                message.push_str(symbol);
                message.push('\n');
            }
        }
        return Err(message.trim_end().to_owned());
    }

    let mut counts = BTreeMap::<Category, usize>::new();
    for entry in inventory.values() {
        *counts.entry(entry.category).or_default() += 1;
    }

    println!("curated C symbols: {}", curated.len());
    for category in [
        Category::Mapped,
        Category::LowLevel,
        Category::Omitted,
        Category::Missing,
    ] {
        println!(
            "{}: {}",
            category.label(),
            counts.get(&category).copied().unwrap_or(0)
        );
    }

    let missing = inventory
        .iter()
        .filter(|(_, entry)| entry.category == Category::Missing)
        .collect::<Vec<_>>();
    if !missing.is_empty() {
        println!("missing symbols:");
        for (symbol, entry) in missing {
            println!("  {symbol}\t{}", entry.rationale);
        }
    }

    Ok(())
}

fn parse_manifest() -> Result<BTreeMap<&'static str, Entry<'static>>, String> {
    let mut entries = BTreeMap::new();
    for (index, raw_line) in MANIFEST.lines().enumerate() {
        let line_number = index + 1;
        let line = raw_line.trim_end();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let fields = line.split('\t').collect::<Vec<_>>();
        if fields.len() != 4 {
            return Err(format!(
                "symbol-coverage.tsv:{line_number}: expected four tab-separated fields"
            ));
        }
        let symbol = fields[0];
        if !symbol.starts_with("isl_") {
            return Err(format!(
                "symbol-coverage.tsv:{line_number}: invalid C symbol {symbol:?}"
            ));
        }
        let category = Category::parse(fields[1])
            .map_err(|error| format!("symbol-coverage.tsv:{line_number}: {error}"))?;
        let rust_api = fields[2];
        let rationale = fields[3];
        match category {
            Category::Mapped if rust_api == "-" => {
                return Err(format!(
                    "symbol-coverage.tsv:{line_number}: mapped entry needs a Rust API"
                ));
            }
            Category::LowLevel if !rust_api.starts_with("isl::low_level::") => {
                return Err(format!(
                    "symbol-coverage.tsv:{line_number}: low-level entry needs an isl::low_level API"
                ));
            }
            Category::Omitted | Category::Missing if rust_api != "-" => {
                return Err(format!(
                    "symbol-coverage.tsv:{line_number}: {:?} entry must use '-' for the Rust API",
                    category
                ));
            }
            _ => {}
        }
        if rationale.is_empty() {
            return Err(format!(
                "symbol-coverage.tsv:{line_number}: rationale must not be empty"
            ));
        }
        if entries
            .insert(
                symbol,
                Entry {
                    category,
                    rationale,
                },
            )
            .is_some()
        {
            return Err(format!(
                "symbol-coverage.tsv:{line_number}: duplicate symbol {symbol}"
            ));
        }
    }
    Ok(entries)
}

fn extract_curated_symbols(repository: &Path) -> Result<BTreeSet<String>, String> {
    let source = preprocess_headers(repository)?;
    let mut symbols = BTreeSet::<String>::new();
    for tail in source.split(EXPORT_ANNOTATION).skip(1) {
        let declaration = tail.split_once(';').map_or(tail, |(head, _)| head);
        let Some(open_parenthesis) = declaration.find('(') else {
            continue;
        };
        let prefix = &declaration[..open_parenthesis];
        let Some(symbol) = trailing_identifier(prefix) else {
            continue;
        };
        if symbol.starts_with("isl_") {
            symbols.insert(symbol.to_owned());
        }
    }
    if symbols.is_empty() {
        return Err("the C preprocessor produced no curated function symbols".to_owned());
    }
    Ok(symbols)
}

fn trailing_identifier(text: &str) -> Option<&str> {
    let bytes = text.as_bytes();
    let mut end = bytes.len();
    while end > 0 && bytes[end - 1].is_ascii_whitespace() {
        end -= 1;
    }
    let mut start = end;
    while start > 0 && (bytes[start - 1].is_ascii_alphanumeric() || bytes[start - 1] == b'_') {
        start -= 1;
    }
    (start < end).then(|| &text[start..end])
}

fn preprocess_headers(repository: &Path) -> Result<String, String> {
    let temporary = temporary_include_dir()?;
    let shim_dir = temporary.join("isl");
    fs::create_dir_all(&shim_dir)
        .map_err(|error| format!("cannot create temporary include directory: {error}"))?;
    fs::write(shim_dir.join("stdint.h"), "#include <stdint.h>\n")
        .map_err(|error| format!("cannot write temporary isl/stdint.h: {error}"))?;

    let compiler = env::var_os("ISL_SYMBOL_COVERAGE_CC").unwrap_or_else(|| "clang".into());
    let output = Command::new(&compiler)
        .current_dir(repository)
        .args(["-E", "-P", "-x", "c", "-std=c11"])
        .arg(format!("-I{}", temporary.display()))
        .arg(format!("-I{}", repository.join("include").display()))
        .args([
            "-D__isl_give=",
            "-D__isl_keep=",
            "-D__isl_take=",
            "-D__isl_export=__attribute__((annotate(\"isl_export\")))",
            "-D__isl_overload=__attribute__((annotate(\"isl_export\")))",
            "-D__isl_constructor=__attribute__((annotate(\"isl_export\")))",
            "-D__isl_subclass(super)=__attribute__((annotate(\"isl_export\")))",
            "all.h",
        ])
        .output()
        .map_err(|error| format!("cannot run {:?}: {error}", compiler))?;
    let _ = fs::remove_dir_all(&temporary);

    if !output.status.success() {
        return Err(format!(
            "C header preprocessing failed:\n{}",
            String::from_utf8_lossy(&output.stderr).trim_end()
        ));
    }
    String::from_utf8(output.stdout)
        .map_err(|error| format!("C preprocessor output is not UTF-8: {error}"))
}

fn temporary_include_dir() -> Result<PathBuf, String> {
    let path = env::temp_dir().join(format!(
        "isl-symbol-coverage-{}-{}",
        std::process::id(),
        std::thread::current().name().unwrap_or("main")
    ));
    if path.exists() {
        fs::remove_dir_all(&path)
            .map_err(|error| format!("cannot clear temporary include directory: {error}"))?;
    }
    Ok(path)
}
