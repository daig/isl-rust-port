use std::collections::HashMap;
use std::fs;
use std::path::PathBuf;
use std::sync::LazyLock;

static GOLDEN: LazyLock<HashMap<Vec<String>, String>> = LazyLock::new(load_golden);

fn unescape_field(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut chars = s.chars();
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            match chars.next() {
                Some('\\') | None => out.push('\\'),
                Some('n') => out.push('\n'),
                Some('r') => out.push('\r'),
                Some('t') => out.push('\t'),
                Some(other) => {
                    out.push('\\');
                    out.push(other);
                }
            }
        } else {
            out.push(ch);
        }
    }
    out
}

fn normalize_arg(arg: &str) -> String {
    if let Some(pos) = arg.find("test_inputs/") {
        format!("<TEST_INPUTS>/{}", &arg[pos + "test_inputs/".len()..])
    } else {
        arg.to_owned()
    }
}

fn load_golden() -> HashMap<Vec<String>, String> {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/c_oracle_golden.tsv");
    let contents = fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("failed to read golden snapshot {}: {e}", path.display()));
    let mut map = HashMap::new();
    for (idx, line) in contents.lines().enumerate() {
        if line.is_empty() {
            continue;
        }
        let parts: Vec<&str> = line.split('\t').collect();
        let n: usize = parts[0]
            .parse()
            .unwrap_or_else(|e| panic!("invalid arg count at line {}: {e}", idx + 1));
        assert_eq!(
            parts.len(),
            n + 2,
            "malformed golden row at line {} (expected {} fields, got {})",
            idx + 1,
            n + 2,
            parts.len()
        );
        let key: Vec<String> = parts[1..=n].iter().map(|s| unescape_field(s)).collect();
        let val = unescape_field(parts[n + 1]);
        map.insert(key, val);
    }
    map
}

pub(crate) fn run_oracle(arguments: &[String]) -> String {
    let key: Vec<String> = arguments.iter().map(|a| normalize_arg(a)).collect();
    GOLDEN
        .get(&key)
        .cloned()
        .unwrap_or_else(|| panic!("missing golden oracle snapshot for args: {key:?}"))
}
