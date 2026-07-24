use isl::{
    Aff, Context, MultiUnionPwAff, MultiVal, PwAff, PwMultiAff, UnionMap, UnionPwMultiAff, UnionSet,
};
use std::fs;

fn main() {
    let source = fs::read_to_string("../isl_test.c").unwrap();
    let strings = c_strings(&source);
    let ctx = Context::new();
    let mut candidates = 0;
    let mut accepted = 0;
    let mut failures = Vec::new();
    for text in strings {
        let text = text.trim();
        if text.len() < 3
            || !text.contains('{')
            || !text.contains('}')
            || !(text.starts_with('{') || text.starts_with('['))
        {
            continue;
        }
        candidates += 1;
        let parsed = ctx.parse::<UnionSet>(text).is_ok()
            || ctx.parse::<UnionMap>(text).is_ok()
            || ctx.parse::<UnionPwMultiAff>(text).is_ok()
            || ctx.parse::<PwMultiAff>(text).is_ok()
            || ctx.parse::<PwAff>(text).is_ok()
            || ctx.parse::<Aff>(text).is_ok()
            || ctx.parse::<MultiUnionPwAff>(text).is_ok()
            || ctx.parse::<MultiVal>(text).is_ok();
        if parsed {
            accepted += 1;
        } else if failures.len() < 80 {
            failures.push(text.to_string());
        }
    }
    println!("accepted {accepted}/{candidates} brace-shaped isl_test.c string literals");
    for failure in failures {
        println!("FAIL {failure}");
    }
}

fn c_strings(source: &str) -> Vec<String> {
    let bytes = source.as_bytes();
    let mut strings = Vec::new();
    let mut position = 0;
    while position < bytes.len() {
        if bytes[position] != b'\"' {
            position += 1;
            continue;
        }
        position += 1;
        let mut value = String::new();
        while position < bytes.len() {
            match bytes[position] {
                b'\"' => {
                    position += 1;
                    break;
                }
                b'\\' if position + 1 < bytes.len() => {
                    position += 1;
                    value.push(match bytes[position] {
                        b'n' => '\n',
                        b't' => '\t',
                        b'r' => '\r',
                        value => char::from(value),
                    });
                    position += 1;
                }
                byte => {
                    value.push(char::from(byte));
                    position += 1;
                }
            }
        }
        strings.push(value);
    }
    strings
}
