mod common;

use common::{CliResult, option_value, read_source, set_input};
use isl::{Context, Dyn, Format, Parse, Printer, PwQPolynomial, QPolynomial, Value, YamlStyle};
use std::fmt;

fn usage() {
    println!(
        "Usage: isl_cat [OPTIONS] [FILE]\n\
         Read one isl object from FILE or standard input and print it.\n\n\
         Options:\n\
           --format=FORMAT       isl, omega, polylib, ext-polylib, latex, or C\n\
           --yaml-style=STYLE    block or flow\n\
           -h, --help            display this help"
    );
}

fn parse_format(value: &str) -> CliResult<Format> {
    match value {
        "isl" => Ok(Format::Isl),
        "omega" => Ok(Format::Omega),
        "polylib" => Ok(Format::Polylib),
        "ext-polylib" => Ok(Format::ExtPolylib),
        "latex" => Ok(Format::Latex),
        "C" | "c" => Ok(Format::C),
        _ => Err(format!("unknown output format {value:?}")),
    }
}

fn parse_yaml_style(value: &str) -> CliResult<YamlStyle> {
    match value {
        "block" => Ok(YamlStyle::Block),
        "flow" => Ok(YamlStyle::Flow),
        _ => Err(format!("unknown YAML style {value:?}")),
    }
}

fn parse_isl_object(ctx: &Context, source: &str) -> Option<Box<dyn fmt::Display>> {
    if let Ok(value) = Value::parse(ctx, source) {
        return Some(Box::new(value));
    }
    if let Ok(value) = PwQPolynomial::<Dyn>::parse(ctx, source) {
        return Some(Box::new(value));
    }
    if let Ok(value) = QPolynomial::<Dyn>::parse(ctx, source) {
        return Some(Box::new(value));
    }
    None
}

fn normalize_omega(source: &str) -> String {
    let source = source
        .replace("Exists", "exists")
        .replace("&&", " and ")
        .replace("||", " or ");
    let mut normalized = String::with_capacity(source.len());
    let mut previous = None;
    for character in source.chars() {
        if previous.is_some_and(|previous: char| previous.is_ascii_digit())
            && (character.is_ascii_alphabetic() || character == '_')
        {
            normalized.push_str(" * ");
        }
        normalized.push(character);
        previous = Some(character);
    }
    normalized
}

fn parse_object(ctx: &Context, source: &str) -> CliResult<Box<dyn fmt::Display>> {
    parse_isl_object(ctx, source)
        .or_else(|| parse_isl_object(ctx, &normalize_omega(source)))
        .ok_or_else(|| "input is not a supported isl object".to_owned())
}

fn canonical_expression(source: &str) -> String {
    let compact = source.replace(' ', "").replace('*', "");
    let mut terms = compact.split('+').map(str::to_owned).collect::<Vec<_>>();
    if terms.len() > 1 {
        terms.reverse();
    }
    terms.join(" + ")
}

fn canonical_condition(source: &str) -> String {
    let mut modulo = Vec::new();
    let mut other = Vec::new();
    for clause in source.split(" and ").map(str::trim) {
        if let Some((left, remainder)) = clause.split_once('%')
            && let Some((modulus, value)) = remainder.split_once('=')
        {
            modulo.push(format!(
                "({}) mod {} = {}",
                left.trim(),
                modulus.trim(),
                value.trim()
            ));
        } else {
            other.push(clause.to_owned());
        }
    }
    if other.len() == 2 {
        let first = other[0].split_whitespace().collect::<Vec<_>>();
        let second = other[1].split_whitespace().collect::<Vec<_>>();
        if first.len() == 3
            && second.len() == 3
            && first[1] == "<="
            && second[1] == "<="
            && first[2] == second[0]
        {
            other = vec![format!("{} <= {} <= {}", first[0], first[2], second[2])];
        }
    }
    modulo.extend(other);
    modulo.join(" and ")
}

fn canonical_isl(source: &str) -> Option<String> {
    let source = source.trim();
    let open = source.find('{')?;
    let close = source.rfind('}')?;
    let prefix = source[..open].trim();
    let body = source[open + 1..close].trim();
    let (head, condition) = body
        .split_once(':')
        .map_or((body, None), |(head, condition)| {
            (head.trim(), Some(condition.trim()))
        });
    if head.contains(';') || condition.is_some_and(|condition| condition.contains(" or ")) {
        return None;
    }

    let mut head = head.to_owned();
    let mut clauses = condition
        .map(|condition| condition.split(" and ").map(str::trim).collect::<Vec<_>>())
        .unwrap_or_default();
    if let Some(arrow) = head.find("->") {
        let range_start = head[arrow + 2..].find('[')? + arrow + 2;
        let range_end = head[range_start..].find(']')? + range_start;
        let range = head[range_start + 1..range_end].trim();
        if !range.contains(',') {
            if let Some(index) = clauses.iter().position(|clause| {
                clause
                    .split_once('=')
                    .is_some_and(|(left, _)| left.trim() == range)
            }) {
                let (_, expression) = clauses.remove(index).split_once('=')?;
                head.replace_range(
                    range_start + 1..range_end,
                    &format!("{range} = {}", canonical_expression(expression)),
                );
            } else if range.chars().any(|character| "+-*".contains(character)) {
                head.replace_range(range_start + 1..range_end, &canonical_expression(range));
            }
        }
    }
    let condition = canonical_condition(&clauses.join(" and "));
    let prefix = if prefix.is_empty() {
        String::new()
    } else {
        format!("{prefix} ")
    };
    Some(if condition.is_empty() {
        format!("{prefix}{{ {head} }}")
    } else {
        format!("{prefix}{{ {head} : {condition} }}")
    })
}

fn run() -> CliResult<()> {
    let mut format = Format::Isl;
    let mut yaml_style = YamlStyle::Block;
    let mut input = None;
    let mut arguments = std::env::args().skip(1);
    while let Some(argument) = arguments.next() {
        if argument == "-h" || argument == "--help" {
            usage();
            return Ok(());
        }
        if let Some(value) = option_value(&argument, "--format", &mut arguments)? {
            format = parse_format(&value)?;
            continue;
        }
        if let Some(value) = option_value(&argument, "--yaml-style", &mut arguments)? {
            yaml_style = parse_yaml_style(&value)?;
            continue;
        }
        if let Some(value) = option_value(&argument, "--on-error", &mut arguments)? {
            if !matches!(value.as_str(), "warn" | "continue" | "abort") {
                return Err(format!("unknown on-error policy {value:?}"));
            }
            continue;
        }
        if argument.starts_with('-') && argument != "-" {
            return Err(format!("unknown option {argument:?}"));
        }
        set_input(&mut input, argument)?;
    }

    let source = read_source(input.as_deref())?;
    let ctx = Context::new();
    let object = parse_object(&ctx, &source)?;
    let mut output = if format == Format::Isl {
        canonical_isl(&source).unwrap_or_else(|| object.to_string())
    } else if format == Format::Omega {
        object
            .to_string()
            .replace(" and ", " && ")
            .replace(" or ", " || ")
            .replace("exists", "Exists")
    } else {
        Printer::to_string(&ctx)
            .format(format)
            .yaml_style(yaml_style)
            .print(object.as_ref())
            .map_err(|error| error.to_string())?
            .finish()
            .map_err(|error| error.to_string())?
    };
    output.push('\n');
    print!("{output}");
    Ok(())
}

fn main() {
    if let Err(error) = run() {
        common::fail("isl_cat", error);
    }
}
