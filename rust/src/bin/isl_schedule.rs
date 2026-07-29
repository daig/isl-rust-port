mod common;

use common::{fail, read_source};
use isl::schedule::ScheduleOptions;
use isl::{Context, Parse, ScheduleConstraints, Set, UnionMap, UnionSet};
use rug::Integer;
use std::collections::BTreeMap;

fn main() {
    if let Err(error) = run() {
        fail("isl_schedule", error);
    }
}

fn run() -> Result<(), String> {
    let mut options = ScheduleOptions::default();
    let mut arguments = std::env::args().skip(1);
    while let Some(argument) = arguments.next() {
        match argument.as_str() {
            "-h" | "--help" => {
                println!(
                    "Usage: isl_schedule [ISL OPTIONS]\n\nRead schedule constraints from standard input and print a valid schedule."
                );
                return Ok(());
            }
            "-V" | "--version" => {
                println!("isl_schedule {}", env!("CARGO_PKG_VERSION"));
                return Ok(());
            }
            "--schedule-whole-component" => options.whole_component = true,
            "--no-schedule-whole-component" => options.whole_component = false,
            "--schedule-maximize-coincidence" => options.maximize_coincidence = true,
            "--no-schedule-maximize-coincidence" => options.maximize_coincidence = false,
            "--schedule-outer-coincidence" => options.outer_coincidence = true,
            "--no-schedule-outer-coincidence" => options.outer_coincidence = false,
            "--schedule-max-coefficient" => {
                options.max_coefficient = Some(parse_integer_option(
                    &argument,
                    arguments
                        .next()
                        .ok_or_else(|| format!("missing value after {argument}"))?,
                )?);
            }
            "--schedule-max-constant" => {
                options.max_constant = Some(parse_integer_option(
                    &argument,
                    arguments
                        .next()
                        .ok_or_else(|| format!("missing value after {argument}"))?,
                )?);
            }
            _ if argument.starts_with("--schedule-max-coefficient=") => {
                options.max_coefficient = Some(parse_integer_option(
                    "--schedule-max-coefficient",
                    argument.split_once('=').unwrap().1,
                )?);
            }
            _ if argument.starts_with("--schedule-max-constant=") => {
                options.max_constant = Some(parse_integer_option(
                    "--schedule-max-constant",
                    argument.split_once('=').unwrap().1,
                )?);
            }
            _ if argument.starts_with('-') => {}
            _ => return Err(format!("unexpected argument {argument:?}")),
        }
    }

    let input = read_source(None)?;
    let fields = parse_fields(&input)?;
    let ctx = Context::new();
    let domain: UnionSet = parse_required(&ctx, &fields, "domain")?;
    let mut constraints = ScheduleConstraints::on_domain(domain);

    if let Some(context) = parse_optional::<Set>(&ctx, &fields, "context")? {
        constraints = constraints.set_context(context);
    }
    if let Some(validity) = parse_optional::<UnionMap>(&ctx, &fields, "validity")? {
        constraints = constraints.set_validity(validity);
    }
    if let Some(coincidence) = parse_optional::<UnionMap>(&ctx, &fields, "coincidence")? {
        constraints = constraints.set_coincidence(coincidence);
    }
    if let Some(proximity) = parse_optional::<UnionMap>(&ctx, &fields, "proximity")? {
        constraints = constraints.set_proximity(proximity);
    }
    let condition = parse_optional::<UnionMap>(&ctx, &fields, "condition")?;
    let conditional_validity = parse_optional::<UnionMap>(&ctx, &fields, "conditional_validity")?;
    match (condition, conditional_validity) {
        (Some(condition), Some(validity)) => {
            constraints = constraints.set_conditional_validity(condition, validity);
        }
        (None, None) => {}
        _ => {
            return Err(
                "condition and conditional_validity must either both be present or both be absent"
                    .to_owned(),
            );
        }
    }

    let schedule = constraints
        .compute_schedule_with_options(options)
        .map_err(|error| format!("cannot compute schedule: {error}"))?;
    print!("{}", schedule.to_yaml_string());
    Ok(())
}

fn parse_integer_option(name: &str, value: impl AsRef<str>) -> Result<Integer, String> {
    value
        .as_ref()
        .parse()
        .map_err(|_| format!("invalid integer for {name}: {:?}", value.as_ref()))
}

fn parse_fields(input: &str) -> Result<BTreeMap<String, String>, String> {
    let mut fields = BTreeMap::<String, String>::new();
    let mut current: Option<String> = None;
    for line in input.lines() {
        if line.trim_start().starts_with('#') || line.trim().is_empty() {
            continue;
        }
        let top_level = line.len() == line.trim_start().len();
        if top_level {
            let (key, value) = line
                .split_once(':')
                .ok_or_else(|| format!("expected 'key: value', found {line:?}"))?;
            let key = key.trim().to_owned();
            if fields
                .insert(key.clone(), value.trim().to_owned())
                .is_some()
            {
                return Err(format!("duplicate input key {key:?}"));
            }
            current = Some(key);
        } else if let Some(key) = &current {
            let value = fields.get_mut(key).unwrap();
            if !value.is_empty() {
                value.push('\n');
            }
            value.push_str(line.trim());
        } else {
            return Err("indented input appears before the first key".to_owned());
        }
    }
    Ok(fields)
}

fn parse_required<T: Parse>(
    ctx: &Context,
    fields: &BTreeMap<String, String>,
    key: &str,
) -> Result<T, String> {
    let value = fields
        .get(key)
        .ok_or_else(|| format!("missing required input key {key:?}"))?;
    ctx.parse(unquote(value))
        .map_err(|error| format!("cannot parse {key}: {error}"))
}

fn parse_optional<T: Parse>(
    ctx: &Context,
    fields: &BTreeMap<String, String>,
    key: &str,
) -> Result<Option<T>, String> {
    fields
        .get(key)
        .map(|value| {
            ctx.parse(unquote(value))
                .map_err(|error| format!("cannot parse {key}: {error}"))
        })
        .transpose()
}

fn unquote(value: &str) -> &str {
    let value = value.trim();
    value
        .strip_prefix('"')
        .and_then(|value| value.strip_suffix('"'))
        .unwrap_or(value)
}
