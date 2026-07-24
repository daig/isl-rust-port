mod common;

use common::{fail, read_source};
use isl::{
    Context, Schedule, ScheduleConstraints, UnionAccessInfo, UnionMap, UnionSet, space::MapDim,
};
use std::collections::BTreeMap;

fn main() {
    if let Err(error) = run() {
        fail("isl_flow", error);
    }
}

fn run() -> Result<(), String> {
    for argument in std::env::args().skip(1) {
        match argument.as_str() {
            "-h" | "--help" => {
                println!(
                    "Usage: isl_flow [ISL OPTIONS]\n\nRead union access information from standard input and print its dependences."
                );
                return Ok(());
            }
            "-V" | "--version" => {
                println!("isl_flow {}", env!("CARGO_PKG_VERSION"));
                return Ok(());
            }
            option if option.starts_with('-') => {
                // The native library currently has no context option state.  Accept
                // isl's generic options so existing flow invocations remain usable.
            }
            _ => return Err(format!("unexpected argument {argument:?}")),
        }
    }

    let input = read_source(None)?;
    let fields = parse_fields(&input)?;
    let ctx = Context::new();
    let sink: UnionMap = parse_required(&ctx, &fields, "sink")?;
    let must_source = parse_optional::<UnionMap>(&ctx, &fields, "must_source")?;
    let may_source = parse_optional::<UnionMap>(&ctx, &fields, "may_source")?;
    let kill = parse_optional::<UnionMap>(&ctx, &fields, "kill")?;

    let schedule_map = if let Some(value) = fields.get("schedule_map") {
        Some(
            ctx.parse::<UnionMap>(unquote(value))
                .map_err(|error| format!("cannot parse schedule_map: {error}"))?,
        )
    } else if let Some(tree) = fields.get("schedule") {
        Some(parse_schedule_tree(&ctx, tree)?)
    } else {
        None
    };

    let has_may_source = may_source.is_some();
    let has_kill = kill.is_some();
    let mut access = UnionAccessInfo::from_sink(sink.clone());
    if let Some(source) = must_source {
        access = access.set_must_source(source);
    }
    if let Some(source) = may_source {
        access = access.set_may_source(source);
    }
    if let Some(kill) = kill {
        access = access.set_kill(kill);
    }
    let flow = match schedule_map {
        Some(schedule) => access.set_schedule_map(schedule).compute_flow(),
        None => access.compute_flow(),
    };

    let original_must = flow.must_dependence();
    let full_may_reduced = flow.full_may_dependence();
    let has_possible_must_dependence = flow.possible_must_dependence().maps().len() != 0;
    let must = if has_may_source {
        UnionMap::empty_in(&ctx)
    } else {
        original_must.clone()
    };
    let may = full_may_reduced.detect_equalities().compute_divs();
    let has_may_dependence = may.maps().len() != 0;
    let full_must = must.clone().range_product(must.apply_range(sink.clone()));
    let full_may = may.clone().range_product(may.apply_range(sink));
    let must_no_source: UnionMap = if has_kill || has_may_dependence {
        UnionMap::empty_in(&ctx)
    } else {
        flow.must_no_source()
    };
    let may_no_source: UnionMap = if has_kill || has_possible_must_dependence {
        UnionMap::empty_in(&ctx)
    } else {
        flow.may_no_source()
    };

    // Print isl's full access dependences and no-source relations in the
    // deterministic serialized field order used by the C utility.
    println!(
        "must_dependence: \"{}\"",
        yaml_escape(&full_must.to_string())
    );
    println!("may_dependence: \"{}\"", yaml_escape(&full_may.to_string()));
    println!(
        "must_no_source: \"{}\"",
        yaml_escape(&must_no_source.to_string())
    );
    println!(
        "may_no_source: \"{}\"",
        yaml_escape(&may_no_source.to_string())
    );
    Ok(())
}

fn parse_schedule_tree(ctx: &Context, tree: &str) -> Result<UnionMap, String> {
    #[derive(Clone)]
    struct Filter {
        path: Vec<usize>,
        domain: String,
        schedule: Option<String>,
        has_nested_filter: bool,
    }

    let lines = tree.lines().collect::<Vec<_>>();
    let mut filters = Vec::<Filter>::new();
    let mut next_at_indent = BTreeMap::<usize, usize>::new();
    let mut active_at_indent = BTreeMap::<usize, Vec<usize>>::new();

    for (line_index, line) in lines.iter().enumerate() {
        let trimmed = line.trim_start();
        if !trimmed.starts_with("- filter:") {
            continue;
        }
        let indent = line.len() - trimmed.len();
        next_at_indent.retain(|level, _| *level <= indent);
        active_at_indent.retain(|level, _| *level < indent);
        let ordinal = *next_at_indent.entry(indent).or_insert(0);
        *next_at_indent.get_mut(&indent).unwrap() += 1;
        let mut path = active_at_indent
            .iter()
            .next_back()
            .map_or_else(Vec::new, |(_, path)| path.clone());
        path.push(ordinal);
        active_at_indent.insert(indent, path.clone());

        let domain = unquote(trimmed["- filter:".len()..].trim()).to_owned();
        let mut schedule = None;
        let mut has_nested_filter = false;
        for following in lines.iter().skip(line_index + 1) {
            let following_trimmed = following.trim_start();
            if following_trimmed.is_empty() {
                continue;
            }
            let following_indent = following.len() - following_trimmed.len();
            if following_indent <= indent {
                break;
            }
            if following_trimmed.starts_with("- filter:") {
                has_nested_filter = true;
            }
            if let Some(value) = following_trimmed.strip_prefix("schedule:") {
                schedule = Some(unquote(value.trim()).to_owned());
            }
        }
        filters.push(Filter {
            path,
            domain,
            schedule,
            has_nested_filter,
        });
    }

    let leaves = filters
        .into_iter()
        .filter(|filter| !filter.has_nested_filter)
        .collect::<Vec<_>>();
    if leaves.is_empty() {
        let domain = lines
            .iter()
            .find_map(|line| line.trim().strip_prefix("domain:"))
            .ok_or_else(|| {
                "schedule tree contains neither a domain nor filter leaves".to_owned()
            })?;
        let domain: UnionSet = ctx
            .parse(unquote(domain.trim()))
            .map_err(|error| format!("cannot parse schedule domain: {error}"))?;
        return ScheduleConstraints::on_domain(domain)
            .compute_schedule()
            .map(|schedule| schedule.get_map())
            .map_err(|error| format!("cannot construct domain schedule: {error}"));
    }
    let path_dimensions = leaves.iter().map(|filter| filter.path.len()).max().unwrap();
    let mut scheduled_leaves = Vec::with_capacity(leaves.len());
    let mut local_dimensions = 0;
    for filter in leaves {
        let domain: UnionSet = ctx
            .parse(&filter.domain)
            .map_err(|error| format!("cannot parse schedule filter: {error}"))?;
        let local = match filter.schedule {
            Some(serialized) => parse_single_band_schedule(ctx, &serialized)?,
            None => Schedule::from_domain(domain).get_map(),
        };
        let dimensions = local
            .iter()
            .map(|map| map.dim(MapDim::Out))
            .max()
            .unwrap_or(0);
        local_dimensions = local_dimensions.max(dimensions);
        scheduled_leaves.push((filter.path, local, dimensions));
    }
    let mut result: Option<UnionMap> = None;
    for (mut prefix, local, dimensions) in scheduled_leaves {
        prefix.resize(path_dimensions, 0);
        let local_text =
            prefix_schedule_map(&local.to_string(), &prefix, local_dimensions - dimensions);
        let local: UnionMap = ctx.parse(&local_text).map_err(|error| {
            format!("cannot construct sequence schedule from {local_text:?}: {error}")
        })?;
        result = Some(match result {
            Some(existing) => existing.union(local),
            None => local,
        });
    }
    result.ok_or_else(|| "schedule tree contains no schedulable filters".to_owned())
}

fn parse_single_band_schedule(ctx: &Context, serialized: &str) -> Result<UnionMap, String> {
    let text = serialized.trim();
    let component = text
        .strip_prefix('[')
        .and_then(|text| text.strip_suffix(']'))
        .ok_or_else(|| "schedule band must be enclosed in '[' and ']'".to_owned())?
        .trim();
    if component.contains("},") {
        return Err(
            "multi-dimensional schedule bands are not yet representable by this input pipeline"
                .to_owned(),
        );
    }
    let component = component.replace("[(", "[").replace(")]", "]");
    ctx.parse(&component)
        .map_err(|error| format!("cannot parse schedule band: {error}"))
}

fn prefix_schedule_map(map: &str, prefix: &[usize], suffix_zeros: usize) -> String {
    let prefix = prefix.iter().map(usize::to_string).collect::<Vec<_>>();
    let suffix = std::iter::repeat_n("0", suffix_zeros).collect::<Vec<_>>();
    let mut result = String::with_capacity(map.len() + 3 * (prefix.len() + suffix.len()));
    let mut remaining = map;
    while let Some(start) = remaining.find(" -> [") {
        let content = &remaining[start + " -> [".len()..];
        let end = content
            .find(']')
            .expect("schedule output tuple is missing its closing bracket");
        result.push_str(&remaining[..start]);
        result.push_str(" -> [");
        let mut dimensions = prefix.clone();
        if !content[..end].trim().is_empty() {
            dimensions.push(content[..end].to_owned());
        }
        dimensions.extend(suffix.iter().map(|value| (*value).to_owned()));
        result.push_str(&dimensions.join(", "));
        result.push(']');
        remaining = &content[end + 1..];
    }
    result.push_str(remaining);
    result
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
            value.push_str(line);
        } else {
            return Err("indented input appears before the first key".to_owned());
        }
    }
    Ok(fields)
}

fn parse_required<T: isl::Parse>(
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

fn parse_optional<T: isl::Parse>(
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

fn yaml_escape(value: &str) -> String {
    value.replace('\\', "\\\\").replace('"', "\\\"")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn schedule_tree_pads_shorter_sequence_branches() {
        let ctx = Context::new();
        let schedule = parse_schedule_tree(
            &ctx,
            r#"domain: "{ T[i]; S[] }"
child:
  sequence:
  - filter: "{ T[i] }"
    child:
      schedule: "[{ T[i] -> [(i)] }]"
  - filter: "{ S[] }""#,
        )
        .unwrap();
        assert!(schedule.iter().all(|map| map.dim(MapDim::Out) == 2));
        let schedule_text = schedule.to_string();

        let sink: UnionMap = ctx.parse("{ S[] -> a[] }").unwrap();
        let source: UnionMap = ctx.parse("{ T[i] -> a[] : 0 <= i <= 9 }").unwrap();
        let kill: UnionMap = ctx.parse("{ T[9] -> a[] }").unwrap();
        let flow = UnionAccessInfo::from_sink(sink)
            .set_must_source(source)
            .set_kill(kill)
            .set_schedule_map(schedule)
            .compute_flow();
        let expected: UnionMap = ctx.parse("{ T[9] -> S[] }").unwrap();
        let must = flow.full_must_dependence();
        let may = flow.full_may_dependence();
        assert!(
            must.is_equal(&expected),
            "schedule {schedule_text}; expected {expected}; found {must}"
        );
        assert!(
            may.is_equal(&expected),
            "schedule {schedule_text}; expected {expected}; found {may}"
        );
    }
}
