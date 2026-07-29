use isl::{
    AstBuild, AstNode, Context, Dyn, Format, MultiUnionPwAff, Printer, Schedule, Set, UnionMap,
    UnionSet,
};
use std::env;
use std::error::Error;
use std::fmt;
use std::io::{self, Read};
use std::process::ExitCode;

const HELP: &str = "Usage: isl_codegen [OPTION]...\n\
Generate C code that scans an isl schedule read from standard input.\n\
\n\
Options:\n\
      --atomic[=BOOL]    globally set the atomic option\n\
      --separate[=BOOL]  globally set the separate option\n\
  -h, --help             display this help and exit\n\
      --version          output version information and exit\n";

#[derive(Default)]
struct Options {
    atomic: bool,
    separate: bool,
}

#[derive(Debug)]
struct CliError(String);

impl fmt::Display for CliError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&self.0)
    }
}

impl Error for CliError {}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("isl_codegen: {error}");
            ExitCode::FAILURE
        }
    }
}

fn run() -> Result<(), Box<dyn Error>> {
    let Some(_options) = parse_args()? else {
        return Ok(());
    };

    let mut input = String::new();
    io::stdin().read_to_string(&mut input)?;
    if input.trim().is_empty() {
        return Err(CliError("failed to read schedule from standard input".into()).into());
    }

    let ctx = Context::new();
    let tree = if input
        .lines()
        .map(str::trim)
        .find(|line| !line.is_empty() && !line.starts_with('#'))
        .is_some_and(|line| line.starts_with("domain:"))
    {
        construct_from_schedule_tree(&ctx, &input)?
    } else {
        construct_from_map_input(&ctx, &input)?
    };

    let _stdout = Printer::to_writer(&ctx, io::stdout().lock())
        .format(Format::C)
        .print(&tree)?
        .finish()?;
    Ok(())
}

fn construct_from_map_input(ctx: &Context, input: &str) -> Result<AstNode, CliError> {
    let objects = split_objects(input)?;
    if objects.len() != 3 {
        return Err(CliError(format!(
            "expected a schedule map, context, and options relation; found {} object{}",
            objects.len(),
            if objects.len() == 1 { "" } else { "s" }
        )));
    }

    let schedule: UnionMap<Dyn, Dyn> = ctx
        .parse(objects[0])
        .map_err(|error| CliError(format!("failed to parse schedule map: {error}")))?;
    let context: Set<Dyn> = ctx
        .parse(objects[1])
        .map_err(|error| CliError(format!("failed to parse context: {error}")))?;
    let build_options: UnionMap<Dyn, Dyn> = ctx
        .parse(objects[2])
        .map_err(|error| CliError(format!("failed to parse AST build options: {error}")))?;

    Ok(AstBuild::from_context(context)
        .set_options(build_options)
        .node_from_schedule_map(schedule))
}

fn construct_from_schedule_tree(ctx: &Context, input: &str) -> Result<AstNode, CliError> {
    let domain_text = quoted_properties(input, "domain")?
        .into_iter()
        .next()
        .ok_or_else(|| CliError("schedule tree is missing its domain".into()))?;
    let domain: UnionSet<Dyn> = ctx
        .parse(&domain_text)
        .map_err(|error| CliError(format!("failed to parse schedule domain: {error}")))?;

    let schedules = quoted_properties(input, "schedule")?;
    if schedules.is_empty() {
        return Ok(AstBuild::new(ctx).node_from_schedule(Schedule::from_domain(domain)));
    }
    let bands = schedules
        .iter()
        .map(|text| {
            ctx.parse::<MultiUnionPwAff<Dyn, Dyn>>(text)
                .map(|value| value.as_union_map())
                .map_err(|error| CliError(format!("failed to parse schedule-tree band: {error}")))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut bands = bands.into_iter();
    let mut schedule = bands.next().expect("non-empty schedule band list");
    for band in bands {
        schedule = schedule.range_product(band).erase();
    }
    let schedule = schedule.intersect_domain(domain);

    let mut build = AstBuild::new(ctx);
    let mut build_options: Option<UnionMap<Dyn, Dyn>> = None;
    let mut schedule_options: Option<UnionSet<Dyn>> = None;
    for option in quoted_properties(input, "options")? {
        if let Ok(option) = ctx.parse::<UnionMap<Dyn, Dyn>>(&option) {
            build_options = Some(match build_options {
                Some(existing) => existing.union(option),
                None => option,
            });
        } else {
            let option = ctx.parse::<UnionSet<Dyn>>(&option).map_err(|error| {
                CliError(format!("failed to parse schedule-tree options: {error}"))
            })?;
            schedule_options = Some(match schedule_options {
                Some(existing) => existing.union(option),
                None => option,
            });
        }
    }
    if let Some(options) = build_options {
        build = build.set_options(options);
    }
    if let Some(options) = schedule_options {
        build = build.set_schedule_options(options);
    }
    Ok(build.node_from_schedule_map(schedule))
}

fn quoted_properties(input: &str, property: &str) -> Result<Vec<String>, CliError> {
    let mut values = Vec::new();
    for line in input.lines() {
        let trimmed = line.trim_start();
        let Some(value) = trimmed
            .strip_prefix(property)
            .and_then(|rest| rest.strip_prefix(':'))
        else {
            continue;
        };
        let value = value.trim();
        if !value.starts_with('"') || !value.ends_with('"') || value.len() < 2 {
            return Err(CliError(format!(
                "schedule-tree {property} must be a quoted scalar"
            )));
        }
        let mut decoded = String::new();
        let mut characters = value[1..value.len() - 1].chars();
        while let Some(character) = characters.next() {
            if character == '\\' {
                let escaped = characters.next().ok_or_else(|| {
                    CliError(format!("unterminated escape in schedule-tree {property}"))
                })?;
                match escaped {
                    '\\' | '"' => decoded.push(escaped),
                    'n' => decoded.push('\n'),
                    _ => {
                        return Err(CliError(format!(
                            "unsupported escape \\{escaped} in schedule-tree {property}"
                        )));
                    }
                }
            } else {
                decoded.push(character);
            }
        }
        values.push(decoded);
    }
    Ok(values)
}

fn parse_args() -> Result<Option<Options>, CliError> {
    let mut options = Options::default();
    for argument in env::args().skip(1) {
        match argument.as_str() {
            "-h" | "--help" => {
                print!("{HELP}");
                return Ok(None);
            }
            "--version" => {
                println!("isl_codegen {}", env!("CARGO_PKG_VERSION"));
                return Ok(None);
            }
            "--atomic" => options.atomic = true,
            "--no-atomic" => options.atomic = false,
            "--separate" => options.separate = true,
            "--no-separate" => options.separate = false,
            _ if argument.starts_with("--atomic=") => {
                options.atomic = parse_bool("atomic", &argument[9..])?;
            }
            _ if argument.starts_with("--separate=") => {
                options.separate = parse_bool("separate", &argument[11..])?;
            }
            _ if argument.starts_with('-') => {
                return Err(CliError(format!("unrecognized option {argument:?}")));
            }
            _ => {
                return Err(CliError(format!(
                    "unexpected input file {argument:?}; input is read from standard input"
                )));
            }
        }
    }
    Ok(Some(options))
}

fn parse_bool(name: &str, value: &str) -> Result<bool, CliError> {
    match value {
        "1" | "true" | "yes" | "on" => Ok(true),
        "0" | "false" | "no" | "off" => Ok(false),
        _ => Err(CliError(format!(
            "invalid value {value:?} for --{name}; expected yes or no"
        ))),
    }
}

fn split_objects(input: &str) -> Result<Vec<&str>, CliError> {
    let mut objects = Vec::new();
    let bytes = input.as_bytes();
    let mut start = 0;

    while start < bytes.len() {
        start = skip_space_and_comments(input, start);
        if start == bytes.len() {
            break;
        }
        let Some(open_offset) = input[start..].find('{') else {
            return Err(CliError(format!("expected an isl object at byte {start}")));
        };
        let open = start + open_offset;
        if input[start..open].contains('\n') && !input[start..open].trim_start().starts_with('[') {
            return Err(CliError(format!("expected an isl object at byte {start}")));
        }

        let mut depth = 0usize;
        let mut quote = None;
        let mut escaped = false;
        let mut end = None;
        for (offset, character) in input[open..].char_indices() {
            if let Some(delimiter) = quote {
                if escaped {
                    escaped = false;
                } else if character == '\\' {
                    escaped = true;
                } else if character == delimiter {
                    quote = None;
                }
                continue;
            }
            match character {
                '\'' | '"' => quote = Some(character),
                '{' => depth += 1,
                '}' => {
                    depth -= 1;
                    if depth == 0 {
                        end = Some(open + offset + character.len_utf8());
                        break;
                    }
                }
                _ => {}
            }
        }
        let end = end.ok_or_else(|| CliError(format!("unclosed object at byte {start}")))?;
        objects.push(input[start..end].trim());
        start = end;
    }

    Ok(objects)
}

fn skip_space_and_comments(input: &str, mut position: usize) -> usize {
    let bytes = input.as_bytes();
    loop {
        while position < bytes.len() && bytes[position].is_ascii_whitespace() {
            position += 1;
        }
        if position == bytes.len() || bytes[position] != b'#' {
            return position;
        }
        while position < bytes.len() && bytes[position] != b'\n' {
            position += 1;
        }
    }
}
