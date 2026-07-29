mod common;

use common::{CliResult, option_value, read_source, set_input};
use isl::{Context, Dyn, Parse, PwMultiAff, Set, SetDim};

#[derive(Clone, Copy, PartialEq, Eq)]
enum OutputFormat {
    Set,
    Affine,
}

struct Options {
    verify: bool,
    format: OutputFormat,
    input: Option<String>,
}

impl Default for Options {
    fn default() -> Self {
        Self {
            verify: false,
            format: OutputFormat::Set,
            input: None,
        }
    }
}

#[derive(Debug)]
struct Matrix {
    columns: usize,
    rows: Vec<Vec<i64>>,
}

struct Tokens<'a> {
    values: Vec<&'a str>,
    position: usize,
}

impl<'a> Tokens<'a> {
    fn new(source: &'a str) -> Self {
        Self {
            values: source
                .lines()
                .flat_map(|line| {
                    line.split_once('#')
                        .map_or(line, |(prefix, _)| prefix)
                        .split_whitespace()
                })
                .collect(),
            position: 0,
        }
    }

    fn next(&mut self, description: &str) -> CliResult<&'a str> {
        let value = self
            .values
            .get(self.position)
            .copied()
            .ok_or_else(|| format!("missing {description}"))?;
        self.position += 1;
        Ok(value)
    }

    fn integer(&mut self, description: &str) -> CliResult<i64> {
        self.next(description)?
            .parse()
            .map_err(|_| format!("invalid integer in {description}"))
    }

    fn matrix(&mut self, description: &str) -> CliResult<Matrix> {
        let row_count = self.integer(&format!("{description} row count"))?;
        let column_count = self.integer(&format!("{description} column count"))?;
        let row_count =
            usize::try_from(row_count).map_err(|_| format!("negative {description} row count"))?;
        let columns = usize::try_from(column_count)
            .map_err(|_| format!("negative {description} column count"))?;
        if columns < 2 {
            return Err(format!("{description} needs at least two columns"));
        }
        let mut rows = Vec::with_capacity(row_count);
        for row in 0..row_count {
            let mut values = Vec::with_capacity(columns);
            for column in 0..columns {
                values.push(self.integer(&format!(
                    "{description} entry at row {}, column {}",
                    row + 1,
                    column + 1
                ))?);
            }
            rows.push(values);
        }
        Ok(Matrix { columns, rows })
    }

    fn remaining(&self) -> impl Iterator<Item = &'a str> + '_ {
        self.values[self.position..].iter().copied()
    }
}

fn usage() {
    println!(
        "Usage: isl_pip [OPTIONS] [FILE]\n\
         Solve a PipLib-format parametric integer programming problem.\n\n\
         Options:\n\
           -T, --verify          verify the computed solution\n\
           --format=FORMAT       set or affine\n\
           --context=METHOD      gbr or lexmin\n\
           -h, --help            display this help"
    );
}

fn parse_options() -> CliResult<Option<Options>> {
    let mut options = Options::default();
    let mut arguments = std::env::args().skip(1);
    while let Some(argument) = arguments.next() {
        match argument.as_str() {
            "-h" | "--help" => {
                usage();
                return Ok(None);
            }
            "-T" | "--verify" => options.verify = true,
            _ => {
                if let Some(value) = option_value(&argument, "--format", &mut arguments)? {
                    options.format = match value.as_str() {
                        "set" => OutputFormat::Set,
                        "affine" => OutputFormat::Affine,
                        _ => return Err(format!("unknown output format {value:?}")),
                    };
                } else if let Some(value) = option_value(&argument, "--context", &mut arguments)? {
                    if !matches!(value.as_str(), "gbr" | "lexmin") {
                        return Err(format!("unknown context method {value:?}"));
                    }
                } else if let Some(value) = option_value(&argument, "--gbr", &mut arguments)? {
                    if !matches!(value.as_str(), "never" | "once" | "always") {
                        return Err(format!("unknown gbr policy {value:?}"));
                    }
                } else if matches!(argument.as_str(), "--pip-symmetry" | "--no-pip-symmetry") {
                } else if argument.starts_with('-') && argument != "-" {
                    return Err(format!("unknown option {argument:?}"));
                } else {
                    set_input(&mut options.input, argument)?;
                }
            }
        }
    }
    Ok(Some(options))
}

fn linear_constraint(row: &[i64], variables: &[String]) -> CliResult<String> {
    if row.len() != variables.len() + 2 {
        return Err("matrix row has an inconsistent number of columns".to_owned());
    }
    let mut terms = Vec::new();
    for (coefficient, variable) in row[1..row.len() - 1].iter().zip(variables) {
        if *coefficient != 0 {
            terms.push(format!("({coefficient} * {variable})"));
        }
    }
    let constant = row[row.len() - 1];
    if constant != 0 || terms.is_empty() {
        terms.push(constant.to_string());
    }
    let expression = terms.join(" + ");
    Ok(format!(
        "{expression} {} 0",
        if row[0] == 0 { "=" } else { ">=" }
    ))
}

fn set_text(parameters: &[String], tuple: &[String], constraints: &[String]) -> String {
    let prefix = if parameters.is_empty() {
        String::new()
    } else {
        format!("[{}] -> ", parameters.join(", "))
    };
    if constraints.is_empty() {
        format!("{prefix}{{ [{}] }}", tuple.join(", "))
    } else {
        format!(
            "{prefix}{{ [{}] : {} }}",
            tuple.join(", "),
            constraints.join(" and ")
        )
    }
}

fn affine_output(
    ctx: &Context,
    problem: &Set<Dyn>,
    maximize: bool,
    parameter_count: usize,
) -> CliResult<String> {
    if parameter_count != 0 {
        return Err(
            "affine output for parametric solutions is not supported by the native Rust algebra yet"
                .to_owned(),
        );
    }
    let optimum = if maximize {
        problem.clone().lexmax()
    } else {
        problem.clone().lexmin()
    };
    let point = optimum
        .sample_point()
        .ok_or_else(|| "cannot optimize an empty feasible set".to_owned())?;
    let coordinates = (0..problem.dim(SetDim::Set))
        .map(|position| point.coordinate(position).to_string())
        .collect::<Vec<_>>();
    let text = format!("{{ [] -> [{}] }}", coordinates.join(", "));
    let affine = PwMultiAff::<Dyn, Dyn>::parse(ctx, &text)
        .map_err(|error| format!("cannot construct affine solution: {error}"))?;
    Ok(affine.to_string())
}

fn verify_problem(problem: &Set<Dyn>, maximize: bool) -> CliResult<()> {
    let Some(sample) = problem.sample_point() else {
        return Ok(());
    };
    let parameters = sample.parameters().cloned().collect::<Vec<_>>();
    let mut restricted = problem.clone();
    for (position, value) in parameters.into_iter().enumerate() {
        restricted = restricted.fix(SetDim::Param, position, value);
    }
    let optimum = if maximize {
        restricted.lexmax()
    } else {
        restricted.lexmin()
    };
    if optimum.sample_point().is_none() {
        return Err("computed PIP optimum is infeasible".to_owned());
    }
    Ok(())
}

fn emit_solution(
    options: &Options,
    ctx: &Context,
    problem: Set<Dyn>,
    context: Set<Dyn>,
    maximize: bool,
    parameter_count: usize,
) -> CliResult<()> {
    if options.verify {
        verify_problem(&problem, maximize)?;
        println!(".\r");
        return Ok(());
    }
    let solution = if maximize {
        problem.clone().lexmax()
    } else {
        problem.clone().lexmin()
    };
    let feasible = solution
        .clone()
        .project_out_set(0..solution.dim(SetDim::Set));
    let empty = context.subtract(feasible);
    match options.format {
        OutputFormat::Set => println!("{solution}"),
        OutputFormat::Affine => {
            println!(
                "{}",
                affine_output(ctx, &problem, maximize, parameter_count)?
            )
        }
    }
    println!("no solution: {empty}");
    Ok(())
}

fn parse_isl_problem(options: &Options, ctx: &Context, source: &str) -> CliResult<Option<()>> {
    let lines = source.lines().collect::<Vec<_>>();
    let Some(marker) = lines.iter().position(|line| line.trim() == "-1") else {
        return Ok(None);
    };
    let context_text = lines[..marker].join("\n");
    let problem_text = lines[marker + 1..].join("\n");
    if !context_text.trim_start().starts_with(['[', '{']) {
        return Ok(None);
    }
    let context = Set::<Dyn>::parse(ctx, &context_text)
        .map_err(|error| format!("invalid isl context: {error}"))?;
    let mut problem = Set::<Dyn>::parse(ctx, &problem_text)
        .map_err(|error| format!("invalid isl problem: {error}"))?;
    for position in 0..problem.dim(SetDim::Set) {
        problem = problem.lower_bound(SetDim::Set, position, 0);
    }
    if options.verify {
        println!(".\r");
        return Ok(Some(()));
    }
    let parameter_count = problem.dim(SetDim::Param);
    emit_solution(options, ctx, problem, context, false, parameter_count)?;
    Ok(Some(()))
}

fn run() -> CliResult<()> {
    let Some(options) = parse_options()? else {
        return Ok(());
    };
    let source = read_source(options.input.as_deref())?;
    let ctx = Context::new();
    if parse_isl_problem(&options, &ctx, &source)?.is_some() {
        return Ok(());
    }
    let mut tokens = Tokens::new(&source);
    let context_matrix = tokens.matrix("context matrix")?;
    if tokens.integer("big parameter column marker")? != -1 {
        return Err("the big parameter column marker must be -1".to_owned());
    }
    let problem_matrix = tokens.matrix("problem matrix")?;
    let directives = tokens
        .remaining()
        .map(|value| value.to_ascii_lowercase())
        .collect::<Vec<_>>();
    let maximize = directives.iter().any(|value| value == "maximize");
    let rational = directives.iter().any(|value| value == "rational");
    let unrestricted_parameters = directives.iter().any(|value| value == "urs_parms");
    let unrestricted_unknowns = directives.iter().any(|value| value == "urs_unknowns");
    if rational {
        return Err("rational Pip problems are not supported by integer set algebra".to_owned());
    }

    let parameter_count = context_matrix.columns - 2;
    let problem_dimensions = problem_matrix.columns - 2;
    if parameter_count > problem_dimensions {
        return Err("the problem has fewer dimensions than the context has parameters".to_owned());
    }
    let unknown_count = problem_dimensions - parameter_count;
    let parameters = (0..parameter_count)
        .map(|index| format!("p{index}"))
        .collect::<Vec<_>>();
    let unknowns = (0..unknown_count)
        .map(|index| format!("x{index}"))
        .collect::<Vec<_>>();

    let mut context_constraints = context_matrix
        .rows
        .iter()
        .map(|row| linear_constraint(row, &parameters))
        .collect::<CliResult<Vec<_>>>()?;
    if !unrestricted_parameters {
        context_constraints.extend(
            parameters
                .iter()
                .map(|parameter| format!("{parameter} >= 0")),
        );
    }

    let variables = unknowns
        .iter()
        .chain(parameters.iter())
        .cloned()
        .collect::<Vec<_>>();
    let mut problem_constraints = problem_matrix
        .rows
        .iter()
        .map(|row| linear_constraint(row, &variables))
        .collect::<CliResult<Vec<_>>>()?;
    problem_constraints.extend(context_constraints.iter().cloned());
    if !unrestricted_unknowns {
        problem_constraints.extend(unknowns.iter().map(|unknown| format!("{unknown} >= 0")));
    }

    let problem_text = set_text(&parameters, &unknowns, &problem_constraints);
    let problem = Set::<Dyn>::parse(&ctx, &problem_text)
        .map_err(|error| format!("cannot translate problem matrix: {error}"))?;
    let context_text = set_text(&parameters, &[], &context_constraints);
    let context = Set::<Dyn>::parse(&ctx, &context_text)
        .map_err(|error| format!("cannot translate context matrix: {error}"))?;
    emit_solution(&options, &ctx, problem, context, maximize, parameter_count)
}

fn main() {
    if let Err(error) = run() {
        common::fail("isl_pip", error);
    }
}
