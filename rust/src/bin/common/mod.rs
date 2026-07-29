use std::fs;
use std::io::{self, Read};
use std::path::Path;

pub type CliResult<T> = Result<T, String>;

pub fn read_source(path: Option<&str>) -> CliResult<String> {
    match path {
        Some(path) if path != "-" => fs::read_to_string(Path::new(path))
            .map_err(|error| format!("cannot read {path:?}: {error}")),
        _ => {
            let mut source = String::new();
            io::stdin()
                .read_to_string(&mut source)
                .map_err(|error| format!("cannot read standard input: {error}"))?;
            Ok(source)
        }
    }
}

#[allow(dead_code)]
pub fn option_value<'a>(
    argument: &'a str,
    name: &str,
    arguments: &mut impl Iterator<Item = String>,
) -> CliResult<Option<String>> {
    if argument == name {
        return arguments
            .next()
            .ok_or_else(|| format!("missing value after {name}"))
            .map(Some);
    }
    let prefix = format!("{name}=");
    Ok(argument.strip_prefix(&prefix).map(ToOwned::to_owned))
}

#[allow(dead_code)]
pub fn set_input(input: &mut Option<String>, argument: String) -> CliResult<()> {
    if input.replace(argument).is_some() {
        Err("more than one input file was specified".to_owned())
    } else {
        Ok(())
    }
}

pub fn fail(program: &str, error: impl std::fmt::Display) -> ! {
    eprintln!("{program}: {error}");
    std::process::exit(1)
}
