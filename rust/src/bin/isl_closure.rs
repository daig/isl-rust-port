mod common;

use common::{CliResult, option_value, read_source, set_input};
use isl::{Context, Dyn, Map, Parse, SpaceTuple};

fn usage() {
    println!(
        "Usage: isl_closure [OPTIONS] [FILE]\n\
         Compute the transitive closure of one isl map.\n\n\
         Options:\n\
           --closure=METHOD   isl or box\n\
           -h, --help         display this help"
    );
}

fn run() -> CliResult<()> {
    let mut input = None;
    let mut arguments = std::env::args().skip(1);
    while let Some(argument) = arguments.next() {
        if argument == "-h" || argument == "--help" {
            usage();
            return Ok(());
        }
        if let Some(value) = option_value(&argument, "--closure", &mut arguments)? {
            if !matches!(value.as_str(), "isl" | "box") {
                return Err(format!("unknown closure method {value:?}"));
            }
            continue;
        }
        if let Some(value) = option_value(&argument, "--gbr", &mut arguments)? {
            if !matches!(value.as_str(), "never" | "once" | "always") {
                return Err(format!("unknown gbr policy {value:?}"));
            }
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
    let map = Map::<Dyn, Dyn>::parse(&ctx, &source)
        .map_err(|error| format!("invalid map input: {error}"))?;
    let space = map.space();
    if !space.tuple_is_equal(SpaceTuple::In, &space, SpaceTuple::Out) {
        return Err("transitive closure requires equal input and output tuple spaces".to_owned());
    }

    let (closure, exact) = map.transitive_closure();
    if !exact {
        println!("# NOT exact");
    }
    println!("{closure}");
    println!("# coalesced");
    println!("{}", closure.compute_divs().coalesce());
    Ok(())
}

fn main() {
    if let Err(error) = run() {
        common::fail("isl_closure", error);
    }
}
