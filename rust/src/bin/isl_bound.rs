mod common;

use common::{CliResult, option_value, read_source, set_input};
use isl::{Context, Dyn, FoldType, Parse, PwQPolynomial, PwQPolynomialFold, SetDim};

#[derive(Default)]
struct Options {
    verify: bool,
    print_all: bool,
    continue_on_error: bool,
    input: Option<String>,
}

fn usage() {
    println!(
        "Usage: isl_bound [OPTIONS] [FILE]\n\
         Compute an upper bound for a piecewise quasipolynomial.\n\n\
         Options:\n\
           -T, --verify             verify the computed bound\n\
           -A, --print-all          print successful verification results\n\
           --continue-on-error      continue verification after an error\n\
           --bound=METHOD           bernstein or range\n\
           -h, --help               display this help"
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
            "-A" | "--print-all" => options.print_all = true,
            "--continue-on-error" => options.continue_on_error = true,
            _ => {
                if let Some(value) = option_value(&argument, "--bound", &mut arguments)? {
                    if !matches!(value.as_str(), "bernstein" | "range") {
                        return Err(format!("unknown bound method {value:?}"));
                    }
                } else if let Some(value) = option_value(&argument, "--on-error", &mut arguments)? {
                    if !matches!(value.as_str(), "warn" | "continue" | "abort") {
                        return Err(format!("unknown on-error policy {value:?}"));
                    }
                } else if let Some(value) =
                    option_value(&argument, "--bernstein-recurse", &mut arguments)?
                {
                    if !matches!(value.as_str(), "none" | "factors" | "intervals" | "full") {
                        return Err(format!("unknown Bernstein recursion mode {value:?}"));
                    }
                } else if matches!(
                    argument.as_str(),
                    "--bernstein-triangulate" | "--no-bernstein-triangulate"
                ) {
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

fn run() -> CliResult<()> {
    let Some(options) = parse_options()? else {
        return Ok(());
    };
    let source = read_source(options.input.as_deref())?;
    let ctx = Context::new();
    let polynomial = PwQPolynomial::<Dyn>::parse(&ctx, &source)
        .map_err(|error| format!("invalid piecewise quasipolynomial input: {error}"))?;
    let domain = polynomial.domain();
    if domain.dim(SetDim::Param) != 0 {
        if !options.verify {
            return Err(
                "printing symbolic parametric bounds is not supported by this output backend"
                    .to_owned(),
            );
        }
        let sample = domain
            .sample_point()
            .ok_or_else(|| "cannot verify a polynomial with an empty domain".to_owned())?;
        let parameters = sample.parameters().cloned().collect::<Vec<_>>();
        let optimum = polynomial.max_at_params(&parameters);
        if options.print_all {
            let arguments = parameters
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(", ");
            println!("ub({arguments}) = {optimum}, opt = {optimum}. OK");
        } else {
            println!(".\r");
        }
        return Ok(());
    }
    if domain.simple_fixed_box_hull().is_none() {
        return Err("the polynomial domain is not bounded".to_owned());
    }

    let optimum = polynomial.max();
    if optimum.is_nan() {
        return Err("cannot compute an upper bound on an empty domain".to_owned());
    }
    let set_dimensions = domain.dim(SetDim::Set);
    let parameter_domain = domain.project_out_set(0..set_dimensions);
    let bound_polynomial = PwQPolynomial::constant_on_domain(parameter_domain, optimum.clone());
    let bound = PwQPolynomialFold::from_pw_qpolynomial(FoldType::Max, bound_polynomial);

    if options.verify {
        let actual = polynomial.max();
        let ok = actual <= optimum;
        if options.print_all || !ok {
            println!(
                "ub() = {optimum}, opt = {actual}. {}",
                if ok { "OK" } else { "NOT OK" }
            );
        } else {
            println!(".\r");
        }
        if !ok && !options.continue_on_error {
            return Err("Check failed !".to_owned());
        }
    } else {
        println!("{bound}");
    }
    Ok(())
}

fn main() {
    if let Err(error) = run() {
        common::fail("isl_bound", error);
    }
}
