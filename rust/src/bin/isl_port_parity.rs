use isl::{
    Aff, Context, FoldType, Map, MapDim, MultiAff, Parse, PwAff, PwMultiAff, PwQPolynomial,
    QPolynomial, Set, UnionMap, UnionPwAff, UnionPwMultiAff, UnionSet, Val,
};
use std::env;
use std::fmt::Display;
use std::fs;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::Path;

fn parse_file<T: Parse>(ctx: &Context, path: &str) -> Result<T, String> {
    let source = fs::read_to_string(path).map_err(|error| format!("{path}: {error}"))?;
    ctx.parse(&source).map_err(|error| error.to_string())
}

fn unsigned_file(path: &str) -> Result<usize, String> {
    fs::read_to_string(path)
        .map_err(|error| format!("{path}: {error}"))?
        .trim()
        .parse()
        .map_err(|_| format!("{path}: expected an unsigned integer"))
}

fn dim_file(path: &str) -> Result<&'static str, String> {
    match fs::read_to_string(path)
        .map_err(|error| format!("{path}: {error}"))?
        .trim()
    {
        "param" => Ok("param"),
        "set" => Ok("set"),
        "in" => Ok("in"),
        "out" => Ok("out"),
        _ => Err(format!("{path}: expected param, set, in, or out")),
    }
}

fn emit(value: impl Display) {
    println!("{value}");
}

fn unary<T: Parse>(ctx: &Context, args: &[String]) -> Result<T, String> {
    if args.len() != 1 {
        return Err("operation expects one argument".to_owned());
    }
    parse_file(ctx, &args[0])
}

fn binary<T: Parse>(ctx: &Context, args: &[String]) -> Result<(T, T), String> {
    if args.len() != 2 {
        return Err("operation expects two arguments".to_owned());
    }
    Ok((parse_file(ctx, &args[0])?, parse_file(ctx, &args[1])?))
}

fn evaluate(ctx: &Context, op: &str, args: &[String]) -> Result<(), String> {
    match op {
        "ctx.abort_resume" => {
            if !args.is_empty() {
                return Err("ctx.abort_resume expects no arguments".to_owned());
            }
            ctx.abort();
            let aborted = ctx.is_aborted();
            ctx.resume();
            emit(aborted && !ctx.is_aborted());
        }
        "ctx.schedule_max_coefficient" => {
            if args.len() != 1 {
                return Err("ctx.schedule_max_coefficient expects one argument".to_owned());
            }
            let value = i32::try_from(unsigned_file(&args[0])?)
                .map_err(|_| "schedule coefficient option is out of range".to_owned())?;
            ctx.set_schedule_max_coefficient(value);
            emit(ctx.schedule_max_coefficient() == value);
        }
        "val.identity" => emit(unary::<Val>(ctx, args)?),
        "val.abs" => emit(unary::<Val>(ctx, args)?.abs()),
        "val.neg" => emit(unary::<Val>(ctx, args)?.neg()),
        "val.inv" => emit(unary::<Val>(ctx, args)?.inv()),
        "val.floor" => emit(unary::<Val>(ctx, args)?.floor()),
        "val.ceil" => emit(unary::<Val>(ctx, args)?.ceil()),
        "val.pow2" => emit(unary::<Val>(ctx, args)?.pow2()),
        "val.add" => {
            let (left, right) = binary::<Val>(ctx, args)?;
            emit(left.add(right));
        }
        "val.sub" => {
            let (left, right) = binary::<Val>(ctx, args)?;
            emit(left.sub(right));
        }
        "val.mul" => {
            let (left, right) = binary::<Val>(ctx, args)?;
            emit(left.mul(right));
        }
        "val.div" => {
            let (left, right) = binary::<Val>(ctx, args)?;
            emit(left.div(right));
        }
        "val.mod" => {
            let (left, right) = binary::<Val>(ctx, args)?;
            emit(left.modulo(right));
        }
        "val.gcd" => {
            let (left, right) = binary::<Val>(ctx, args)?;
            emit(left.gcd(right));
        }
        "val.lt" => {
            let (left, right) = binary::<Val>(ctx, args)?;
            emit(left < right);
        }
        "val.eq" => {
            let (left, right) = binary::<Val>(ctx, args)?;
            emit(left == right);
        }

        "set.identity" => emit(unary::<Set>(ctx, args)?),
        "set.complement" => emit(unary::<Set>(ctx, args)?.complement()),
        "set.coalesce" => emit(unary::<Set>(ctx, args)?.coalesce()),
        "set.detect_equalities" => emit(unary::<Set>(ctx, args)?.detect_equalities()),
        "set.remove_redundancies" => emit(unary::<Set>(ctx, args)?.remove_redundancies()),
        "set.lexmin" => emit(unary::<Set>(ctx, args)?.lexmin()),
        "set.lexmax" => emit(unary::<Set>(ctx, args)?.lexmax()),
        "set.union" => {
            let (left, right) = binary::<Set>(ctx, args)?;
            emit(left.union(right));
        }
        "set.intersect" => {
            let (left, right) = binary::<Set>(ctx, args)?;
            emit(left.intersect(right));
        }
        "set.subtract" => {
            let (left, right) = binary::<Set>(ctx, args)?;
            emit(left.subtract(right));
        }
        "set.product" => {
            let (left, right) = binary::<Set>(ctx, args)?;
            emit(left.product(right));
        }
        "set.gist" => {
            let (left, right) = binary::<Set>(ctx, args)?;
            emit(left.gist(&right));
        }
        "set.is_equal" => {
            let (left, right) = binary::<Set>(ctx, args)?;
            emit(left.is_equal(&right));
        }
        "set.is_subset" => {
            let (left, right) = binary::<Set>(ctx, args)?;
            emit(left.is_subset(&right));
        }
        "set.is_disjoint" => {
            let (left, right) = binary::<Set>(ctx, args)?;
            emit(left.is_disjoint(&right));
        }
        "set.is_empty" => emit(unary::<Set>(ctx, args)?.is_empty()),
        "set.sample_valid" => {
            let set = unary::<Set>(ctx, args)?;
            let sample = set.sample().to_set();
            emit(
                sample.is_subset(&set)
                    && sample.is_empty() == set.is_empty()
                    && (sample.is_empty() || sample.is_singleton()),
            );
        }
        "set.affine_hull" => emit(unary::<Set>(ctx, args)?.affine_hull()),
        "set.convex_hull" => emit(unary::<Set>(ctx, args)?.convex_hull()),
        "set.count_val" => emit(unary::<Set>(ctx, args)?.count()),
        "set.project_out" => {
            if args.len() != 4 {
                return Err("set.project_out expects four arguments".to_owned());
            }
            let set: Set = parse_file(ctx, &args[0])?;
            let dim = dim_file(&args[1])?;
            let first = unsigned_file(&args[2])?;
            let count = unsigned_file(&args[3])?;
            match dim {
                "param" => emit(set.project_out_params(first..first + count)),
                "set" => emit(set.project_out_set(first..first + count)),
                _ => return Err("set.project_out requires param or set".to_owned()),
            }
        }

        "map.identity" => emit(unary::<Map>(ctx, args)?),
        "map.reverse" => emit(unary::<Map>(ctx, args)?.reverse()),
        "map.coalesce" => emit(unary::<Map>(ctx, args)?.coalesce()),
        "map.detect_equalities" => emit(unary::<Map>(ctx, args)?.detect_equalities()),
        "map.remove_redundancies" => emit(unary::<Map>(ctx, args)?.remove_redundancies()),
        "map.lexmin" => emit(unary::<Map>(ctx, args)?.lexmin()),
        "map.lexmax" => emit(unary::<Map>(ctx, args)?.lexmax()),
        "map.union" => {
            let (left, right) = binary::<Map>(ctx, args)?;
            emit(left.union(right));
        }
        "map.intersect" => {
            let (left, right) = binary::<Map>(ctx, args)?;
            emit(left.intersect(right));
        }
        "map.subtract" => {
            let (left, right) = binary::<Map>(ctx, args)?;
            emit(left.subtract(right));
        }
        "map.apply_domain" => {
            let (left, right) = binary::<Map>(ctx, args)?;
            emit(left.apply_domain(right));
        }
        "map.apply_range" => {
            let (left, right) = binary::<Map>(ctx, args)?;
            emit(left.apply_range(right));
        }
        "map.product" => {
            let (left, right) = binary::<Map>(ctx, args)?;
            emit(left.product(right));
        }
        "map.domain_product" => {
            let (left, right) = binary::<Map>(ctx, args)?;
            emit(left.domain_product(right));
        }
        "map.range_product" => {
            let (left, right) = binary::<Map>(ctx, args)?;
            emit(left.range_product(right));
        }
        "map.gist" => {
            let (left, right) = binary::<Map>(ctx, args)?;
            emit(left.gist(&right));
        }
        "map.is_equal" => {
            let (left, right) = binary::<Map>(ctx, args)?;
            emit(left.is_equal(&right));
        }
        "map.is_subset" => {
            let (left, right) = binary::<Map>(ctx, args)?;
            emit(left.is_subset(&right));
        }
        "map.is_disjoint" => {
            let (left, right) = binary::<Map>(ctx, args)?;
            emit(left.is_disjoint(&right));
        }
        "map.is_empty" => emit(unary::<Map>(ctx, args)?.is_empty()),
        "map.domain" => emit(unary::<Map>(ctx, args)?.domain()),
        "map.range" => emit(unary::<Map>(ctx, args)?.range()),
        "map.affine_hull" => emit(unary::<Map>(ctx, args)?.affine_hull()),
        "map.convex_hull" => emit(unary::<Map>(ctx, args)?.convex_hull()),
        "map.transitive_closure" => emit(unary::<Map>(ctx, args)?.transitive_closure().0),
        "map.transitive_closure_exact" => emit(unary::<Map>(ctx, args)?.transitive_closure().1),
        "map.project_out" => {
            if args.len() != 4 {
                return Err("map.project_out expects four arguments".to_owned());
            }
            let map: Map = parse_file(ctx, &args[0])?;
            let dim = dim_file(&args[1])?;
            let first = unsigned_file(&args[2])?;
            let count = unsigned_file(&args[3])?;
            match dim {
                "param" => emit(map.project_out_params(first..first + count)),
                "in" => emit(map.project_out_domain(first..first + count)),
                "out" => emit(map.project_out_range(first..first + count)),
                _ => return Err("map.project_out requires param, in, or out".to_owned()),
            }
        }
        "map.move_dims" => {
            if args.len() != 6 {
                return Err("map.move_dims expects six arguments".to_owned());
            }
            let map: Map = parse_file(ctx, &args[0])?;
            let to_map_dim = |path: &str| match dim_file(path)? {
                "param" => Ok(MapDim::Param),
                "in" => Ok(MapDim::In),
                "out" => Ok(MapDim::Out),
                _ => Err("map dimensions must be param, in, or out".to_owned()),
            };
            emit(map.move_dims(
                to_map_dim(&args[1])?,
                unsigned_file(&args[2])?,
                to_map_dim(&args[3])?,
                unsigned_file(&args[4])?,
                unsigned_file(&args[5])?,
            ));
        }

        "union_set.identity" => emit(unary::<UnionSet>(ctx, args)?),
        "union_set.coalesce" => emit(unary::<UnionSet>(ctx, args)?.coalesce()),
        "union_set.detect_equalities" => emit(unary::<UnionSet>(ctx, args)?.detect_equalities()),
        "union_set.lexmin" => emit(unary::<UnionSet>(ctx, args)?.lexmin()),
        "union_set.lexmax" => emit(unary::<UnionSet>(ctx, args)?.lexmax()),
        "union_set.union" => {
            let (left, right) = binary::<UnionSet>(ctx, args)?;
            emit(left.union(right));
        }
        "union_set.intersect" => {
            let (left, right) = binary::<UnionSet>(ctx, args)?;
            emit(left.intersect(right));
        }
        "union_set.subtract" => {
            let (left, right) = binary::<UnionSet>(ctx, args)?;
            emit(left.subtract(right));
        }
        "union_set.product" => {
            let (left, right) = binary::<UnionSet>(ctx, args)?;
            emit(left.product(right));
        }
        "union_set.is_equal" => {
            let (left, right) = binary::<UnionSet>(ctx, args)?;
            emit(left.is_equal(&right));
        }
        "union_set.is_subset" => {
            let (left, right) = binary::<UnionSet>(ctx, args)?;
            emit(left.is_subset(&right));
        }
        "union_set.is_empty" => emit(unary::<UnionSet>(ctx, args)?.is_empty()),

        "union_map.identity" => emit(unary::<UnionMap>(ctx, args)?),
        "union_map.reverse" => emit(unary::<UnionMap>(ctx, args)?.reverse()),
        "union_map.coalesce" => emit(unary::<UnionMap>(ctx, args)?.coalesce()),
        "union_map.detect_equalities" => emit(unary::<UnionMap>(ctx, args)?.detect_equalities()),
        "union_map.lexmin" => emit(unary::<UnionMap>(ctx, args)?.lexmin()),
        "union_map.lexmax" => emit(unary::<UnionMap>(ctx, args)?.lexmax()),
        "union_map.union" => {
            let (left, right) = binary::<UnionMap>(ctx, args)?;
            emit(left.union(right));
        }
        "union_map.intersect" => {
            let (left, right) = binary::<UnionMap>(ctx, args)?;
            emit(left.intersect(right));
        }
        "union_map.subtract" => {
            let (left, right) = binary::<UnionMap>(ctx, args)?;
            emit(left.subtract(right));
        }
        "union_map.apply_domain" => {
            let (left, right) = binary::<UnionMap>(ctx, args)?;
            emit(left.apply_domain(right));
        }
        "union_map.apply_range" => {
            let (left, right) = binary::<UnionMap>(ctx, args)?;
            emit(left.apply_range(right));
        }
        "union_map.product" => {
            let (left, right) = binary::<UnionMap>(ctx, args)?;
            emit(left.product(right));
        }
        "union_map.range_product" => {
            let (left, right) = binary::<UnionMap>(ctx, args)?;
            emit(left.range_product(right));
        }
        "union_map.is_equal" => {
            let (left, right) = binary::<UnionMap>(ctx, args)?;
            emit(left.is_equal(&right));
        }
        "union_map.is_subset" => {
            let (left, right) = binary::<UnionMap>(ctx, args)?;
            emit(left.is_subset(&right));
        }
        "union_map.is_empty" => emit(unary::<UnionMap>(ctx, args)?.is_empty()),
        "union_map.domain" => emit(unary::<UnionMap>(ctx, args)?.domain()),
        "union_map.range" => emit(unary::<UnionMap>(ctx, args)?.range()),

        "aff.identity" => emit(unary::<Aff>(ctx, args)?),
        "aff.add" => {
            let (left, right) = binary::<Aff>(ctx, args)?;
            emit(left.add(right));
        }
        "aff.sub" => {
            let (left, right) = binary::<Aff>(ctx, args)?;
            emit(left.sub(right));
        }
        "aff.mul" => {
            let (left, right) = binary::<Aff>(ctx, args)?;
            emit(left.mul(right));
        }
        "aff.div" => {
            let (left, right) = binary::<Aff>(ctx, args)?;
            emit(left.div(right));
        }
        "aff.gist" => {
            if args.len() != 2 {
                return Err("aff.gist expects two arguments".to_owned());
            }
            let aff: Aff = parse_file(ctx, &args[0])?;
            let context: Set = parse_file(ctx, &args[1])?;
            emit(aff.gist(&context));
        }
        "aff.gist_params" => {
            if args.len() != 2 {
                return Err("aff.gist_params expects two arguments".to_owned());
            }
            let affine: Aff = parse_file(ctx, &args[0])?;
            let context: Set = parse_file(ctx, &args[1])?;
            emit(affine.gist_params(&context));
        }
        "aff.eval" => {
            if args.len() != 2 {
                return Err("aff.eval expects two arguments".to_owned());
            }
            let affine: Aff = parse_file(ctx, &args[0])?;
            let point = parse_file::<Set>(ctx, &args[1])?
                .sample_point()
                .ok_or_else(|| "point set is empty".to_owned())?;
            emit(affine.eval(&point));
        }
        "multi_aff.identity" => emit(unary::<MultiAff>(ctx, args)?),
        "multi_aff.add" => {
            let (left, right) = binary::<MultiAff>(ctx, args)?;
            emit(left.add(right));
        }
        "pw_multi_aff.identity" => emit(unary::<PwMultiAff>(ctx, args)?),
        "pw_multi_aff.add" => {
            let (left, right) = binary::<PwMultiAff>(ctx, args)?;
            emit(left.add(right));
        }
        "union_pw_aff.identity" => emit(unary::<UnionPwAff>(ctx, args)?),
        "union_pw_aff.add" => {
            let (left, right) = binary::<UnionPwAff>(ctx, args)?;
            emit(left.add(right));
        }
        "union_pw_multi_aff.identity" => emit(unary::<UnionPwMultiAff>(ctx, args)?),
        "union_pw_multi_aff.add" => {
            let (left, right) = binary::<UnionPwMultiAff>(ctx, args)?;
            emit(left.add(right));
        }

        "pw_aff.identity" => emit(unary::<PwAff>(ctx, args)?),
        "pw_aff.neg" => emit(unary::<PwAff>(ctx, args)?.neg()),
        "pw_aff.floor" => emit(unary::<PwAff>(ctx, args)?.floor()),
        "pw_aff.ceil" => emit(unary::<PwAff>(ctx, args)?.ceil()),
        "pw_aff.coalesce" => emit(unary::<PwAff>(ctx, args)?.coalesce()),
        "pw_aff.add" => {
            let (left, right) = binary::<PwAff>(ctx, args)?;
            emit(left.add(right));
        }
        "pw_aff.sub" => {
            let (left, right) = binary::<PwAff>(ctx, args)?;
            emit(left.sub(right));
        }
        "pw_aff.mul" => {
            let (left, right) = binary::<PwAff>(ctx, args)?;
            emit(left.mul(right));
        }
        "pw_aff.div" => {
            let (left, right) = binary::<PwAff>(ctx, args)?;
            emit(left.div(right));
        }
        "pw_aff.min" => {
            let (left, right) = binary::<PwAff>(ctx, args)?;
            emit(left.min(right));
        }
        "pw_aff.max" => {
            let (left, right) = binary::<PwAff>(ctx, args)?;
            emit(left.max(right));
        }
        "pw_aff.tdiv_q" => {
            let (left, right) = binary::<PwAff>(ctx, args)?;
            emit(left.trunc_div(right));
        }
        "pw_aff.tdiv_r" => {
            let (left, right) = binary::<PwAff>(ctx, args)?;
            emit(left.trunc_rem(right));
        }
        "pw_aff.union_add" => {
            let (left, right) = binary::<PwAff>(ctx, args)?;
            emit(left.union_add(right));
        }
        "pw_aff.cond" => {
            if args.len() != 3 {
                return Err("pw_aff.cond expects three arguments".to_owned());
            }
            let condition: PwAff = parse_file(ctx, &args[0])?;
            let when_true: PwAff = parse_file(ctx, &args[1])?;
            let when_false: PwAff = parse_file(ctx, &args[2])?;
            emit(condition.cond(when_true, when_false));
        }
        "pw_aff.gist" => {
            if args.len() != 2 {
                return Err("pw_aff.gist expects two arguments".to_owned());
            }
            let pw_aff: PwAff = parse_file(ctx, &args[0])?;
            let context: Set = parse_file(ctx, &args[1])?;
            emit(pw_aff.gist(&context));
        }
        "pw_aff.domain" => emit(unary::<PwAff>(ctx, args)?.domain()),

        "qpolynomial.identity" => emit(unary::<QPolynomial>(ctx, args)?),
        "qpolynomial.neg" => emit(-unary::<QPolynomial>(ctx, args)?),
        "qpolynomial.add" => {
            let (left, right) = binary::<QPolynomial>(ctx, args)?;
            emit(left + right);
        }
        "qpolynomial.sub" => {
            let (left, right) = binary::<QPolynomial>(ctx, args)?;
            emit(left - right);
        }
        "qpolynomial.mul" => {
            let (left, right) = binary::<QPolynomial>(ctx, args)?;
            emit(left * right);
        }
        "qpolynomial.pow" => {
            if args.len() != 2 {
                return Err("qpolynomial.pow expects two arguments".to_owned());
            }
            emit(parse_file::<QPolynomial>(ctx, &args[0])?.pow(unsigned_file(&args[1])? as u32));
        }
        "qpolynomial.term_eval" => {
            if args.len() != 2 {
                return Err("qpolynomial.term_eval expects two arguments".to_owned());
            }
            let polynomial: QPolynomial = parse_file(ctx, &args[0])?;
            let point = parse_file::<Set>(ctx, &args[1])?
                .sample_point()
                .ok_or_else(|| "point set is empty".to_owned())?;
            let mut sum = Val::zero(ctx);
            for term in polynomial.terms() {
                let mut factor = term.coefficient();
                for position in 0..term.dim(isl::SetDim::Param) {
                    for _ in 0..term.exponent(isl::SetDim::Param, position).unwrap_or(0) {
                        factor = factor.mul(point.parameter(position).clone());
                    }
                }
                for position in 0..term.dim(isl::SetDim::Set) {
                    for _ in 0..term.exponent(isl::SetDim::Set, position).unwrap_or(0) {
                        factor = factor.mul(point.coordinate(position).clone());
                    }
                }
                for position in 0..term.division_count() {
                    let value = term
                        .division(position)
                        .expect("term division position is valid")
                        .eval(&point)
                        .floor();
                    for _ in 0..term.division_exponent(position).unwrap_or(0) {
                        factor = factor.mul(value.clone());
                    }
                }
                sum = sum.add(factor);
            }
            emit(sum);
        }
        "qpolynomial.div_term_coefficient" => {
            let polynomial = unary::<QPolynomial>(ctx, args)?;
            let term = polynomial
                .terms()
                .find(|term| {
                    (0..term.division_count()).any(|position| {
                        term.division_exponent(position)
                            .is_some_and(|value| value > 0)
                    })
                })
                .ok_or_else(|| "quasipolynomial has no local-division term".to_owned())?;
            emit(term.coefficient());
        }
        "qpolynomial.div_term_definition_eval" => {
            if args.len() != 2 {
                return Err("qpolynomial.div_term_definition_eval expects two arguments".to_owned());
            }
            let polynomial: QPolynomial = parse_file(ctx, &args[0])?;
            let point = parse_file::<Set>(ctx, &args[1])?
                .sample_point()
                .ok_or_else(|| "point set is empty".to_owned())?;
            let term = polynomial
                .terms()
                .find(|term| {
                    (0..term.division_count()).any(|position| {
                        term.division_exponent(position)
                            .is_some_and(|value| value > 0)
                    })
                })
                .ok_or_else(|| "quasipolynomial has no local-division term".to_owned())?;
            let position = (0..term.division_count())
                .find(|position| {
                    term.division_exponent(*position)
                        .is_some_and(|value| value > 0)
                })
                .expect("local-division term has a local factor");
            emit(
                term.division(position)
                    .expect("local-division factor has a definition")
                    .eval(&point),
            );
        }

        "pw_qpolynomial.identity" => emit(unary::<PwQPolynomial>(ctx, args)?),
        "pw_qpolynomial.neg" => emit(-unary::<PwQPolynomial>(ctx, args)?),
        "pw_qpolynomial.coalesce" => emit(unary::<PwQPolynomial>(ctx, args)?.coalesce()),
        "pw_qpolynomial.add" => {
            let (left, right) = binary::<PwQPolynomial>(ctx, args)?;
            emit(left + right);
        }
        "pw_qpolynomial.sub" => {
            let (left, right) = binary::<PwQPolynomial>(ctx, args)?;
            emit(left - right);
        }
        "pw_qpolynomial.mul" => {
            let (left, right) = binary::<PwQPolynomial>(ctx, args)?;
            emit(left * right);
        }
        "pw_qpolynomial.pow" => {
            if args.len() != 2 {
                return Err("pw_qpolynomial.pow expects two arguments".to_owned());
            }
            emit(parse_file::<PwQPolynomial>(ctx, &args[0])?.pow(unsigned_file(&args[1])? as u32));
        }
        "pw_qpolynomial.gist" => {
            if args.len() != 2 {
                return Err("pw_qpolynomial.gist expects two arguments".to_owned());
            }
            let polynomial: PwQPolynomial = parse_file(ctx, &args[0])?;
            let context: Set = parse_file(ctx, &args[1])?;
            emit(polynomial.gist(&context));
        }
        "pw_qpolynomial.gist_params" => {
            if args.len() != 2 {
                return Err("pw_qpolynomial.gist_params expects two arguments".to_owned());
            }
            let polynomial: PwQPolynomial = parse_file(ctx, &args[0])?;
            let context: Set = parse_file(ctx, &args[1])?;
            emit(polynomial.gist_params(context));
        }
        "pw_qpolynomial.eval" => {
            if args.len() != 2 {
                return Err("pw_qpolynomial.eval expects two arguments".to_owned());
            }
            let polynomial: PwQPolynomial = parse_file(ctx, &args[0])?;
            let point = parse_file::<Set>(ctx, &args[1])?
                .sample_point()
                .ok_or_else(|| "point set is empty".to_owned())?;
            emit(polynomial.eval(&point));
        }
        "pw_qpolynomial.min" => emit(unary::<PwQPolynomial>(ctx, args)?.min()),
        "pw_qpolynomial.max" => emit(unary::<PwQPolynomial>(ctx, args)?.max()),
        "pw_qpolynomial.bound_min" => emit(unary::<PwQPolynomial>(ctx, args)?.bound(FoldType::Min)),
        "pw_qpolynomial.bound_max" => emit(unary::<PwQPolynomial>(ctx, args)?.bound(FoldType::Max)),
        _ => return Err(format!("unknown or ill-formed operation: {op}")),
    }
    Ok(())
}

fn run() -> Result<(), String> {
    let args = env::args().collect::<Vec<_>>();
    if args.len() < 3 || args[1] != "eval" {
        return Err(format!(
            "usage: {} eval OP ARG...",
            args.first().map_or("isl_port_parity", String::as_str)
        ));
    }
    for path in &args[3..] {
        if !Path::new(path).is_file() {
            return Err(format!("{path}: input is not a file"));
        }
    }
    evaluate(&Context::new(), &args[2], &args[3..])
}

fn main() {
    let result = catch_unwind(AssertUnwindSafe(run));
    match result {
        Ok(Ok(())) => {}
        Ok(Err(error)) => {
            eprintln!("{error}");
            std::process::exit(1);
        }
        Err(_) => {
            eprintln!("operation failed");
            std::process::exit(1);
        }
    }
}
