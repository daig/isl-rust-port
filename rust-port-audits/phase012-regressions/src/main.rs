use crate::audit_internals::{
    aff_domain_reverse, basic_map_set_rational, basic_set_set_rational, basic_set_unwrap,
    local_space_div, local_space_from_divisions, map_basic_maps, multi_aff_domain_reverse,
    multi_aff_space, same_context, set_basic_sets,
};
use crate::low_level::{
    Constraint, IntMat, IntVec, MapMatrixOrder, MatrixError, SetMatrixOrder, equality_from_aff,
    inequality_from_aff,
};
use crate::{
    Aff, AffCoeffDim, BasicMap, BasicMapDim, BasicSet, BasicSetDim, BoundAlgorithm, ConstraintDim,
    Context, Id, IdUser, LocalSpace, LocalSpaceDim, Map, MapDim, MapSpace, MultiAff, MultiId,
    MultiVal, Parse, Point, ScheduleAlgorithm, Set, SetDim, SetSpace, Space, SpaceDim, SpaceTuple,
    TupleSpec, Val, sccs_by, try_sccs_by,
};

fn bit(value: bool) -> u8 {
    u8::from(value)
}

fn multi_val(ctx: &Context, text: &str) -> MultiVal {
    MultiVal::parse(ctx, text).unwrap()
}

fn multi_id(ctx: &Context, text: &str) -> MultiId {
    MultiId::parse(ctx, text).unwrap()
}

fn print_names(space: &Space, dim: SpaceDim) -> String {
    let names = (0..space.dim(dim))
        .map(|position| space.dim_name(dim, position).unwrap_or("-"))
        .collect::<Vec<_>>();
    format!("[{}]", names.join(","))
}

fn print_set_space(label: &str, space: Space) {
    println!(
        "{label} tuple={} wrapping={} param={} set={}",
        space.tuple_name(SpaceTuple::Set).unwrap_or("-"),
        bit(space.is_wrapping()),
        print_names(&space, SpaceDim::Param),
        print_names(&space, SpaceDim::Set),
    );
}

fn print_map_space(label: &str, space: Space) {
    println!(
        "{label} domain={} range={} domain-wrapping={} range-wrapping={} param={} in={} out={}",
        space.tuple_name(SpaceTuple::In).unwrap_or("-"),
        space.tuple_name(SpaceTuple::Out).unwrap_or("-"),
        bit(space.domain_is_wrapping()),
        bit(space.range_is_wrapping()),
        print_names(&space, SpaceDim::Param),
        print_names(&space, SpaceDim::In),
        print_names(&space, SpaceDim::Out),
    );
}

fn set_space(ctx: &Context, text: &str) -> SetSpace {
    Space::parse(ctx, text)
        .unwrap()
        .try_into_set()
        .unwrap_or_else(|_| panic!("expected a set space: {text}"))
}

fn map_space(ctx: &Context, text: &str) -> MapSpace {
    Space::parse(ctx, text)
        .unwrap()
        .try_into_map()
        .unwrap_or_else(|_| panic!("expected a map space: {text}"))
}

fn print_space_value(label: &str, space: impl std::fmt::Display) {
    println!("{label} {space}");
}

fn test_vec(ctx: &Context) -> IntVec {
    (0..4).fold(IntVec::zero(ctx, 4), |vec, position| {
        vec.set_element(position, 10 + position as i64)
    })
}

fn vec_from(ctx: &Context, values: &[i64]) -> IntVec {
    values
        .iter()
        .enumerate()
        .fold(IntVec::zero(ctx, values.len()), |vec, (position, value)| {
            vec.set_element(position, *value)
        })
}

fn mat_from(ctx: &Context, rows: &[&[i64]]) -> IntMat {
    let cols = rows.first().map_or(0, |row| row.len());
    assert!(rows.iter().all(|row| row.len() == cols));
    rows.iter()
        .enumerate()
        .flat_map(|(row, values)| {
            values
                .iter()
                .enumerate()
                .map(move |(col, value)| (row, col, *value))
        })
        .fold(
            IntMat::zero(ctx, rows.len(), cols),
            |mat, (row, col, value)| mat.set_element(row, col, value),
        )
}

fn print_vec(label: &str, vec: IntVec) {
    let values = (0..vec.len())
        .map(|position| vec.element(position).to_string())
        .collect::<Vec<_>>();
    println!("{label} [{}]", values.join(","));
}

fn print_vec_result(label: &str, result: std::thread::Result<IntVec>) {
    match result {
        Ok(vec) => print_vec(label, vec),
        Err(_) => println!("{label} error"),
    }
}

fn test_mat(ctx: &Context) -> IntMat {
    let mut matrix = IntMat::zero(ctx, 2, 4);
    for row in 0..2 {
        for col in 0..4 {
            matrix = matrix.set_element(row, col, 10 * (row as i64 + 1) + col as i64);
        }
    }
    matrix
}

fn print_mat(label: &str, matrix: IntMat) {
    let rows = (0..matrix.rows())
        .map(|row| {
            (0..matrix.cols())
                .map(|col| matrix.element(row, col).to_string())
                .collect::<Vec<_>>()
                .join(",")
        })
        .collect::<Vec<_>>();
    println!(
        "{label} {}x{} [{}]",
        matrix.rows(),
        matrix.cols(),
        rows.join(";")
    );
}

fn print_mat_result(label: &str, result: std::thread::Result<IntMat>) {
    match result {
        Ok(matrix) => print_mat(label, matrix),
        Err(_) => println!("{label} error"),
    }
}

fn print_matrix_result(label: &str, result: Result<IntMat, MatrixError>) {
    match result {
        Ok(matrix) => print_mat(label, matrix),
        Err(_) => println!("{label} error"),
    }
}

fn print_vector_result(label: &str, result: Result<IntVec, MatrixError>) {
    match result {
        Ok(vector) => print_vec(label, vector),
        Err(_) => println!("{label} error"),
    }
}

fn print_local_space(label: &str, local: LocalSpace) {
    print_set_space(label, local.space());
}

fn print_local_value(label: &str, local: LocalSpace) {
    println!("{label} {local}");
}

fn print_local_result(label: &str, result: std::thread::Result<LocalSpace>) {
    match result {
        Ok(local) => print_local_space(label, local),
        Err(_) => println!("{label} error"),
    }
}

fn print_multi_val_value(label: &str, multi: MultiVal) {
    println!("{label} {multi}");
}

fn print_multi_val_result(label: &str, result: std::thread::Result<MultiVal>) {
    match result {
        Ok(multi) => print_multi_val_value(label, multi),
        Err(_) => println!("{label} error"),
    }
}

fn aff(ctx: &Context, text: &str) -> Aff {
    Aff::parse(ctx, text).unwrap()
}

fn print_aff_value(label: &str, value: Aff) {
    println!("{label} {value}");
}

fn basic_set(ctx: &Context, text: &str) -> BasicSet {
    BasicSet::parse(ctx, text).unwrap()
}

fn basic_map(ctx: &Context, text: &str) -> BasicMap {
    BasicMap::parse(ctx, text).unwrap()
}

fn print_basic_set_value(label: &str, value: BasicSet) {
    println!("{label} {value}");
}

fn print_basic_map_value(label: &str, value: BasicMap) {
    println!("{label} {value}");
}

fn print_basic_set_pieces(label: &str, value: Set) {
    let pieces = set_basic_sets(&value)
        .into_iter()
        .map(|piece| piece.to_string())
        .collect::<Vec<_>>();
    println!("{label} [{}]", pieces.join(";"));
}

fn print_basic_map_pieces(label: &str, value: Map) {
    let pieces = map_basic_maps(&value)
        .into_iter()
        .map(|piece| piece.to_string())
        .collect::<Vec<_>>();
    println!("{label} [{}]", pieces.join(";"));
}

fn print_constraint_list(label: &str, constraints: impl IntoIterator<Item = Constraint>) {
    let values = constraints
        .into_iter()
        .map(|constraint| constraint.to_string())
        .collect::<Vec<_>>();
    println!("{label} [{}]", values.join(";"));
}

fn print_optional_constraint(label: &str, value: Option<Constraint>) {
    match value {
        Some(value) => println!("{label} {value}"),
        None => println!("{label} none"),
    }
}

fn print_fixed_value(label: &str, value: Option<Val>) {
    println!(
        "{label} {}",
        value.map_or_else(|| String::from("NaN"), |value| value.to_string())
    );
}

fn ordering(value: std::cmp::Ordering) -> i8 {
    match value {
        std::cmp::Ordering::Less => -1,
        std::cmp::Ordering::Equal => 0,
        std::cmp::Ordering::Greater => 1,
    }
}

fn print_val_double(label: &str, ctx: &Context, text: &str) {
    let bits = Val::parse(ctx, text).unwrap().to_f64().to_bits();
    println!("{label} {bits:016x}");
}

fn print_val_from_chunks(label: &str, ctx: &Context, chunk_bytes: usize, chunks: &[u8]) {
    println!("{label} {}", Val::from_chunks(ctx, chunk_bytes, chunks));
}

fn print_abs_chunks(label: &str, value: Val, chunk_bytes: usize) {
    match value.abs_num_chunks(chunk_bytes) {
        Some(chunks) => {
            let text = chunks
                .iter()
                .map(|byte| format!("{byte:02x}"))
                .collect::<String>();
            println!("{label} {text}");
        }
        None => println!("{label} error"),
    }
}

fn print_id_prefix(label: &str, ctx: &Context, text: &str) {
    match Id::parse_prefix(ctx, text) {
        Ok(id) => println!("{label} {}", id.name().unwrap_or("")),
        Err(_) => println!("{label} error"),
    }
}

fn print_val_prefix(label: &str, ctx: &Context, text: &str) {
    match Val::parse_prefix(ctx, text) {
        Ok(value) => println!("{label} {value}"),
        Err(_) => println!("{label} error"),
    }
}

fn exercise_val_surface(ctx: &Context) {
    let values = ["NaN", "infty", "-infty", "0", "1", "-2", "3/5"];
    let unary = ['a', 'n', 'i', 'f', 'c', 't'];
    let binary = ['+', '-', '*', '/', 'm', 'M'];
    let integers = ["-12", "-1", "0", "1", "18"];

    println!(
        "val.constructors {} {} {} {} {} {} {}",
        if Val::zero(ctx).is_zero() { "0" } else { "bad" },
        if Val::one(ctx).is_one() { "1" } else { "bad" },
        if Val::neg_one(ctx).is_neg_one() {
            "-1"
        } else {
            "bad"
        },
        if Val::infty(ctx).is_infty() {
            "infty"
        } else {
            "bad"
        },
        if Val::neg_infty(ctx).is_neg_infty() {
            "-infty"
        } else {
            "bad"
        },
        if Val::nan(ctx).is_nan() { "NaN" } else { "bad" },
        if Val::from_i64(ctx, 1).is_one() {
            "si"
        } else {
            "bad"
        },
    );

    for text in values {
        let value = Val::parse(ctx, text).unwrap();
        let sign = match value.sign() {
            Some(std::cmp::Ordering::Less) => -1,
            Some(std::cmp::Ordering::Equal) => 0,
            Some(std::cmp::Ordering::Greater) => 1,
            None => 2,
        };
        println!(
            "val.pred {text} {}{}{}{}{}{}{}{}{}{}{}{} {sign}",
            bit(value.is_integer()),
            bit(value.is_rational()),
            bit(value.is_nan()),
            bit(value.is_infty()),
            bit(value.is_neg_infty()),
            bit(value.is_zero()),
            bit(value.is_one()),
            bit(value.is_neg_one()),
            bit(value.is_positive()),
            bit(value.is_negative()),
            bit(value.is_non_negative()),
            bit(value.is_non_positive()),
        );
    }

    for text in values {
        for operation in unary {
            let value = Val::parse(ctx, text).unwrap();
            let result = match operation {
                'a' => value.abs(),
                'n' => -value,
                'i' => value.inv(),
                'f' => value.floor(),
                'c' => value.ceil(),
                't' => value.trunc(),
                _ => unreachable!(),
            };
            println!("val.unary {operation} {text} - {result}");
        }
    }

    for left_text in values {
        for right_text in values {
            let left = Val::parse(ctx, left_text).unwrap();
            let right = Val::parse(ctx, right_text).unwrap();
            println!(
                "val.cmp {left_text} {right_text} {}{}{}{}{}",
                bit(left < right),
                bit(left <= right),
                bit(left > right),
                bit(left >= right),
                bit(left.abs_eq(&right)),
            );
            for operation in binary {
                let left = Val::parse(ctx, left_text).unwrap();
                let right = Val::parse(ctx, right_text).unwrap();
                let result = match operation {
                    '+' => left + right,
                    '-' => left - right,
                    '*' => left * right,
                    '/' => left / right,
                    'm' => left.min(right),
                    'M' => left.max(right),
                    _ => unreachable!(),
                };
                println!("val.binary {operation} {left_text} {right_text} {result}");
            }
        }
    }

    for left_text in integers {
        for right_text in integers {
            let left = Val::parse(ctx, left_text).unwrap();
            let right = Val::parse(ctx, right_text).unwrap();
            println!(
                "val.divisible {left_text} {right_text} {}",
                bit(left.is_divisible_by(&right))
            );

            let gcd = Val::parse(ctx, left_text)
                .unwrap()
                .gcd(Val::parse(ctx, right_text).unwrap());
            println!("val.gcd g {left_text} {right_text} {gcd}");

            let (gcd, x, y) = Val::parse(ctx, left_text)
                .unwrap()
                .gcdext(Val::parse(ctx, right_text).unwrap());
            println!("val.gcdext {left_text} {right_text} {gcd} {x} {y}");

            if right_text != "0" {
                let remainder = Val::parse(ctx, left_text)
                    .unwrap()
                    .mod_floor(Val::parse(ctx, right_text).unwrap());
                println!("val.mod % {left_text} {right_text} {remainder}");
            }
        }
    }

    for text in [
        "-7/3",
        "0",
        "9223372036854775807",
        "9223372036854775808",
        "infty",
        "NaN",
    ] {
        let value = Val::parse(ctx, text).unwrap();
        let (num_prefix, num) = match value.num_i64() {
            Some(value) => ("", value),
            None => ("error:", 0),
        };
        let (den_prefix, den) = match value.den_i64() {
            Some(value) => ("", value),
            None => ("error:", 0),
        };
        let denominator = value
            .denominator()
            .map_or_else(|| String::from("error"), |value| value.to_string());
        println!("val.convert {text} {num_prefix}{num} {den_prefix}{den} {denominator}");
    }
}

fn exercise_dumps(ctx: &Context) {
    Id::new(ctx, "tag").dump();
    Val::parse(ctx, "-7/3").unwrap().dump();
    Space::parse(ctx, "[p] -> { D[i] -> R[j] }").unwrap().dump();
    LocalSpace::from(Space::parse(ctx, "[p] -> { S[i] }").unwrap()).dump();
    MultiVal::parse(ctx, "[p] -> { S[3/5,-2] }").unwrap().dump();
    MultiId::parse(ctx, "[p] -> { S[a,b] }").unwrap().dump();
    test_vec(ctx).dump();
    test_mat(ctx).dump();
    IntMat::zero(ctx, 0, 3).dump();
    aff(ctx, "[p] -> { S[i] -> [((i + p)/2)] }").dump();
    inequality_from_aff(aff(ctx, "{ S[i] -> [(i + 1)] }")).dump();
    Point::zero(set_space(ctx, "[p] -> { S[i, j] }")).dump();
    BasicSet::try_from(equality_from_aff(aff(
        ctx,
        "[p] -> { S[i, j] -> [(j - floor((1 + p + i)/3))] }",
    )))
    .unwrap()
    .dump();
    BasicMap::try_from(
        Constraint::inequality(LocalSpace::from(
            Space::parse(ctx, "[p] -> { D[i] -> R[j] }").unwrap(),
        ))
        .set_constant(3)
        .set_coefficient(ConstraintDim::Param, 0, 1)
        .set_coefficient(ConstraintDim::In, 0, 2)
        .set_coefficient(ConstraintDim::Out, 0, -1),
    )
    .unwrap()
    .dump();
    basic_set(ctx, "{ S[i] : i = 0 }")
        .union(basic_set(ctx, "{ S[i] : i = 1 }"))
        .dump();
    basic_map(ctx, "{ D[i] -> R[j] : i >= 0 and j = i }")
        .union(basic_map(ctx, "{ D[i] -> R[j] : i >= 0 and j = i + 1 }"))
        .dump();
}

fn exercise_context_abort() {
    let ctx = Context::new();
    println!("ctx.abort.initial {}", bit(ctx.is_aborted()));
    ctx.abort();
    println!("ctx.abort.marked {}", bit(ctx.is_aborted()));
    let stopped = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| IntVec::zero(&ctx, 1)));
    println!("ctx.abort.stops {}", bit(stopped.is_err()));
}

fn print_context_options(label: &str, ctx: &Context) {
    let bound = match ctx.bound_algorithm() {
        BoundAlgorithm::Bernstein => "bernstein",
        BoundAlgorithm::Range => "range",
    };
    let schedule = match ctx.schedule_algorithm() {
        ScheduleAlgorithm::Isl => "isl",
        ScheduleAlgorithm::Feautrier => "feautrier",
    };
    println!(
        "ctx.options.{label} {}{}{}{} {schedule} {bound}",
        bit(ctx.coalesce_bounded_wrapping()),
        bit(ctx.coalesce_preserve_locals()),
        bit(ctx.gbr_only_first()),
        bit(ctx.pip_symmetry()),
    );
}

fn exercise_context_options() {
    let first = Context::new();
    let second = Context::new();
    print_context_options("default", &first);
    first.set_coalesce_bounded_wrapping(false);
    first.set_coalesce_preserve_locals(true);
    first.set_gbr_only_first(true);
    first.set_pip_symmetry(false);
    first.set_schedule_algorithm(ScheduleAlgorithm::Feautrier);
    first.set_bound_algorithm(BoundAlgorithm::Range);
    print_context_options("mutated", &first);
    print_context_options("independent", &second);
}

fn exercise_id_hash(ctx: &Context) {
    for name in ["", "x", "alpha_17", "é"] {
        println!("id.hash {name:?} {}", Id::new(ctx, name).hash32());
    }
}

fn exercise_id_user_identity(ctx: &Context) {
    let first_user = IdUser::new(17_i32);
    let second_user = IdUser::new(17_i32);
    let first = Id::with_user(ctx, "S", &first_user);
    let again = Id::with_user(ctx, "S", &first_user);
    let other = Id::with_user(ctx, "S", &second_user);
    let anonymous = Id::anonymous_with_user(ctx, &first_user);
    let anonymous_again = Id::anonymous_with_user(ctx, &first_user);
    let null_user = Id::anonymous(ctx);
    let null_user_again = Id::anonymous(ctx);
    let first_text = first.to_string();
    let anonymous_text = anonymous.to_string();
    println!(
        "id.user {}{}{}{}{}{}{}{}{}{}{}",
        bit(first == again),
        bit(first != other),
        bit(anonymous == anonymous_again),
        bit(std::ptr::eq(first.user::<i32>().unwrap(), first_user.get())),
        bit(first.hash32() == other.hash32()),
        bit(first_text.starts_with("S@0x")),
        bit(anonymous_text.starts_with("@0x")),
        bit(null_user == null_user_again),
        bit(null_user.to_string().is_empty()),
        bit(first.name() == Some("S") && anonymous.name().is_none()),
        bit(Id::new(first.ctx(), "ctx-probe") == Id::new(ctx, "ctx-probe")),
    );
}

fn print_scc_case(label: &str, graph: &[&[bool]]) {
    let components = sccs_by(0..graph.len(), |a, b| graph[*a][*b]);
    let text = components
        .iter()
        .map(|component| {
            format!(
                "{{{}}}",
                component
                    .iter()
                    .map(usize::to_string)
                    .collect::<Vec<_>>()
                    .join(",")
            )
        })
        .collect::<Vec<_>>()
        .join("");
    println!("scc.{label} [{text}]");
}

fn exercise_sccs() {
    let disconnected: &[&[bool]] = &[
        &[false, false, false, false],
        &[false, false, false, false],
        &[false, false, false, false],
        &[false, false, false, false],
    ];
    let dag: &[&[bool]] = &[
        &[false, true, false, false],
        &[false, false, true, false],
        &[false, false, false, true],
        &[false, false, false, false],
    ];
    let mixed: &[&[bool]] = &[
        &[false, true, false, false, false],
        &[true, false, false, false, false],
        &[false, true, false, true, false],
        &[false, false, true, false, false],
        &[false, false, false, true, false],
    ];
    print_scc_case("disconnected", disconnected);
    print_scc_case("dag", dag);
    print_scc_case("mixed", mixed);
    let failed = try_sccs_by(0..3, |_, _| Err::<bool, _>("edge error")).unwrap_err();
    println!("scc.error {}", bit(failed == "edge error"));
}

fn exercise_vec_surface(ctx: &Context) {
    let zero = IntVec::zero(ctx, 3);
    let ctx_probe = Id::new(zero.ctx(), "vec-ctx") == Id::new(ctx, "vec-ctx");
    println!(
        "vec.meta {} {} {}",
        zero.len(),
        bit(ctx_probe),
        zero.element(1)
    );
    print_vec(
        "vec.set",
        vec_from(ctx, &[1, 2, 3]).set_element(1, Val::from_i64(ctx, -7)),
    );
    print_vec("vec.fill", vec_from(ctx, &[1, 2, 3]).fill(-4));
    print_vec("vec.clear", vec_from(ctx, &[1, 2, 3]).clear());
    print_vec(
        "vec.extend.same",
        vec_from(ctx, &[1, 2, 3]).resize_zeroed(2),
    );
    print_vec(
        "vec.extend.grow",
        vec_from(ctx, &[1, 2, 3]).resize_zeroed(5),
    );
    print_vec(
        "vec.add",
        vec_from(ctx, &[1, -2, 3]) + vec_from(ctx, &[4, 5, -6]),
    );
    print_vec("vec.neg", -vec_from(ctx, &[1, -2, 3]));
    print_vec(
        "vec.concat",
        vec_from(ctx, &[1, 2]).concat(vec_from(ctx, &[-3, 4])),
    );
    print_vec("vec.sort", vec_from(ctx, &[3, -1, 3, 0]).sort());
    print_vec("vec.normalize", vec_from(ctx, &[-6, 9, 0]).normalize());
    print_vec("vec.normalize.zero", vec_from(ctx, &[0, 0, 0]).normalize());
    print_vec("vec.ceil.pos", vec_from(ctx, &[3, -7, 7, 0]).ceil());
    print_vec("vec.ceil.neg", vec_from(ctx, &[-3, -7, 7, 0]).ceil());

    let left = vec_from(ctx, &[1, 4, 3]);
    let right = vec_from(ctx, &[1, -2, 3]);
    let cmp = match left.cmp_element(&right, 1) {
        std::cmp::Ordering::Less => -1,
        std::cmp::Ordering::Equal => 0,
        std::cmp::Ordering::Greater => 1,
    };
    println!(
        "vec.compare {cmp} {} {}",
        bit(left.is_equal(&left.clone())),
        bit(left.is_equal(&right))
    );

    let matrix = mat_from(ctx, &[&[1, 2], &[3, 4], &[-1, 5]]);
    print_vec(
        "vec.mat-product",
        vec_from(ctx, &[2, -1, 3]).mul_matrix(matrix.clone()),
    );
    print_vec(
        "mat.vec-product",
        matrix.mul_vector(vec_from(ctx, &[2, -1])),
    );
    println!("vec.display {}", vec_from(ctx, &[1, -2, 3]));
}

fn exercise_mat_surface(ctx: &Context) {
    let zero = IntMat::zero(ctx, 2, 3);
    let ctx_probe = Id::new(zero.ctx(), "mat-ctx") == Id::new(ctx, "mat-ctx");
    println!(
        "mat.meta {} {} {} {}",
        zero.rows(),
        zero.cols(),
        bit(ctx_probe),
        zero.element(1, 2)
    );
    print_mat("mat.identity", IntMat::identity(ctx, 3));
    print_mat("mat.from-row", IntMat::from_row(vec_from(ctx, &[1, -2, 3])));
    print_mat(
        "mat.set",
        mat_from(ctx, &[&[1, 2], &[3, 4]]).set_element(1, 0, Val::from_i64(ctx, -9)),
    );
    let equal = mat_from(ctx, &[&[1, 2], &[3, 4]]);
    let unequal = mat_from(ctx, &[&[1, 2], &[3, 5]]);
    println!(
        "mat.equal {} {}",
        bit(equal.is_equal(&equal.clone())),
        bit(equal.is_equal(&unequal))
    );
    print_mat("mat.swap-cols", equal.clone().swap_cols(0, 1));
    print_mat("mat.swap-rows", equal.clone().swap_rows(0, 1));
    print_mat(
        "mat.concat",
        equal
            .clone()
            .concat_rows(mat_from(ctx, &[&[5, 6], &[7, 8]])),
    );
    print_mat(
        "mat.append-row",
        equal.clone().append_row(vec_from(ctx, &[5, 6])),
    );
    print_mat(
        "mat.diagonal",
        equal.clone().block_diagonal(mat_from(ctx, &[&[-1, 5, 7]])),
    );
    print_mat(
        "mat.affine-direct-sum",
        mat_from(ctx, &[&[2, 0, 0], &[3, 4, 0], &[5, 0, 6]])
            .affine_direct_sum(mat_from(ctx, &[&[3, 0], &[7, 9], &[11, 12]])),
    );
    print_mat(
        "mat.lin-to-aff",
        mat_from(ctx, &[&[1, 2, 3], &[-4, 5, 6]]).linear_to_affine(),
    );
    print_mat(
        "mat.transpose.rect",
        mat_from(ctx, &[&[1, 2, 3], &[-4, 5, 6]]).transpose(),
    );
    print_mat(
        "mat.transpose.square",
        mat_from(ctx, &[&[1, 2], &[3, 4]]).transpose(),
    );
    print_mat(
        "mat.product",
        mat_from(ctx, &[&[1, 2, 3], &[-4, 5, 6]])
            .product(mat_from(ctx, &[&[7, 8], &[9, 10], &[11, 12]])),
    );
    print_mat(
        "mat.normalize",
        mat_from(ctx, &[&[-6, 9], &[12, 3]]).normalize(),
    );
    print_mat(
        "mat.normalize-row",
        mat_from(ctx, &[&[-6, 9], &[12, 3]]).normalize_row(0),
    );

    let rank = mat_from(ctx, &[&[1, 2, 3], &[2, 4, 6], &[0, 1, 0]]);
    println!("mat.rank {} {}", rank.rank(), rank.initial_non_zero_cols());
    let independent_left = mat_from(ctx, &[&[1, 0, 0]]);
    let independent_right = mat_from(ctx, &[&[0, 1, 0]]);
    let dependent_right = mat_from(ctx, &[&[2, 0, 0]]);
    println!(
        "mat.independent {} {}",
        bit(independent_left.has_linearly_independent_rows(&independent_right)),
        bit(independent_left.has_linearly_independent_rows(&dependent_right))
    );

    for negative in [false, true] {
        let (h, u, q) = mat_from(ctx, &[&[2, 4, 4], &[6, 6, 12]]).left_hermite(negative);
        print_mat(&format!("mat.hermite.{}.h", bit(negative)), h);
        print_mat(&format!("mat.hermite.{}.u", bit(negative)), u);
        print_mat(&format!("mat.hermite.{}.q", bit(negative)), q);
    }
    print_mat(
        "mat.kernel",
        mat_from(ctx, &[&[2, 4, 4], &[6, 6, 12]]).right_kernel(),
    );

    let invertible = mat_from(ctx, &[&[2, 1], &[1, 1]]);
    print_matrix_result(
        "mat.solve-matrix",
        invertible
            .clone()
            .solve_matrix(mat_from(ctx, &[&[1, 2], &[3, 4]])),
    );
    print_vector_result(
        "mat.solve-vector",
        invertible.clone().solve_vector(vec_from(ctx, &[5, 8])),
    );
    print_matrix_result(
        "mat.solve-singular",
        mat_from(ctx, &[&[1, 2], &[2, 4]]).solve_matrix(mat_from(ctx, &[&[1], &[1]])),
    );
    print_matrix_result(
        "mat.right-inverse",
        mat_from(ctx, &[&[1, 2, 0], &[0, 1, 1]]).right_inverse(),
    );
    print_mat(
        "mat.row-basis",
        mat_from(ctx, &[&[2, 4, 6], &[1, 2, 3], &[0, 3, 3]]).row_basis(),
    );
    print_mat(
        "mat.row-basis-extension",
        mat_from(ctx, &[&[1, 0, 0]]).row_basis_extension(mat_from(ctx, &[&[0, 1, 0], &[1, 1, 0]])),
    );
    print_matrix_result(
        "mat.unimodular",
        mat_from(ctx, &[&[1, 2, 3], &[0, 0, 0], &[0, 0, 0]]).unimodular_complete(1),
    );
}

fn exercise_space_surface(ctx: &Context) {
    print_space_value("space.params-alloc", Space::parameter_space(ctx, 2));
    print_space_value("space.unit", Space::unit(ctx));
    print_space_value("space.set-alloc", SetSpace::anonymous(ctx, 2, 3));
    print_space_value("space.map-alloc", MapSpace::anonymous(ctx, 2, 1, 2));
    print_space_value(
        "space.add-param",
        Space::unit(ctx)
            .add_param("p")
            .add_param("p")
            .add_param("q"),
    );
    print_space_value(
        "space.add-tuples",
        Space::parameter_space(ctx, 0)
            .add_named_tuple("D", 1)
            .add_unnamed_tuple(2),
    );
    print_space_value(
        "space.set-from-params",
        Space::parse(ctx, "[p, q] -> { : }")
            .unwrap()
            .set_from_params(),
    );

    let metadata = Space::parse(ctx, "[p] -> { D[i] -> R[j, k] }").unwrap();
    let p = Id::new(ctx, "p");
    let i = Id::new(ctx, "i");
    let d = Id::new(ctx, "D");
    let r = Id::new(ctx, "R");
    let ctx_probe = Id::new(metadata.ctx(), "space-ctx") == Id::new(ctx, "space-ctx");
    println!(
        "space.meta dims={},{},{} total={} ctx={} shape={},{},{} \
         dim={},{},{},{} find={},{} tuples={},{},{},{} names={},{},{},{}",
        metadata.dim(SpaceDim::Param),
        metadata.dim(SpaceDim::In),
        metadata.dim(SpaceDim::Out),
        metadata.total_dim(),
        bit(ctx_probe),
        bit(metadata.is_params()),
        bit(metadata.is_set()),
        bit(metadata.is_map()),
        bit(metadata.has_dim_id(SpaceDim::Param, 0)),
        bit(metadata.has_dim_name(SpaceDim::In, 0)),
        metadata.dim_id(SpaceDim::Out, 1).unwrap(),
        metadata.dim_name(SpaceDim::Out, 0).unwrap(),
        metadata
            .find_dim_by_id(SpaceDim::Param, &p)
            .map_or(-1, |pos| pos as isize),
        metadata
            .find_dim_by_name(SpaceDim::In, "i")
            .map_or(-1, |pos| pos as isize),
        bit(metadata.has_domain_tuple_id()),
        bit(metadata.has_range_tuple_id()),
        metadata.domain_tuple_id().unwrap(),
        metadata.range_tuple_id().unwrap(),
        bit(metadata.has_tuple_id(SpaceTuple::In)),
        bit(metadata.has_tuple_name(SpaceTuple::Out)),
        metadata.tuple_id(SpaceTuple::In).unwrap(),
        metadata.tuple_name(SpaceTuple::Out).unwrap(),
    );
    println!(
        "space.meta-identity {} {} {} {}",
        bit(metadata.find_dim_by_id(SpaceDim::In, &i) == Some(0)),
        bit(metadata.tuple_id(SpaceTuple::In).as_ref() == Some(&d)),
        bit(metadata.tuple_id(SpaceTuple::Out).as_ref() == Some(&r)),
        bit(metadata.dim_id(SpaceDim::In, 0).as_ref() == Some(&i)),
    );
    print_space_value(
        "space.set-metadata",
        Space::parse(ctx, "[p] -> { [i] -> [j] }")
            .unwrap()
            .set_dim_name(SpaceDim::Param, 0, "P")
            .set_dim_id(SpaceDim::In, 0, Id::new(ctx, "I"))
            .set_tuple_name(SpaceTuple::In, "D")
            .set_domain_tuple_id(Id::new(ctx, "D2"))
            .set_range_tuple_id(Id::new(ctx, "R"))
            .reset_tuple_id(SpaceTuple::In),
    );

    let user = IdUser::new(7_u8);
    let payload_space = Space::parameter_space(ctx, 1)
        .set_dim_id(SpaceDim::Param, 0, Id::with_user(ctx, "p", &user))
        .add_unnamed_tuple(1)
        .set_dim_id(SpaceDim::Set, 0, Id::with_user(ctx, "i", &user))
        .set_tuple_id(SpaceTuple::Set, Id::with_user(ctx, "S", &user));
    println!(
        "space.reset-user before={} after={} {}",
        bit(payload_space.to_string().contains("@0x")),
        bit(!payload_space
            .clone()
            .reset_user()
            .to_string()
            .contains("@0x")),
        payload_space.reset_user(),
    );

    print_space_value(
        "space.align",
        Space::parse(ctx, "[b, a] -> { D[i] -> R[j] }")
            .unwrap()
            .align_params(&Space::parse(ctx, "[a, c, b] -> { M[x] }").unwrap()),
    );
    print_space_value(
        "space.drop-all-params",
        Space::parse(ctx, "[p, q] -> { D[i] -> R[j] }")
            .unwrap()
            .project_out_all_params(),
    );
    print_space_value(
        "space.params",
        Space::parse(ctx, "[p, q] -> { D[i] -> R[j] }")
            .unwrap()
            .params(),
    );

    let relation = map_space(ctx, "[p] -> { D[i] -> R[j, k] }");
    print_space_value("space.domain", relation.clone().domain());
    print_space_value("space.range", relation.clone().range());
    print_space_value("space.reverse", relation.clone().reverse());
    print_space_value("space.wrap", relation.clone().wrap());
    print_space_value("space.unwrap", relation.clone().wrap().unwrap());
    print_space_value(
        "space.wrapped-reverse",
        relation.clone().wrap().wrapped_reverse(),
    );
    print_space_value("space.domain-map", relation.clone().domain_map());
    print_space_value("space.range-map", relation.clone().range_map());
    print_space_value(
        "space.from-domain",
        MapSpace::from_domain(set_space(ctx, "[p] -> { D[i] }")),
    );
    print_space_value(
        "space.from-range",
        MapSpace::from_range(set_space(ctx, "[p] -> { R[j] }")),
    );
    print_space_value(
        "space.map-from-set",
        MapSpace::from_set(set_space(ctx, "[p] -> { S[i] }")),
    );
    print_space_value(
        "space.map-from-domain-range",
        MapSpace::from_domain_and_range(
            set_space(ctx, "[p] -> { D[i] }"),
            set_space(ctx, "[p] -> { R[j, k] }"),
        ),
    );
    print_space_value(
        "space.join",
        map_space(ctx, "[p] -> { A[a] -> B[b] }")
            .join(map_space(ctx, "[p] -> { B[b] -> C[c, d] }")),
    );
    print_space_value(
        "space.set-product",
        set_space(ctx, "[p] -> { A[a] }").product(set_space(ctx, "[p] -> { B[b, c] }")),
    );
    print_space_value(
        "space.map-product",
        map_space(ctx, "[p] -> { A[a] -> B[b] }")
            .product(map_space(ctx, "[p] -> { C[c] -> D[d, e] }")),
    );
    print_space_value(
        "space.domain-product",
        map_space(ctx, "[p] -> { A[a] -> R[r] }")
            .domain_product(map_space(ctx, "[p] -> { B[b, c] -> R[r] }")),
    );
    print_space_value(
        "space.range-product",
        map_space(ctx, "[p] -> { D[d] -> A[a] }")
            .range_product(map_space(ctx, "[p] -> { D[d] -> B[b, c] }")),
    );

    let set_product = set_space(ctx, "{ A[a] }").product(set_space(ctx, "{ B[b, c] }"));
    print_space_value(
        "space.factor-domain.set",
        set_product.clone().factor_domain(),
    );
    print_space_value("space.factor-range.set", set_product.factor_range());

    let domain_product =
        map_space(ctx, "{ A[a] -> R[r] }").domain_product(map_space(ctx, "{ B[b, c] -> R[r] }"));
    print_space_value(
        "space.domain-factor-domain",
        domain_product.clone().domain_factor_domain(),
    );
    print_space_value(
        "space.domain-factor-range",
        domain_product.clone().domain_factor_range(),
    );
    print_space_value(
        "space.domain-wrapped-domain",
        domain_product.clone().domain_wrapped_domain(),
    );
    print_space_value(
        "space.domain-wrapped-range",
        domain_product.domain_wrapped_range(),
    );

    let range_product =
        map_space(ctx, "{ D[d] -> A[a] }").range_product(map_space(ctx, "{ D[d] -> B[b, c] }"));
    print_space_value(
        "space.range-factor-domain",
        range_product.clone().range_factor_domain(),
    );
    print_space_value(
        "space.range-factor-range",
        range_product.clone().range_factor_range(),
    );
    print_space_value(
        "space.range-wrapped-domain",
        range_product.clone().range_wrapped_domain(),
    );
    print_space_value(
        "space.range-wrapped-range",
        range_product.range_wrapped_range(),
    );

    let full_product =
        map_space(ctx, "{ A[a] -> B[b] }").product(map_space(ctx, "{ C[c] -> D[d] }"));
    print_space_value(
        "space.factor-domain.map",
        full_product.clone().factor_domain(),
    );
    print_space_value(
        "space.factor-range.map",
        full_product.clone().factor_range(),
    );
    print_space_value("space.zip", full_product.clone().zip());
    print_space_value(
        "space.domain-reverse",
        full_product.clone().domain_reverse(),
    );
    print_space_value("space.range-reverse", full_product.range_reverse());

    let curry_source = MapSpace::from_domain_and_range(
        set_space(ctx, "{ A[a] }").product(set_space(ctx, "{ B[b] }")),
        set_space(ctx, "{ C[c] }"),
    );
    print_space_value("space.curry", curry_source.clone().curry());
    let uncurry_source = MapSpace::from_domain_and_range(
        set_space(ctx, "{ A[a] }"),
        set_space(ctx, "{ B[b] }").product(set_space(ctx, "{ C[c] }")),
    );
    print_space_value("space.uncurry", uncurry_source.clone().uncurry());
    let range_curry_source = MapSpace::from_domain_and_range(
        set_space(ctx, "{ A[a] }"),
        set_space(ctx, "{ B[b] }")
            .product(set_space(ctx, "{ C[c] }"))
            .product(set_space(ctx, "{ D[d] }")),
    );
    print_space_value(
        "space.range-curry",
        range_curry_source.clone().range_curry(),
    );
    let curry_dynamic = Space::parse(ctx, "{ [A[a] -> B[b]] -> C[c] }").unwrap();
    let uncurry_dynamic = Space::parse(ctx, "{ A[a] -> [B[b] -> C[c]] }").unwrap();
    let range_curry_dynamic = Space::parse(ctx, "{ A[a] -> [[B[b] -> C[c]] -> D[d]] }").unwrap();
    let zip_dynamic = Space::parse(ctx, "{ [A[a] -> B[b]] -> [C[c] -> D[d]] }").unwrap();
    let wrapped_dynamic = Space::parse(ctx, "{ [D[d] -> R[r]] }").unwrap();
    let plain_dynamic = Space::parse(ctx, "{ D[d] -> R[r] }").unwrap();
    let params_dynamic = Space::parameter_space(ctx, 1);
    let set_dynamic = Space::parse(ctx, "{ S[s] }").unwrap();
    println!(
        "space.predicates can={},{},{},{} false={},{},{} product={},{} \
         wrapping={},{},{},{},{} shape={},{},{}",
        bit(curry_dynamic.can_curry()),
        bit(uncurry_dynamic.can_uncurry()),
        bit(range_curry_dynamic.can_range_curry()),
        bit(zip_dynamic.can_zip()),
        bit(plain_dynamic.can_curry()),
        bit(plain_dynamic.can_uncurry()),
        bit(plain_dynamic.can_zip()),
        bit(zip_dynamic.is_product()),
        bit(plain_dynamic.is_product()),
        bit(wrapped_dynamic.is_wrapping()),
        bit(plain_dynamic.is_wrapping()),
        bit(zip_dynamic.domain_is_wrapping()),
        bit(zip_dynamic.range_is_wrapping()),
        bit(plain_dynamic.range_is_wrapping()),
        bit(params_dynamic.is_params()),
        bit(set_dynamic.is_set()),
        bit(plain_dynamic.is_map()),
    );
    print_space_value(
        "space.flatten-domain",
        map_space(ctx, "{ [A[a] -> B[b, c]] -> R[r] }").flatten_domain(),
    );
    print_space_value(
        "space.flatten-range",
        map_space(ctx, "{ D[d] -> [A[a] -> B[b, c]] }").flatten_range(),
    );

    let domain = Space::parse(ctx, "[p] -> { D[i] }").unwrap();
    let range = Space::parse(ctx, "[p] -> { R[j, k] }").unwrap();
    let relation_dynamic = Space::parse(ctx, "[p] -> { D[i] -> R[j, k] }").unwrap();
    let same = Space::parse(ctx, "[p] -> { D[i] -> R[j, k] }").unwrap();
    let other_params = Space::parse(ctx, "[q] -> { D[i] -> R[j, k] }").unwrap();
    let other_tuple = Space::parse(ctx, "[p] -> { X[i] -> R[j, k] }").unwrap();
    println!(
        "space.compare eq={},{},{} params={},{},{} tuples={},{},{} tuple={} domain={} range={}",
        bit(relation_dynamic == same),
        bit(relation_dynamic == other_params),
        bit(relation_dynamic == other_tuple),
        bit(relation_dynamic.has_equal_params(&same)),
        bit(relation_dynamic.has_equal_params(&other_params)),
        bit(relation_dynamic.has_equal_params(&other_tuple)),
        bit(relation_dynamic.has_equal_tuples(&same)),
        bit(relation_dynamic.has_equal_tuples(&other_params)),
        bit(relation_dynamic.has_equal_tuples(&other_tuple)),
        bit(relation_dynamic.tuple_is_equal(SpaceTuple::In, &domain, SpaceTuple::Set,)),
        bit(domain.is_domain_of(&relation_dynamic)),
        bit(range.is_range_of(&relation_dynamic)),
    );
}

fn exercise_local_space_surface(ctx: &Context) {
    let metadata = LocalSpace::from(Space::parse(ctx, "[p] -> { D[i] -> R[j, k] }").unwrap());
    let p = Id::new(ctx, "p");
    let i = Id::new(ctx, "i");
    println!(
        "local.meta dims={},{},{},{} ctx={} shape={},{} dim={},{},{},{} find={},{} space={}",
        metadata.dim(LocalSpaceDim::Param),
        metadata.dim(LocalSpaceDim::In),
        metadata.dim(LocalSpaceDim::Out),
        metadata.dim(LocalSpaceDim::Div),
        bit(Id::new(metadata.ctx(), "local-ctx") == Id::new(ctx, "local-ctx")),
        bit(metadata.is_params()),
        bit(metadata.is_set()),
        bit(metadata.has_dim_id(LocalSpaceDim::Param, 0)),
        bit(metadata.has_dim_name(LocalSpaceDim::In, 0)),
        metadata.dim_id(LocalSpaceDim::Out, 1).unwrap(),
        metadata.dim_name(LocalSpaceDim::Out, 0).unwrap(),
        metadata
            .find_dim_by_name(LocalSpaceDim::Param, "p")
            .map_or(-1, |pos| pos as isize),
        metadata
            .find_dim_by_name(LocalSpaceDim::In, "missing")
            .map_or(-1, |pos| pos as isize),
        metadata.space(),
    );
    println!(
        "local.meta-identity {} {}",
        bit(metadata.dim_id(LocalSpaceDim::Param, 0).as_ref() == Some(&p)),
        bit(metadata.dim_id(LocalSpaceDim::In, 0).as_ref() == Some(&i)),
    );
    print_local_value(
        "local.set-metadata",
        LocalSpace::from(Space::parse(ctx, "{ [i, j] }").unwrap())
            .set_dim_name(LocalSpaceDim::Set, 0, "I")
            .set_dim_id(LocalSpaceDim::Set, 1, Id::new(ctx, "J"))
            .set_tuple_id(SpaceTuple::Set, "S"),
    );
    println!(
        "local.shape params={},{} set={},{}",
        bit(LocalSpace::from(Space::parameter_space(ctx, 1)).is_params()),
        bit(metadata.is_params()),
        bit(LocalSpace::from(Space::parse(ctx, "{ S[i] }").unwrap()).is_set()),
        bit(metadata.is_set()),
    );

    print_local_value(
        "local.domain",
        LocalSpace::from(Space::parse(ctx, "[p] -> { D[i] -> R[j, k] }").unwrap()).domain(),
    );
    print_local_value(
        "local.range",
        LocalSpace::from(Space::parse(ctx, "[p] -> { D[i] -> R[j, k] }").unwrap()).range(),
    );
    print_local_value(
        "local.from-domain",
        LocalSpace::from(Space::parse(ctx, "[p] -> { D[i] }").unwrap()).from_domain(),
    );
    print_local_value(
        "local.set-from-params",
        LocalSpace::from(Space::parse(ctx, "[p] -> { : }").unwrap()).set_from_params(),
    );
    print_local_value(
        "local.wrap",
        LocalSpace::from(Space::parse(ctx, "[p] -> { D[i] -> R[j, k] }").unwrap()).wrap(),
    );
    print_local_value(
        "local.flatten-domain",
        LocalSpace::from(Space::parse(ctx, "{ [A[a] -> B[b, c]] -> R[r] }").unwrap())
            .add_dims(LocalSpaceDim::Div, 1)
            .flatten_domain(),
    );
    print_local_value(
        "local.flatten-range",
        LocalSpace::from(Space::parse(ctx, "{ D[d] -> [A[a] -> B[b, c]] }").unwrap())
            .add_dims(LocalSpaceDim::Div, 1)
            .flatten_range(),
    );

    let plain = LocalSpace::from(Space::parse(ctx, "{ S[i] }").unwrap());
    let unknown_one = plain.clone().add_dims(LocalSpaceDim::Div, 1);
    let unknown_two = plain.clone().add_dims(LocalSpaceDim::Div, 2);
    print_local_value(
        "local.intersect.empty-empty",
        plain.clone().intersect(plain.clone()),
    );
    print_local_value(
        "local.intersect.empty-unknown",
        plain.clone().intersect(unknown_one.clone()),
    );
    print_local_value(
        "local.intersect.unknown-same",
        unknown_one.clone().intersect(unknown_one.clone()),
    );
    print_local_value(
        "local.intersect.unknown-more",
        unknown_one.clone().intersect(unknown_two),
    );
    println!(
        "local.equal {} {} {}",
        bit(plain.is_equal(&plain.clone())),
        bit(unknown_one.is_equal(&unknown_one.clone())),
        bit(plain.is_equal(&LocalSpace::from(Space::parse(ctx, "{ T[i] }").unwrap()))),
    );

    let explicit_first =
        local_space_from_divisions(Space::parse(ctx, "{ A[i] }").unwrap(), 1, 4, &[2, 0, 1, 0]);
    let explicit_same =
        local_space_from_divisions(Space::parse(ctx, "{ A[i] }").unwrap(), 1, 4, &[2, 0, 1, 0]);
    let explicit_second =
        local_space_from_divisions(Space::parse(ctx, "{ A[i] }").unwrap(), 1, 4, &[2, 1, 1, 0]);
    let recursive = local_space_from_divisions(
        Space::parse(ctx, "{ A[i] }").unwrap(),
        2,
        5,
        &[2, 0, 1, 0, 0, 6, 2, 1, 0, 0],
    );
    println!(
        "local.equal-explicit {} {}",
        bit(explicit_first.is_equal(&explicit_same)),
        bit(explicit_first.is_equal(&explicit_second)),
    );
    print_aff_value("local.div", local_space_div(&explicit_second, 0));
    print_local_value(
        "local.intersect.explicit-same",
        explicit_first.clone().intersect(explicit_same),
    );
    print_local_value(
        "local.intersect.explicit-distinct",
        explicit_first.clone().intersect(explicit_second),
    );
    print_local_value(
        "local.intersect.explicit-recursive",
        explicit_first.intersect(recursive),
    );
}

fn exercise_multi_id_surface(ctx: &Context) {
    let from_list = MultiId::from_iter(
        set_space(ctx, "[p] -> { S[a, b] }"),
        [Id::new(ctx, "x"), Id::new(ctx, "y")],
    );
    print_space_value("multi-id.from-list", from_list.clone());
    println!(
        "multi-id.meta size={} empty={} ctx={} at={},{} list={} domain={} space={}",
        from_list.len(),
        bit(from_list.is_empty()),
        bit(Id::new(from_list.ctx(), "multi-id-ctx") == Id::new(ctx, "multi-id-ctx")),
        from_list.at(0),
        from_list.at(1),
        from_list
            .iter()
            .map(|id| id.to_string())
            .collect::<Vec<_>>()
            .join(","),
        from_list.domain_space(),
        from_list.space(),
    );
    print_space_value(
        "multi-id.set-at",
        from_list.clone().set_at(1, Id::new(ctx, "z")),
    );
    print_space_value(
        "multi-id.align",
        multi_id(ctx, "[b, a] -> { S[x, y] }")
            .align_params(Space::parse(ctx, "[a, c, b] -> { M[m] }").unwrap()),
    );

    let user = IdUser::new(9_u8);
    let payload_space = Space::parameter_space(ctx, 1)
        .set_dim_id(SpaceDim::Param, 0, Id::with_user(ctx, "p", &user))
        .add_unnamed_tuple(1)
        .set_dim_id(SpaceDim::Set, 0, Id::with_user(ctx, "a", &user))
        .set_tuple_id(SpaceTuple::Set, Id::with_user(ctx, "S", &user))
        .try_into_set()
        .unwrap();
    let payload_multi = MultiId::from_iter(payload_space, [Id::new(ctx, "x")]);
    println!(
        "multi-id.reset-user before={} after={} {}",
        bit(payload_multi.to_string().contains("@0x")),
        bit(!payload_multi
            .clone()
            .reset_user()
            .to_string()
            .contains("@0x")),
        payload_multi.reset_user(),
    );

    let left = multi_id(ctx, "[p] -> { A[x] }");
    let right = multi_id(ctx, "[p] -> { B[y, z] }");
    let product = left.clone().range_product(right.clone());
    let map_product = left
        .clone()
        .from_range()
        .range_product(right.clone().from_range());
    print_space_value("multi-id.range-product", product.clone());
    print_space_value(
        "multi-id.flat-range-product",
        left.clone().flat_range_product(right.clone()),
    );
    print_space_value("multi-id.factor-range", product.clone().factor_range());
    print_space_value(
        "multi-id.range-factor-domain",
        map_product.clone().range_factor_domain(),
    );
    print_space_value(
        "multi-id.range-factor-range",
        map_product.clone().range_factor_range(),
    );
    print_space_value(
        "multi-id.flatten-range",
        map_product.clone().flatten_range(),
    );
    println!(
        "multi-id.range-wrapping {} {} {}",
        bit(product.range_is_wrapping()),
        bit(left.range_is_wrapping()),
        bit(map_product.range_is_wrapping()),
    );
    print_space_value(
        "multi-id.from-range",
        multi_id(ctx, "[p] -> { A[x] }").from_range(),
    );
    print_space_value(
        "multi-id.range-splice",
        multi_id(ctx, "[p] -> { A[x, w] }").range_splice(1, multi_id(ctx, "[p] -> { B[y, z] }")),
    );
    print_space_value(
        "multi-id.empty",
        MultiId::from_iter(set_space(ctx, "{ Z[] }"), []),
    );
}

fn exercise_multi_val_surface(ctx: &Context) {
    let from_list = MultiVal::from_iter(
        set_space(ctx, "[p] -> { S[a, b] }"),
        [Val::from_i64(ctx, -7), Val::from_i64(ctx, 5)],
    );
    print_multi_val_value("multi-val.from-list", from_list.clone());
    println!(
        "multi-val.meta size={} empty={} ctx={} at={},{} list={} dims={},{},{} \
         domain={} space={} range-id={} tuple={}:{} dim-id={} find={},{} has={},{},{}",
        from_list.len(),
        bit(from_list.is_empty()),
        bit(Id::new(from_list.ctx(), "multi-val-ctx") == Id::new(ctx, "multi-val-ctx")),
        from_list.at(0),
        from_list.at(1),
        from_list
            .iter()
            .map(|value| value.to_string())
            .collect::<Vec<_>>()
            .join(","),
        from_list.dim(SpaceDim::Param),
        from_list.dim(SpaceDim::Set),
        from_list.total_dim(),
        from_list.domain_space(),
        from_list.space(),
        from_list.range_tuple_id().unwrap(),
        from_list.tuple_id(SpaceTuple::Set).unwrap(),
        from_list.tuple_name(SpaceTuple::Set).unwrap(),
        from_list.dim_id(SpaceDim::Set, 1).unwrap(),
        from_list
            .find_dim_by_id(SpaceDim::Param, &Id::new(ctx, "p"))
            .map_or(-1, |pos| pos as isize),
        from_list
            .find_dim_by_name(SpaceDim::Set, "missing")
            .map_or(-1, |pos| pos as isize),
        bit(from_list.has_range_tuple_id()),
        bit(from_list.has_tuple_id(SpaceTuple::Set)),
        bit(from_list.dim_id(SpaceDim::Set, 0).is_some()),
    );
    print_multi_val_value(
        "multi-val.set-at",
        from_list.clone().set_at(1, Val::from_i64(ctx, 9)),
    );
    print_multi_val_value(
        "multi-val.align",
        multi_val(ctx, "[b, a] -> { S[1, 2] }")
            .align_params(Space::parse(ctx, "[a, c, b] -> { M[m] }").unwrap()),
    );
    print_multi_val_value(
        "multi-val.set-dim-id",
        multi_val(ctx, "[p] -> { S[1, 2] }").set_dim_id(SpaceDim::Set, 0, Id::new(ctx, "I")),
    );
    print_multi_val_value(
        "multi-val.set-dim-name",
        multi_val(ctx, "[p] -> { S[1, 2] }").set_dim_name(SpaceDim::Set, 1, "J"),
    );
    print_multi_val_value(
        "multi-val.set-range-tuple-id",
        multi_val(ctx, "{ [1, 2] }").set_range_tuple_id("R"),
    );
    print_multi_val_value(
        "multi-val.set-tuple-id",
        multi_val(ctx, "{ [1, 2] }").set_tuple_id(SpaceTuple::Set, "S"),
    );
    print_multi_val_value(
        "multi-val.set-tuple-name",
        multi_val(ctx, "{ [1, 2] }").set_tuple_name(SpaceTuple::Set, "T"),
    );
    print_multi_val_value(
        "multi-val.reset-range-tuple-id",
        multi_val(ctx, "{ R[1, 2] }").reset_range_tuple_id(),
    );
    print_multi_val_value(
        "multi-val.reset-tuple-id",
        multi_val(ctx, "{ R[1, 2] }").reset_tuple_id(SpaceTuple::Set),
    );

    let user = IdUser::new(11_u8);
    let payload_space = Space::parameter_space(ctx, 1)
        .set_dim_id(SpaceDim::Param, 0, Id::with_user(ctx, "p", &user))
        .add_unnamed_tuple(1)
        .set_dim_id(SpaceDim::Set, 0, Id::with_user(ctx, "a", &user))
        .set_tuple_id(SpaceTuple::Set, Id::with_user(ctx, "S", &user))
        .try_into_set()
        .unwrap();
    let payload_multi = MultiVal::from_iter(payload_space, [Val::one(ctx)]);
    println!(
        "multi-val.reset-user before={} after={} {}",
        bit(payload_multi.to_string().contains("@0x")),
        bit(!payload_multi
            .clone()
            .reset_user()
            .to_string()
            .contains("@0x")),
        payload_multi.reset_user(),
    );

    println!(
        "multi-val.predicates nan={},{},{} zero={},{},{}",
        bit(multi_val(ctx, "{ [NaN, 0] }").involves_nan()),
        bit(multi_val(ctx, "{ [0, 1] }").involves_nan()),
        bit(MultiVal::zero(set_space(ctx, "{ Z[] }")).involves_nan()),
        bit(multi_val(ctx, "{ [0, 0] }").is_zero()),
        bit(multi_val(ctx, "{ [0, 1] }").is_zero()),
        bit(MultiVal::zero(set_space(ctx, "{ Z[] }")).is_zero()),
    );
    print_multi_val_value(
        "multi-val.zero",
        MultiVal::zero(set_space(ctx, "[p] -> { Z[a, b] }")),
    );
    print_multi_val_value(
        "multi-val.empty",
        MultiVal::from_iter(set_space(ctx, "{ Z[] }"), []),
    );

    let left = multi_val(ctx, "[p] -> { A[-7, 5, 12, -11] }");
    let right = multi_val(ctx, "[p] -> { A[3, -2, 5, 4] }");
    print_multi_val_value("multi-val.add", left.clone().add(right.clone()));
    print_multi_val_value("multi-val.sub", left.clone().sub(right.clone()));
    print_multi_val_value("multi-val.min", left.clone().min(right.clone()));
    print_multi_val_value("multi-val.max", left.clone().max(right.clone()));
    print_multi_val_value(
        "multi-val.mod-multi",
        left.clone().mod_floor_multi(right.clone()),
    );
    print_multi_val_value(
        "multi-val.scale-multi",
        left.clone().scale_multi(right.clone()),
    );
    print_multi_val_value(
        "multi-val.scale-down-multi",
        left.clone().scale_down_multi(right),
    );
    print_multi_val_value("multi-val.add-val", left.clone().add_constant(2));
    print_multi_val_value("multi-val.mod-val", left.clone().mod_floor(4));
    print_multi_val_value(
        "multi-val.scale-val",
        left.clone().scale(Val::parse(ctx, "-3/2").unwrap()),
    );
    print_multi_val_value(
        "multi-val.scale-down-val",
        left.clone().scale_down(Val::parse(ctx, "-3/2").unwrap()),
    );
    print_multi_val_value("multi-val.neg", left.neg());

    let product_left = multi_val(ctx, "[p] -> { A[1] }");
    let product_right = multi_val(ctx, "[p] -> { B[2, 3] }");
    let range_product = product_left.clone().range_product(product_right.clone());
    let map_range_product = product_left
        .clone()
        .from_range()
        .range_product(product_right.clone().from_range());
    print_space_value(
        "multi-val.product",
        product_left.clone().product(product_right.clone()),
    );
    print_space_value("multi-val.range-product", range_product.clone());
    print_multi_val_value(
        "multi-val.flat-range-product",
        product_left
            .clone()
            .flat_range_product(product_right.clone()),
    );
    print_multi_val_value(
        "multi-val.factor-range",
        range_product.clone().factor_range(),
    );
    print_multi_val_value(
        "multi-val.range-factor-domain",
        map_range_product.clone().range_factor_domain(),
    );
    print_multi_val_value(
        "multi-val.range-factor-range",
        map_range_product.clone().range_factor_range(),
    );
    print_multi_val_value(
        "multi-val.flatten-range",
        map_range_product.clone().flatten_range(),
    );
    println!(
        "multi-val.range-wrapping {} {} {}",
        bit(range_product.range_is_wrapping()),
        bit(product_left.range_is_wrapping()),
        bit(map_range_product.range_is_wrapping()),
    );
    print_multi_val_value("multi-val.from-range", product_left.clone().from_range());
    print_multi_val_value(
        "multi-val.project-domain",
        product_left
            .clone()
            .from_range()
            .add_domain_dims(2)
            .project_domain_on_params(),
    );
    print_multi_val_value(
        "multi-val.range-splice",
        multi_val(ctx, "[p] -> { A[1, 4] }").range_splice(1, multi_val(ctx, "[p] -> { B[2, 3] }")),
    );
    print_multi_val_value(
        "multi-val.splice",
        multi_val(ctx, "[p] -> { A[1, 4] }")
            .from_range()
            .add_domain_dims(2)
            .splice(
                1,
                1,
                multi_val(ctx, "[p] -> { B[2, 3] }")
                    .from_range()
                    .add_domain_dims(1),
            ),
    );
}

fn print_aff_result(label: &str, result: std::thread::Result<Aff>) {
    match result {
        Ok(value) => print_aff_value(label, value),
        Err(_) => println!("{label} error"),
    }
}

fn exercise_aff_surface(ctx: &Context) {
    let base_text = "[p] -> { S[i, j] -> [((3i - 2j + p + 5)/6)] }";
    let base = aff(ctx, base_text);
    print_aff_value("aff.parse-to-str", base.clone());
    println!("aff.ctx {}", bit(same_context(base.ctx(), ctx)));
    println!(
        "aff.dim {} {} {} {}",
        base.dim(AffCoeffDim::Param),
        base.dim(AffCoeffDim::In),
        base.dim(AffCoeffDim::Div),
        base.total_dim(),
    );
    println!(
        "aff.values {} {} {} {} {}",
        base.constant(),
        base.coefficient(AffCoeffDim::Param, 0),
        base.coefficient(AffCoeffDim::In, 0),
        base.denominator(),
        ordering(base.coefficient_sign(AffCoeffDim::In, 1)),
    );
    println!(
        "aff.names {} {} {}",
        base.dim_name(AffCoeffDim::Param, 0).unwrap_or("-"),
        base.dim_name(AffCoeffDim::In, 1).unwrap_or("-"),
        base.find_dim_by_name(AffCoeffDim::In, "j")
            .unwrap_or(usize::MAX),
    );
    print_space_value("aff.domain-space", base.domain_space());
    print_space_value("aff.space", base.space());
    print_local_value("aff.domain-local", base.domain_local_space());
    print_local_value("aff.function-local", base.function_local_space());

    let dependent = aff(ctx, "[p] -> { S[i, j] -> [(3 * floor((i + p)/2) + j)] }");
    print_aff_value("aff.local-div", dependent.local_div(0));
    println!(
        "aff.involves {}{}{}{}{}{}",
        bit(dependent.involves_dims(AffCoeffDim::Param, 0..1)),
        bit(dependent.involves_dims(AffCoeffDim::In, 0..1)),
        bit(dependent.involves_dims(AffCoeffDim::In, 1..2)),
        bit(dependent.involves_dims(AffCoeffDim::In, 0..0)),
        bit(dependent.involves_dims(AffCoeffDim::Div, 0..1)),
        bit(dependent.involves_locals()),
    );
    let nan = Aff::nan_on_domain(set_space(ctx, "[p] -> { S[i, j] }"));
    println!(
        "aff.predicates {}{}{}{}{}{}{}{}",
        bit(base.is_constant()),
        bit(base.is_nan()),
        bit(base.plain_is_zero()),
        bit(Aff::val_on_domain(set_space(ctx, "{ S[i] }"), 4).is_constant()),
        bit(nan.is_constant()),
        bit(nan.is_nan()),
        bit(nan.plain_is_equal(&nan)),
        bit(base.plain_is_equal(&base.clone())),
    );

    print_aff_value(
        "aff.zero-domain",
        Aff::zero_on_domain(set_space(ctx, "[p] -> { S[i, j] }")),
    );
    print_aff_value(
        "aff.zero-local",
        Aff::zero_on_local_space(dependent.domain_local_space()),
    );
    print_aff_value(
        "aff.val-domain",
        Aff::val_on_domain(
            set_space(ctx, "[p] -> { S[i, j] }"),
            Val::parse(ctx, "-7/3").unwrap(),
        ),
    );
    print_aff_value(
        "aff.val-local",
        Aff::val_on_local_space(
            dependent.domain_local_space(),
            Val::parse(ctx, "-7/3").unwrap(),
        ),
    );
    print_aff_value(
        "aff.nan-local",
        Aff::nan_on_local_space(dependent.domain_local_space()),
    );
    print_aff_value(
        "aff.var",
        Aff::var_on_local_space(
            LocalSpace::from(Space::parse(ctx, "[p] -> { S[i, j] }").unwrap()),
            AffCoeffDim::In,
            1,
        ),
    );
    print_aff_value(
        "aff.param",
        Aff::param_on_domain(set_space(ctx, "[p] -> { S[i, j] }"), Id::new(ctx, "p")),
    );

    print_aff_value(
        "aff.set-coefficient",
        base.clone()
            .set_coefficient(AffCoeffDim::In, 0, Val::parse(ctx, "5/4").unwrap()),
    );
    print_aff_value(
        "aff.add-coefficient",
        base.clone()
            .add_coefficient(AffCoeffDim::In, 1, Val::parse(ctx, "-7/10").unwrap()),
    );
    print_aff_value(
        "aff.add-coefficient-zero-oob",
        base.clone().add_coefficient(AffCoeffDim::In, 99, 0),
    );
    print_aff_value(
        "aff.set-constant",
        base.clone().set_constant(Val::parse(ctx, "5/4").unwrap()),
    );
    print_aff_value(
        "aff.add-constant",
        base.clone().add_constant(Val::parse(ctx, "-7/10").unwrap()),
    );
    print_aff_value(
        "aff.add-constant-nan",
        base.clone().add_constant(Val::nan(ctx)),
    );
    print_aff_value(
        "aff.nan-mutation",
        nan.clone()
            .set_constant(7)
            .set_coefficient(AffCoeffDim::In, 0, 9)
            .add_constant(3)
            .add_coefficient(AffCoeffDim::In, 1, 2),
    );

    print_aff_value(
        "aff.set-metadata",
        base.clone()
            .set_dim_name(AffCoeffDim::Param, 0, "q")
            .set_dim_id(AffCoeffDim::In, 0, Id::new(ctx, "x"))
            .set_domain_tuple_id(Id::new(ctx, "T")),
    );

    let left = aff(ctx, "[p] -> { S[i] -> [((i + p)/2)] }");
    let right = aff(ctx, "[p] -> { S[i] -> [(floor((i + 1)/3))] }");
    print_aff_value("aff.add", left.clone().add(right.clone()));
    print_aff_value("aff.sub", left.clone().sub(right.clone()));
    print_aff_value("aff.neg", left.clone().neg());
    print_aff_value("aff.floor", left.clone().floor());
    print_aff_value("aff.ceil", left.clone().ceil());
    print_aff_value(
        "aff.floor-constant",
        aff(ctx, "{ S[i] -> [(-7/3)] }").floor(),
    );
    print_aff_value("aff.ceil-constant", aff(ctx, "{ S[i] -> [(-7/3)] }").ceil());
    print_aff_value("aff.mod", aff(ctx, "{ S[i] -> [(3i - 7)] }").mod_floor(5));
    print_aff_value(
        "aff.scale",
        left.clone().scale(Val::parse(ctx, "-14/9").unwrap()),
    );
    print_aff_value("aff.scale-zero", dependent.clone().scale(Val::zero(ctx)));
    print_aff_value(
        "aff.scale-down",
        left.clone().scale_down(Val::parse(ctx, "14/9").unwrap()),
    );
    print_aff_result(
        "aff.scale-nan",
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            left.clone().scale(Val::nan(ctx))
        })),
    );
    let constant = aff(ctx, "[p] -> { S[i] -> [(-7/3)] }");
    print_aff_value("aff.mul-right", left.clone().mul(constant.clone()));
    print_aff_value("aff.mul-left", constant.clone().mul(left.clone()));
    print_aff_value("aff.div-positive", left.clone().div(constant.clone().neg()));
    print_aff_value("aff.div-negative", left.clone().div(constant.clone()));
    print_aff_value(
        "aff.div-zero",
        left.clone().div(Aff::zero_on_domain(left.domain_space())),
    );
    print_aff_value("aff.mul-nan", left.clone().mul(nan.clone()));

    print_aff_value("aff.add-params", base.clone().add_params(2));
    print_aff_value("aff.add-domain", base.clone().add_domain_dims(2));
    print_aff_value("aff.add-div", base.clone().add_local_divs(2));
    print_aff_value("aff.insert-params", base.clone().insert_params(0, 2));
    print_aff_value("aff.insert-domain", base.clone().insert_domain_dims(1, 2));
    print_aff_value("aff.insert-div", dependent.clone().insert_local_divs(0, 2));
    print_aff_value("aff.drop-params", base.clone().drop_params(0..1));
    print_aff_value("aff.drop-domain", base.clone().drop_domain_dims(0..1));
    print_aff_value("aff.drop-div", dependent.clone().drop_local_divs(0..1));
    print_aff_value(
        "aff.move-param-domain",
        base.clone().move_params_to_domain(1, 0..1),
    );
    print_aff_value(
        "aff.move-domain-param",
        base.clone().move_domain_to_params(1, 0..1),
    );
    print_aff_value(
        "aff.align",
        base.clone()
            .align_params(Space::parse(ctx, "[q, p] -> { M[] }").unwrap()),
    );
    print_aff_value(
        "aff.domain-reverse",
        aff_domain_reverse(aff(
            ctx,
            "[p] -> { [A[i] -> B[j, k]] -> [(p + 2i + 3j + 5k)] }",
        )),
    );

    let point = Point::zero(base.domain_space())
        .set_coordinate(SetDim::Param, 0, 2)
        .set_coordinate(SetDim::Set, 0, 5)
        .set_coordinate(SetDim::Set, 1, -1);
    println!("aff.eval {}", base.eval(point));
}

fn print_constraint_value(label: &str, value: Constraint) {
    println!("{label} {value}");
}

fn exercise_constraint_surface(ctx: &Context) {
    let local = LocalSpace::from(Space::parse(ctx, "[p] -> { S[i, j] }").unwrap());
    let equality = Constraint::equality(local.clone())
        .set_constant(5)
        .set_coefficient(ConstraintDim::Param, 0, 1)
        .set_coefficient(ConstraintDim::In, 0, 3)
        .set_coefficient(ConstraintDim::In, 1, -2);
    let inequality = Constraint::inequality(local.clone())
        .set_constant(5)
        .set_coefficient(ConstraintDim::Param, 0, 1)
        .set_coefficient(ConstraintDim::In, 0, 3)
        .set_coefficient(ConstraintDim::In, 1, -2);
    print_constraint_value("constraint.alloc-equality", equality.clone());
    print_constraint_value("constraint.alloc-inequality", inequality.clone());
    println!("constraint.ctx {}", bit(same_context(equality.ctx(), ctx)));
    println!(
        "constraint.dim {} {} {} {}",
        equality.dim(ConstraintDim::Param),
        equality.dim(ConstraintDim::In),
        equality.dim(ConstraintDim::Div),
        equality.total_dim(),
    );
    println!(
        "constraint.values {} {} {} {}",
        equality.constant(),
        equality.coefficient(ConstraintDim::Param, 0),
        equality.coefficient(ConstraintDim::In, 1),
        equality.dim_name(ConstraintDim::In, 0).unwrap_or("-"),
    );
    print_space_value("constraint.space", equality.space());
    print_local_value("constraint.local", equality.local_space());
    println!(
        "constraint.involves {}{}{}{}",
        bit(equality.involves_dims(ConstraintDim::Param, 0..1)),
        bit(equality.involves_dims(ConstraintDim::In, 0..1)),
        bit(equality.involves_dims(ConstraintDim::In, 1..2)),
        bit(equality.involves_dims(ConstraintDim::In, 0..0)),
    );
    println!(
        "constraint.kind-bounds {}{}{}{}",
        bit(equality.is_equality()),
        bit(inequality.is_equality()),
        bit(inequality.is_lower_bound(ConstraintDim::In, 0)),
        bit(inequality.is_upper_bound(ConstraintDim::In, 1)),
    );
    print_constraint_value(
        "constraint.set",
        inequality
            .clone()
            .set_constant(-7)
            .set_coefficient(ConstraintDim::In, 0, 11),
    );
    print_constraint_value("constraint.negate", inequality.clone().negate());
    print_aff_value("constraint.aff", equality.aff());
    print_aff_value(
        "constraint.bound-lower",
        inequality.bound(ConstraintDim::In, 0),
    );
    print_aff_value(
        "constraint.bound-upper",
        inequality.bound(ConstraintDim::In, 1),
    );

    let division_local = aff(ctx, "{ S[i] -> [(floor((i + 1)/2))] }").domain_local_space();
    let lower = Constraint::inequality(division_local.clone())
        .set_constant(1)
        .set_coefficient(ConstraintDim::In, 0, 1)
        .set_coefficient(ConstraintDim::Div, 0, -2);
    let upper = Constraint::inequality(division_local.clone())
        .set_constant(0)
        .set_coefficient(ConstraintDim::In, 0, -1)
        .set_coefficient(ConstraintDim::Div, 0, 2);
    print_aff_value("constraint.div", lower.div(0));
    println!(
        "constraint.div-predicates {}{}{}{}",
        bit(lower.is_div_constraint()),
        bit(upper.is_div_constraint()),
        bit(Constraint::equality(division_local.clone()).is_div_constraint()),
        bit(lower.involves_dims(ConstraintDim::In, 0..1)),
    );

    let from_aff = aff(ctx, "{ S[i] -> [((3i + 6)/4)] }");
    let from_equality = equality_from_aff(from_aff.clone());
    let from_inequality = inequality_from_aff(from_aff);
    print_constraint_value("constraint.from-equality", from_equality.clone());
    print_constraint_value("constraint.from-inequality", from_inequality.clone());
    println!(
        "constraint.compare {} {} {} {} {} {}",
        ordering(from_equality.plain_cmp(&from_inequality)),
        ordering(from_equality.cmp_last_non_zero(&from_inequality)),
        bit(from_equality.is_equal(&from_inequality)),
        ordering(from_equality.plain_cmp(&from_equality.clone().set_constant(99))),
        ordering(
            from_equality.cmp_last_non_zero(&from_equality.clone().set_coefficient(
                ConstraintDim::In,
                0,
                -9
            ),),
        ),
        bit(from_equality.is_equal(&from_equality.clone())),
    );

    let map_local = LocalSpace::from(Space::parse(ctx, "[p] -> { D[i] -> R[j] }").unwrap());
    let map_constraint = Constraint::inequality(map_local)
        .set_constant(1)
        .set_coefficient(ConstraintDim::In, 0, 2)
        .set_coefficient(ConstraintDim::Out, 0, -3);
    println!(
        "constraint.map-dims {} {} {} {}",
        map_constraint.dim(ConstraintDim::In),
        map_constraint.dim(ConstraintDim::Out),
        map_constraint.coefficient(ConstraintDim::Out, 0),
        bit(map_constraint.involves_dims(ConstraintDim::Out, 0..1)),
    );
}

fn print_point_value(label: &str, value: Point) {
    println!("{label} {value}");
}

fn exercise_point_surface(ctx: &Context) {
    let zero = Point::zero(set_space(ctx, "[p] -> { S[i, j] }"));
    print_point_value("point.zero", zero.clone());
    println!("point.ctx {}", bit(same_context(zero.ctx(), ctx)));
    print_space_value("point.space", zero.space().clone());
    println!(
        "point.zero-coordinates {} {} {}",
        zero.coordinate(SetDim::Param, 0),
        zero.coordinate(SetDim::Set, 0),
        zero.coordinate(SetDim::Set, 1),
    );
    let point = zero
        .set_coordinate(SetDim::Param, 0, Val::parse(ctx, "2/3").unwrap())
        .set_coordinate(SetDim::Set, 0, Val::parse(ctx, "-5/7").unwrap())
        .set_coordinate(SetDim::Set, 1, Val::parse(ctx, "11/4").unwrap());
    print_point_value("point.set", point.clone());
    println!(
        "point.coordinates {} {} {}",
        point.coordinate(SetDim::Param, 0),
        point.coordinate(SetDim::Set, 0),
        point.coordinate(SetDim::Set, 1),
    );
    print_multi_val_value("point.multi-val", point.coordinates());
}

fn multi_aff(ctx: &Context) -> MultiAff {
    let domain = set_space(ctx, "[p] -> { D[i, j] }");
    let range = set_space(ctx, "[p] -> { R[x, y] }");
    MultiAff::from_components(
        MapSpace::from_domain_and_range(domain, range),
        [
            aff(ctx, "[p] -> { D[i, j] -> [(i + p)] }"),
            aff(ctx, "[p] -> { D[i, j] -> [(floor((j + 1)/2))] }"),
        ],
    )
}

fn multi_aff_other(ctx: &Context) -> MultiAff {
    let domain = set_space(ctx, "[p] -> { D[i, j] }");
    let range = set_space(ctx, "[p] -> { R[x, y] }");
    MultiAff::from_components(
        MapSpace::from_domain_and_range(domain, range),
        [
            aff(ctx, "[p] -> { D[i, j] -> [(2i)] }"),
            aff(ctx, "[p] -> { D[i, j] -> [(j/3)] }"),
        ],
    )
}

fn print_multi_aff_value<D: TupleSpec, R: TupleSpec>(label: &str, value: MultiAff<D, R>) {
    let components = value
        .components()
        .map(|component| component.to_string())
        .collect::<Vec<_>>();
    println!(
        "{label} space={} components=[{}]",
        multi_aff_space(&value),
        components.join(";"),
    );
}

fn exercise_multi_aff_surface(ctx: &Context) {
    let base = multi_aff(ctx);
    print_multi_aff_value("multi-aff.from-components", base.clone());
    print_multi_aff_value(
        "multi-aff.from-aff",
        MultiAff::from(aff(ctx, "[p] -> { D[i, j] -> [(i - j + p)] }")),
    );
    print_multi_aff_value("multi-aff.component", MultiAff::from(base.component(1)));
    let listed = base.components().collect::<Vec<_>>();
    println!(
        "multi-aff.list {} {}",
        listed.len(),
        listed
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join(";"),
    );
    print_space_value("multi-aff.domain", base.domain_space());
    println!(
        "multi-aff.metadata {} {} {} {} {} {} {} {}",
        base.dim_id(MapDim::Param, 0)
            .and_then(|id| id.name().map(str::to_owned))
            .unwrap_or_else(|| String::from("-")),
        base.find_dim_by_id(MapDim::In, &Id::new(ctx, "j"))
            .unwrap_or(usize::MAX),
        base.find_dim_by_name(MapDim::Out, "y")
            .unwrap_or(usize::MAX),
        base.tuple_name(SpaceTuple::In).unwrap_or("-"),
        base.tuple_name(SpaceTuple::Out).unwrap_or("-"),
        bit(base.has_tuple_id(SpaceTuple::In)),
        bit(base.has_range_tuple_id()),
        base.range_tuple_id()
            .and_then(|id| id.name().map(str::to_owned))
            .unwrap_or_else(|| String::from("-")),
    );
    let tuple_ids = base
        .clone()
        .set_domain_tuple_id("X-id")
        .set_range_tuple_id("Y-id");
    println!(
        "multi-aff.tuple-ids {} {}",
        tuple_ids
            .tuple_id(SpaceTuple::In)
            .and_then(|id| id.name().map(str::to_owned))
            .unwrap_or_else(|| String::from("-")),
        tuple_ids
            .range_tuple_id()
            .and_then(|id| id.name().map(str::to_owned))
            .unwrap_or_else(|| String::from("-")),
    );
    print_multi_val_value("multi-aff.constant", base.constant());
    let output_involves_error = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        base.involves_dims(MapDim::Out, 0..2)
    }))
    .is_err();
    println!(
        "multi-aff.involves {}{}{}{}{}",
        bit(base.involves_dims(MapDim::Param, 0..1)),
        bit(base.involves_dims(MapDim::In, 0..1)),
        bit(base.involves_dims(MapDim::In, 1..2)),
        bit(output_involves_error),
        bit(base.involves_locals()),
    );

    let other = multi_aff_other(ctx);
    print_multi_aff_value("multi-aff.add", base.clone().add(other.clone()));
    print_multi_aff_value("multi-aff.sub", base.clone().sub(other.clone()));
    print_multi_aff_value("multi-aff.neg", base.clone().neg());
    print_multi_aff_value("multi-aff.floor", other.clone().floor());
    print_multi_aff_value("multi-aff.add-constant", base.clone().add_constant(-2));
    print_multi_aff_value(
        "multi-aff.add-constant-multi",
        base.clone()
            .add_constant_multi(multi_val(ctx, "[p] -> { R[2, -3] }")),
    );
    print_multi_aff_value(
        "multi-aff.scale",
        base.clone().scale(Val::parse(ctx, "-7/3").unwrap()),
    );
    print_multi_aff_value(
        "multi-aff.scale-multi",
        base.clone()
            .scale_multi(multi_val(ctx, "[p] -> { R[2, -3] }")),
    );
    print_multi_aff_value(
        "multi-aff.scale-down",
        base.clone().scale_down(Val::parse(ctx, "7/3").unwrap()),
    );
    print_multi_aff_value(
        "multi-aff.scale-down-multi",
        base.clone()
            .scale_down_multi(multi_val(ctx, "[p] -> { R[2, 3] }")),
    );
    print_multi_aff_value(
        "multi-aff.set",
        base.clone()
            .set_component(1, aff(ctx, "[p] -> { D[i, j] -> [(i - 2j)] }")),
    );

    print_multi_aff_value("multi-aff.add-params", base.clone().add_params(2));
    print_multi_aff_value("multi-aff.add-domain", base.clone().add_domain_dims(2));
    print_multi_aff_value("multi-aff.insert-params", base.clone().insert_params(0, 2));
    print_multi_aff_value(
        "multi-aff.insert-domain",
        base.clone().insert_domain_dims(1, 2),
    );
    print_multi_aff_value("multi-aff.drop-params", base.clone().drop_params(0..1));
    print_multi_aff_value("multi-aff.drop-domain", base.clone().drop_domain_dims(0..1));
    print_multi_aff_value("multi-aff.drop-range", base.clone().drop_range_dims(0..1));
    print_multi_aff_value(
        "multi-aff.move-param-domain",
        base.clone().move_params_to_domain(1, 0..1),
    );
    print_multi_aff_value(
        "multi-aff.move-domain-param",
        base.clone().move_domain_to_params(1, 0..1),
    );
    print_multi_aff_value(
        "multi-aff.align",
        base.clone()
            .align_params(Space::parse(ctx, "[q, p] -> { M[] }").unwrap()),
    );

    let metadata = base
        .clone()
        .set_dim_name(MapDim::Param, 0, "q")
        .set_dim_id(MapDim::In, 0, Id::new(ctx, "u"))
        .set_dim_name(MapDim::Out, 1, "v")
        .set_domain_tuple_name("X")
        .set_range_tuple_name("Y");
    print_multi_aff_value("multi-aff.set-metadata", metadata.clone());
    print_multi_aff_value(
        "multi-aff.reset-tuples",
        metadata
            .clone()
            .reset_domain_tuple_id()
            .reset_range_tuple_id(),
    );
    print_multi_aff_value("multi-aff.reset-user", metadata.reset_user());

    print_multi_aff_value(
        "multi-aff.project-out",
        MultiAff::project_out(set_space(ctx, "[p] -> { D[i, j, k] }"), 1..2),
    );
    print_multi_aff_value(
        "multi-aff.domain-reverse",
        multi_aff_domain_reverse(MultiAff::from_components(
            MapSpace::from_domain_and_range(
                set_space(ctx, "[p] -> { [A[i] -> B[j, k]] }"),
                set_space(ctx, "[p] -> { R[x, y] }"),
            ),
            [
                aff(ctx, "[p] -> { [A[i] -> B[j, k]] -> [(p + i + 2j + 3k)] }"),
                aff(ctx, "[p] -> { [A[i] -> B[j, k]] -> [(i - j + k)] }"),
            ],
        )),
    );
    println!(
        "multi-aff.compare {} {}",
        ordering(base.structural_cmp(&base.clone())),
        ordering(base.structural_cmp(&base.clone().add_constant(1))),
    );
}

fn exercise_basic_relation_surface(ctx: &Context) {
    let set = basic_set(ctx, "[p] -> { S[i, j] : j = p + 2i and i >= 0 and i <= 5 }");
    print_basic_set_value("basic-set.fixture", set.clone());
    println!(
        "basic-set.meta dims={},{},{} total={} ctx={} id={} names={},{} tuple={} involves={},{},{} wrapping={}",
        set.dim(BasicSetDim::Param),
        set.dim(BasicSetDim::Set),
        set.dim(BasicSetDim::Div),
        set.total_dim(),
        bit(Id::new(set.ctx(), "basic-set-ctx") == Id::new(ctx, "basic-set-ctx")),
        set.dim_id(BasicSetDim::Param, 0).unwrap(),
        set.dim_name(BasicSetDim::Param, 0).unwrap_or("-"),
        set.dim_name(BasicSetDim::Set, 1).unwrap_or("-"),
        set.tuple_name().unwrap_or("-"),
        bit(set.involves_dims(BasicSetDim::Param, 0..1)),
        bit(set.involves_dims(BasicSetDim::Set, 0..1)),
        bit(set.involves_dims(BasicSetDim::Div, 0..0)),
        bit(set.is_wrapping()),
    );
    let anonymous_set = BasicSet::universe(SetSpace::anonymous(ctx, 0, 1));
    println!(
        "basic-set.meta-unnamed id={} name={}",
        bit(anonymous_set.dim_id(BasicSetDim::Set, 0).is_none()),
        bit(anonymous_set.dim_name(BasicSetDim::Set, 0).is_none())
    );
    print_space_value("basic-set.space", set.space().clone());
    print_local_value("basic-set.local", set.local_space());
    print_constraint_list("basic-set.constraints", set.constraints());
    print_optional_constraint(
        "basic-set.defining-equality",
        set.defining_equality(BasicSetDim::Set, 1),
    );
    print_optional_constraint(
        "basic-set.defining-equality-none",
        set.defining_equality(BasicSetDim::Set, 0),
    );

    let bounded = basic_set(ctx, "{ S[i, j] : 2j - i >= 0 and 1 + i - 2j >= 0 }");
    match bounded.defining_inequalities(BasicSetDim::Set, 1) {
        Some((lower, upper)) => {
            println!("basic-set.defining-inequalities-lower {lower}");
            println!("basic-set.defining-inequalities-upper {upper}");
        }
        None => {
            println!("basic-set.defining-inequalities-lower none");
            println!("basic-set.defining-inequalities-upper none");
        }
    }
    println!(
        "basic-set.defining-inequalities-none {}",
        bit(bounded.defining_inequalities(BasicSetDim::Set, 0).is_some())
    );

    let set_with_div = BasicSet::try_from(equality_from_aff(aff(
        ctx,
        "[p] -> { S[i, j] -> [(j - floor((1 + p + i)/3))] }",
    )))
    .unwrap();
    print_mat(
        "basic-set.div-raw-inequalities-matrix",
        set_with_div.inequalities_matrix(SetMatrixOrder::new(3, 2, 1, 0)),
    );
    print_constraint_list("basic-set.div-constraints", set_with_div.constraints());
    print_mat(
        "basic-set.div-after-constraints-matrix",
        set_with_div.inequalities_matrix(SetMatrixOrder::new(3, 2, 1, 0)),
    );
    print_basic_set_value("basic-set.div-fixture", set_with_div.clone());
    print_mat(
        "basic-set.div-after-display-matrix",
        set_with_div.inequalities_matrix(SetMatrixOrder::new(3, 2, 1, 0)),
    );
    print_aff_value("basic-set.div", set_with_div.local_div(0));
    let mixed_div_local = local_space_from_divisions(
        Space::parse(ctx, "{ S[i] }").unwrap(),
        2,
        5,
        &[2, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    );
    let mixed_div_set = BasicSet::try_from(Constraint::equality(mixed_div_local)).unwrap();
    let other_unknown_error =
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| mixed_div_set.local_div(0)))
            .is_err();
    println!(
        "basic-set.div-other-unknown-error {}",
        bit(other_unknown_error)
    );
    let set_order = SetMatrixOrder::new(3, 2, 1, 0);
    print_mat(
        "basic-set.equalities-matrix",
        set_with_div.equalities_matrix(set_order),
    );
    print_mat(
        "basic-set.inequalities-matrix",
        set_with_div.inequalities_matrix(set_order),
    );

    let set_constraint = equality_from_aff(aff(ctx, "[p] -> { S[i] -> [(3 + p - 2i)] }"));
    print_basic_set_value(
        "basic-set.from-constraint",
        BasicSet::try_from(set_constraint).unwrap(),
    );

    let basic_set_space = set_space(ctx, "[p] -> { S[i, j] }");
    let set_empty = BasicSet::empty(basic_set_space.clone());
    let set_universe = BasicSet::universe(basic_set_space.clone());
    let set_nat = BasicSet::nat_universe(basic_set_space);
    println!(
        "basic-set.plain empty={},{},{} universe={},{},{} equal={},{},{} rational={},{},{}",
        bit(set_empty.plain_is_empty()),
        bit(set_universe.plain_is_empty()),
        bit(set.plain_is_empty()),
        bit(set_empty.plain_is_universe()),
        bit(set_universe.plain_is_universe()),
        bit(set_nat.plain_is_universe()),
        bit(set.plain_is_equal(&set.clone())),
        bit(set.plain_is_equal(&basic_set(
            ctx,
            "[p] -> { S[i, j] : j = p + 2i and i >= 0 and i <= 5 }"
        ))),
        bit(set.plain_is_equal(&basic_set(
            ctx,
            "[p] -> { S[i, j] : j = p + 2i and i >= 0 and i <= 4 }"
        ))),
        bit(set.is_rational()),
        bit(basic_set_set_rational(set.clone()).is_rational()),
        bit(set_nat.is_rational()),
    );
    print_basic_set_value("basic-set.nat-universe", set_nat);
    print_basic_set_value(
        "basic-set.format-universe",
        BasicSet::universe(set_space(ctx, "{ S[i] }")),
    );
    print_basic_set_value(
        "basic-set.format-empty",
        BasicSet::empty(set_space(ctx, "{ S[i] }")),
    );
    print_basic_set_value(
        "basic-set.format-rational",
        basic_set_set_rational(
            BasicSet::try_from(inequality_from_aff(aff(ctx, "{ S[i] -> [(2i - 1)] }"))).unwrap(),
        ),
    );
    print_basic_set_value(
        "basic-set.format-modulo",
        BasicSet::try_from(equality_from_aff(aff(
            ctx,
            "{ S[i] -> [(3 * floor((1 + i)/3) - i)] }",
        )))
        .unwrap(),
    );
    let format_chain = basic_set(ctx, "{ S[i] : 0 <= i < 5 }");
    print_constraint_list(
        "basic-set.format-chain-constraints",
        format_chain.constraints(),
    );
    print_basic_set_value("basic-set.format-chain", format_chain);
    let format_exists = basic_set(ctx, "{ S[i] : exists (q : 2q <= i and i <= 3q) }");
    print_constraint_list(
        "basic-set.format-exists-constraints",
        format_exists.constraints(),
    );
    print_basic_set_value("basic-set.format-exists", format_exists);
    println!(
        "basic-set.wrapping {} {}",
        bit(basic_set(ctx, "{ [A[a] -> B[b]] }").is_wrapping()),
        bit(basic_set(ctx, "{ A[a] }").is_wrapping()),
    );
    let unknown_div_coeff_local =
        local_space_from_divisions(Space::parse(ctx, "{ S[i] }").unwrap(), 1, 4, &[0, 0, 1, 0]);
    let unknown_div_coeff_set =
        BasicSet::try_from(Constraint::equality(unknown_div_coeff_local)).unwrap();
    println!(
        "basic-set.involves-unknown-div-coeff {}",
        bit(unknown_div_coeff_set.involves_dims(BasicSetDim::Set, 0..1))
    );
    let unknown_div_coeff_union = Set::from(unknown_div_coeff_set);
    println!(
        "set.bounds-unknown-div-coeff {}{}{}{}{}",
        bit(unknown_div_coeff_union.dim_has_any_lower_bound(SetDim::Set, 0)),
        bit(unknown_div_coeff_union.dim_has_any_upper_bound(SetDim::Set, 0)),
        bit(unknown_div_coeff_union.dim_has_lower_bound(SetDim::Set, 0)),
        bit(unknown_div_coeff_union.dim_has_upper_bound(SetDim::Set, 0)),
        bit(unknown_div_coeff_union.dim_is_bounded(SetDim::Set, 0)),
    );
    print_basic_set_pieces(
        "basic-set.union",
        basic_set(ctx, "{ S[i] : i = 0 }").union(basic_set(ctx, "{ S[i] : i = 1 }")),
    );
    let set_union_space_error = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        basic_set(ctx, "[p] -> { S[i] : i = 0 }").union(basic_set(ctx, "[q] -> { S[i] : i = 1 }"))
    }))
    .is_err();
    println!("basic-set.union-space-error {}", bit(set_union_space_error));

    let map = basic_map(
        ctx,
        "[p] -> { D[i, k] -> R[j, l] : l = k and j = p + 2i and i >= 0 }",
    );
    print_basic_map_value("basic-map.fixture", map.clone());
    println!(
        "basic-map.meta dims={},{},{},{} total={} ctx={} names={},{},{} find={},{} ids={},{},{} tuples={},{} involves={},{},{}",
        map.dim(BasicMapDim::Param),
        map.dim(BasicMapDim::In),
        map.dim(BasicMapDim::Out),
        map.dim(BasicMapDim::Div),
        map.total_dim(),
        bit(Id::new(map.ctx(), "basic-map-ctx") == Id::new(ctx, "basic-map-ctx")),
        map.dim_name(BasicMapDim::Param, 0).unwrap_or("-"),
        map.dim_name(BasicMapDim::In, 1).unwrap_or("-"),
        map.dim_name(BasicMapDim::Out, 0).unwrap_or("-"),
        map.find_dim_by_name(BasicMapDim::Out, "l")
            .map_or(-1, |pos| pos as isize),
        map.find_dim_by_name(BasicMapDim::Out, "missing")
            .map_or(-1, |pos| pos as isize),
        bit(map.has_dim_id(BasicMapDim::Param, 0)),
        bit(map.has_dim_id(BasicMapDim::In, 0)),
        bit(map.has_dim_id(BasicMapDim::Out, 1)),
        map.tuple_name(SpaceTuple::In).unwrap_or("-"),
        map.tuple_name(SpaceTuple::Out).unwrap_or("-"),
        bit(map.involves_dims(BasicMapDim::Param, 0..1)),
        bit(map.involves_dims(BasicMapDim::In, 1..2)),
        bit(map.involves_dims(BasicMapDim::Out, 0..2)),
    );
    print_space_value("basic-map.space", map.space().clone());
    print_local_value("basic-map.local", map.local_space());
    print_constraint_list("basic-map.constraints", map.constraints());
    print_optional_constraint(
        "basic-map.defining-equality",
        map.defining_equality(BasicMapDim::Out, 1),
    );
    print_optional_constraint(
        "basic-map.defining-equality-none",
        map.defining_equality(BasicMapDim::In, 0),
    );

    let map_with_div = basic_set_unwrap(
        BasicSet::try_from(equality_from_aff(aff(
            ctx,
            "[p] -> { [D[i] -> R[j]] -> [(j - floor((1 + p + i)/3))] }",
        )))
        .unwrap(),
    );
    print_basic_map_value("basic-map.div-fixture", map_with_div.clone());
    let map_order = MapMatrixOrder::new(1, 4, 3, 0, 2);
    print_mat(
        "basic-map.equalities-matrix",
        map_with_div.equalities_matrix(map_order),
    );
    print_mat(
        "basic-map.inequalities-matrix",
        map_with_div.inequalities_matrix(map_order),
    );

    let map_local = LocalSpace::from(Space::parse(ctx, "[p] -> { D[i] -> R[j] }").unwrap());
    let map_constraint = Constraint::inequality(map_local)
        .set_constant(3)
        .set_coefficient(ConstraintDim::Param, 0, 1)
        .set_coefficient(ConstraintDim::In, 0, 2)
        .set_coefficient(ConstraintDim::Out, 0, -1);
    print_basic_map_value(
        "basic-map.from-constraint",
        BasicMap::try_from(map_constraint).unwrap(),
    );

    let plain_map_space = map_space(ctx, "[p] -> { D[i] -> R[j] }");
    let map_empty = BasicMap::empty(plain_map_space.clone());
    let map_universe = BasicMap::universe(plain_map_space.clone());
    let map_nat = BasicMap::nat_universe(plain_map_space);
    println!(
        "basic-map.plain empty={},{},{} universe={},{},{} rational={},{},{}",
        bit(map_empty.plain_is_empty()),
        bit(map_universe.plain_is_empty()),
        bit(map.plain_is_empty()),
        bit(map_empty.plain_is_universe()),
        bit(map_universe.plain_is_universe()),
        bit(map_nat.plain_is_universe()),
        bit(map.is_rational()),
        bit(basic_map_set_rational(map.clone()).is_rational()),
        bit(map_nat.is_rational()),
    );
    let fixed_map = BasicMap::try_from(
        Constraint::equality(LocalSpace::from(
            Space::parse(ctx, "{ D[i] -> R[j] }").unwrap(),
        ))
        .set_constant(-7)
        .set_coefficient(ConstraintDim::In, 0, 1),
    )
    .unwrap();
    print_fixed_value(
        "basic-map.fixed",
        fixed_map.plain_fixed_value(BasicMapDim::In, 0),
    );
    print_fixed_value(
        "basic-map.fixed-none",
        fixed_map.plain_fixed_value(BasicMapDim::Out, 0),
    );
    let fixed_adversarial = BasicMap::from_constraint_matrices(
        map_space(ctx, "{ D[i] -> R[j] }"),
        mat_from(ctx, &[&[0, 1, 1], &[-7, 0, 1]]),
        IntMat::zero(ctx, 0, 3),
        MapMatrixOrder::CANONICAL,
    );
    print_mat(
        "basic-map.fixed-adversarial-matrix",
        fixed_adversarial.equalities_matrix(MapMatrixOrder::CANONICAL),
    );
    print_fixed_value(
        "basic-map.fixed-adversarial",
        fixed_adversarial.plain_fixed_value(BasicMapDim::Out, 0),
    );
    print_basic_map_value("basic-map.nat-universe", map_nat);
    print_basic_map_value(
        "basic-map.format-rational",
        basic_map_set_rational(
            BasicMap::try_from(
                Constraint::inequality(LocalSpace::from(
                    Space::parse(ctx, "{ D[i] -> R[j] }").unwrap(),
                ))
                .set_constant(-1)
                .set_coefficient(ConstraintDim::In, 0, 2)
                .set_coefficient(ConstraintDim::Out, 0, -1),
            )
            .unwrap(),
        ),
    );
    println!(
        "basic-map.shape {}{}{} {}{}{} {}{}{}",
        bit(BasicMap::universe(map_space(ctx, "{ [A[a] -> B[b]] -> C[c] }")).can_curry()),
        bit(BasicMap::universe(map_space(ctx, "{ A[a] -> [B[b] -> C[c]] }")).can_uncurry()),
        bit(BasicMap::universe(map_space(ctx, "{ [A[a] -> B[b]] -> [C[c] -> E[e]] }")).can_zip()),
        bit(BasicMap::universe(map_space(ctx, "{ A[a] -> C[c] }")).can_curry()),
        bit(BasicMap::universe(map_space(ctx, "{ A[a] -> C[c] }")).can_uncurry()),
        bit(BasicMap::universe(map_space(ctx, "{ A[a] -> C[c] }")).can_zip()),
        bit(map.has_dim_id(BasicMapDim::Param, 0)),
        bit(map.has_dim_id(BasicMapDim::In, 0)),
        bit(map.has_dim_id(BasicMapDim::Out, 0)),
    );
    print_basic_map_pieces(
        "basic-map.union",
        basic_map(ctx, "{ D[i] -> R[j] : j = i }")
            .union(basic_map(ctx, "{ D[i] -> R[j] : j = i + 1 }")),
    );
    let map_union_space_error = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        basic_map(ctx, "[p] -> { D[i] -> R[j] : j = i }")
            .union(basic_map(ctx, "[q] -> { D[i] -> R[j] : j = i + 1 }"))
    }))
    .is_err();
    println!("basic-map.union-space-error {}", bit(map_union_space_error));
}

fn exercise_relation_surface(ctx: &Context) {
    let set = Set::from(basic_set(ctx, "[p] -> { S[i, j] : j = p and 0 <= i <= 2 }"));
    let set_param_id = set.dim_id(SetDim::Param, 0).unwrap();
    let set_tuple_id = set.tuple_id().unwrap();
    println!(
        "set.meta dims={},{} total={} ctx={} names={},{},{} find={},{},{} ids={},{},{} tuple={} tuple-id={} has={},{},{},{},{} equal-space={},{} wrapping={}",
        set.dim(SetDim::Param),
        set.dim(SetDim::Set),
        set.total_dim(),
        bit(same_context(set.ctx(), ctx)),
        set.dim_name(SetDim::Param, 0).unwrap_or("-"),
        set.dim_name(SetDim::Set, 0).unwrap_or("-"),
        set.dim_name(SetDim::Set, 1).unwrap_or("-"),
        set.find_dim_by_id(SetDim::Param, &set_param_id)
            .map_or(-1, |pos| pos as isize),
        set.find_dim_by_name(SetDim::Set, "j")
            .map_or(-1, |pos| pos as isize),
        set.find_dim_by_name(SetDim::Set, "missing")
            .map_or(-1, |pos| pos as isize),
        set.dim_id(SetDim::Param, 0)
            .and_then(|id| id.name().map(ToOwned::to_owned))
            .unwrap_or_else(|| String::from("-")),
        bit(set.dim_id(SetDim::Set, 0).is_some()),
        bit(set.dim_id(SetDim::Set, 1).is_some()),
        set.tuple_name().unwrap_or("-"),
        set_tuple_id.name().unwrap_or("-"),
        bit(set.has_dim_id(SetDim::Param, 0)),
        bit(set.has_dim_name(SetDim::Set, 0)),
        bit(set.has_tuple_id()),
        bit(set.has_tuple_name()),
        bit(Set::from(BasicSet::universe(SetSpace::anonymous(ctx, 0, 1))).has_tuple_id()),
        bit(set.has_equal_space(&set.clone())),
        bit(set.has_equal_space(&Set::empty(set_space(ctx, "[p] -> { T[i, j] }")))),
        bit(set.is_wrapping()),
    );
    print_space_value("set.space", set.space().clone());
    println!(
        "set.involves {}{}{}{} locals={},{},{}",
        bit(set.involves_dims(SetDim::Param, 0..1)),
        bit(set.involves_dims(SetDim::Set, 0..1)),
        bit(set.involves_dims(SetDim::Set, 1..2)),
        bit(set.involves_dims(SetDim::Set, 0..0)),
        bit(set.involves_locals()),
        bit(Set::from(basic_set(ctx, "{ S[i] : exists (q : i = 2q) }")).involves_locals()),
        bit(Set::empty(set_space(ctx, "{ S[i] }")).involves_locals()),
    );

    let set_empty = Set::empty(set_space(ctx, "{ S[i] }"));
    let set_empty_from_basic = Set::from(BasicSet::empty(set_space(ctx, "{ S[i] }")));
    let set_universe = Set::from(BasicSet::universe(set_space(ctx, "{ S[i] }")));
    let set_nonempty = Set::from(basic_set(ctx, "{ S[i] : i = 3 }"));
    println!(
        "set.plain empty={},{},{},{} universe={},{},{},{} pieces={},{},{}",
        bit(set_empty.plain_is_empty()),
        bit(set_empty_from_basic.plain_is_empty()),
        bit(set_universe.plain_is_empty()),
        bit(set_nonempty.plain_is_empty()),
        bit(set_empty.plain_is_universe()),
        bit(set_empty_from_basic.plain_is_universe()),
        bit(set_universe.plain_is_universe()),
        bit(set_nonempty.plain_is_universe()),
        set_basic_sets(&set_empty).len(),
        set_basic_sets(&set_empty_from_basic).len(),
        set_basic_sets(&set_nonempty).len(),
    );
    print_basic_set_pieces(
        "set.nat-universe",
        Set::nat_universe(set_space(ctx, "[p] -> { S[i, j] }")),
    );

    print_fixed_value(
        "set.fixed-empty",
        set_empty.plain_fixed_value(SetDim::Set, 0),
    );
    print_fixed_value(
        "set.fixed-one",
        set_nonempty.plain_fixed_value(SetDim::Set, 0),
    );
    let set_fixed_same =
        basic_set(ctx, "{ S[i] : i = 3 }").union(basic_set(ctx, "{ S[i] : i = 3 and i >= 0 }"));
    let set_fixed_different =
        basic_set(ctx, "{ S[i] : i = 3 }").union(basic_set(ctx, "{ S[i] : i = 4 }"));
    print_fixed_value(
        "set.fixed-multi-same",
        set_fixed_same.plain_fixed_value(SetDim::Set, 0),
    );
    print_fixed_value(
        "set.fixed-multi-different",
        set_fixed_different.plain_fixed_value(SetDim::Set, 0),
    );
    print_multi_val_value(
        "set.fixed-vector",
        Set::from(basic_set(ctx, "[p] -> { S[i, j] : i = 3 }")).plain_fixed_values(),
    );

    let print_bounds = |label: &str, value: &Set| {
        println!(
            "{label} {}{}{}{}{}",
            bit(value.dim_has_any_lower_bound(SetDim::Set, 0)),
            bit(value.dim_has_any_upper_bound(SetDim::Set, 0)),
            bit(value.dim_has_lower_bound(SetDim::Set, 0)),
            bit(value.dim_has_upper_bound(SetDim::Set, 0)),
            bit(value.dim_is_bounded(SetDim::Set, 0)),
        );
    };
    print_bounds("set.bounds-empty", &set_empty);
    print_bounds(
        "set.bounds-lower",
        &Set::from(basic_set(ctx, "{ S[i] : i >= 0 }")),
    );
    print_bounds(
        "set.bounds-upper",
        &Set::from(basic_set(ctx, "{ S[i] : i <= 4 }")),
    );
    print_bounds(
        "set.bounds-equality",
        &Set::from(basic_set(ctx, "{ S[i] : i = 2 }")),
    );
    print_bounds(
        "set.bounds-mixed-pieces",
        &basic_set(ctx, "{ S[i] : i >= 0 }").union(BasicSet::universe(set_space(ctx, "{ S[i] }"))),
    );
    print_bounds(
        "set.bounds-known-div",
        &Set::from(
            BasicSet::try_from(equality_from_aff(aff(ctx, "{ S[i] -> [(floor(i/2))] }"))).unwrap(),
        ),
    );

    println!(
        "set.box zero={} box={} fixed={} coupled={} local={} multi={}",
        bit(Set::from(BasicSet::universe(set_space(ctx, "{ S[] }"))).is_box()),
        bit(Set::from(basic_set(ctx, "{ S[i, j] : 0 <= i <= 1 and 2 <= j <= 3 }")).is_box()),
        bit(Set::from(basic_set(ctx, "{ S[i, j] : i = 1 and j = 2 }")).is_box()),
        bit(Set::from(basic_set(ctx, "{ S[i, j] : 0 <= i <= 1 and 0 <= j <= i }")).is_box()),
        bit(Set::from(basic_set(ctx, "{ S[i] : exists (q : i = 2q) }")).is_box()),
        bit(basic_set(ctx, "{ S[i] : i = 0 }")
            .union(basic_set(ctx, "{ S[i] : i = 1 }"))
            .is_box()),
    );
    println!(
        "set.cmp {} {} {} {}",
        ordering(
            Set::empty(set_space(ctx, "{ A[i] }"))
                .structural_cmp(&Set::empty(set_space(ctx, "{ B[i, j] }")))
        ),
        ordering(
            Set::from(basic_set(ctx, "{ S[i] : i = 0 }"))
                .structural_cmp(&Set::from(basic_set(ctx, "{ S[i] : i = 0 }")))
        ),
        ordering(
            Set::from(basic_set(ctx, "{ S[i] : i = 0 }"))
                .structural_cmp(&Set::from(basic_set(ctx, "{ S[i] : i = 1 }")))
        ),
        ordering(
            basic_set(ctx, "{ S[i] : i = 0 }")
                .union(basic_set(ctx, "{ S[i] : i = 1 }"))
                .structural_cmp(&Set::from(basic_set(ctx, "{ S[i] : i = 0 }")))
        ),
    );
    println!(
        "set.wrapping {} {}",
        bit(Set::empty(set_space(ctx, "{ [A[a] -> B[b]] }")).is_wrapping()),
        bit(Set::empty(set_space(ctx, "{ A[a] }")).is_wrapping()),
    );

    let map = Map::from(basic_map(
        ctx,
        "[p] -> { D[i, k] -> R[j, l] : j = p and l = k }",
    ));
    let map_param_id = map.dim_id(MapDim::Param, 0).unwrap();
    let map_domain_id = map.tuple_id(SpaceTuple::In).unwrap();
    let map_range_id = map.range_tuple_id().unwrap();
    println!(
        "map.meta dims={},{},{} total={} ctx={} names={},{},{} find={},{},{} ids={},{},{} tuples={},{},{},{} has={},{},{},{},{},{},{},{} equal-space={},{}",
        map.dim(MapDim::Param),
        map.dim(MapDim::In),
        map.dim(MapDim::Out),
        map.total_dim(),
        bit(same_context(map.ctx(), ctx)),
        map.dim_name(MapDim::Param, 0).unwrap_or("-"),
        map.dim_name(MapDim::In, 0).unwrap_or("-"),
        map.dim_name(MapDim::Out, 1).unwrap_or("-"),
        map.find_dim_by_id(MapDim::Param, &map_param_id)
            .map_or(-1, |pos| pos as isize),
        map.find_dim_by_name(MapDim::Out, "l")
            .map_or(-1, |pos| pos as isize),
        map.find_dim_by_name(MapDim::Out, "missing")
            .map_or(-1, |pos| pos as isize),
        bit(map.has_dim_id(MapDim::Param, 0)),
        bit(map.has_dim_id(MapDim::In, 0)),
        bit(map.has_dim_name(MapDim::Param, 0)),
        map.tuple_name(SpaceTuple::In).unwrap_or("-"),
        map.tuple_name(SpaceTuple::Out).unwrap_or("-"),
        map_domain_id.name().unwrap_or("-"),
        map_range_id.name().unwrap_or("-"),
        bit(map.has_tuple_id(SpaceTuple::In)),
        bit(map.has_tuple_id(SpaceTuple::Out)),
        bit(map.has_tuple_name(SpaceTuple::In)),
        bit(map.has_tuple_name(SpaceTuple::Out)),
        bit(map.has_domain_tuple_id()),
        bit(map.has_range_tuple_id()),
        bit(map.domain_tuple_id().is_some()),
        bit(map.range_tuple_id().is_some()),
        bit(map.has_equal_space(&map.clone())),
        bit(map.has_equal_space(&Map::empty(map_space(ctx, "[p] -> { X[i, k] -> R[j, l] }")))),
    );
    print_space_value("map.space", map.space().clone());
    println!(
        "map.involves {}{}{}{}",
        bit(map.involves_dims(MapDim::Param, 0..1)),
        bit(map.involves_dims(MapDim::In, 0..1)),
        bit(map.involves_dims(MapDim::Out, 0..1)),
        bit(map.involves_dims(MapDim::Out, 1..2)),
    );

    let map_empty = Map::empty(map_space(ctx, "{ D[i] -> R[j] }"));
    let map_empty_from_basic = Map::from(BasicMap::empty(map_space(ctx, "{ D[i] -> R[j] }")));
    let map_universe = Map::from(BasicMap::universe(map_space(ctx, "{ D[i] -> R[j] }")));
    let map_nonempty = Map::from(basic_map(ctx, "{ D[i] -> R[j] : j = 3 }"));
    println!(
        "map.plain empty={},{},{},{} universe={},{},{},{} pieces={},{},{}",
        bit(map_empty.plain_is_empty()),
        bit(map_empty_from_basic.plain_is_empty()),
        bit(map_universe.plain_is_empty()),
        bit(map_nonempty.plain_is_empty()),
        bit(map_empty.plain_is_universe()),
        bit(map_empty_from_basic.plain_is_universe()),
        bit(map_universe.plain_is_universe()),
        bit(map_nonempty.plain_is_universe()),
        map_basic_maps(&map_empty).len(),
        map_basic_maps(&map_empty_from_basic).len(),
        map_basic_maps(&map_nonempty).len(),
    );
    print_basic_map_pieces(
        "map.nat-universe",
        Map::nat_universe(map_space(ctx, "[p] -> { D[i] -> R[j] }")),
    );
    print_fixed_value(
        "map.fixed-empty",
        map_empty.plain_fixed_value(MapDim::Out, 0),
    );
    print_fixed_value(
        "map.fixed-one",
        map_nonempty.plain_fixed_value(MapDim::Out, 0),
    );
    print_fixed_value(
        "map.fixed-multi-same",
        basic_map(ctx, "{ D[i] -> R[j] : j = 3 }")
            .union(basic_map(ctx, "{ D[i] -> R[j] : j = 3 and i >= 0 }"))
            .plain_fixed_value(MapDim::Out, 0),
    );
    print_fixed_value(
        "map.fixed-multi-different",
        basic_map(ctx, "{ D[i] -> R[j] : j = 3 }")
            .union(basic_map(ctx, "{ D[i] -> R[j] : j = 4 }"))
            .plain_fixed_value(MapDim::Out, 0),
    );
    println!(
        "map.single-valued empty={} fixed={} free={} known-div={} modulo={} multi={}",
        bit(map_empty.plain_is_single_valued()),
        bit(Map::from(basic_map(ctx, "{ D[i] -> R[j] : j = i + 1 }")).plain_is_single_valued()),
        bit(Map::from(basic_map(ctx, "{ D[i] -> R[j] : j >= i }")).plain_is_single_valued()),
        bit(Map::from(
            BasicMap::try_from(
                Constraint::equality(local_space_from_divisions(
                    Space::parse(ctx, "{ D[i] -> R[j] }").unwrap(),
                    1,
                    5,
                    &[2, 0, 1, 0, 0],
                ))
                .set_coefficient(ConstraintDim::Out, 0, 1)
                .set_coefficient(ConstraintDim::Div, 0, -1),
            )
            .unwrap(),
        )
        .plain_is_single_valued()),
        bit(Map::from(basic_map(
            ctx,
            "{ D[] -> R[j] : 0 <= j <= 1 and j mod 2 = 0 }",
        ))
        .plain_is_single_valued()),
        bit(basic_map(ctx, "{ D[i] -> R[j] : j = i }")
            .union(basic_map(ctx, "{ D[i] -> R[j] : j = i + 1 }"))
            .plain_is_single_valued()),
    );

    let shape = |text: &str| Map::empty(map_space(ctx, text));
    let curry = shape("{ [A[a] -> B[b]] -> C[c] }");
    let uncurry = shape("{ A[a] -> [B[b] -> C[c]] }");
    let range_curry = shape("{ A[a] -> [[B[b] -> C[c]] -> D[d]] }");
    let zip = shape("{ [A[a] -> B[b]] -> [C[c] -> D[d]] }");
    let flat = shape("{ A[a] -> B[b] }");
    println!(
        "map.shape curry={},{},{},{},{} uncurry={},{},{},{} range-curry={},{},{},{} zip={},{},{},{},{}",
        bit(curry.can_curry()),
        bit(curry.can_uncurry()),
        bit(curry.can_range_curry()),
        bit(curry.can_zip()),
        bit(curry.domain_is_wrapping()),
        bit(uncurry.can_curry()),
        bit(uncurry.can_uncurry()),
        bit(uncurry.can_range_curry()),
        bit(uncurry.range_is_wrapping()),
        bit(range_curry.can_curry()),
        bit(range_curry.can_uncurry()),
        bit(range_curry.can_range_curry()),
        bit(range_curry.range_is_wrapping()),
        bit(zip.can_curry()),
        bit(zip.can_uncurry()),
        bit(zip.can_zip()),
        bit(zip.is_product()),
        bit(zip.domain_is_wrapping() && zip.range_is_wrapping()),
    );
    println!(
        "map.shape-flat {}{}{}{}{}{}{}",
        bit(flat.can_curry()),
        bit(flat.can_uncurry()),
        bit(flat.can_range_curry()),
        bit(flat.can_zip()),
        bit(flat.is_product()),
        bit(flat.domain_is_wrapping()),
        bit(flat.range_is_wrapping()),
    );
}

pub(crate) fn emit(dump: bool) {
    let left_ctx = Context::new();
    let right_ctx = Context::new();

    if dump {
        exercise_dumps(&left_ctx);
        return;
    }

    exercise_context_abort();
    exercise_context_options();
    exercise_id_hash(&left_ctx);
    exercise_id_user_identity(&left_ctx);
    exercise_sccs();
    exercise_vec_surface(&left_ctx);
    exercise_mat_surface(&left_ctx);
    exercise_space_surface(&left_ctx);
    exercise_local_space_surface(&left_ctx);
    exercise_multi_id_surface(&left_ctx);
    exercise_multi_val_surface(&left_ctx);
    exercise_aff_surface(&left_ctx);
    exercise_constraint_surface(&left_ctx);
    exercise_point_surface(&left_ctx);
    exercise_multi_aff_surface(&left_ctx);
    exercise_basic_relation_surface(&left_ctx);
    exercise_relation_surface(&left_ctx);

    println!(
        "val.pow2-width {}",
        std::mem::size_of::<std::os::raw::c_ulong>()
    );
    for exponent in ["-5", "-1", "0", "1", "12", "63"] {
        println!(
            "val.pow2 {exponent} {}",
            Val::parse(&left_ctx, exponent).unwrap().pow2()
        );
    }
    let invalid_pow2 = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        Val::parse(&left_ctx, "1/2").unwrap().pow2()
    }));
    println!("val.pow2-invalid {}", bit(invalid_pow2.is_err()));
    print_val_double("val.get-d.zero", &left_ctx, "0");
    print_val_double("val.get-d.third", &left_ctx, "1/3");
    print_val_double(
        "val.get-d.large",
        &left_ctx,
        "123456789012345678901234567890/7",
    );
    let invalid_get_d = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        Val::infty(&left_ctx).to_f64()
    }));
    println!("val.get-d-invalid {}", bit(invalid_get_d.is_err()));
    let chunks = [0x01, 0x23, 0x45, 0x67, 0x89, 0xab, 0xcd, 0xef];
    print_val_from_chunks("val.from-chunks-1", &left_ctx, 1, &chunks);
    print_val_from_chunks("val.from-chunks-2", &left_ctx, 2, &chunks);
    print_val_from_chunks("val.from-chunks-4", &left_ctx, 4, &chunks);
    print_val_from_chunks("val.from-chunks-empty", &left_ctx, 4, &[]);
    print_abs_chunks("val.abs-chunks-zero", Val::zero(&left_ctx), 4);
    print_abs_chunks(
        "val.abs-chunks-positive",
        Val::parse(&left_ctx, "123456789012345678901234567890").unwrap(),
        3,
    );
    print_abs_chunks(
        "val.abs-chunks-negative",
        Val::parse(&left_ctx, "-123456789012345678901234567890").unwrap(),
        4,
    );
    print_abs_chunks("val.abs-chunks-invalid", Val::infty(&left_ctx), 4);
    exercise_val_surface(&left_ctx);
    let val_ctx = Val::parse(&left_ctx, "4").unwrap();
    let val_ctx_one = Val::one(val_ctx.ctx());
    println!("val.ctx {}", val_ctx + val_ctx_one);
    print_id_prefix("parse.id-trailing", &left_ctx, "name trailing");
    print_id_prefix(
        "parse.id-quoted-trailing",
        &left_ctx,
        "\"name with spaces\" trailing",
    );
    print_id_prefix("parse.id-invalid", &left_ctx, "");
    print_val_prefix("parse.val-trailing", &left_ctx, "-7/3 trailing");
    print_val_prefix("parse.val-nan-trailing", &left_ctx, "NaN trailing");
    print_val_prefix("parse.val-invalid", &left_ctx, "-NaN");
    print_set_space(
        "parse.space-trailing",
        Space::parse_prefix(&left_ctx, "{ S[i] } trailing").unwrap(),
    );
    print_multi_val_value(
        "parse.multi-val-trailing",
        MultiVal::parse_prefix(&left_ctx, "{ S[1, 2] } trailing").unwrap(),
    );
    println!(
        "parse.multi-id-trailing {}",
        MultiId::parse_prefix(&left_ctx, "{ S[x, y] } trailing").unwrap()
    );

    let val_cases = [
        ("NaN", "NaN"),
        ("NaN", "0"),
        ("0", "NaN"),
        ("0", "0"),
        ("0", "1"),
        ("infty", "infty"),
        ("infty", "-infty"),
        ("-7/3", "-7/3"),
        ("-7/3", "7/3"),
    ];
    for (left, right) in val_cases {
        let left = Val::parse(&left_ctx, left).unwrap();
        let right = Val::parse(&right_ctx, right).unwrap();
        println!("val.eq-ne {} {}", bit(left == right), bit(left != right));
    }

    let equal_left = multi_val(&left_ctx, "{ A[1, 2] }");
    let equal_right = multi_val(&left_ctx, "{ A[1, 2] }");
    println!(
        "multi-val.equal {}",
        bit(equal_left.plain_is_equal(&equal_right))
    );
    println!(
        "multi-val.is-equal {}",
        bit(equal_left.is_equal(&equal_right))
    );
    println!(
        "multi-val.count {}",
        bit(equal_left.plain_is_equal(&multi_val(&left_ctx, "{ A[1] }")))
    );
    println!(
        "multi-val.value {}",
        bit(equal_left.plain_is_equal(&multi_val(&left_ctx, "{ A[1, 3] }")))
    );
    println!(
        "multi-val.tuple {}",
        bit(equal_left.plain_is_equal(&multi_val(&left_ctx, "{ B[1, 2] }")))
    );
    println!(
        "multi-val.nan {}",
        bit(multi_val(&left_ctx, "{ [NaN] }").plain_is_equal(&multi_val(&left_ctx, "{ [NaN] }")))
    );
    println!(
        "multi-val.is-equal-nan {}",
        bit(multi_val(&left_ctx, "{ [NaN] }").is_equal(&multi_val(&left_ctx, "{ [NaN] }")))
    );
    println!(
        "multi-val.cross-anonymous {}",
        bit(multi_val(&left_ctx, "{ [1, 2] }").plain_is_equal(&multi_val(&right_ctx, "{ [1, 2] }")))
    );
    println!(
        "multi-val.cross-named {}",
        bit(multi_val(&left_ctx, "{ A[1, 2] }")
            .plain_is_equal(&multi_val(&right_ctx, "{ A[1, 2] }")))
    );
    let dim_left = multi_val(&left_ctx, "{ A[1, 2] }").set_dim_name(SpaceDim::Set, 0, "left");
    let dim_right = multi_val(&left_ctx, "{ A[1, 2] }").set_dim_name(SpaceDim::Set, 0, "right");
    println!(
        "multi-val.dim-metadata {}",
        bit(dim_left.plain_is_equal(&dim_right))
    );

    let id_equal_left = multi_id(&left_ctx, "{ [x, y] }");
    let id_equal_right = multi_id(&left_ctx, "{ [x, y] }");
    println!(
        "multi-id.equal {}",
        bit(id_equal_left.plain_is_equal(&id_equal_right))
    );
    println!(
        "multi-id.count {}",
        bit(id_equal_left.plain_is_equal(&multi_id(&left_ctx, "{ [x] }")))
    );
    println!(
        "multi-id.value {}",
        bit(id_equal_left.plain_is_equal(&multi_id(&left_ctx, "{ [x, z] }")))
    );
    println!(
        "multi-id.cross-anonymous {}",
        bit(multi_id(&left_ctx, "{ [x, y] }").plain_is_equal(&multi_id(&right_ctx, "{ [x, y] }")))
    );
    println!(
        "multi-id.cross-named {}",
        bit(multi_id(&left_ctx, "{ A[x, y] }").plain_is_equal(&multi_id(&right_ctx, "{ A[x, y] }")))
    );
    let shared = Id::with_fresh_user(&left_ctx, "x", 7_u8);
    let shared_left = multi_id(&left_ctx, "{ [x] }").set_at(0, shared.clone());
    let shared_right = multi_id(&left_ctx, "{ [x] }").set_at(0, shared);
    println!(
        "multi-id.shared-payload {}",
        bit(shared_left.plain_is_equal(&shared_right))
    );
    let distinct_left =
        multi_id(&left_ctx, "{ [x] }").set_at(0, Id::with_fresh_user(&left_ctx, "x", 7_u8));
    let distinct_right =
        multi_id(&left_ctx, "{ [x] }").set_at(0, Id::with_fresh_user(&left_ctx, "x", 7_u8));
    println!(
        "multi-id.distinct-payload {}",
        bit(distinct_left.plain_is_equal(&distinct_right))
    );

    print_set_space(
        "space.add-zero-name",
        Space::parse(&left_ctx, "{ S[i] }")
            .unwrap()
            .add_dims(SpaceDim::Set, 0),
    );
    print_set_space(
        "space.add-zero-wrap",
        Space::parse(&left_ctx, "{ [A[i] -> B[j]] }")
            .unwrap()
            .add_dims(SpaceDim::Set, 0),
    );
    print_set_space(
        "space.add-one",
        Space::parse(&left_ctx, "{ S[i] }")
            .unwrap()
            .add_dims(SpaceDim::Set, 1),
    );
    print_set_space(
        "space.insert-zero-invalid-pos",
        Space::parse(&left_ctx, "{ S[i] }")
            .unwrap()
            .insert_dims(SpaceDim::Set, usize::MAX, 0),
    );
    print_set_space(
        "space.insert-one",
        Space::parse(&left_ctx, "{ S[a, b] }")
            .unwrap()
            .insert_dims(SpaceDim::Set, 1, 1),
    );
    print_set_space(
        "space.drop-zero-invalid-pos",
        Space::parse(&left_ctx, "{ S[i] }")
            .unwrap()
            .drop_dims(SpaceDim::Set, usize::MAX..usize::MAX),
    );
    print_set_space(
        "space.drop-one",
        Space::parse(&left_ctx, "{ S[a, b, c] }")
            .unwrap()
            .drop_dims(SpaceDim::Set, 1..2),
    );
    print_map_space(
        "space.move-zero-invalid-pos",
        Space::parse(&left_ctx, "{ D[i] -> R[j] }")
            .unwrap()
            .move_dims((SpaceDim::Out, usize::MAX), (SpaceDim::In, usize::MAX), 0),
    );
    print_set_space(
        "space.move-same-position",
        Space::parse(&left_ctx, "{ S[a, b] }").unwrap().move_dims(
            (SpaceDim::Set, 0),
            (SpaceDim::Set, 0),
            1,
        ),
    );
    print_map_space(
        "space.move-param-to-in",
        Space::parse(&left_ctx, "[p, q] -> { D[i] -> R[j] }")
            .unwrap()
            .move_dims((SpaceDim::In, 1), (SpaceDim::Param, 0), 1),
    );
    print_map_space(
        "space.move-out-to-in",
        Space::parse(&left_ctx, "{ D[a] -> R[b, c] }")
            .unwrap()
            .move_dims((SpaceDim::In, 1), (SpaceDim::Out, 0), 1),
    );

    print_vec(
        "vec.insert-zero-invalid-pos",
        test_vec(&left_ctx).insert_zeros(usize::MAX, 0),
    );
    print_vec("vec.insert-two", test_vec(&left_ctx).insert_zeros(1, 2));
    print_vec(
        "vec.drop-zero-invalid-pos",
        test_vec(&left_ctx).drop(usize::MAX..usize::MAX),
    );
    print_vec("vec.drop-two", test_vec(&left_ctx).drop(1..3));
    print_vec_result(
        "vec.move-zero-invalid-pos",
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            test_vec(&left_ctx).move_elements(usize::MAX, usize::MAX..usize::MAX)
        })),
    );
    print_vec("vec.move-two", test_vec(&left_ctx).move_elements(0, 2..4));

    print_mat_result(
        "mat.insert-rows-zero-invalid-pos",
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            test_mat(&left_ctx).insert_zero_rows(usize::MAX, 0)
        })),
    );
    print_mat_result(
        "mat.insert-cols-zero-invalid-pos",
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            test_mat(&left_ctx).insert_zero_cols(usize::MAX, 0)
        })),
    );
    print_mat("mat.insert-row", test_mat(&left_ctx).insert_zero_rows(1, 1));
    print_mat("mat.insert-col", test_mat(&left_ctx).insert_zero_cols(1, 1));
    print_mat("mat.add-rows-zero", test_mat(&left_ctx).append_zero_rows(0));
    print_mat("mat.add-row", test_mat(&left_ctx).append_zero_rows(1));
    print_mat("mat.add-cols-zero", test_mat(&left_ctx).append_zero_cols(0));
    print_mat("mat.add-col", test_mat(&left_ctx).append_zero_cols(1));
    print_mat(
        "mat.drop-cols-zero-invalid-pos",
        test_mat(&left_ctx).drop_cols(usize::MAX..usize::MAX),
    );
    print_mat("mat.drop-col", test_mat(&left_ctx).drop_cols(1..2));
    print_mat_result(
        "mat.drop-rows-zero-invalid-pos",
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            test_mat(&left_ctx).drop_rows(usize::MAX..usize::MAX)
        })),
    );
    print_mat("mat.drop-row", test_mat(&left_ctx).drop_rows(1..2));
    print_mat(
        "mat.move-zero-invalid-pos",
        test_mat(&left_ctx).move_cols(usize::MAX, usize::MAX..usize::MAX),
    );
    print_mat(
        "mat.move-same-invalid-range",
        test_mat(&left_ctx).move_cols(9, 9..29),
    );
    print_mat("mat.move-two", test_mat(&left_ctx).move_cols(0, 2..4));

    print_local_space(
        "local.insert-zero-anonymous-invalid-pos",
        LocalSpace::from(Space::parse(&left_ctx, "{ [i] }").unwrap()).insert_dims(
            LocalSpaceDim::Set,
            usize::MAX,
            0,
        ),
    );
    print_local_result(
        "local.insert-zero-named-invalid-pos",
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            LocalSpace::from(Space::parse(&left_ctx, "{ S[i] }").unwrap()).insert_dims(
                LocalSpaceDim::Set,
                usize::MAX,
                0,
            )
        })),
    );
    print_local_space(
        "local.insert-zero-named-valid",
        LocalSpace::from(Space::parse(&left_ctx, "{ S[i] }").unwrap()).insert_dims(
            LocalSpaceDim::Set,
            0,
            0,
        ),
    );
    print_local_space(
        "local.insert-one",
        LocalSpace::from(Space::parse(&left_ctx, "{ S[a, b] }").unwrap()).insert_dims(
            LocalSpaceDim::Set,
            1,
            1,
        ),
    );
    print_local_space(
        "local.add-zero-named",
        LocalSpace::from(Space::parse(&left_ctx, "{ S[i] }").unwrap())
            .add_dims(LocalSpaceDim::Set, 0),
    );
    print_local_space(
        "local.add-one",
        LocalSpace::from(Space::parse(&left_ctx, "{ S[i] }").unwrap())
            .add_dims(LocalSpaceDim::Set, 1),
    );
    print_local_space(
        "local.drop-zero-anonymous-invalid-pos",
        LocalSpace::from(Space::parse(&left_ctx, "{ [i] }").unwrap())
            .drop_dims(LocalSpaceDim::Set, usize::MAX..usize::MAX),
    );
    print_local_result(
        "local.drop-zero-named-invalid-pos",
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            LocalSpace::from(Space::parse(&left_ctx, "{ S[i] }").unwrap())
                .drop_dims(LocalSpaceDim::Set, usize::MAX..usize::MAX)
        })),
    );
    print_local_space(
        "local.drop-zero-named-valid",
        LocalSpace::from(Space::parse(&left_ctx, "{ S[i] }").unwrap())
            .drop_dims(LocalSpaceDim::Set, 0..0),
    );
    print_local_space(
        "local.drop-one",
        LocalSpace::from(Space::parse(&left_ctx, "{ S[a, b] }").unwrap())
            .drop_dims(LocalSpaceDim::Set, 1..2),
    );

    let multi = multi_val(&left_ctx, "[p] -> { S[1, 2] }");
    println!(
        "multi-val.involves-zero-invalid-pos {}",
        bit(multi.involves_dims(SpaceDim::Param, usize::MAX..usize::MAX))
    );
    print_multi_val_value(
        "multi-val.insert-zero-invalid-pos",
        multi.clone().insert_params(usize::MAX, 0),
    );
    print_multi_val_value("multi-val.insert-one", multi.clone().insert_params(0, 1));
    print_multi_val_value("multi-val.add-zero", multi.clone().add_params(0));
    print_multi_val_value("multi-val.add-one", multi.clone().add_params(1));
    print_multi_val_result(
        "multi-val.drop-zero-invalid-pos",
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            multi.clone().project_out_params(usize::MAX..usize::MAX)
        })),
    );
    print_multi_val_value(
        "multi-val.drop-output-zero",
        multi.clone().project_out_range(0..0),
    );
    print_multi_val_value("multi-val.drop-output-one", multi.project_out_range(0..1));
}
