use isl::{AstBuild, Context, ScheduleConstraints, UnionSet};

fn main() {
    let ctx = Context::new();
    let domain: UnionSet = ctx
        .parse("[N] -> { S[i] : 0 <= i < N; T[i] : 0 <= i < N }")
        .unwrap();
    let schedule = ScheduleConstraints::on_domain(domain)
        .compute_schedule()
        .unwrap();
    let body = AstBuild::new(&ctx)
        .node_from_schedule(schedule)
        .to_c_string();
    println!("void S(long);\nvoid T(long);\nvoid generated(long N) {{\n{body}}}");
}
