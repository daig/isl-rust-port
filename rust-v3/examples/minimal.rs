//! Build a model programmatically, then run dependence analysis, scheduling,
//! and C code generation on a parsed loop.
//!
//! Run: `cargo run --manifest-path rust-v3/Cargo.toml --example minimal`

use isl::{
    Aff, AstBuild, BasicSet, Constraint, Context, LocalSpace, PwAff, Schedule, ScheduleConstraints,
    Set, SetSpace, SpaceDim, SpaceTuple, UnionAccessInfo, UnionSet,
};

fn main() {
    let ctx = Context::new();
    build_model(&ctx);
    print_loop(&ctx);
}

fn build_model(ctx: &Context) {
    // --- space: 1 parameter n, set tuple S[i, j] -------------------------
    // Parameters that participate in unions must be identified by Id, not
    // only by a display name: UnionSet aligns members by parameter identity.
    let n = ctx.id("n");
    let space = ctx
        .set_space(1, 2)
        .set_dim_id(SpaceDim::Param, 0, n.clone())
        .set_tuple_name(SpaceTuple::Set, "S")
        .set_dim_name(SpaceDim::Set, 0, "i")
        .set_dim_name(SpaceDim::Set, 1, "j");
    let set_space = SetSpace::try_from_space(space).expect("set-shaped");
    let local = LocalSpace::from(set_space.clone().into_space());

    // Constraint row layout for a set local space:
    //   [ constant, params..., set dims..., local divs... ]
    // here: [ c, n, i, j ]
    //
    // An inequality row is the nonnegative form  expr >= 0.
    let n_ge_0 = Constraint::inequality(local.clone(), ctx.int_vec([0, 1, 0, 0])); // n >= 0
    let i_ge_0 = Constraint::inequality(local.clone(), ctx.int_vec([0, 0, 1, 0])); // i >= 0
    let i_lt_n = Constraint::inequality(local.clone(), ctx.int_vec([-1, 1, -1, 0])); // n-i-1 >= 0
    let j_eq_i = Constraint::equality(local.clone(), ctx.int_vec([0, 0, 1, -1])); // i - j == 0

    let basic = BasicSet::from_constraints(local.clone(), vec![n_ge_0, i_ge_0, i_lt_n, j_eq_i]);
    let set = Set::from_basic_set(basic);

    // --- affine over the same domain: (1 + 3*i) / 2 ----------------------
    let aff = Aff::from_coefficients(local, 2_i64, ctx.int_vec([1, 0, 3, 0]));
    let pw = PwAff::from_aff(aff);

    // --- schedule tree rooted on a one-member union domain --------------
    let params = ctx.params_space(1).set_dim_id(SpaceDim::Param, 0, n);
    let domain = UnionSet::empty(params).add_set(set.clone());
    let schedule = Schedule::from_domain(domain);
    let root_kind = schedule.root().kind();

    let summary = Summary {
        params: set.space().n_param(),
        set_dims: set.space().dim(SpaceDim::Set).unwrap_or(0),
        tuple_name: set
            .space()
            .tuple_name(SpaceTuple::Set)
            .unwrap_or("?")
            .to_owned(),
        n_basic: set.n_basic_set(),
        n_eq: set.basic_sets().next().map_or(0, |b| b.n_equality()),
        n_ineq: set.basic_sets().next().map_or(0, |b| b.n_inequality()),
        pw_pieces: pw.len(),
        schedule_root: format!("{root_kind:?}"),
        sample_val: (ctx.val(40) + ctx.val_fraction(4, 2)).to_i64(),
    };

    println!(
        "set {name}[*,*] : {p} param(s), {d} dim(s); \
         {b} basic set(s) with {eq} eq + {ineq} ineq; \
         pw-aff pieces={pw}; schedule root={root}; 40+2={val:?}",
        name = summary.tuple_name,
        p = summary.params,
        d = summary.set_dims,
        b = summary.n_basic,
        eq = summary.n_eq,
        ineq = summary.n_ineq,
        pw = summary.pw_pieces,
        root = summary.schedule_root,
        val = summary.sample_val,
    );
}

fn print_loop(ctx: &Context) {
    let domain = ctx.read_union_set("[N] -> { Update[i] : 1 <= i < N }");
    let reads = ctx.read_union_map("[N] -> { Update[i] -> A[i - 1] : 1 <= i < N }");
    let writes = ctx.read_union_map("[N] -> { Update[i] -> A[i] : 1 <= i < N }");
    let order = ctx.read_union_map("[N] -> { Update[i] -> [i] }");

    let flow = UnionAccessInfo::from_sink(reads)
        .set_must_source(writes)
        .set_schedule_map(order)
        .compute_flow();
    let schedule = ScheduleConstraints::on_domain(domain)
        .set_validity(flow.must_dependence().clone())
        .compute_schedule();
    let ast = AstBuild::new(ctx).node_from_schedule(schedule);
    println!("{}", ast.to_c_str());
}

struct Summary {
    params: usize,
    set_dims: usize,
    tuple_name: String,
    n_basic: usize,
    n_eq: usize,
    n_ineq: usize,
    pw_pieces: usize,
    schedule_root: String,
    sample_val: Option<i64>,
}
