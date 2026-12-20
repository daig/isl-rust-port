//! Construct a parameterized set, then schedule a loop with a flow dependence.

use isl::{
    Aff, AstBuild, BasicSet, Constraint, Context, IdMap, IslResult, LocalSpace,
    ScheduleConstraints, Set, SetDim, UnionAccessInfo,
};

fn main() -> IslResult<()> {
    let ctx = Context::new();
    let mut labels = IdMap::default();
    let statement = labels.bind(&ctx, "S", "iteration domain");
    let space = ctx
        .set_space(1, 1)
        .set_tuple_id(&statement)
        .set_param_id(0, ctx.id("n"))
        .set_dim_name(SetDim::Set, 0, "i");
    let local = LocalSpace::from(space);
    let i = Aff::var_on_domain(local.clone(), SetDim::Set, 0);
    let n = Aff::var_on_domain(local.clone(), SetDim::Param, 0);
    // Each inequality requires its affine expression to be nonnegative.
    let bounds = vec![
        Constraint::inequality_from_aff(2 * &i + &n - 1),
        Constraint::inequality_from_aff(&n - &i - 1),
    ];
    let domain = Set::from_basic_set(BasicSet::from_constraints(local, bounds));
    println!("{} = {}", labels.get(&statement).unwrap(), domain.to_str()?);

    ctx.with_max_operations(1_000_000, print_loop)
}

fn print_loop(ctx: &Context) -> IslResult<()> {
    let domain = ctx.read_union_set("[N] -> { Update[i] : 1 <= i < N }")?;
    let reads = ctx.read_union_map("[N] -> { Update[i] -> A[i - 1] : 1 <= i < N }")?;
    let writes = ctx.read_union_map("[N] -> { Update[i] -> A[i] : 1 <= i < N }")?;
    let order = ctx.read_union_map("[N] -> { Update[i] -> [i] }")?;

    // Each iteration reads the element written by its predecessor.
    let flow = UnionAccessInfo::from_sink(reads)
        .set_must_source(writes)
        .set_schedule_map(order)
        .compute_flow()?;
    let schedule = ScheduleConstraints::on_domain(domain)
        .set_validity(flow.must_dependence())
        .compute_schedule()?;
    let ast = AstBuild::new(ctx).node_from_schedule(schedule)?;
    println!("{}", ast.to_c_str()?);
    Ok(())
}
