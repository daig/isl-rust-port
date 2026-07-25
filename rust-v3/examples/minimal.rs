//! Minimal complete usage of the current `isl` data-model API.
//!
//! What this shows (and only this):
//! 1. open a branded context
//! 2. name a set space `{ S[i,j] : n }`
//! 3. build the basic set `n >= 0 and 0 <= i < n and j = i`
//! 4. wrap it as a disjunctive `Set`
//! 5. build the affine `2*i + 1` and a one-piece `PwAff`
//! 6. put the set in a `UnionSet` / `Schedule`
//! 7. return only context-free data
//!
//! Run: `cargo run --manifest-path rust-v3/Cargo.toml --example minimal`

use isl::{
    Aff, BasicSet, Constraint, Context, Dyn, LocalSpace, PwAff, Schedule, Set, SetSpace, SpaceDim,
    SpaceTuple, UnionSet,
};

fn main() {
    let summary = Context::with(|ctx| {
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
        let set_space = SetSpace::<Dyn>::try_from_space(space).expect("set-shaped");
        let local = LocalSpace::from_space(set_space.clone().into_space());

        // Constraint row layout for a set local space:
        //   [ constant, params..., set dims..., local divs... ]
        // here: [ c, n, i, j ]
        //
        // An inequality row is the nonnegative form  expr >= 0.
        let n_ge_0 = Constraint::inequality(local.clone(), ctx.int_vec([0, 1, 0, 0])); // n >= 0
        let i_ge_0 = Constraint::inequality(local.clone(), ctx.int_vec([0, 0, 1, 0])); // i >= 0
        let i_lt_n = Constraint::inequality(local.clone(), ctx.int_vec([-1, 1, -1, 0])); // n-i-1 >= 0
        let j_eq_i = Constraint::equality(local.clone(), ctx.int_vec([0, 0, 1, -1])); // i - j == 0

        let basic = BasicSet::<Dyn>::from_constraints(
            local.clone(),
            vec![n_ge_0, i_ge_0, i_lt_n, j_eq_i],
        );
        let set = Set::from_basic_set(basic);

        // --- affine over the same domain: (1 + 3*i) / 2 ----------------------
        let aff = Aff::<Dyn>::from_coefficients(local, 2_i64, ctx.int_vec([1, 0, 3, 0]));
        let pw = PwAff::from_aff(aff);

        // --- schedule tree rooted on a one-member union domain --------------
        let params = ctx.params_space(1).set_dim_id(SpaceDim::Param, 0, n);
        let domain = UnionSet::<Dyn>::empty(params).add_set(set.clone());
        let schedule = Schedule::from_domain(domain);
        let root_kind = schedule.root().kind();

        // Only context-free data may leave Context::with.
        Summary {
            params: set.space().n_param(),
            set_dims: set.space().dim(SpaceDim::Set).unwrap_or(0),
            tuple_name: set
                .space()
                .tuple_name(SpaceTuple::Set)
                .unwrap_or("?")
                .to_owned(),
            n_basic: set.n_basic_set(),
            n_eq: set.basic_sets().next().map(|b| b.n_equality()).unwrap_or(0),
            n_ineq: set
                .basic_sets()
                .next()
                .map(|b| b.n_inequality())
                .unwrap_or(0),
            pw_pieces: pw.len(),
            schedule_root: format!("{root_kind:?}"),
            sample_val: (ctx.val(40) + ctx.val_fraction(4, 2)).to_i64(),
        }
    });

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
