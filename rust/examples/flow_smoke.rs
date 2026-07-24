use isl::{Context, UnionAccessInfo, UnionMap};

fn main() {
    let ctx = Context::new();
    let writes: UnionMap = ctx.parse("{ S[i] -> A[i] : 0 <= i < 4 }").unwrap();
    let reads: UnionMap = ctx.parse("{ T[i] -> A[i - 1] : 1 <= i < 4 }").unwrap();
    let schedule: UnionMap = ctx
        .parse("{ S[i] -> [2 * i]; T[i] -> [2 * i + 1] }")
        .unwrap();

    let flow = UnionAccessInfo::from_sink(reads)
        .set_must_source(writes)
        .set_schedule_map(schedule)
        .compute_flow();
    let expected: UnionMap = ctx
        .parse("{ S[i] -> T[j] : j = i + 1 and 0 <= i < 3 }")
        .unwrap();
    assert!(flow.must_dependence().is_equal(&expected));
    assert!(flow.may_dependence().is_empty());

    assert!(flow.must_no_source().is_empty());

    let repeated_writes: UnionMap = ctx.parse("{ W[i] -> A[0] : 0 <= i <= 3 }").unwrap();
    let final_read: UnionMap = ctx.parse("{ R[] -> A[0] }").unwrap();
    let serial: UnionMap = ctx
        .parse("{ W[i] -> [i] : 0 <= i <= 3; R[] -> [4] }")
        .unwrap();
    let latest = UnionAccessInfo::from_sink(final_read)
        .set_must_source(repeated_writes)
        .set_schedule_map(serial)
        .compute_flow()
        .must_dependence();
    let expected_latest: UnionMap = ctx.parse("{ W[3] -> R[] }").unwrap();
    assert!(latest.is_equal(&expected_latest));

    let source: UnionMap = ctx.parse("{ W[] -> A[0] }").unwrap();
    let kill: UnionMap = ctx.parse("{ K[] -> A[0] }").unwrap();
    let sink: UnionMap = ctx.parse("{ R[] -> A[0] }").unwrap();
    let schedule: UnionMap = ctx.parse("{ W[] -> [0]; K[] -> [1]; R[] -> [2] }").unwrap();
    let killed = UnionAccessInfo::from_sink(sink)
        .set_must_source(source)
        .set_kill(kill)
        .set_schedule_map(schedule)
        .compute_flow();
    assert!(killed.must_dependence().is_empty());
    assert!(!killed.must_no_source().is_empty());
}
