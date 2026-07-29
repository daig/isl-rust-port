use isl::{
    Context, MultiVal, ScheduleConstraints, ScheduleNodeKind, UnionAccessInfo, UnionMap, UnionSet,
};

fn main() {
    let ctx = Context::new();
    let domain: UnionSet = ctx
        .parse("{ S[i] : 0 <= i < 4; T[i] : 0 <= i < 4 }")
        .unwrap();
    let validity: UnionMap = ctx.parse("{ S[i] -> T[i] : 0 <= i < 4 }").unwrap();
    let schedule = ScheduleConstraints::on_domain(domain.clone())
        .set_validity(validity)
        .compute_schedule()
        .unwrap();

    assert!(schedule.domain().is_equal(&domain));
    let writes: UnionMap = ctx.parse("{ S[i] -> A[i] : 0 <= i < 4 }").unwrap();
    let reads: UnionMap = ctx.parse("{ T[i] -> A[i] : 0 <= i < 4 }").unwrap();
    let dependence = UnionAccessInfo::from_sink(reads)
        .set_must_source(writes)
        .set_schedule(schedule.clone())
        .compute_flow()
        .must_dependence();
    let expected: UnionMap = ctx.parse("{ S[i] -> T[i] : 0 <= i < 4 }").unwrap();
    assert!(dependence.is_equal(&expected));
    assert_eq!(schedule.root().kind(), ScheduleNodeKind::Domain);
    let band = schedule.root().first_child();
    assert_eq!(band.kind(), ScheduleNodeKind::Band);
    assert_eq!(band.band_members(), 2);
    assert_eq!(band.as_band().unwrap().n_members(), 2);
    assert_eq!(band.clone().descendants().count(), 1);

    let tile_sizes: MultiVal = ctx.parse("[2, 4]").unwrap();
    let tiled = band
        .try_into_band()
        .unwrap()
        .set_permutable(true)
        .set_member_coincident(1, true)
        .tile(tile_sizes)
        .into_node();
    assert!(tiled.band_permutable());
    assert!(tiled.band_member_coincident(1));

    let split = tiled.split(1);
    assert_eq!(split.band_members(), 1);
    assert_eq!(split.clone().first_child().band_members(), 1);

    let filtered = split.insert_filter(domain);
    assert_eq!(filtered.kind(), ScheduleNodeKind::Filter);
    assert_eq!(
        filtered.clone().first_child().kind(),
        ScheduleNodeKind::Band
    );
    assert_eq!(filtered.clone().delete().kind(), ScheduleNodeKind::Band);
}
