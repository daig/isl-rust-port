#![cfg(any())]
// Phase 2 closure is revoked. This former positive client remains disabled until
// every exposed Phase-2 row has exact C/Rust evidence.

use isl::low_level::{equality_from_aff, inequality_from_aff};
use isl::{
    Aff, AffCoeffDim, Anonymous, BasicMap, BasicMapDim, BasicSet, BasicSetDim, Constraint, Context,
    Dyn, FixedBox, LocalSpaceDim, Map, MapDim, MultiAff, Pair, Point, Set, SetDim, StrideInfo,
};

#[test]
fn external_phase2_core_representations_work_together() {
    let context = Context::new();

    let affine = Aff::parse(&context, "[n] -> { A[i] -> [(floor((i + n)/2) + 1/3)] }").unwrap();
    assert_eq!(affine.dim(AffCoeffDim::Div), 1);
    let affine_roundtrip = Aff::parse(&context, &affine.to_string()).unwrap();
    assert!(affine.plain_is_equal(&affine_roundtrip));

    let multi = MultiAff::from(affine.clone());
    let graph = match multi.clone().try_into_basic_map() {
        Ok(graph) => graph,
        Err(_) => panic!("one affine component must form a basic graph"),
    };
    assert_eq!(graph.dim(BasicMapDim::Out), 1);
    assert_eq!(multi.component(0).dim(AffCoeffDim::Div), 1);

    let equality: Constraint = equality_from_aff(affine.clone().sub(affine.clone()));
    let basic_from_constraint = match BasicSet::try_from(equality) {
        Ok(set) => set,
        Err(_) => panic!("set-shaped affine equality must form a basic set"),
    };
    assert_eq!(basic_from_constraint.dim(BasicSetDim::Set), 1);
    let inequality = inequality_from_aff(affine.clone());
    assert!(!inequality.is_equality());

    let point = Point::zero(affine.domain_space()).set_coordinate(SetDim::Set, 0, 4);
    let point_set: Set = point.clone().into();
    assert_eq!(point.coordinate(SetDim::Set, 0).to_string(), "4");
    assert_eq!(
        point_set
            .plain_fixed_value(SetDim::Set, 0)
            .unwrap()
            .to_string(),
        "4"
    );

    let bounded = Set::parse(&context, "[n] -> { A[i] : 0 <= i <= n }").unwrap();
    let singleton = Set::parse(&context, "[n] -> { A[i] : i = 4 }").unwrap();
    let union = bounded.clone().union(singleton);
    assert_eq!(union.to_string().matches("A[").count(), 2);
    let identity = bounded.clone().identity();
    assert_eq!(identity.dim(MapDim::In), 1);
    assert_eq!(identity.dim(MapDim::Out), 1);
    let product: Set<Pair<Dyn, Dyn>> = bounded.clone().product(bounded.clone());
    assert_eq!(product.dim(SetDim::Set), 2);

    let relation = Map::parse(&context, "[n] -> { A[i] -> B[j] : j = floor((i + n)/2) }").unwrap();
    assert!(relation.plain_is_single_valued());
    let reversed = relation.clone().reverse();
    assert_eq!(reversed.dim(MapDim::In), 1);
    assert_eq!(relation.clone().domain().dim(SetDim::Set), 1);
    assert_eq!(relation.clone().range().dim(SetDim::Set), 1);
    assert_eq!(relation.clone().floor_div(2).dim(MapDim::Out), 1);
    let basic_relation: BasicMap<Dyn, Anonymous> = graph;
    assert_eq!(basic_relation.constraints().len(), 1);

    let local = affine.domain_local_space();
    assert_eq!(local.dim(LocalSpaceDim::Div), 1);
    assert_eq!(local.div(0).dim(AffCoeffDim::Div), 1);
    assert_eq!(local.lifting().dim(BasicMapDim::Out), 2);

    let _: Option<FixedBox<Anonymous, Dyn>> = None;
    let _: Option<StrideInfo<Dyn>> = None;
}
