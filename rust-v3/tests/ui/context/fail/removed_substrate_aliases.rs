use isl::{BasicMap, Context, LocalSpace, MapSpace, SpaceDim};

fn main() {
    Context::with(|ctx| {
        let _ = ctx.int_vec_zero(1);
        let _ = ctx.int_mat_zero(1, 1);
        let map_space =
            MapSpace::try_from_space(ctx.map_space(0, 1, 1)).expect("map-shaped space");
        let map = BasicMap::universe(map_space);
        let _ = map.local_div(0);


        let local = LocalSpace::from(ctx.set_space(0, 1));
        let _ = local.dim(SpaceDim::Set);
        let _ = local.clone().insert_dims(SpaceDim::Set, 0, 1);
        let _ = local.clone().drop_dims(SpaceDim::Set, 0..1);
        let _ = local
            .clone()
            .move_dims(SpaceDim::Set, 0, SpaceDim::Set, 0, 1);
        let _ = local.div_matrix_i64();
        let _ = local.plain_is_equal(&local);

        let vector = ctx.int_vec([1, 2]);
        let _ = vector.get(0);
        let _ = vector.clone().set(0, 3);
        let _ = vector.clone().insert(0, 1);
        let _ = vector.remove(0, 1);

        let matrix = ctx.int_mat(vec![vec![1, 2]]);
        let _ = matrix.columns();
        let _ = matrix.get(0, 0);
        let _ = matrix.clone().set(0, 0, 3);
        let _ = matrix.plain_is_equal(&matrix);
    });
}
