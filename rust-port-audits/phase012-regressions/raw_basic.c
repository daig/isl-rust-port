#include "isl_map_private.h"
#include "isl_local_space_private.h"
#include "isl_mat_private.h"
#include <isl/constraint.h>

isl_basic_map *phase012_raw_adversarial_basic_map(isl_ctx *ctx)
{
	isl_basic_map *bmap = isl_basic_map_alloc_space(
		isl_space_read_from_str(ctx, "{ D[i] -> R[j] }"), 0, 2, 0);
	int first = isl_basic_map_alloc_equality(bmap);
	int second = isl_basic_map_alloc_equality(bmap);

	isl_int_set_si(bmap->eq[first][0], 0);
	isl_int_set_si(bmap->eq[first][1], 1);
	isl_int_set_si(bmap->eq[first][2], 1);
	isl_int_set_si(bmap->eq[second][0], -7);
	isl_int_set_si(bmap->eq[second][1], 0);
	isl_int_set_si(bmap->eq[second][2], 1);

	return bmap;
}

void *phase012_raw_mixed_div_basic_set(isl_ctx *ctx)
{
	isl_basic_map *bmap = isl_basic_map_alloc_space(
		isl_space_read_from_str(ctx, "{ S[i] }"), 2, 0, 0);
	int known = isl_basic_map_alloc_div(bmap);
	int unknown = isl_basic_map_alloc_div(bmap);
	int col;

	for (col = 0; col < 5; ++col) {
		isl_int_set_si(bmap->div[known][col], 0);
		isl_int_set_si(bmap->div[unknown][col], 0);
	}
	isl_int_set_si(bmap->div[known][0], 2);
	isl_int_set_si(bmap->div[known][2], 1);

	return bmap;
}

void *phase012_raw_unknown_div_coeff_basic_set(isl_ctx *ctx)
{
	isl_basic_map *bmap = isl_basic_map_alloc_space(
		isl_space_read_from_str(ctx, "{ S[i] }"), 1, 0, 0);
	int unknown = isl_basic_map_alloc_div(bmap);
	int col;

	for (col = 0; col < 4; ++col)
		isl_int_set_si(bmap->div[unknown][col], 0);
	isl_int_set_si(bmap->div[unknown][2], 1);

	return bmap;
}

isl_basic_map *phase012_raw_single_valued_div_map(isl_ctx *ctx)
{
	isl_mat *div = isl_mat_alloc(ctx, 1, 5);
	isl_local_space *local;
	isl_constraint *constraint;
	int col;

	for (col = 0; col < 5; ++col)
		isl_int_set_si(div->row[0][col], 0);
	isl_int_set_si(div->row[0][0], 2);
	isl_int_set_si(div->row[0][2], 1);
	local = isl_local_space_alloc_div(
		isl_space_read_from_str(ctx, "{ D[i] -> R[j] }"), div);
	constraint = isl_constraint_alloc_equality(local);
	constraint = isl_constraint_set_coefficient_si(
		constraint, isl_dim_out, 0, 1);
	constraint = isl_constraint_set_coefficient_si(
		constraint, isl_dim_div, 0, -1);
	return isl_basic_map_from_constraint(constraint);
}
