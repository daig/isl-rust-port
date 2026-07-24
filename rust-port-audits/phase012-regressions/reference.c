#include <isl/aff.h>
#include <isl/constraint.h>
#include <isl/ctx.h>
#include <isl/id.h>
#include <isl/local_space.h>
#include <isl/map.h>
#include <isl/mat.h>
#include <isl/options.h>
#include <isl/point.h>
#include <isl/set.h>
#include <isl/space.h>
#include <isl/val.h>
#include <isl/vec.h>

#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

isl_basic_map *isl_basic_map_set_rational(isl_basic_map *bmap);
isl_basic_set *isl_basic_set_set_rational(isl_basic_set *bset);
isl_basic_map *phase012_raw_adversarial_basic_map(isl_ctx *ctx);
isl_basic_map *phase012_raw_single_valued_div_map(isl_ctx *ctx);
void *phase012_raw_mixed_div_basic_set(isl_ctx *ctx);
void *phase012_raw_unknown_div_coeff_basic_set(isl_ctx *ctx);

static isl_multi_val *multi_val(isl_ctx *ctx, const char *text)
{
	return isl_multi_val_read_from_str(ctx, text);
}

static isl_multi_id *multi_id(isl_ctx *ctx, const char *text)
{
	return isl_multi_id_read_from_str(ctx, text);
}

static isl_aff *aff(isl_ctx *ctx, const char *text)
{
	return isl_aff_read_from_str(ctx, text);
}

static void print_aff_value(const char *label, isl_aff *value)
{
	char *text;

	if (!value) {
		printf("%s error\n", label);
		return;
	}
	text = isl_aff_to_str(value);
	printf("%s %s\n", label, text);
	free(text);
	isl_aff_free(value);
}

static void print_constraint_value(const char *label, isl_constraint *value)
{
	isl_printer *printer;
	char *text;

	if (!value) {
		printf("%s error\n", label);
		return;
	}
	printer = isl_printer_to_str(isl_constraint_get_ctx(value));
	printer = isl_printer_print_constraint(printer, value);
	text = isl_printer_get_str(printer);
	printf("%s %s\n", label, text);
	free(text);
	isl_printer_free(printer);
	isl_constraint_free(value);
}

static int sign_int(int value)
{
	return (value > 0) - (value < 0);
}

static void print_point_value(const char *label, isl_point *value)
{
	char *text;

	if (!value) {
		printf("%s error\n", label);
		return;
	}
	text = isl_point_to_str(value);
	printf("%s %s\n", label, text);
	free(text);
	isl_point_free(value);
}

static isl_basic_set *basic_set(isl_ctx *ctx, const char *text)
{
	return isl_basic_set_read_from_str(ctx, text);
}

static isl_basic_map *basic_map(isl_ctx *ctx, const char *text)
{
	return isl_basic_map_read_from_str(ctx, text);
}

static void print_basic_set_value(const char *label, isl_basic_set *value)
{
	char *text;

	if (!value) {
		printf("%s error\n", label);
		return;
	}
	text = isl_basic_set_to_str(value);
	printf("%s %s\n", label, text);
	free(text);
	isl_basic_set_free(value);
}

static void print_basic_map_value(const char *label, isl_basic_map *value)
{
	char *text;

	if (!value) {
		printf("%s error\n", label);
		return;
	}
	text = isl_basic_map_to_str(value);
	printf("%s %s\n", label, text);
	free(text);
	isl_basic_map_free(value);
}

static void print_set_value(const char *label, isl_set *value)
{
	char *text;

	if (!value) {
		printf("%s error\n", label);
		return;
	}
	text = isl_set_to_str(value);
	printf("%s %s\n", label, text);
	free(text);
	isl_set_free(value);
}

static void print_map_value(const char *label, isl_map *value)
{
	char *text;

	if (!value) {
		printf("%s error\n", label);
		return;
	}
	text = isl_map_to_str(value);
	printf("%s %s\n", label, text);
	free(text);
	isl_map_free(value);
}

struct constraint_sequence {
	int first;
};

static isl_stat print_constraint_item(isl_constraint *constraint, void *user)
{
	struct constraint_sequence *sequence = user;
	isl_printer *printer;
	char *text;

	printer = isl_printer_to_str(isl_constraint_get_ctx(constraint));
	printer = isl_printer_print_constraint(printer, constraint);
	text = isl_printer_get_str(printer);
	if (!sequence->first)
		printf(";");
	printf("%s", text);
	sequence->first = 0;
	free(text);
	isl_printer_free(printer);
	isl_constraint_free(constraint);
	return isl_stat_ok;
}

static void print_basic_set_constraints(const char *label,
	isl_basic_set *value)
{
	struct constraint_sequence sequence = { 1 };

	printf("%s [", label);
	isl_basic_set_foreach_constraint(value, &print_constraint_item, &sequence);
	printf("]\n");
	isl_basic_set_free(value);
}

static void print_basic_map_constraints(const char *label,
	isl_basic_map *value)
{
	struct constraint_sequence sequence = { 1 };

	printf("%s [", label);
	isl_basic_map_foreach_constraint(value, &print_constraint_item, &sequence);
	printf("]\n");
	isl_basic_map_free(value);
}

static isl_stat print_basic_set_piece(isl_basic_set *piece, void *user)
{
	struct constraint_sequence *sequence = user;
	char *text = isl_basic_set_to_str(piece);

	if (!sequence->first)
		printf(";");
	printf("%s", text);
	sequence->first = 0;
	free(text);
	isl_basic_set_free(piece);
	return isl_stat_ok;
}

static isl_stat print_basic_map_piece(isl_basic_map *piece, void *user)
{
	struct constraint_sequence *sequence = user;
	char *text = isl_basic_map_to_str(piece);

	if (!sequence->first)
		printf(";");
	printf("%s", text);
	sequence->first = 0;
	free(text);
	isl_basic_map_free(piece);
	return isl_stat_ok;
}

static void print_set_pieces(const char *label, isl_set *value)
{
	struct constraint_sequence sequence = { 1 };

	printf("%s [", label);
	isl_set_foreach_basic_set(value, &print_basic_set_piece, &sequence);
	printf("]\n");
	isl_set_free(value);
}

static void print_map_pieces(const char *label, isl_map *value)
{
	struct constraint_sequence sequence = { 1 };

	printf("%s [", label);
	isl_map_foreach_basic_map(value, &print_basic_map_piece, &sequence);
	printf("]\n");
	isl_map_free(value);
}

static void print_optional_constraint(const char *label, int found,
	isl_constraint *constraint)
{
	if (found > 0)
		print_constraint_value(label, constraint);
	else {
		printf("%s none\n", label);
		isl_constraint_free(constraint);
	}
}

static void print_fixed_value(const char *label, isl_val *value)
{
	char *text = isl_val_to_str(value);

	printf("%s %s\n", label, text);
	free(text);
	isl_val_free(value);
}

static isl_multi_aff *multi_aff(isl_ctx *ctx)
{
	isl_aff_list *list = isl_aff_list_alloc(ctx, 2);

	list = isl_aff_list_add(list,
		aff(ctx, "[p] -> { D[i, j] -> [(i + p)] }"));
	list = isl_aff_list_add(list,
		aff(ctx, "[p] -> { D[i, j] -> [(floor((j + 1)/2))] }"));
	return isl_multi_aff_from_aff_list(
		isl_space_read_from_str(ctx,
			"[p] -> { D[i, j] -> R[x, y] }"), list);
}

static isl_multi_aff *multi_aff_other(isl_ctx *ctx)
{
	isl_aff_list *list = isl_aff_list_alloc(ctx, 2);

	list = isl_aff_list_add(list,
		aff(ctx, "[p] -> { D[i, j] -> [(2i)] }"));
	list = isl_aff_list_add(list,
		aff(ctx, "[p] -> { D[i, j] -> [(j/3)] }"));
	return isl_multi_aff_from_aff_list(
		isl_space_read_from_str(ctx,
			"[p] -> { D[i, j] -> R[x, y] }"), list);
}

static void print_multi_aff_value(const char *label, isl_multi_aff *value)
{
	isl_space *space;
	char *space_text;
	isl_size n;
	int i;

	if (!value) {
		printf("%s error\n", label);
		return;
	}
	space = isl_multi_aff_get_space(value);
	space_text = isl_space_to_str(space);
	isl_space_free(space);
	n = isl_multi_aff_size(value);
	printf("%s space=%s components=[", label, space_text);
	free(space_text);
	for (i = 0; i < n; ++i) {
		isl_aff *component = isl_multi_aff_get_at(value, i);
		char *text = isl_aff_to_str(component);
		if (i)
			printf(";");
		printf("%s", text);
		free(text);
		isl_aff_free(component);
	}
	printf("]\n");
	isl_multi_aff_free(value);
}

static void print_multi_val(const char *label, isl_multi_val *left,
	isl_multi_val *right)
{
	printf("%s %d\n", label, isl_multi_val_plain_is_equal(left, right));
	isl_multi_val_free(left);
	isl_multi_val_free(right);
}

static void print_multi_id(const char *label, isl_multi_id *left,
	isl_multi_id *right)
{
	printf("%s %d\n", label, isl_multi_id_plain_is_equal(left, right));
	isl_multi_id_free(left);
	isl_multi_id_free(right);
}

static void print_multi_id_value(const char *label, isl_multi_id *multi)
{
	char *text = isl_multi_id_to_str(multi);

	printf("%s %s\n", label, text);
	free(text);
	isl_multi_id_free(multi);
}

static void print_dim_names(isl_space *space, enum isl_dim_type type)
{
	isl_size n = isl_space_dim(space, type);
	int i;

	printf("[");
	for (i = 0; i < n; ++i) {
		const char *name;

		if (i)
			printf(",");
		name = isl_space_get_dim_name(space, type, i);
		printf("%s", name ? name : "-");
	}
	printf("]");
}

static void print_set_space(const char *label, isl_space *space)
{
	const char *tuple = isl_space_get_tuple_name(space, isl_dim_set);

	printf("%s tuple=%s wrapping=%d param=", label, tuple ? tuple : "-",
		isl_space_is_wrapping(space));
	print_dim_names(space, isl_dim_param);
	printf(" set=");
	print_dim_names(space, isl_dim_set);
	printf("\n");
	isl_space_free(space);
}

static void print_map_space(const char *label, isl_space *space)
{
	const char *domain = isl_space_get_tuple_name(space, isl_dim_in);
	const char *range = isl_space_get_tuple_name(space, isl_dim_out);

	printf("%s domain=%s range=%s domain-wrapping=%d range-wrapping=%d param=",
		label, domain ? domain : "-", range ? range : "-",
		isl_space_domain_is_wrapping(space),
		isl_space_range_is_wrapping(space));
	print_dim_names(space, isl_dim_param);
	printf(" in=");
	print_dim_names(space, isl_dim_in);
	printf(" out=");
	print_dim_names(space, isl_dim_out);
	printf("\n");
	isl_space_free(space);
}

static void print_space_value(const char *label, isl_space *space)
{
	char *text = isl_space_to_str(space);

	printf("%s %s\n", label, text);
	free(text);
	isl_space_free(space);
}

static isl_vec *test_vec(isl_ctx *ctx)
{
	isl_vec *vec = isl_vec_alloc(ctx, 4);
	int i;

	for (i = 0; i < 4; ++i)
		vec = isl_vec_set_element_si(vec, i, 10 + i);
	return vec;
}

static isl_vec *vec_from(isl_ctx *ctx, const long *values, int n)
{
	isl_vec *vec = isl_vec_zero(ctx, n);
	int i;

	for (i = 0; i < n; ++i)
		vec = isl_vec_set_element_val(vec, i,
				isl_val_int_from_si(ctx, values[i]));
	return vec;
}

static isl_mat *mat_from(isl_ctx *ctx, const long *values, int rows, int cols)
{
	isl_mat *mat = isl_mat_alloc(ctx, rows, cols);
	int row;
	int col;

	for (row = 0; row < rows; ++row)
		for (col = 0; col < cols; ++col)
			mat = isl_mat_set_element_val(mat, row, col,
				isl_val_int_from_si(ctx, values[row * cols + col]));
	return mat;
}

static void print_vec(const char *label, isl_vec *vec)
{
	isl_size n;
	int i;

	if (!vec) {
		printf("%s error\n", label);
		return;
	}
	n = isl_vec_size(vec);
	printf("%s [", label);
	for (i = 0; i < n; ++i) {
		isl_val *value = isl_vec_get_element_val(vec, i);
		if (i)
			printf(",");
		printf("%ld", isl_val_get_num_si(value));
		isl_val_free(value);
	}
	printf("]\n");
	isl_vec_free(vec);
}

static isl_mat *test_mat(isl_ctx *ctx)
{
	isl_mat *mat = isl_mat_alloc(ctx, 2, 4);
	int row;
	int col;

	for (row = 0; row < 2; ++row)
		for (col = 0; col < 4; ++col)
			mat = isl_mat_set_element_si(mat, row, col,
						    10 * (row + 1) + col);
	return mat;
}

static void print_mat(const char *label, isl_mat *mat)
{
	isl_size rows;
	isl_size cols;
	int row;
	int col;

	if (!mat) {
		printf("%s error\n", label);
		return;
	}
	rows = isl_mat_rows(mat);
	cols = isl_mat_cols(mat);
	printf("%s %ldx%ld [", label, (long)rows, (long)cols);
	for (row = 0; row < rows; ++row) {
		if (row)
			printf(";");
		for (col = 0; col < cols; ++col) {
			isl_val *value = isl_mat_get_element_val(mat, row, col);
			if (col)
				printf(",");
			printf("%ld", isl_val_get_num_si(value));
			isl_val_free(value);
		}
	}
	printf("]\n");
	isl_mat_free(mat);
}

static void print_local_space(const char *label, isl_local_space *local)
{
	isl_space *space;

	if (!local) {
		printf("%s error\n", label);
		return;
	}
	space = isl_local_space_get_space(local);
	print_set_space(label, space);
	isl_local_space_free(local);
}

static void print_local_value(const char *label, isl_local_space *local)
{
	isl_printer *printer;
	char *text;

	if (!local) {
		printf("%s error\n", label);
		return;
	}
	printer = isl_printer_to_str(isl_local_space_get_ctx(local));
	printer = isl_printer_print_local_space(printer, local);
	text = isl_printer_get_str(printer);
	printf("%s %s\n", label, text);
	free(text);
	isl_printer_free(printer);
	isl_local_space_free(local);
}

static isl_local_space *local_from_aff(isl_ctx *ctx, const char *text)
{
	isl_aff *aff = isl_aff_read_from_str(ctx, text);
	isl_local_space *local = isl_aff_get_domain_local_space(aff);

	isl_aff_free(aff);
	return local;
}

static void print_multi_val_value(const char *label, isl_multi_val *multi)
{
	char *text;

	if (!multi) {
		printf("%s error\n", label);
		return;
	}
	text = isl_multi_val_to_str(multi);
	printf("%s %s\n", label, text);
	free(text);
	isl_multi_val_free(multi);
}

static void print_val_double(const char *label, isl_ctx *ctx, const char *text)
{
	isl_val *value = isl_val_read_from_str(ctx, text);
	double result = isl_val_get_d(value);
	uint64_t bits;

	memcpy(&bits, &result, sizeof(bits));
	printf("%s %016llx\n", label, (unsigned long long)bits);
	isl_val_free(value);
}

static void print_val_from_chunks(const char *label, isl_ctx *ctx,
	size_t chunk_bytes, size_t n, const unsigned char *chunks)
{
	isl_val *value =
		isl_val_int_from_chunks(ctx, n, chunk_bytes, chunks);
	char *text = isl_val_to_str(value);

	printf("%s %s\n", label, text);
	free(text);
	isl_val_free(value);
}

static void print_abs_chunks(const char *label, isl_ctx *ctx,
	const char *text, size_t chunk_bytes)
{
	isl_val *value = isl_val_read_from_str(ctx, text);
	isl_size n = isl_val_n_abs_num_chunks(value, chunk_bytes);
	unsigned char *chunks;
	int i;

	if (n < 0) {
		printf("%s error\n", label);
		isl_val_free(value);
		isl_ctx_reset_error(ctx);
		return;
	}
	chunks = calloc(n, chunk_bytes);
	if (isl_val_get_abs_num_chunks(value, chunk_bytes, chunks) < 0) {
		printf("%s error\n", label);
	} else {
		printf("%s ", label);
		for (i = 0; i < n * chunk_bytes; ++i)
			printf("%02x", chunks[i]);
		printf("\n");
	}
	free(chunks);
	isl_val_free(value);
}

static void print_id_prefix(const char *label, isl_ctx *ctx, const char *text)
{
	isl_id *id = isl_id_read_from_str(ctx, text);

	if (!id) {
		printf("%s error\n", label);
		isl_ctx_reset_error(ctx);
		return;
	}
	printf("%s %s\n", label, isl_id_get_name(id));
	isl_id_free(id);
}

static void print_val_prefix(const char *label, isl_ctx *ctx, const char *text)
{
	isl_val *value = isl_val_read_from_str(ctx, text);
	char *result;

	if (!value) {
		printf("%s error\n", label);
		isl_ctx_reset_error(ctx);
		return;
	}
	result = isl_val_to_str(value);
	printf("%s %s\n", label, result);
	free(result);
	isl_val_free(value);
}

static void print_val_result(const char *label, char operation,
	const char *left, const char *right, isl_val *value)
{
	char *text;

	if (!value) {
		printf("%s %c %s %s error\n", label, operation, left,
			right ? right : "-");
		return;
	}
	text = isl_val_to_str(value);
	printf("%s %c %s %s %s\n", label, operation, left,
		right ? right : "-", text);
	free(text);
	isl_val_free(value);
}

static void exercise_val_surface(isl_ctx *ctx)
{
	static const char *values[] = {
		"NaN", "infty", "-infty", "0", "1", "-2", "3/5"
	};
	static const char unary[] = {'a', 'n', 'i', 'f', 'c', 't'};
	static const char binary[] = {'+', '-', '*', '/', 'm', 'M'};
	static const char *integers[] = {"-12", "-1", "0", "1", "18"};
	isl_val *zero;
	isl_val *one;
	isl_val *negone;
	isl_val *infty;
	isl_val *neginfty;
	isl_val *nan;
	isl_val *from_si;
	int i;
	int j;
	int k;

	zero = isl_val_zero(ctx);
	one = isl_val_one(ctx);
	negone = isl_val_negone(ctx);
	infty = isl_val_infty(ctx);
	neginfty = isl_val_neginfty(ctx);
	nan = isl_val_nan(ctx);
	from_si = isl_val_int_from_si(ctx, 1);
	printf("val.constructors %s %s %s %s %s %s %s\n",
		isl_val_is_zero(zero) ? "0" : "bad",
		isl_val_is_one(one) ? "1" : "bad",
		isl_val_is_negone(negone) ? "-1" : "bad",
		isl_val_is_infty(infty) ? "infty" : "bad",
		isl_val_is_neginfty(neginfty) ? "-infty" : "bad",
		isl_val_is_nan(nan) ? "NaN" : "bad",
		isl_val_is_one(from_si) ? "si" : "bad");
	isl_val_free(zero);
	isl_val_free(one);
	isl_val_free(negone);
	isl_val_free(infty);
	isl_val_free(neginfty);
	isl_val_free(nan);
	isl_val_free(from_si);

	for (i = 0; i < (int)(sizeof(values) / sizeof(values[0])); ++i) {
		isl_val *value = isl_val_read_from_str(ctx, values[i]);
		int sign = isl_val_is_nan(value) ? 2 : isl_val_sgn(value);
		printf("val.pred %s %d%d%d%d%d%d%d%d%d%d%d%d %d\n", values[i],
			isl_val_is_int(value), isl_val_is_rat(value),
			isl_val_is_nan(value), isl_val_is_infty(value),
			isl_val_is_neginfty(value), isl_val_is_zero(value),
			isl_val_is_one(value), isl_val_is_negone(value),
			isl_val_is_pos(value), isl_val_is_neg(value),
			isl_val_is_nonneg(value), isl_val_is_nonpos(value), sign);
		isl_val_free(value);
	}

	for (i = 0; i < (int)(sizeof(values) / sizeof(values[0])); ++i) {
		for (j = 0; j < (int)(sizeof(unary) / sizeof(unary[0])); ++j) {
			isl_val *value = isl_val_read_from_str(ctx, values[i]);
			switch (unary[j]) {
			case 'a': value = isl_val_abs(value); break;
			case 'n': value = isl_val_neg(value); break;
			case 'i': value = isl_val_inv(value); break;
			case 'f': value = isl_val_floor(value); break;
			case 'c': value = isl_val_ceil(value); break;
			case 't': value = isl_val_trunc(value); break;
			}
			print_val_result("val.unary", unary[j], values[i], NULL,
					 value);
		}
	}

	for (i = 0; i < (int)(sizeof(values) / sizeof(values[0])); ++i) {
		for (j = 0; j < (int)(sizeof(values) / sizeof(values[0])); ++j) {
			isl_val *left = isl_val_read_from_str(ctx, values[i]);
			isl_val *right = isl_val_read_from_str(ctx, values[j]);
			printf("val.cmp %s %s %d%d%d%d%d\n", values[i], values[j],
				isl_val_lt(left, right), isl_val_le(left, right),
				isl_val_gt(left, right), isl_val_ge(left, right),
				isl_val_abs_eq(left, right));
			isl_val_free(left);
			isl_val_free(right);
			for (k = 0; k < (int)(sizeof(binary) / sizeof(binary[0])); ++k) {
				isl_val *result;
				left = isl_val_read_from_str(ctx, values[i]);
				right = isl_val_read_from_str(ctx, values[j]);
				switch (binary[k]) {
				case '+': result = isl_val_add(left, right); break;
				case '-': result = isl_val_sub(left, right); break;
				case '*': result = isl_val_mul(left, right); break;
				case '/': result = isl_val_div(left, right); break;
				case 'm': result = isl_val_min(left, right); break;
				default: result = isl_val_max(left, right); break;
				}
				print_val_result("val.binary", binary[k], values[i],
						 values[j], result);
			}
		}
	}

	for (i = 0; i < (int)(sizeof(integers) / sizeof(integers[0])); ++i) {
		for (j = 0; j < (int)(sizeof(integers) / sizeof(integers[0])); ++j) {
			isl_val *left = isl_val_read_from_str(ctx, integers[i]);
			isl_val *right = isl_val_read_from_str(ctx, integers[j]);
			isl_val *x;
			isl_val *y;
			isl_val *gcdext;

			printf("val.divisible %s %s %d\n", integers[i], integers[j],
				isl_val_is_divisible_by(left, right));
			isl_val_free(left);
			isl_val_free(right);

			left = isl_val_read_from_str(ctx, integers[i]);
			right = isl_val_read_from_str(ctx, integers[j]);
			print_val_result("val.gcd", 'g', integers[i], integers[j],
				isl_val_gcd(left, right));

			left = isl_val_read_from_str(ctx, integers[i]);
			right = isl_val_read_from_str(ctx, integers[j]);
			gcdext = isl_val_gcdext(left, right, &x, &y);
			{
				char *g = isl_val_to_str(gcdext);
				char *xs = isl_val_to_str(x);
				char *ys = isl_val_to_str(y);
				printf("val.gcdext %s %s %s %s %s\n",
					integers[i], integers[j], g, xs, ys);
				free(g);
				free(xs);
				free(ys);
			}
			isl_val_free(gcdext);
			isl_val_free(x);
			isl_val_free(y);

			if (strcmp(integers[j], "0") != 0) {
				left = isl_val_read_from_str(ctx, integers[i]);
				right = isl_val_read_from_str(ctx, integers[j]);
				print_val_result("val.mod", '%', integers[i],
					integers[j], isl_val_mod(left, right));
			}
		}
	}

	{
		static const char *conversions[] = {
			"-7/3", "0", "9223372036854775807",
			"9223372036854775808", "infty", "NaN"
		};
		for (i = 0;
		     i < (int)(sizeof(conversions) / sizeof(conversions[0])); ++i) {
			isl_val *value = isl_val_read_from_str(ctx, conversions[i]);
			long num = isl_val_get_num_si(value);
			int num_error = isl_ctx_last_error(ctx) != isl_error_none;
			isl_ctx_reset_error(ctx);
			long den = isl_val_get_den_si(value);
			int den_error = isl_ctx_last_error(ctx) != isl_error_none;
			isl_val *den_value;
			char *den_text = NULL;
			isl_ctx_reset_error(ctx);
			den_value = isl_val_get_den_val(value);
			if (den_value)
				den_text = isl_val_to_str(den_value);
			printf("val.convert %s %s%ld %s%ld %s\n",
				conversions[i], num_error ? "error:" : "", num,
				den_error ? "error:" : "", den,
				den_text ? den_text : "error");
			free(den_text);
			isl_val_free(den_value);
			isl_val_free(value);
			isl_ctx_reset_error(ctx);
		}
	}
}

static void exercise_dumps(isl_ctx *ctx)
{
	isl_id *id = isl_id_alloc(ctx, "tag", NULL);
	isl_val *val = isl_val_read_from_str(ctx, "-7/3");
	isl_space *space = isl_space_read_from_str(ctx,
				"[p] -> { D[i] -> R[j] }");
	isl_local_space *local = isl_local_space_from_space(
				isl_space_read_from_str(ctx, "[p] -> { S[i] }"));
	isl_multi_val *multi_val = isl_multi_val_read_from_str(ctx,
				"[p] -> { S[3/5,-2] }");
	isl_multi_id *multi_id = isl_multi_id_read_from_str(ctx,
				"[p] -> { S[a,b] }");
	isl_vec *vec = test_vec(ctx);
	isl_mat *mat = test_mat(ctx);
	isl_mat *empty = isl_mat_alloc(ctx, 0, 3);
	isl_aff *affine = aff(ctx, "[p] -> { S[i] -> [((i + p)/2)] }");
	isl_constraint *constraint = isl_inequality_from_aff(
		aff(ctx, "{ S[i] -> [(i + 1)] }"));
	isl_point *point = isl_point_zero(
		isl_space_read_from_str(ctx, "[p] -> { S[i, j] }"));
	isl_basic_set *basic_set_dump_value =
		isl_basic_set_from_constraint(isl_equality_from_aff(
			aff(ctx, "[p] -> { S[i, j] -> "
				"[(j - floor((1 + p + i)/3))] }")));
	isl_local_space *map_local = isl_local_space_from_space(
		isl_space_read_from_str(ctx, "[p] -> { D[i] -> R[j] }"));
	isl_constraint *map_constraint =
		isl_constraint_alloc_inequality(map_local);
	isl_basic_map *basic_map_dump_value;
	isl_set *set_dump_value;
	isl_map *map_dump_value;
	map_constraint = isl_constraint_set_constant_si(map_constraint, 3);
	map_constraint = isl_constraint_set_coefficient_si(map_constraint,
		isl_dim_param, 0, 1);
	map_constraint = isl_constraint_set_coefficient_si(map_constraint,
		isl_dim_in, 0, 2);
	map_constraint = isl_constraint_set_coefficient_si(map_constraint,
		isl_dim_out, 0, -1);
	basic_map_dump_value = isl_basic_map_from_constraint(map_constraint);
	set_dump_value = isl_basic_set_union(
		basic_set(ctx, "{ S[i] : i = 0 }"),
		basic_set(ctx, "{ S[i] : i = 1 }"));
	map_dump_value = isl_basic_map_union(
		basic_map(ctx, "{ D[i] -> R[j] : i >= 0 and j = i }"),
		basic_map(ctx, "{ D[i] -> R[j] : i >= 0 and j = i + 1 }"));

	isl_id_dump(id);
	isl_val_dump(val);
	isl_space_dump(space);
	isl_local_space_dump(local);
	isl_multi_val_dump(multi_val);
	isl_multi_id_dump(multi_id);
	isl_vec_dump(vec);
	isl_mat_dump(mat);
	isl_mat_dump(empty);
	isl_aff_dump(affine);
	isl_constraint_dump(constraint);
	isl_point_dump(point);
	isl_basic_set_dump(basic_set_dump_value);
	isl_basic_map_dump(basic_map_dump_value);
	isl_set_dump(set_dump_value);
	isl_map_dump(map_dump_value);
	isl_id_free(id);
	isl_val_free(val);
	isl_space_free(space);
	isl_local_space_free(local);
	isl_multi_val_free(multi_val);
	isl_multi_id_free(multi_id);
	isl_vec_free(vec);
	isl_mat_free(mat);
	isl_mat_free(empty);
	isl_aff_free(affine);
	isl_constraint_free(constraint);
	isl_point_free(point);
	isl_basic_set_free(basic_set_dump_value);
	isl_basic_map_free(basic_map_dump_value);
	isl_set_free(set_dump_value);
	isl_map_free(map_dump_value);
}

static void exercise_context_abort(void)
{
	isl_ctx *ctx = isl_ctx_alloc();
	isl_vec *vec;

	printf("ctx.abort.initial %d\n", isl_ctx_aborted(ctx));
	isl_ctx_abort(ctx);
	printf("ctx.abort.marked %d\n", isl_ctx_aborted(ctx));
	vec = isl_vec_alloc(ctx, 1);
	printf("ctx.abort.stops %d\n", vec == NULL);
	isl_vec_free(vec);
	isl_ctx_free(ctx);
}

static void print_context_options(const char *label, isl_ctx *ctx)
{
	const char *schedule =
		isl_options_get_schedule_algorithm(ctx) ==
			ISL_SCHEDULE_ALGORITHM_ISL ? "isl" : "feautrier";
	const char *bound =
		isl_options_get_bound(ctx) == ISL_BOUND_BERNSTEIN ?
			"bernstein" : "range";

	printf("ctx.options.%s %d%d%d%d %s %s\n", label,
		isl_options_get_coalesce_bounded_wrapping(ctx),
		isl_options_get_coalesce_preserve_locals(ctx),
		isl_options_get_gbr_only_first(ctx),
		isl_options_get_pip_symmetry(ctx), schedule, bound);
}

static void exercise_context_options(void)
{
	isl_ctx *first = isl_ctx_alloc();
	isl_ctx *second = isl_ctx_alloc();

	print_context_options("default", first);
	isl_options_set_coalesce_bounded_wrapping(first, 0);
	isl_options_set_coalesce_preserve_locals(first, 1);
	isl_options_set_gbr_only_first(first, 1);
	isl_options_set_pip_symmetry(first, 0);
	isl_options_set_schedule_algorithm(first,
					ISL_SCHEDULE_ALGORITHM_FEAUTRIER);
	isl_options_set_bound(first, ISL_BOUND_RANGE);
	print_context_options("mutated", first);
	print_context_options("independent", second);
	isl_ctx_free(first);
	isl_ctx_free(second);
}

static void exercise_id_hash(isl_ctx *ctx)
{
	static const char *names[] = {"", "x", "alpha_17", "é"};
	int i;

	for (i = 0; i < (int)(sizeof(names) / sizeof(names[0])); ++i) {
		isl_id *id = isl_id_alloc(ctx, names[i], NULL);
		printf("id.hash \"%s\" %u\n", names[i],
			(unsigned)isl_id_get_hash(id));
		isl_id_free(id);
	}
}

static void exercise_id_user_identity(isl_ctx *ctx)
{
	int first_user = 17;
	int second_user = 17;
	isl_id *first = isl_id_alloc(ctx, "S", &first_user);
	isl_id *again = isl_id_alloc(ctx, "S", &first_user);
	isl_id *other = isl_id_alloc(ctx, "S", &second_user);
	isl_id *anonymous = isl_id_alloc(ctx, NULL, &first_user);
	isl_id *anonymous_again = isl_id_alloc(ctx, NULL, &first_user);
	isl_id *null_user = isl_id_alloc(ctx, NULL, NULL);
	isl_id *null_user_again = isl_id_alloc(ctx, NULL, NULL);
	char *first_text = isl_id_to_str(first);
	char *anonymous_text = isl_id_to_str(anonymous);
	char *null_text = isl_id_to_str(null_user);

	printf("id.user %d%d%d%d%d%d%d%d%d%d%d\n",
		first == again,
		first != other,
		anonymous == anonymous_again,
		isl_id_get_user(first) == &first_user,
		isl_id_get_hash(first) == isl_id_get_hash(other),
		strncmp(first_text, "S@0x", 4) == 0,
		strncmp(anonymous_text, "@0x", 3) == 0,
		null_user == null_user_again,
		null_text[0] == '\0',
		strcmp(isl_id_get_name(first), "S") == 0 &&
			isl_id_get_name(anonymous) == NULL,
		isl_id_get_ctx(first) == ctx);
	free(first_text);
	free(anonymous_text);
	free(null_text);
	isl_id_free(first);
	isl_id_free(again);
	isl_id_free(other);
	isl_id_free(anonymous);
	isl_id_free(anonymous_again);
	isl_id_free(null_user);
	isl_id_free(null_user_again);
}

struct scc_graph {
	int n;
	const unsigned char *edges;
};

struct scc_output {
	int first;
};

static isl_bool scc_follows(isl_id *a, isl_id *b, void *user)
{
	struct scc_graph *graph = user;
	int ai = atoi(isl_id_get_name(a));
	int bi = atoi(isl_id_get_name(b));

	return graph->edges[ai * graph->n + bi] ?
		isl_bool_true : isl_bool_false;
}

static isl_bool scc_follows_error(isl_id *a, isl_id *b, void *user)
{
	(void)a;
	(void)b;
	(void)user;
	return isl_bool_error;
}

static isl_stat print_scc(isl_id_list *component, void *user)
{
	struct scc_output *output = user;
	isl_size n = isl_id_list_size(component);
	int i;

	if (!output->first)
		printf("");
	output->first = 0;
	printf("{");
	for (i = 0; i < n; ++i) {
		isl_id *id = isl_id_list_get_at(component, i);
		if (i)
			printf(",");
		printf("%s", isl_id_get_name(id));
		isl_id_free(id);
	}
	printf("}");
	isl_id_list_free(component);
	return isl_stat_ok;
}

static isl_id_list *scc_ids(isl_ctx *ctx, int n)
{
	isl_id_list *list = isl_id_list_alloc(ctx, n);
	int i;

	for (i = 0; i < n; ++i) {
		char name[20];
		snprintf(name, sizeof(name), "%d", i);
		list = isl_id_list_add(list, isl_id_alloc(ctx, name, NULL));
	}
	return list;
}

static void print_scc_case(isl_ctx *ctx, const char *label,
	const unsigned char *edges, int n)
{
	struct scc_graph graph = {n, edges};
	struct scc_output output = {1};
	isl_id_list *list = scc_ids(ctx, n);

	printf("scc.%s [", label);
	isl_id_list_foreach_scc(list, &scc_follows, &graph,
				&print_scc, &output);
	printf("]\n");
	isl_id_list_free(list);
}

static void exercise_sccs(isl_ctx *ctx)
{
	static const unsigned char disconnected[] = {
		0, 0, 0, 0,
		0, 0, 0, 0,
		0, 0, 0, 0,
		0, 0, 0, 0,
	};
	static const unsigned char dag[] = {
		0, 1, 0, 0,
		0, 0, 1, 0,
		0, 0, 0, 1,
		0, 0, 0, 0,
	};
	static const unsigned char mixed[] = {
		0, 1, 0, 0, 0,
		1, 0, 0, 0, 0,
		0, 1, 0, 1, 0,
		0, 0, 1, 0, 0,
		0, 0, 0, 1, 0,
	};
	isl_id_list *list;
	isl_stat status;

	print_scc_case(ctx, "disconnected", disconnected, 4);
	print_scc_case(ctx, "dag", dag, 4);
	print_scc_case(ctx, "mixed", mixed, 5);
	list = scc_ids(ctx, 3);
	status = isl_id_list_foreach_scc(list, &scc_follows_error, NULL,
					&print_scc, NULL);
	printf("scc.error %d\n", status < 0);
	isl_id_list_free(list);
	isl_ctx_reset_error(ctx);
}

static void exercise_vec_surface(isl_ctx *ctx)
{
	static const long one_two_three[] = {1, 2, 3};
	static const long add_left[] = {1, -2, 3};
	static const long add_right[] = {4, 5, -6};
	static const long concat_left[] = {1, 2};
	static const long concat_right[] = {-3, 4};
	static const long sort[] = {3, -1, 3, 0};
	static const long normalize[] = {-6, 9, 0};
	static const long zeros[] = {0, 0, 0};
	static const long ceil_pos[] = {3, -7, 7, 0};
	static const long ceil_neg[] = {-3, -7, 7, 0};
	static const long compare_left[] = {1, 4, 3};
	static const long compare_right[] = {1, -2, 3};
	static const long matrix_values[] = {1, 2, 3, 4, -1, 5};
	static const long left_vector[] = {2, -1, 3};
	static const long right_vector[] = {2, -1};
	isl_vec *zero = isl_vec_zero(ctx, 3);
	isl_val *element = isl_vec_get_element_val(zero, 1);
	isl_vec *left;
	isl_vec *right;

	printf("vec.meta %ld %d %ld\n", (long)isl_vec_size(zero),
		isl_vec_get_ctx(zero) == ctx, isl_val_get_num_si(element));
	isl_val_free(element);
	isl_vec_free(zero);

	print_vec("vec.set", isl_vec_set_element_val(
		vec_from(ctx, one_two_three, 3), 1,
		isl_val_int_from_si(ctx, -7)));
	print_vec("vec.fill", isl_vec_set_val(
		vec_from(ctx, one_two_three, 3), isl_val_int_from_si(ctx, -4)));
	print_vec("vec.clear", isl_vec_clr(vec_from(ctx, one_two_three, 3)));
	print_vec("vec.extend.same", isl_vec_zero_extend(
		vec_from(ctx, one_two_three, 3), 2));
	print_vec("vec.extend.grow", isl_vec_zero_extend(
		vec_from(ctx, one_two_three, 3), 5));
	print_vec("vec.add", isl_vec_add(vec_from(ctx, add_left, 3),
		vec_from(ctx, add_right, 3)));
	print_vec("vec.neg", isl_vec_neg(vec_from(ctx, add_left, 3)));
	print_vec("vec.concat", isl_vec_concat(vec_from(ctx, concat_left, 2),
		vec_from(ctx, concat_right, 2)));
	print_vec("vec.sort", isl_vec_sort(vec_from(ctx, sort, 4)));
	print_vec("vec.normalize", isl_vec_normalize(
		vec_from(ctx, normalize, 3)));
	print_vec("vec.normalize.zero", isl_vec_normalize(
		vec_from(ctx, zeros, 3)));
	print_vec("vec.ceil.pos", isl_vec_ceil(vec_from(ctx, ceil_pos, 4)));
	print_vec("vec.ceil.neg", isl_vec_ceil(vec_from(ctx, ceil_neg, 4)));

	left = vec_from(ctx, compare_left, 3);
	right = vec_from(ctx, compare_right, 3);
	printf("vec.compare %d %d %d\n", isl_vec_cmp_element(left, right, 1),
		isl_vec_is_equal(left, left), isl_vec_is_equal(left, right));
	isl_vec_free(left);
	isl_vec_free(right);

	print_vec("vec.mat-product", isl_vec_mat_product(
		vec_from(ctx, left_vector, 3),
		mat_from(ctx, matrix_values, 3, 2)));
	print_vec("mat.vec-product", isl_mat_vec_product(
		mat_from(ctx, matrix_values, 3, 2),
		vec_from(ctx, right_vector, 2)));
	{
		isl_vec *vec = vec_from(ctx, add_left, 3);
		isl_printer *printer = isl_printer_to_str(ctx);
		char *text;
		printer = isl_printer_print_vec(printer, vec);
		text = isl_printer_get_str(printer);
		printf("vec.display %s\n", text);
		free(text);
		isl_printer_free(printer);
		isl_vec_free(vec);
	}
}

static void exercise_mat_surface(isl_ctx *ctx)
{
	static const long equal_values[] = {1, 2, 3, 4};
	static const long unequal_values[] = {1, 2, 3, 5};
	static const long bottom_values[] = {5, 6, 7, 8};
	static const long bottom_row[] = {5, 6};
	static const long diagonal_right[] = {-1, 5, 7};
	static const long affine_left[] = {2, 0, 0, 3, 4, 0, 5, 0, 6};
	static const long affine_right[] = {3, 0, 7, 9, 11, 12};
	static const long linear[] = {1, 2, 3, -4, 5, 6};
	static const long product_right[] = {7, 8, 9, 10, 11, 12};
	static const long normalize[] = {-6, 9, 12, 3};
	static const long rank_values[] = {1, 2, 3, 2, 4, 6, 0, 1, 0};
	static const long independent_left[] = {1, 0, 0};
	static const long independent_right[] = {0, 1, 0};
	static const long dependent_right[] = {2, 0, 0};
	static const long hermite_values[] = {2, 4, 4, 6, 6, 12};
	static const long invertible[] = {2, 1, 1, 1};
	static const long solve_right[] = {1, 2, 3, 4};
	static const long solve_vector[] = {5, 8};
	static const long singular[] = {1, 2, 2, 4};
	static const long singular_right[] = {1, 1};
	static const long right_inverse[] = {1, 2, 0, 0, 1, 1};
	static const long row_basis[] = {2, 4, 6, 1, 2, 3, 0, 3, 3};
	static const long extension_left[] = {1, 0, 0};
	static const long extension_right[] = {0, 1, 0, 1, 1, 0};
	static const long unimodular[] = {1, 2, 3, 0, 0, 0, 0, 0, 0};
	isl_mat *zero = isl_mat_alloc(ctx, 2, 3);
	isl_val *element;
	isl_mat *equal;
	isl_mat *unequal;
	int row;
	int col;
	int negative;

	for (row = 0; row < 2; ++row)
		for (col = 0; col < 3; ++col)
			zero = isl_mat_set_element_si(zero, row, col, 0);
	element = isl_mat_get_element_val(zero, 1, 2);
	printf("mat.meta %ld %ld %d %ld\n", (long)isl_mat_rows(zero),
		(long)isl_mat_cols(zero), isl_mat_get_ctx(zero) == ctx,
		isl_val_get_num_si(element));
	isl_val_free(element);
	isl_mat_free(zero);

	print_mat("mat.identity", isl_mat_identity(ctx, 3));
	print_mat("mat.from-row", isl_mat_from_row_vec(
		vec_from(ctx, (const long[]){1, -2, 3}, 3)));
	print_mat("mat.set", isl_mat_set_element_val(
		mat_from(ctx, equal_values, 2, 2), 1, 0,
		isl_val_int_from_si(ctx, -9)));
	equal = mat_from(ctx, equal_values, 2, 2);
	unequal = mat_from(ctx, unequal_values, 2, 2);
	printf("mat.equal %d %d\n", isl_mat_is_equal(equal, equal),
		isl_mat_is_equal(equal, unequal));
	isl_mat_free(equal);
	isl_mat_free(unequal);
	print_mat("mat.swap-cols", isl_mat_swap_cols(
		mat_from(ctx, equal_values, 2, 2), 0, 1));
	print_mat("mat.swap-rows", isl_mat_swap_rows(
		mat_from(ctx, equal_values, 2, 2), 0, 1));
	print_mat("mat.concat", isl_mat_concat(
		mat_from(ctx, equal_values, 2, 2),
		mat_from(ctx, bottom_values, 2, 2)));
	print_mat("mat.append-row", isl_mat_vec_concat(
		mat_from(ctx, equal_values, 2, 2),
		vec_from(ctx, bottom_row, 2)));
	print_mat("mat.diagonal", isl_mat_diagonal(
		mat_from(ctx, equal_values, 2, 2),
		mat_from(ctx, diagonal_right, 1, 3)));
	print_mat("mat.affine-direct-sum", isl_mat_aff_direct_sum(
		mat_from(ctx, affine_left, 3, 3),
		mat_from(ctx, affine_right, 3, 2)));
	print_mat("mat.lin-to-aff", isl_mat_lin_to_aff(
		mat_from(ctx, linear, 2, 3)));
	print_mat("mat.transpose.rect", isl_mat_transpose(
		mat_from(ctx, linear, 2, 3)));
	print_mat("mat.transpose.square", isl_mat_transpose(
		mat_from(ctx, equal_values, 2, 2)));
	print_mat("mat.product", isl_mat_product(
		mat_from(ctx, linear, 2, 3),
		mat_from(ctx, product_right, 3, 2)));
	print_mat("mat.normalize", isl_mat_normalize(
		mat_from(ctx, normalize, 2, 2)));
	print_mat("mat.normalize-row", isl_mat_normalize_row(
		mat_from(ctx, normalize, 2, 2), 0));

	equal = mat_from(ctx, rank_values, 3, 3);
	printf("mat.rank %ld %d\n", (long)isl_mat_rank(equal),
		isl_mat_initial_non_zero_cols(equal));
	isl_mat_free(equal);
	equal = mat_from(ctx, independent_left, 1, 3);
	unequal = mat_from(ctx, independent_right, 1, 3);
	printf("mat.independent %d ",
		isl_mat_has_linearly_independent_rows(equal, unequal));
	isl_mat_free(unequal);
	unequal = mat_from(ctx, dependent_right, 1, 3);
	printf("%d\n", isl_mat_has_linearly_independent_rows(equal, unequal));
	isl_mat_free(equal);
	isl_mat_free(unequal);

	for (negative = 0; negative <= 1; ++negative) {
		isl_mat *u;
		isl_mat *q;
		isl_mat *h = isl_mat_left_hermite(
			mat_from(ctx, hermite_values, 2, 3), negative, &u, &q);
		char label[40];
		snprintf(label, sizeof(label), "mat.hermite.%d.h", negative);
		print_mat(label, h);
		snprintf(label, sizeof(label), "mat.hermite.%d.u", negative);
		print_mat(label, u);
		snprintf(label, sizeof(label), "mat.hermite.%d.q", negative);
		print_mat(label, q);
	}
	print_mat("mat.kernel", isl_mat_right_kernel(
		mat_from(ctx, hermite_values, 2, 3)));
	print_mat("mat.solve-matrix", isl_mat_inverse_product(
		mat_from(ctx, invertible, 2, 2),
		mat_from(ctx, solve_right, 2, 2)));
	print_vec("mat.solve-vector", isl_mat_vec_inverse_product(
		mat_from(ctx, invertible, 2, 2),
		vec_from(ctx, solve_vector, 2)));
	print_mat("mat.solve-singular", isl_mat_inverse_product(
		mat_from(ctx, singular, 2, 2),
		mat_from(ctx, singular_right, 2, 1)));
	isl_ctx_reset_error(ctx);
	print_mat("mat.right-inverse", isl_mat_right_inverse(
		mat_from(ctx, right_inverse, 2, 3)));
	print_mat("mat.row-basis", isl_mat_row_basis(
		mat_from(ctx, row_basis, 3, 3)));
	print_mat("mat.row-basis-extension", isl_mat_row_basis_extension(
		mat_from(ctx, extension_left, 1, 3),
		mat_from(ctx, extension_right, 2, 3)));
	print_mat("mat.unimodular", isl_mat_unimodular_complete(
		mat_from(ctx, unimodular, 3, 3), 1));
}

static void exercise_space_surface(isl_ctx *ctx)
{
	isl_space *metadata;
	isl_space *relation;
	isl_space *domain;
	isl_space *range;
	isl_space *same;
	isl_space *other_params;
	isl_space *other_tuple;
	isl_id *id;
	isl_id *p;
	isl_id *i;
	isl_id *d;
	isl_id *r;
	const char *name;
	int user;
	char *text;

	print_space_value("space.params-alloc", isl_space_params_alloc(ctx, 2));
	print_space_value("space.unit", isl_space_unit(ctx));
	print_space_value("space.set-alloc", isl_space_set_alloc(ctx, 2, 3));
	print_space_value("space.map-alloc", isl_space_alloc(ctx, 2, 1, 2));
	{
		isl_space *space = isl_space_unit(ctx);
		space = isl_space_add_param_id(space, isl_id_alloc(ctx, "p", NULL));
		space = isl_space_add_param_id(space, isl_id_alloc(ctx, "p", NULL));
		space = isl_space_add_param_id(space, isl_id_alloc(ctx, "q", NULL));
		print_space_value("space.add-param", space);
	}
	print_space_value("space.add-tuples",
		isl_space_add_unnamed_tuple_ui(
			isl_space_add_named_tuple_id_ui(
				isl_space_params_alloc(ctx, 0),
				isl_id_alloc(ctx, "D", NULL), 1),
			2));
	print_space_value("space.set-from-params",
		isl_space_set_from_params(
			isl_space_read_from_str(ctx, "[p, q] -> { : }")));

	metadata = isl_space_read_from_str(ctx,
		"[p] -> { D[i] -> R[j, k] }");
	p = isl_id_alloc(ctx, "p", NULL);
	i = isl_id_alloc(ctx, "i", NULL);
	d = isl_id_alloc(ctx, "D", NULL);
	r = isl_id_alloc(ctx, "R", NULL);
	id = isl_space_get_dim_id(metadata, isl_dim_out, 1);
	printf("space.meta dims=%ld,%ld,%ld total=%ld ctx=%d shape=%d,%d,%d "
		"dim=%d,%d,%s,%s find=%d,%d tuples=%d,%d,",
		(long)isl_space_dim(metadata, isl_dim_param),
		(long)isl_space_dim(metadata, isl_dim_in),
		(long)isl_space_dim(metadata, isl_dim_out),
		(long)isl_space_dim(metadata, isl_dim_all),
		isl_space_get_ctx(metadata) == ctx,
		isl_space_is_params(metadata),
		isl_space_is_set(metadata),
		isl_space_is_map(metadata),
		isl_space_has_dim_id(metadata, isl_dim_param, 0),
		isl_space_has_dim_name(metadata, isl_dim_in, 0),
		isl_id_get_name(id),
		isl_space_get_dim_name(metadata, isl_dim_out, 0),
		isl_space_find_dim_by_id(metadata, isl_dim_param, p),
		isl_space_find_dim_by_name(metadata, isl_dim_in, "i"),
		isl_space_has_domain_tuple_id(metadata),
		isl_space_has_range_tuple_id(metadata));
	isl_id_free(id);
	id = isl_space_get_domain_tuple_id(metadata);
	printf("%s,", isl_id_get_name(id));
	isl_id_free(id);
	id = isl_space_get_range_tuple_id(metadata);
	printf("%s names=%d,%d,", isl_id_get_name(id),
		isl_space_has_tuple_id(metadata, isl_dim_in),
		isl_space_has_tuple_name(metadata, isl_dim_out));
	isl_id_free(id);
	id = isl_space_get_tuple_id(metadata, isl_dim_in);
	name = isl_space_get_tuple_name(metadata, isl_dim_out);
	printf("%s,%s\n", isl_id_get_name(id), name);
	isl_id_free(id);

	id = isl_space_get_dim_id(metadata, isl_dim_in, 0);
	printf("space.meta-identity %d ", id == i);
	isl_id_free(id);
	id = isl_space_get_tuple_id(metadata, isl_dim_in);
	printf("%d ", id == d);
	isl_id_free(id);
	id = isl_space_get_tuple_id(metadata, isl_dim_out);
	printf("%d ", id == r);
	isl_id_free(id);
	id = isl_space_get_dim_id(metadata, isl_dim_in, 0);
	printf("%d\n", id == i);
	isl_id_free(id);
	isl_id_free(p);
	isl_id_free(i);
	isl_id_free(d);
	isl_id_free(r);
	isl_space_free(metadata);

	{
		isl_space *space =
			isl_space_read_from_str(ctx, "[p] -> { [i] -> [j] }");
		space = isl_space_set_dim_name(space, isl_dim_param, 0, "P");
		space = isl_space_set_dim_id(space, isl_dim_in, 0,
			isl_id_alloc(ctx, "I", NULL));
		space = isl_space_set_tuple_name(space, isl_dim_in, "D");
		space = isl_space_set_domain_tuple_id(space,
			isl_id_alloc(ctx, "D2", NULL));
		space = isl_space_set_range_tuple_id(space,
			isl_id_alloc(ctx, "R", NULL));
		space = isl_space_reset_tuple_id(space, isl_dim_in);
		print_space_value("space.set-metadata", space);
	}
	{
		isl_space *space = isl_space_params_alloc(ctx, 1);
		space = isl_space_set_dim_id(space, isl_dim_param, 0,
			isl_id_alloc(ctx, "p", &user));
		space = isl_space_add_unnamed_tuple_ui(space, 1);
		space = isl_space_set_dim_id(space, isl_dim_set, 0,
			isl_id_alloc(ctx, "i", &user));
		space = isl_space_set_tuple_id(space, isl_dim_set,
			isl_id_alloc(ctx, "S", &user));
		text = isl_space_to_str(space);
		printf("space.reset-user before=%d ", strstr(text, "@0x") != NULL);
		free(text);
		space = isl_space_reset_user(space);
		text = isl_space_to_str(space);
		printf("after=%d %s\n", strstr(text, "@0x") == NULL, text);
		free(text);
		isl_space_free(space);
	}

	print_space_value("space.align",
		isl_space_align_params(
			isl_space_read_from_str(ctx,
				"[b, a] -> { D[i] -> R[j] }"),
			isl_space_read_from_str(ctx, "[a, c, b] -> { M[x] }")));
	print_space_value("space.drop-all-params",
		isl_space_drop_all_params(
			isl_space_read_from_str(ctx,
				"[p, q] -> { D[i] -> R[j] }")));
	print_space_value("space.params",
		isl_space_params(
			isl_space_read_from_str(ctx,
				"[p, q] -> { D[i] -> R[j] }")));

	print_space_value("space.domain",
		isl_space_domain(isl_space_read_from_str(ctx,
			"[p] -> { D[i] -> R[j, k] }")));
	print_space_value("space.range",
		isl_space_range(isl_space_read_from_str(ctx,
			"[p] -> { D[i] -> R[j, k] }")));
	print_space_value("space.reverse",
		isl_space_reverse(isl_space_read_from_str(ctx,
			"[p] -> { D[i] -> R[j, k] }")));
	print_space_value("space.wrap",
		isl_space_wrap(isl_space_read_from_str(ctx,
			"[p] -> { D[i] -> R[j, k] }")));
	print_space_value("space.unwrap",
		isl_space_unwrap(isl_space_wrap(isl_space_read_from_str(ctx,
			"[p] -> { D[i] -> R[j, k] }"))));
	print_space_value("space.wrapped-reverse",
		isl_space_wrapped_reverse(isl_space_wrap(
			isl_space_read_from_str(ctx,
				"[p] -> { D[i] -> R[j, k] }"))));
	print_space_value("space.domain-map",
		isl_space_domain_map(isl_space_read_from_str(ctx,
			"[p] -> { D[i] -> R[j, k] }")));
	print_space_value("space.range-map",
		isl_space_range_map(isl_space_read_from_str(ctx,
			"[p] -> { D[i] -> R[j, k] }")));
	print_space_value("space.from-domain",
		isl_space_from_domain(isl_space_read_from_str(ctx,
			"[p] -> { D[i] }")));
	print_space_value("space.from-range",
		isl_space_from_range(isl_space_read_from_str(ctx,
			"[p] -> { R[j] }")));
	print_space_value("space.map-from-set",
		isl_space_map_from_set(isl_space_read_from_str(ctx,
			"[p] -> { S[i] }")));
	print_space_value("space.map-from-domain-range",
		isl_space_map_from_domain_and_range(
			isl_space_read_from_str(ctx, "[p] -> { D[i] }"),
			isl_space_read_from_str(ctx, "[p] -> { R[j, k] }")));
	print_space_value("space.join",
		isl_space_join(
			isl_space_read_from_str(ctx, "[p] -> { A[a] -> B[b] }"),
			isl_space_read_from_str(ctx,
				"[p] -> { B[b] -> C[c, d] }")));
	print_space_value("space.set-product",
		isl_space_product(
			isl_space_read_from_str(ctx, "[p] -> { A[a] }"),
			isl_space_read_from_str(ctx, "[p] -> { B[b, c] }")));
	print_space_value("space.map-product",
		isl_space_product(
			isl_space_read_from_str(ctx, "[p] -> { A[a] -> B[b] }"),
			isl_space_read_from_str(ctx,
				"[p] -> { C[c] -> D[d, e] }")));
	print_space_value("space.domain-product",
		isl_space_domain_product(
			isl_space_read_from_str(ctx, "[p] -> { A[a] -> R[r] }"),
			isl_space_read_from_str(ctx,
				"[p] -> { B[b, c] -> R[r] }")));
	print_space_value("space.range-product",
		isl_space_range_product(
			isl_space_read_from_str(ctx, "[p] -> { D[d] -> A[a] }"),
			isl_space_read_from_str(ctx,
				"[p] -> { D[d] -> B[b, c] }")));

	print_space_value("space.factor-domain.set",
		isl_space_factor_domain(isl_space_product(
			isl_space_read_from_str(ctx, "{ A[a] }"),
			isl_space_read_from_str(ctx, "{ B[b, c] }"))));
	print_space_value("space.factor-range.set",
		isl_space_factor_range(isl_space_product(
			isl_space_read_from_str(ctx, "{ A[a] }"),
			isl_space_read_from_str(ctx, "{ B[b, c] }"))));
	print_space_value("space.domain-factor-domain",
		isl_space_domain_factor_domain(isl_space_domain_product(
			isl_space_read_from_str(ctx, "{ A[a] -> R[r] }"),
			isl_space_read_from_str(ctx, "{ B[b, c] -> R[r] }"))));
	print_space_value("space.domain-factor-range",
		isl_space_domain_factor_range(isl_space_domain_product(
			isl_space_read_from_str(ctx, "{ A[a] -> R[r] }"),
			isl_space_read_from_str(ctx, "{ B[b, c] -> R[r] }"))));
	print_space_value("space.domain-wrapped-domain",
		isl_space_domain_wrapped_domain(isl_space_domain_product(
			isl_space_read_from_str(ctx, "{ A[a] -> R[r] }"),
			isl_space_read_from_str(ctx, "{ B[b, c] -> R[r] }"))));
	print_space_value("space.domain-wrapped-range",
		isl_space_domain_wrapped_range(isl_space_domain_product(
			isl_space_read_from_str(ctx, "{ A[a] -> R[r] }"),
			isl_space_read_from_str(ctx, "{ B[b, c] -> R[r] }"))));
	print_space_value("space.range-factor-domain",
		isl_space_range_factor_domain(isl_space_range_product(
			isl_space_read_from_str(ctx, "{ D[d] -> A[a] }"),
			isl_space_read_from_str(ctx, "{ D[d] -> B[b, c] }"))));
	print_space_value("space.range-factor-range",
		isl_space_range_factor_range(isl_space_range_product(
			isl_space_read_from_str(ctx, "{ D[d] -> A[a] }"),
			isl_space_read_from_str(ctx, "{ D[d] -> B[b, c] }"))));
	print_space_value("space.range-wrapped-domain",
		isl_space_range_wrapped_domain(isl_space_range_product(
			isl_space_read_from_str(ctx, "{ D[d] -> A[a] }"),
			isl_space_read_from_str(ctx, "{ D[d] -> B[b, c] }"))));
	print_space_value("space.range-wrapped-range",
		isl_space_range_wrapped_range(isl_space_range_product(
			isl_space_read_from_str(ctx, "{ D[d] -> A[a] }"),
			isl_space_read_from_str(ctx, "{ D[d] -> B[b, c] }"))));
	print_space_value("space.factor-domain.map",
		isl_space_factor_domain(isl_space_product(
			isl_space_read_from_str(ctx, "{ A[a] -> B[b] }"),
			isl_space_read_from_str(ctx, "{ C[c] -> D[d] }"))));
	print_space_value("space.factor-range.map",
		isl_space_factor_range(isl_space_product(
			isl_space_read_from_str(ctx, "{ A[a] -> B[b] }"),
			isl_space_read_from_str(ctx, "{ C[c] -> D[d] }"))));
	print_space_value("space.zip",
		isl_space_zip(isl_space_product(
			isl_space_read_from_str(ctx, "{ A[a] -> B[b] }"),
			isl_space_read_from_str(ctx, "{ C[c] -> D[d] }"))));
	print_space_value("space.domain-reverse",
		isl_space_domain_reverse(isl_space_product(
			isl_space_read_from_str(ctx, "{ A[a] -> B[b] }"),
			isl_space_read_from_str(ctx, "{ C[c] -> D[d] }"))));
	print_space_value("space.range-reverse",
		isl_space_range_reverse(isl_space_product(
			isl_space_read_from_str(ctx, "{ A[a] -> B[b] }"),
			isl_space_read_from_str(ctx, "{ C[c] -> D[d] }"))));

	print_space_value("space.curry",
		isl_space_curry(isl_space_read_from_str(ctx,
			"{ [A[a] -> B[b]] -> C[c] }")));
	print_space_value("space.uncurry",
		isl_space_uncurry(isl_space_read_from_str(ctx,
			"{ A[a] -> [B[b] -> C[c]] }")));
	print_space_value("space.range-curry",
		isl_space_range_curry(isl_space_read_from_str(ctx,
			"{ A[a] -> [[B[b] -> C[c]] -> D[d]] }")));
	{
		isl_space *curry = isl_space_read_from_str(ctx,
			"{ [A[a] -> B[b]] -> C[c] }");
		isl_space *uncurry = isl_space_read_from_str(ctx,
			"{ A[a] -> [B[b] -> C[c]] }");
		isl_space *range_curry = isl_space_read_from_str(ctx,
			"{ A[a] -> [[B[b] -> C[c]] -> D[d]] }");
		isl_space *zip = isl_space_read_from_str(ctx,
			"{ [A[a] -> B[b]] -> [C[c] -> D[d]] }");
		isl_space *wrapped = isl_space_read_from_str(ctx,
			"{ [D[d] -> R[r]] }");
		isl_space *plain = isl_space_read_from_str(ctx,
			"{ D[d] -> R[r] }");
		isl_space *params = isl_space_params_alloc(ctx, 1);
		isl_space *set = isl_space_read_from_str(ctx, "{ S[s] }");
		printf("space.predicates can=%d,%d,%d,%d false=%d,%d,%d "
			"product=%d,%d wrapping=%d,%d,%d,%d,%d shape=%d,%d,%d\n",
			isl_space_can_curry(curry),
			isl_space_can_uncurry(uncurry),
			isl_space_can_range_curry(range_curry),
			isl_space_can_zip(zip),
			isl_space_can_curry(plain),
			isl_space_can_uncurry(plain),
			isl_space_can_zip(plain),
			isl_space_is_product(zip),
			isl_space_is_product(plain),
			isl_space_is_wrapping(wrapped),
			isl_space_is_wrapping(plain),
			isl_space_domain_is_wrapping(zip),
			isl_space_range_is_wrapping(zip),
			isl_space_range_is_wrapping(plain),
			isl_space_is_params(params),
			isl_space_is_set(set),
			isl_space_is_map(plain));
		isl_space_free(curry);
		isl_space_free(uncurry);
		isl_space_free(range_curry);
		isl_space_free(zip);
		isl_space_free(wrapped);
		isl_space_free(plain);
		isl_space_free(params);
		isl_space_free(set);
	}
	print_space_value("space.flatten-domain",
		isl_space_flatten_domain(isl_space_read_from_str(ctx,
			"{ [A[a] -> B[b, c]] -> R[r] }")));
	print_space_value("space.flatten-range",
		isl_space_flatten_range(isl_space_read_from_str(ctx,
			"{ D[d] -> [A[a] -> B[b, c]] }")));

	domain = isl_space_read_from_str(ctx, "[p] -> { D[i] }");
	range = isl_space_read_from_str(ctx, "[p] -> { R[j, k] }");
	relation = isl_space_read_from_str(ctx,
		"[p] -> { D[i] -> R[j, k] }");
	same = isl_space_read_from_str(ctx,
		"[p] -> { D[i] -> R[j, k] }");
	other_params = isl_space_read_from_str(ctx,
		"[q] -> { D[i] -> R[j, k] }");
	other_tuple = isl_space_read_from_str(ctx,
		"[p] -> { X[i] -> R[j, k] }");
	printf("space.compare eq=%d,%d,%d params=%d,%d,%d "
		"tuples=%d,%d,%d tuple=%d domain=%d range=%d\n",
		isl_space_is_equal(relation, same),
		isl_space_is_equal(relation, other_params),
		isl_space_is_equal(relation, other_tuple),
		isl_space_has_equal_params(relation, same),
		isl_space_has_equal_params(relation, other_params),
		isl_space_has_equal_params(relation, other_tuple),
		isl_space_has_equal_tuples(relation, same),
		isl_space_has_equal_tuples(relation, other_params),
		isl_space_has_equal_tuples(relation, other_tuple),
		isl_space_tuple_is_equal(relation, isl_dim_in,
			domain, isl_dim_set),
		isl_space_is_domain(domain, relation),
		isl_space_is_range(range, relation));
	isl_space_free(domain);
	isl_space_free(range);
	isl_space_free(relation);
	isl_space_free(same);
	isl_space_free(other_params);
	isl_space_free(other_tuple);
}

static void exercise_local_space_surface(isl_ctx *ctx)
{
	isl_local_space *metadata;
	isl_local_space *plain;
	isl_local_space *unknown_one;
	isl_local_space *unknown_two;
	isl_space *space;
	isl_id *id;
	isl_id *p;
	isl_id *i;

	metadata = isl_local_space_from_space(isl_space_read_from_str(ctx,
		"[p] -> { D[i] -> R[j, k] }"));
	p = isl_id_alloc(ctx, "p", NULL);
	i = isl_id_alloc(ctx, "i", NULL);
	id = isl_local_space_get_dim_id(metadata, isl_dim_out, 1);
	space = isl_local_space_get_space(metadata);
	{
		char *space_text = isl_space_to_str(space);
		printf("local.meta dims=%ld,%ld,%ld,%ld ctx=%d shape=%d,%d "
			"dim=%d,%d,%s,%s find=%d,%d space=%s\n",
			(long)isl_local_space_dim(metadata, isl_dim_param),
			(long)isl_local_space_dim(metadata, isl_dim_in),
			(long)isl_local_space_dim(metadata, isl_dim_out),
			(long)isl_local_space_dim(metadata, isl_dim_div),
			isl_local_space_get_ctx(metadata) == ctx,
			isl_local_space_is_params(metadata),
			isl_local_space_is_set(metadata),
			isl_local_space_has_dim_id(metadata, isl_dim_param, 0),
			isl_local_space_has_dim_name(metadata, isl_dim_in, 0),
			isl_id_get_name(id),
			isl_local_space_get_dim_name(metadata, isl_dim_out, 0),
			isl_local_space_find_dim_by_name(metadata,
				isl_dim_param, "p"),
			isl_local_space_find_dim_by_name(metadata,
				isl_dim_in, "missing"),
			space_text);
		free(space_text);
	}
	isl_space_free(space);
	isl_id_free(id);
	id = isl_local_space_get_dim_id(metadata, isl_dim_param, 0);
	printf("local.meta-identity %d ", id == p);
	isl_id_free(id);
	id = isl_local_space_get_dim_id(metadata, isl_dim_in, 0);
	printf("%d\n", id == i);
	isl_id_free(id);
	isl_id_free(p);
	isl_id_free(i);

	{
		isl_local_space *local = isl_local_space_from_space(
			isl_space_read_from_str(ctx, "{ [i, j] }"));
		local = isl_local_space_set_dim_name(local, isl_dim_set, 0, "I");
		local = isl_local_space_set_dim_id(local, isl_dim_set, 1,
			isl_id_alloc(ctx, "J", NULL));
		local = isl_local_space_set_tuple_id(local, isl_dim_set,
			isl_id_alloc(ctx, "S", NULL));
		print_local_value("local.set-metadata", local);
	}
	{
		isl_local_space *params = isl_local_space_from_space(
			isl_space_params_alloc(ctx, 1));
		isl_local_space *set = isl_local_space_from_space(
			isl_space_read_from_str(ctx, "{ S[i] }"));
		printf("local.shape params=%d,%d set=%d,%d\n",
			isl_local_space_is_params(params),
			isl_local_space_is_params(metadata),
			isl_local_space_is_set(set),
			isl_local_space_is_set(metadata));
		isl_local_space_free(params);
		isl_local_space_free(set);
	}
	isl_local_space_free(metadata);

	print_local_value("local.domain",
		isl_local_space_domain(isl_local_space_from_space(
			isl_space_read_from_str(ctx,
				"[p] -> { D[i] -> R[j, k] }"))));
	print_local_value("local.range",
		isl_local_space_range(isl_local_space_from_space(
			isl_space_read_from_str(ctx,
				"[p] -> { D[i] -> R[j, k] }"))));
	print_local_value("local.from-domain",
		isl_local_space_from_domain(isl_local_space_from_space(
			isl_space_read_from_str(ctx, "[p] -> { D[i] }"))));
	print_local_value("local.set-from-params",
		isl_local_space_set_from_params(isl_local_space_from_space(
			isl_space_read_from_str(ctx, "[p] -> { : }"))));
	print_local_value("local.wrap",
		isl_local_space_wrap(isl_local_space_from_space(
			isl_space_read_from_str(ctx,
				"[p] -> { D[i] -> R[j, k] }"))));
	print_local_value("local.flatten-domain",
		isl_local_space_flatten_domain(isl_local_space_add_dims(
			isl_local_space_from_space(isl_space_read_from_str(ctx,
				"{ [A[a] -> B[b, c]] -> R[r] }")),
			isl_dim_div, 1)));
	print_local_value("local.flatten-range",
		isl_local_space_flatten_range(isl_local_space_add_dims(
			isl_local_space_from_space(isl_space_read_from_str(ctx,
				"{ D[d] -> [A[a] -> B[b, c]] }")),
			isl_dim_div, 1)));

	plain = isl_local_space_from_space(
		isl_space_read_from_str(ctx, "{ S[i] }"));
	unknown_one = isl_local_space_add_dims(
		isl_local_space_copy(plain), isl_dim_div, 1);
	unknown_two = isl_local_space_add_dims(
		isl_local_space_copy(plain), isl_dim_div, 2);
	print_local_value("local.intersect.empty-empty",
		isl_local_space_intersect(
			isl_local_space_copy(plain),
			isl_local_space_copy(plain)));
	print_local_value("local.intersect.empty-unknown",
		isl_local_space_intersect(
			isl_local_space_copy(plain),
			isl_local_space_copy(unknown_one)));
	print_local_value("local.intersect.unknown-same",
		isl_local_space_intersect(
			isl_local_space_copy(unknown_one),
			isl_local_space_copy(unknown_one)));
	print_local_value("local.intersect.unknown-more",
		isl_local_space_intersect(
			isl_local_space_copy(unknown_one), unknown_two));
	{
		isl_local_space *different = isl_local_space_from_space(
			isl_space_read_from_str(ctx, "{ T[i] }"));
		printf("local.equal %d %d %d\n",
			isl_local_space_is_equal(plain, plain),
			isl_local_space_is_equal(unknown_one, unknown_one),
			isl_local_space_is_equal(plain, different));
		isl_local_space_free(different);
	}
	isl_local_space_free(plain);
	isl_local_space_free(unknown_one);

	{
		isl_local_space *explicit_first = local_from_aff(ctx,
			"{ A[i] -> [floor((i)/2)] }");
		isl_local_space *explicit_same = local_from_aff(ctx,
			"{ A[i] -> [floor((i)/2)] }");
		isl_local_space *explicit_second = local_from_aff(ctx,
			"{ A[i] -> [floor((1 + i)/2)] }");
		isl_local_space *recursive = local_from_aff(ctx,
			"{ A[i] -> [floor((i)/2) + "
			"floor((1 + floor((i)/2))/3)] }");
		printf("local.equal-explicit %d %d\n",
			isl_local_space_is_equal(explicit_first, explicit_same),
			isl_local_space_is_equal(explicit_first, explicit_second));
		print_aff_value("local.div", isl_local_space_get_div(
			isl_local_space_copy(explicit_second), 0));
		print_local_value("local.intersect.explicit-same",
			isl_local_space_intersect(
				isl_local_space_copy(explicit_first),
				explicit_same));
		print_local_value("local.intersect.explicit-distinct",
			isl_local_space_intersect(
				isl_local_space_copy(explicit_first),
				explicit_second));
		print_local_value("local.intersect.explicit-recursive",
			isl_local_space_intersect(explicit_first, recursive));
	}
}

static isl_multi_id *multi_id_from_names(isl_ctx *ctx, const char *space_text,
	const char *const *names, int n)
{
	isl_id_list *list = isl_id_list_alloc(ctx, n);
	int index;

	for (index = 0; index < n; ++index)
		list = isl_id_list_add(list,
			isl_id_alloc(ctx, names[index], NULL));
	return isl_multi_id_from_id_list(
		isl_space_read_from_str(ctx, space_text), list);
}

static void exercise_multi_id_surface(isl_ctx *ctx)
{
	static const char *const names[] = {"x", "y"};
	isl_multi_id *from_list = multi_id_from_names(ctx,
		"[p] -> { S[a, b] }", names, 2);
	isl_id *id0;
	isl_id *id1;
	isl_id_list *list;
	isl_space *domain;
	isl_space *space;
	char *domain_text;
	char *space_text;
	isl_id *list_id0;
	isl_id *list_id1;
	int user;

	print_multi_id_value("multi-id.from-list",
		isl_multi_id_copy(from_list));
	id0 = isl_multi_id_get_at(from_list, 0);
	id1 = isl_multi_id_get_at(from_list, 1);
	list = isl_multi_id_get_list(from_list);
	list_id0 = isl_id_list_get_at(list, 0);
	list_id1 = isl_id_list_get_at(list, 1);
	domain = isl_multi_id_get_domain_space(from_list);
	space = isl_multi_id_get_space(from_list);
	domain_text = isl_space_to_str(domain);
	space_text = isl_space_to_str(space);
	printf("multi-id.meta size=%ld empty=%d ctx=%d at=%s,%s "
		"list=%s,%s domain=%s space=%s\n",
		(long)isl_multi_id_size(from_list),
		isl_multi_id_size(from_list) == 0,
		isl_multi_id_get_ctx(from_list) == ctx,
		isl_id_get_name(id0), isl_id_get_name(id1),
		isl_id_get_name(list_id0), isl_id_get_name(list_id1),
		domain_text, space_text);
	free(domain_text);
	free(space_text);
	isl_id_list_free(list);
	isl_space_free(domain);
	isl_space_free(space);
	isl_id_free(id0);
	isl_id_free(id1);
	isl_id_free(list_id0);
	isl_id_free(list_id1);

	print_multi_id_value("multi-id.set-at",
		isl_multi_id_set_at(isl_multi_id_copy(from_list), 1,
			isl_id_alloc(ctx, "z", NULL)));
	print_multi_id_value("multi-id.align",
		isl_multi_id_align_params(
			multi_id(ctx, "[b, a] -> { S[x, y] }"),
			isl_space_read_from_str(ctx,
				"[a, c, b] -> { M[m] }")));
	isl_multi_id_free(from_list);

	{
		isl_space *payload_space = isl_space_params_alloc(ctx, 1);
		isl_multi_id *payload;
		static const char *const one_name[] = {"x"};
		char *before;
		char *after;

		payload_space = isl_space_set_dim_id(payload_space,
			isl_dim_param, 0, isl_id_alloc(ctx, "p", &user));
		payload_space = isl_space_add_unnamed_tuple_ui(payload_space, 1);
		payload_space = isl_space_set_dim_id(payload_space,
			isl_dim_set, 0, isl_id_alloc(ctx, "a", &user));
		payload_space = isl_space_set_tuple_id(payload_space,
			isl_dim_set, isl_id_alloc(ctx, "S", &user));
		{
			isl_id_list *payload_list = isl_id_list_alloc(ctx, 1);
			payload_list = isl_id_list_add(payload_list,
				isl_id_alloc(ctx, one_name[0], NULL));
			payload = isl_multi_id_from_id_list(payload_space,
				payload_list);
		}
		before = isl_multi_id_to_str(payload);
		payload = isl_multi_id_reset_user(payload);
		after = isl_multi_id_to_str(payload);
		printf("multi-id.reset-user before=%d after=%d %s\n",
			strstr(before, "@0x") != NULL,
			strstr(after, "@0x") == NULL, after);
		free(before);
		free(after);
		isl_multi_id_free(payload);
	}

	print_multi_id_value("multi-id.range-product",
		isl_multi_id_range_product(
			multi_id(ctx, "[p] -> { A[x] }"),
			multi_id(ctx, "[p] -> { B[y, z] }")));
	print_multi_id_value("multi-id.flat-range-product",
		isl_multi_id_flat_range_product(
			multi_id(ctx, "[p] -> { A[x] }"),
			multi_id(ctx, "[p] -> { B[y, z] }")));
	print_multi_id_value("multi-id.factor-range",
		isl_multi_id_factor_range(isl_multi_id_range_product(
			multi_id(ctx, "[p] -> { A[x] }"),
			multi_id(ctx, "[p] -> { B[y, z] }"))));
	print_multi_id_value("multi-id.range-factor-domain",
		isl_multi_id_range_factor_domain(
			isl_multi_id_range_product(
				isl_multi_id_from_range(
					multi_id(ctx, "[p] -> { A[x] }")),
				isl_multi_id_from_range(
					multi_id(ctx, "[p] -> { B[y, z] }")))));
	print_multi_id_value("multi-id.range-factor-range",
		isl_multi_id_range_factor_range(
			isl_multi_id_range_product(
				isl_multi_id_from_range(
					multi_id(ctx, "[p] -> { A[x] }")),
				isl_multi_id_from_range(
					multi_id(ctx, "[p] -> { B[y, z] }")))));
	print_multi_id_value("multi-id.flatten-range",
		isl_multi_id_flatten_range(isl_multi_id_range_product(
			isl_multi_id_from_range(
				multi_id(ctx, "[p] -> { A[x] }")),
			isl_multi_id_from_range(
				multi_id(ctx, "[p] -> { B[y, z] }")))));
	{
		isl_multi_id *product = isl_multi_id_range_product(
			multi_id(ctx, "[p] -> { A[x] }"),
			multi_id(ctx, "[p] -> { B[y, z] }"));
		isl_multi_id *left = multi_id(ctx, "[p] -> { A[x] }");
		isl_multi_id *map_product = isl_multi_id_range_product(
			isl_multi_id_from_range(
				multi_id(ctx, "[p] -> { A[x] }")),
			isl_multi_id_from_range(
				multi_id(ctx, "[p] -> { B[y, z] }")));
		printf("multi-id.range-wrapping %d %d %d\n",
			isl_multi_id_range_is_wrapping(product),
			isl_multi_id_range_is_wrapping(left),
			isl_multi_id_range_is_wrapping(map_product));
		isl_multi_id_free(product);
		isl_multi_id_free(left);
		isl_multi_id_free(map_product);
	}
	print_multi_id_value("multi-id.from-range",
		isl_multi_id_from_range(
			multi_id(ctx, "[p] -> { A[x] }")));
	print_multi_id_value("multi-id.range-splice",
		isl_multi_id_range_splice(
			multi_id(ctx, "[p] -> { A[x, w] }"), 1,
			multi_id(ctx, "[p] -> { B[y, z] }")));
	print_multi_id_value("multi-id.empty",
		multi_id_from_names(ctx, "{ Z[] }", names, 0));
}

static isl_multi_val *multi_val_from_longs(isl_ctx *ctx,
	const char *space_text, const long *values, int n)
{
	isl_val_list *list = isl_val_list_alloc(ctx, n);
	int index;

	for (index = 0; index < n; ++index)
		list = isl_val_list_add(list,
			isl_val_int_from_si(ctx, values[index]));
	return isl_multi_val_from_val_list(
		isl_space_read_from_str(ctx, space_text), list);
}

static void exercise_multi_val_surface(isl_ctx *ctx)
{
	static const long from_values[] = {-7, 5};
	isl_multi_val *from_list = multi_val_from_longs(ctx,
		"[p] -> { S[a, b] }", from_values, 2);
	isl_val *value0;
	isl_val *value1;
	isl_val *list_value0;
	isl_val *list_value1;
	isl_val_list *list;
	isl_space *domain;
	isl_space *space;
	isl_id *id;
	isl_id *find_id;
	isl_id *has_id;
	int find_pos;
	int has_dim_id;
	char *value0_text;
	char *value1_text;
	char *list_value0_text;
	char *list_value1_text;
	char *domain_text;
	char *space_text;
	int user;

	print_multi_val_value("multi-val.from-list",
		isl_multi_val_copy(from_list));
	value0 = isl_multi_val_get_at(from_list, 0);
	value1 = isl_multi_val_get_at(from_list, 1);
	value0_text = isl_val_to_str(value0);
	value1_text = isl_val_to_str(value1);
	list = isl_multi_val_get_list(from_list);
	list_value0 = isl_val_list_get_at(list, 0);
	list_value1 = isl_val_list_get_at(list, 1);
	list_value0_text = isl_val_to_str(list_value0);
	list_value1_text = isl_val_to_str(list_value1);
	domain = isl_multi_val_get_domain_space(from_list);
	space = isl_multi_val_get_space(from_list);
	domain_text = isl_space_to_str(domain);
	space_text = isl_space_to_str(space);
	id = isl_multi_val_get_range_tuple_id(from_list);
	printf("multi-val.meta size=%ld empty=%d ctx=%d at=%s,%s "
		"list=%s,%s dims=%ld,%ld,%ld domain=%s space=%s "
		"range-id=%s tuple=",
		(long)isl_multi_val_size(from_list),
		isl_multi_val_size(from_list) == 0,
		isl_multi_val_get_ctx(from_list) == ctx,
		value0_text, value1_text, list_value0_text, list_value1_text,
		(long)isl_multi_val_dim(from_list, isl_dim_param),
		(long)isl_multi_val_dim(from_list, isl_dim_out),
		(long)isl_multi_val_dim(from_list, isl_dim_all),
		domain_text, space_text, isl_id_get_name(id));
	isl_id_free(id);
	id = isl_multi_val_get_tuple_id(from_list, isl_dim_out);
	printf("%s:%s dim-id=", isl_id_get_name(id),
		isl_multi_val_get_tuple_name(from_list, isl_dim_out));
	isl_id_free(id);
	id = isl_multi_val_get_dim_id(from_list, isl_dim_out, 1);
	find_id = isl_id_alloc(ctx, "p", NULL);
	find_pos = isl_multi_val_find_dim_by_id(from_list,
		isl_dim_param, find_id);
	isl_id_free(find_id);
	has_id = isl_multi_val_get_dim_id(from_list, isl_dim_out, 0);
	has_dim_id = has_id != NULL;
	isl_id_free(has_id);
	printf("%s find=%d,%d has=%d,%d,%d\n",
		isl_id_get_name(id),
		find_pos,
		isl_multi_val_find_dim_by_name(from_list, isl_dim_out,
			"missing"),
		isl_multi_val_has_range_tuple_id(from_list),
		isl_multi_val_has_tuple_id(from_list, isl_dim_out),
		has_dim_id);
	isl_id_free(id);
	free(value0_text);
	free(value1_text);
	free(list_value0_text);
	free(list_value1_text);
	free(domain_text);
	free(space_text);
	isl_val_free(value0);
	isl_val_free(value1);
	isl_val_free(list_value0);
	isl_val_free(list_value1);
	isl_val_list_free(list);
	isl_space_free(domain);
	isl_space_free(space);

	print_multi_val_value("multi-val.set-at",
		isl_multi_val_set_at(isl_multi_val_copy(from_list), 1,
			isl_val_int_from_si(ctx, 9)));
	print_multi_val_value("multi-val.align",
		isl_multi_val_align_params(
			multi_val(ctx, "[b, a] -> { S[1, 2] }"),
			isl_space_read_from_str(ctx,
				"[a, c, b] -> { M[m] }")));
	print_multi_val_value("multi-val.set-dim-id",
		isl_multi_val_set_dim_id(
			multi_val(ctx, "[p] -> { S[1, 2] }"),
			isl_dim_out, 0, isl_id_alloc(ctx, "I", NULL)));
	print_multi_val_value("multi-val.set-dim-name",
		isl_multi_val_set_dim_name(
			multi_val(ctx, "[p] -> { S[1, 2] }"),
			isl_dim_out, 1, "J"));
	print_multi_val_value("multi-val.set-range-tuple-id",
		isl_multi_val_set_range_tuple_id(
			multi_val(ctx, "{ [1, 2] }"),
			isl_id_alloc(ctx, "R", NULL)));
	print_multi_val_value("multi-val.set-tuple-id",
		isl_multi_val_set_tuple_id(
			multi_val(ctx, "{ [1, 2] }"), isl_dim_out,
			isl_id_alloc(ctx, "S", NULL)));
	print_multi_val_value("multi-val.set-tuple-name",
		isl_multi_val_set_tuple_name(
			multi_val(ctx, "{ [1, 2] }"), isl_dim_out, "T"));
	print_multi_val_value("multi-val.reset-range-tuple-id",
		isl_multi_val_reset_range_tuple_id(
			multi_val(ctx, "{ R[1, 2] }")));
	print_multi_val_value("multi-val.reset-tuple-id",
		isl_multi_val_reset_tuple_id(
			multi_val(ctx, "{ R[1, 2] }"), isl_dim_out));
	isl_multi_val_free(from_list);

	{
		isl_space *payload_space = isl_space_params_alloc(ctx, 1);
		isl_val_list *payload_list = isl_val_list_alloc(ctx, 1);
		isl_multi_val *payload;
		char *before;
		char *after;

		payload_space = isl_space_set_dim_id(payload_space,
			isl_dim_param, 0, isl_id_alloc(ctx, "p", &user));
		payload_space = isl_space_add_unnamed_tuple_ui(payload_space, 1);
		payload_space = isl_space_set_dim_id(payload_space,
			isl_dim_set, 0, isl_id_alloc(ctx, "a", &user));
		payload_space = isl_space_set_tuple_id(payload_space,
			isl_dim_set, isl_id_alloc(ctx, "S", &user));
		payload_list = isl_val_list_add(payload_list,
			isl_val_one(ctx));
		payload = isl_multi_val_from_val_list(payload_space, payload_list);
		before = isl_multi_val_to_str(payload);
		payload = isl_multi_val_reset_user(payload);
		after = isl_multi_val_to_str(payload);
		printf("multi-val.reset-user before=%d after=%d %s\n",
			strstr(before, "@0x") != NULL,
			strstr(after, "@0x") == NULL, after);
		free(before);
		free(after);
		isl_multi_val_free(payload);
	}

	{
		isl_multi_val *nan = multi_val(ctx, "{ [NaN, 0] }");
		isl_multi_val *finite = multi_val(ctx, "{ [0, 1] }");
		isl_multi_val *empty = isl_multi_val_zero(
			isl_space_read_from_str(ctx, "{ Z[] }"));
		isl_multi_val *zeros = multi_val(ctx, "{ [0, 0] }");
		printf("multi-val.predicates nan=%d,%d,%d zero=%d,%d,%d\n",
			isl_multi_val_involves_nan(nan),
			isl_multi_val_involves_nan(finite),
			isl_multi_val_involves_nan(empty),
			isl_multi_val_is_zero(zeros),
			isl_multi_val_is_zero(finite),
			isl_multi_val_is_zero(empty));
		isl_multi_val_free(nan);
		isl_multi_val_free(finite);
		isl_multi_val_free(empty);
		isl_multi_val_free(zeros);
	}
	print_multi_val_value("multi-val.zero",
		isl_multi_val_zero(isl_space_read_from_str(ctx,
			"[p] -> { Z[a, b] }")));
	print_multi_val_value("multi-val.empty",
		multi_val_from_longs(ctx, "{ Z[] }", from_values, 0));

	print_multi_val_value("multi-val.add",
		isl_multi_val_add(
			multi_val(ctx, "[p] -> { A[-7, 5, 12, -11] }"),
			multi_val(ctx, "[p] -> { A[3, -2, 5, 4] }")));
	print_multi_val_value("multi-val.sub",
		isl_multi_val_sub(
			multi_val(ctx, "[p] -> { A[-7, 5, 12, -11] }"),
			multi_val(ctx, "[p] -> { A[3, -2, 5, 4] }")));
	print_multi_val_value("multi-val.min",
		isl_multi_val_min(
			multi_val(ctx, "[p] -> { A[-7, 5, 12, -11] }"),
			multi_val(ctx, "[p] -> { A[3, -2, 5, 4] }")));
	print_multi_val_value("multi-val.max",
		isl_multi_val_max(
			multi_val(ctx, "[p] -> { A[-7, 5, 12, -11] }"),
			multi_val(ctx, "[p] -> { A[3, -2, 5, 4] }")));
	print_multi_val_value("multi-val.mod-multi",
		isl_multi_val_mod_multi_val(
			multi_val(ctx, "[p] -> { A[-7, 5, 12, -11] }"),
			multi_val(ctx, "[p] -> { A[3, -2, 5, 4] }")));
	print_multi_val_value("multi-val.scale-multi",
		isl_multi_val_scale_multi_val(
			multi_val(ctx, "[p] -> { A[-7, 5, 12, -11] }"),
			multi_val(ctx, "[p] -> { A[3, -2, 5, 4] }")));
	print_multi_val_value("multi-val.scale-down-multi",
		isl_multi_val_scale_down_multi_val(
			multi_val(ctx, "[p] -> { A[-7, 5, 12, -11] }"),
			multi_val(ctx, "[p] -> { A[3, -2, 5, 4] }")));
	print_multi_val_value("multi-val.add-val",
		isl_multi_val_add_val(
			multi_val(ctx, "[p] -> { A[-7, 5, 12, -11] }"),
			isl_val_int_from_si(ctx, 2)));
	print_multi_val_value("multi-val.mod-val",
		isl_multi_val_mod_val(
			multi_val(ctx, "[p] -> { A[-7, 5, 12, -11] }"),
			isl_val_int_from_si(ctx, 4)));
	print_multi_val_value("multi-val.scale-val",
		isl_multi_val_scale_val(
			multi_val(ctx, "[p] -> { A[-7, 5, 12, -11] }"),
			isl_val_read_from_str(ctx, "-3/2")));
	print_multi_val_value("multi-val.scale-down-val",
		isl_multi_val_scale_down_val(
			multi_val(ctx, "[p] -> { A[-7, 5, 12, -11] }"),
			isl_val_read_from_str(ctx, "-3/2")));
	print_multi_val_value("multi-val.neg",
		isl_multi_val_neg(
			multi_val(ctx, "[p] -> { A[-7, 5, 12, -11] }")));

	print_multi_val_value("multi-val.product",
		isl_multi_val_product(
			multi_val(ctx, "[p] -> { A[1] }"),
			multi_val(ctx, "[p] -> { B[2, 3] }")));
	print_multi_val_value("multi-val.range-product",
		isl_multi_val_range_product(
			multi_val(ctx, "[p] -> { A[1] }"),
			multi_val(ctx, "[p] -> { B[2, 3] }")));
	print_multi_val_value("multi-val.flat-range-product",
		isl_multi_val_flat_range_product(
			multi_val(ctx, "[p] -> { A[1] }"),
			multi_val(ctx, "[p] -> { B[2, 3] }")));
	print_multi_val_value("multi-val.factor-range",
		isl_multi_val_factor_range(isl_multi_val_range_product(
			multi_val(ctx, "[p] -> { A[1] }"),
			multi_val(ctx, "[p] -> { B[2, 3] }"))));
	print_multi_val_value("multi-val.range-factor-domain",
		isl_multi_val_range_factor_domain(
			isl_multi_val_range_product(
				isl_multi_val_from_range(
					multi_val(ctx, "[p] -> { A[1] }")),
				isl_multi_val_from_range(
					multi_val(ctx, "[p] -> { B[2, 3] }")))));
	print_multi_val_value("multi-val.range-factor-range",
		isl_multi_val_range_factor_range(
			isl_multi_val_range_product(
				isl_multi_val_from_range(
					multi_val(ctx, "[p] -> { A[1] }")),
				isl_multi_val_from_range(
					multi_val(ctx, "[p] -> { B[2, 3] }")))));
	print_multi_val_value("multi-val.flatten-range",
		isl_multi_val_flatten_range(isl_multi_val_range_product(
			isl_multi_val_from_range(
				multi_val(ctx, "[p] -> { A[1] }")),
			isl_multi_val_from_range(
				multi_val(ctx, "[p] -> { B[2, 3] }")))));
	{
		isl_multi_val *product = isl_multi_val_range_product(
			multi_val(ctx, "[p] -> { A[1] }"),
			multi_val(ctx, "[p] -> { B[2, 3] }"));
		isl_multi_val *left = multi_val(ctx, "[p] -> { A[1] }");
		isl_multi_val *map_product = isl_multi_val_range_product(
			isl_multi_val_from_range(
				multi_val(ctx, "[p] -> { A[1] }")),
			isl_multi_val_from_range(
				multi_val(ctx, "[p] -> { B[2, 3] }")));
		printf("multi-val.range-wrapping %d %d %d\n",
			isl_multi_val_range_is_wrapping(product),
			isl_multi_val_range_is_wrapping(left),
			isl_multi_val_range_is_wrapping(map_product));
		isl_multi_val_free(product);
		isl_multi_val_free(left);
		isl_multi_val_free(map_product);
	}
	print_multi_val_value("multi-val.from-range",
		isl_multi_val_from_range(
			multi_val(ctx, "[p] -> { A[1] }")));
	print_multi_val_value("multi-val.project-domain",
		isl_multi_val_project_domain_on_params(
			isl_multi_val_add_dims(isl_multi_val_from_range(
				multi_val(ctx, "[p] -> { A[1] }")),
				isl_dim_in, 2)));
	print_multi_val_value("multi-val.range-splice",
		isl_multi_val_range_splice(
			multi_val(ctx, "[p] -> { A[1, 4] }"), 1,
			multi_val(ctx, "[p] -> { B[2, 3] }")));
	print_multi_val_value("multi-val.splice",
		isl_multi_val_splice(
			isl_multi_val_add_dims(isl_multi_val_from_range(
				multi_val(ctx, "[p] -> { A[1, 4] }")),
				isl_dim_in, 2),
			1, 1,
			isl_multi_val_add_dims(isl_multi_val_from_range(
				multi_val(ctx, "[p] -> { B[2, 3] }")),
				isl_dim_in, 1)));
}

static void exercise_aff_surface(isl_ctx *ctx)
{
	const char *base_text =
		"[p] -> { S[i, j] -> [((3i - 2j + p + 5)/6)] }";
	isl_aff *base = aff(ctx, base_text);
	isl_aff *dependent = aff(ctx,
		"[p] -> { S[i, j] -> [(3 * floor((i + p)/2) + j)] }");
	isl_aff *nan;
	isl_aff *left;
	isl_aff *right;
	isl_aff *constant;
	isl_val *value;
	isl_point *point;
	const char *name;
	int found;
	int p;
	int in;
	int div;

	print_aff_value("aff.parse-to-str", isl_aff_copy(base));
	printf("aff.ctx %d\n", isl_aff_get_ctx(base) == ctx);
	p = isl_aff_dim(base, isl_dim_param);
	in = isl_aff_dim(base, isl_dim_in);
	div = isl_aff_dim(base, isl_dim_div);
	printf("aff.dim %d %d %d %d\n", p, in, div, p + in + div);
	{
		isl_val *constant_value = isl_aff_get_constant_val(base);
		isl_val *parameter = isl_aff_get_coefficient_val(base,
			isl_dim_param, 0);
		isl_val *input = isl_aff_get_coefficient_val(base,
			isl_dim_in, 0);
		isl_val *denominator = isl_aff_get_denominator_val(base);
		char *constant_text = isl_val_to_str(constant_value);
		char *parameter_text = isl_val_to_str(parameter);
		char *input_text = isl_val_to_str(input);
		char *denominator_text = isl_val_to_str(denominator);
		printf("aff.values %s %s %s %s %d\n",
			constant_text, parameter_text, input_text,
			denominator_text,
			isl_aff_coefficient_sgn(base, isl_dim_in, 1));
		free(constant_text);
		free(parameter_text);
		free(input_text);
		free(denominator_text);
		isl_val_free(constant_value);
		isl_val_free(parameter);
		isl_val_free(input);
		isl_val_free(denominator);
	}
	name = isl_aff_get_dim_name(base, isl_dim_param, 0);
	printf("aff.names %s ", name ? name : "-");
	name = isl_aff_get_dim_name(base, isl_dim_in, 1);
	found = isl_aff_find_dim_by_name(base, isl_dim_in, "j");
	printf("%s %d\n", name ? name : "-", found < 0 ? -1 : found);
	print_space_value("aff.domain-space",
		isl_aff_get_domain_space(base));
	print_space_value("aff.space", isl_aff_get_space(base));
	print_local_value("aff.domain-local",
		isl_aff_get_domain_local_space(base));
	print_local_value("aff.function-local",
		isl_aff_get_local_space(base));

	print_aff_value("aff.local-div", isl_aff_get_div(dependent, 0));
	printf("aff.involves %d%d%d%d%d%d\n",
		isl_aff_involves_dims(dependent, isl_dim_param, 0, 1),
		isl_aff_involves_dims(dependent, isl_dim_in, 0, 1),
		isl_aff_involves_dims(dependent, isl_dim_in, 1, 1),
		isl_aff_involves_dims(dependent, isl_dim_in, 0, 0),
		isl_aff_involves_dims(dependent, isl_dim_div, 0, 1),
		isl_aff_involves_locals(dependent));
	nan = isl_aff_nan_on_domain_space(
		isl_space_read_from_str(ctx, "[p] -> { S[i, j] }"));
	{
		isl_aff *constant_aff = isl_aff_val_on_domain_space(
			isl_space_read_from_str(ctx, "{ S[i] }"),
			isl_val_int_from_si(ctx, 4));
		printf("aff.predicates %d%d%d%d%d%d%d%d\n",
			isl_aff_is_cst(base),
			isl_aff_is_nan(base),
			isl_aff_plain_is_zero(base),
			isl_aff_is_cst(constant_aff),
			isl_aff_is_cst(nan),
			isl_aff_is_nan(nan),
			isl_aff_plain_is_equal(nan, nan),
			isl_aff_plain_is_equal(base, base));
		isl_aff_free(constant_aff);
	}

	print_aff_value("aff.zero-domain",
		isl_aff_zero_on_domain_space(
			isl_space_read_from_str(ctx, "[p] -> { S[i, j] }")));
	print_aff_value("aff.zero-local",
		isl_aff_zero_on_domain(
			isl_aff_get_domain_local_space(dependent)));
	print_aff_value("aff.val-domain",
		isl_aff_val_on_domain_space(
			isl_space_read_from_str(ctx, "[p] -> { S[i, j] }"),
			isl_val_read_from_str(ctx, "-7/3")));
	print_aff_value("aff.val-local",
		isl_aff_val_on_domain(
			isl_aff_get_domain_local_space(dependent),
			isl_val_read_from_str(ctx, "-7/3")));
	print_aff_value("aff.nan-local",
		isl_aff_nan_on_domain(
			isl_aff_get_domain_local_space(dependent)));
	print_aff_value("aff.var",
		isl_aff_var_on_domain(
			isl_local_space_from_space(
				isl_space_read_from_str(ctx, "[p] -> { S[i, j] }")),
			isl_dim_set, 1));
	print_aff_value("aff.param",
		isl_aff_param_on_domain_space_id(
			isl_space_read_from_str(ctx, "[p] -> { S[i, j] }"),
			isl_id_alloc(ctx, "p", NULL)));

	print_aff_value("aff.set-coefficient",
		isl_aff_set_coefficient_val(isl_aff_copy(base), isl_dim_in, 0,
			isl_val_read_from_str(ctx, "5/4")));
	print_aff_value("aff.add-coefficient",
		isl_aff_add_coefficient_val(isl_aff_copy(base), isl_dim_in, 1,
			isl_val_read_from_str(ctx, "-7/10")));
	print_aff_value("aff.add-coefficient-zero-oob",
		isl_aff_add_coefficient_val(isl_aff_copy(base), isl_dim_in, 99,
			isl_val_zero(ctx)));
	print_aff_value("aff.set-constant",
		isl_aff_set_constant_val(isl_aff_copy(base),
			isl_val_read_from_str(ctx, "5/4")));
	print_aff_value("aff.add-constant",
		isl_aff_add_constant_val(isl_aff_copy(base),
			isl_val_read_from_str(ctx, "-7/10")));
	print_aff_value("aff.add-constant-nan",
		isl_aff_add_constant_val(isl_aff_copy(base), isl_val_nan(ctx)));
	{
		isl_aff *mutated = isl_aff_set_constant_val(isl_aff_copy(nan),
			isl_val_int_from_si(ctx, 7));
		mutated = isl_aff_set_coefficient_val(mutated, isl_dim_in, 0,
			isl_val_int_from_si(ctx, 9));
		mutated = isl_aff_add_constant_val(mutated,
			isl_val_int_from_si(ctx, 3));
		mutated = isl_aff_add_coefficient_val(mutated, isl_dim_in, 1,
			isl_val_int_from_si(ctx, 2));
		print_aff_value("aff.nan-mutation", mutated);
	}

	{
		isl_aff *metadata = isl_aff_set_dim_name(isl_aff_copy(base),
			isl_dim_param, 0, "q");
		metadata = isl_aff_set_dim_id(metadata, isl_dim_in, 0,
			isl_id_alloc(ctx, "x", NULL));
		metadata = isl_aff_set_tuple_id(metadata, isl_dim_in,
			isl_id_alloc(ctx, "T", NULL));
		print_aff_value("aff.set-metadata", metadata);
	}

	left = aff(ctx, "[p] -> { S[i] -> [((i + p)/2)] }");
	right = aff(ctx, "[p] -> { S[i] -> [(floor((i + 1)/3))] }");
	print_aff_value("aff.add",
		isl_aff_add(isl_aff_copy(left), isl_aff_copy(right)));
	print_aff_value("aff.sub",
		isl_aff_sub(isl_aff_copy(left), isl_aff_copy(right)));
	print_aff_value("aff.neg", isl_aff_neg(isl_aff_copy(left)));
	print_aff_value("aff.floor", isl_aff_floor(isl_aff_copy(left)));
	print_aff_value("aff.ceil", isl_aff_ceil(isl_aff_copy(left)));
	print_aff_value("aff.floor-constant",
		isl_aff_floor(aff(ctx, "{ S[i] -> [(-7/3)] }")));
	print_aff_value("aff.ceil-constant",
		isl_aff_ceil(aff(ctx, "{ S[i] -> [(-7/3)] }")));
	print_aff_value("aff.mod",
		isl_aff_mod_val(aff(ctx, "{ S[i] -> [(3i - 7)] }"),
			isl_val_int_from_si(ctx, 5)));
	print_aff_value("aff.scale",
		isl_aff_scale_val(isl_aff_copy(left),
			isl_val_read_from_str(ctx, "-14/9")));
	print_aff_value("aff.scale-zero",
		isl_aff_scale_val(isl_aff_copy(dependent), isl_val_zero(ctx)));
	print_aff_value("aff.scale-down",
		isl_aff_scale_down_val(isl_aff_copy(left),
			isl_val_read_from_str(ctx, "14/9")));
	print_aff_value("aff.scale-nan",
		isl_aff_scale_val(isl_aff_copy(left), isl_val_nan(ctx)));
	isl_ctx_reset_error(ctx);
	constant = aff(ctx, "[p] -> { S[i] -> [(-7/3)] }");
	print_aff_value("aff.mul-right",
		isl_aff_mul(isl_aff_copy(left), isl_aff_copy(constant)));
	print_aff_value("aff.mul-left",
		isl_aff_mul(isl_aff_copy(constant), isl_aff_copy(left)));
	print_aff_value("aff.div-positive",
		isl_aff_div(isl_aff_copy(left),
			isl_aff_neg(isl_aff_copy(constant))));
	print_aff_value("aff.div-negative",
		isl_aff_div(isl_aff_copy(left), isl_aff_copy(constant)));
	print_aff_value("aff.div-zero",
		isl_aff_div(isl_aff_copy(left),
			isl_aff_zero_on_domain_space(
				isl_aff_get_domain_space(left))));
	print_aff_value("aff.mul-nan",
		isl_aff_mul(isl_aff_copy(left), isl_aff_copy(nan)));

	print_aff_value("aff.add-params",
		isl_aff_add_dims(isl_aff_copy(base), isl_dim_param, 2));
	print_aff_value("aff.add-domain",
		isl_aff_add_dims(isl_aff_copy(base), isl_dim_in, 2));
	print_aff_value("aff.add-div",
		isl_aff_add_dims(isl_aff_copy(base), isl_dim_div, 2));
	print_aff_value("aff.insert-params",
		isl_aff_insert_dims(isl_aff_copy(base), isl_dim_param, 0, 2));
	print_aff_value("aff.insert-domain",
		isl_aff_insert_dims(isl_aff_copy(base), isl_dim_in, 1, 2));
	print_aff_value("aff.insert-div",
		isl_aff_insert_dims(isl_aff_copy(dependent), isl_dim_div, 0, 2));
	print_aff_value("aff.drop-params",
		isl_aff_drop_dims(isl_aff_copy(base), isl_dim_param, 0, 1));
	print_aff_value("aff.drop-domain",
		isl_aff_drop_dims(isl_aff_copy(base), isl_dim_in, 0, 1));
	print_aff_value("aff.drop-div",
		isl_aff_drop_dims(isl_aff_copy(dependent), isl_dim_div, 0, 1));
	print_aff_value("aff.move-param-domain",
		isl_aff_move_dims(isl_aff_copy(base), isl_dim_in, 1,
			isl_dim_param, 0, 1));
	print_aff_value("aff.move-domain-param",
		isl_aff_move_dims(isl_aff_copy(base), isl_dim_param, 1,
			isl_dim_in, 0, 1));
	print_aff_value("aff.align",
		isl_aff_align_params(isl_aff_copy(base),
			isl_space_read_from_str(ctx, "[q, p] -> { M[] }")));
	print_aff_value("aff.domain-reverse",
		isl_aff_domain_reverse(aff(ctx,
			"[p] -> { [A[i] -> B[j, k]] -> "
			"[(p + 2i + 3j + 5k)] }")));

	point = isl_point_zero(isl_aff_get_domain_space(base));
	point = isl_point_set_coordinate_val(point, isl_dim_param, 0,
		isl_val_int_from_si(ctx, 2));
	point = isl_point_set_coordinate_val(point, isl_dim_set, 0,
		isl_val_int_from_si(ctx, 5));
	point = isl_point_set_coordinate_val(point, isl_dim_set, 1,
		isl_val_int_from_si(ctx, -1));
	value = isl_aff_eval(isl_aff_copy(base), point);
	{
		char *text = isl_val_to_str(value);
		printf("aff.eval %s\n", text);
		free(text);
	}
	isl_val_free(value);

	isl_aff_free(constant);
	isl_aff_free(right);
	isl_aff_free(left);
	isl_aff_free(nan);
	isl_aff_free(dependent);
	isl_aff_free(base);
}

static void exercise_constraint_surface(isl_ctx *ctx)
{
	isl_local_space *local = isl_local_space_from_space(
		isl_space_read_from_str(ctx, "[p] -> { S[i, j] }"));
	isl_constraint *equality = isl_constraint_alloc_equality(
		isl_local_space_copy(local));
	isl_constraint *inequality = isl_constraint_alloc_inequality(
		isl_local_space_copy(local));
	isl_local_space *division_local;
	isl_constraint *lower;
	isl_constraint *upper;
	isl_constraint *from_equality;
	isl_constraint *from_inequality;
	isl_constraint *map_constraint;
	isl_aff *from_aff;
	const char *name;
	int p;
	int in;
	int div;

	equality = isl_constraint_set_constant_val(equality,
		isl_val_int_from_si(ctx, 5));
	equality = isl_constraint_set_coefficient_val(equality,
		isl_dim_param, 0, isl_val_int_from_si(ctx, 1));
	equality = isl_constraint_set_coefficient_val(equality,
		isl_dim_set, 0, isl_val_int_from_si(ctx, 3));
	equality = isl_constraint_set_coefficient_val(equality,
		isl_dim_set, 1, isl_val_int_from_si(ctx, -2));
	inequality = isl_constraint_set_constant_si(inequality, 5);
	inequality = isl_constraint_set_coefficient_si(inequality,
		isl_dim_param, 0, 1);
	inequality = isl_constraint_set_coefficient_si(inequality,
		isl_dim_set, 0, 3);
	inequality = isl_constraint_set_coefficient_si(inequality,
		isl_dim_set, 1, -2);
	print_constraint_value("constraint.alloc-equality",
		isl_constraint_copy(equality));
	print_constraint_value("constraint.alloc-inequality",
		isl_constraint_copy(inequality));
	printf("constraint.ctx %d\n", isl_constraint_get_ctx(equality) == ctx);
	p = isl_constraint_dim(equality, isl_dim_param);
	in = isl_constraint_dim(equality, isl_dim_set);
	div = isl_constraint_dim(equality, isl_dim_div);
	printf("constraint.dim %d %d %d %d\n", p, in, div, p + in + div);
	{
		isl_val *constant = isl_constraint_get_constant_val(equality);
		isl_val *parameter = isl_constraint_get_coefficient_val(equality,
			isl_dim_param, 0);
		isl_val *input = isl_constraint_get_coefficient_val(equality,
			isl_dim_set, 1);
		char *constant_text = isl_val_to_str(constant);
		char *parameter_text = isl_val_to_str(parameter);
		char *input_text = isl_val_to_str(input);
		name = isl_constraint_get_dim_name(equality, isl_dim_set, 0);
		printf("constraint.values %s %s %s %s\n",
			constant_text, parameter_text, input_text,
			name ? name : "-");
		free(constant_text);
		free(parameter_text);
		free(input_text);
		isl_val_free(constant);
		isl_val_free(parameter);
		isl_val_free(input);
	}
	print_space_value("constraint.space",
		isl_constraint_get_space(equality));
	print_local_value("constraint.local",
		isl_constraint_get_local_space(equality));
	printf("constraint.involves %d%d%d%d\n",
		isl_constraint_involves_dims(equality, isl_dim_param, 0, 1),
		isl_constraint_involves_dims(equality, isl_dim_set, 0, 1),
		isl_constraint_involves_dims(equality, isl_dim_set, 1, 1),
		isl_constraint_involves_dims(equality, isl_dim_set, 0, 0));
	printf("constraint.kind-bounds %d%d%d%d\n",
		isl_constraint_is_equality(equality),
		isl_constraint_is_equality(inequality),
		isl_constraint_is_lower_bound(inequality, isl_dim_set, 0),
		isl_constraint_is_upper_bound(inequality, isl_dim_set, 1));
	print_constraint_value("constraint.set",
		isl_constraint_set_coefficient_si(
			isl_constraint_set_constant_si(
				isl_constraint_copy(inequality), -7),
			isl_dim_set, 0, 11));
	print_constraint_value("constraint.negate",
		isl_constraint_negate(isl_constraint_copy(inequality)));
	print_aff_value("constraint.aff",
		isl_constraint_get_aff(equality));
	print_aff_value("constraint.bound-lower",
		isl_constraint_get_bound(inequality, isl_dim_set, 0));
	print_aff_value("constraint.bound-upper",
		isl_constraint_get_bound(inequality, isl_dim_set, 1));

	{
		isl_aff *division = aff(ctx,
			"{ S[i] -> [(floor((i + 1)/2))] }");
		division_local = isl_aff_get_domain_local_space(division);
		isl_aff_free(division);
	}
	lower = isl_constraint_alloc_inequality(
		isl_local_space_copy(division_local));
	lower = isl_constraint_set_constant_si(lower, 1);
	lower = isl_constraint_set_coefficient_si(lower,
		isl_dim_set, 0, 1);
	lower = isl_constraint_set_coefficient_si(lower,
		isl_dim_div, 0, -2);
	upper = isl_constraint_alloc_inequality(
		isl_local_space_copy(division_local));
	upper = isl_constraint_set_constant_si(upper, 0);
	upper = isl_constraint_set_coefficient_si(upper,
		isl_dim_set, 0, -1);
	upper = isl_constraint_set_coefficient_si(upper,
		isl_dim_div, 0, 2);
	print_aff_value("constraint.div", isl_constraint_get_div(lower, 0));
	{
		isl_constraint *division_equality = isl_constraint_alloc_equality(
			isl_local_space_copy(division_local));
		printf("constraint.div-predicates %d%d%d%d\n",
			isl_constraint_is_div_constraint(lower),
			isl_constraint_is_div_constraint(upper),
			isl_constraint_is_div_constraint(division_equality),
			isl_constraint_involves_dims(lower,
				isl_dim_set, 0, 1));
		isl_constraint_free(division_equality);
	}

	from_aff = aff(ctx, "{ S[i] -> [((3i + 6)/4)] }");
	from_equality = isl_equality_from_aff(isl_aff_copy(from_aff));
	from_inequality = isl_inequality_from_aff(from_aff);
	print_constraint_value("constraint.from-equality",
		isl_constraint_copy(from_equality));
	print_constraint_value("constraint.from-inequality",
		isl_constraint_copy(from_inequality));
	{
		isl_constraint *changed_constant =
			isl_constraint_set_constant_si(
				isl_constraint_copy(from_equality), 99);
		isl_constraint *changed_coefficient =
			isl_constraint_set_coefficient_si(
				isl_constraint_copy(from_equality),
				isl_dim_set, 0, -9);
		printf("constraint.compare %d %d %d %d %d %d\n",
			sign_int(isl_constraint_plain_cmp(from_equality,
				from_inequality)),
			sign_int(isl_constraint_cmp_last_non_zero(from_equality,
				from_inequality)),
			isl_constraint_is_equal(from_equality, from_inequality),
			sign_int(isl_constraint_plain_cmp(from_equality,
				changed_constant)),
			sign_int(isl_constraint_cmp_last_non_zero(from_equality,
				changed_coefficient)),
			isl_constraint_is_equal(from_equality, from_equality));
		isl_constraint_free(changed_constant);
		isl_constraint_free(changed_coefficient);
	}

	map_constraint = isl_constraint_alloc_inequality(
		isl_local_space_from_space(isl_space_read_from_str(ctx,
			"[p] -> { D[i] -> R[j] }")));
	map_constraint = isl_constraint_set_constant_si(map_constraint, 1);
	map_constraint = isl_constraint_set_coefficient_si(map_constraint,
		isl_dim_in, 0, 2);
	map_constraint = isl_constraint_set_coefficient_si(map_constraint,
		isl_dim_out, 0, -3);
	{
		isl_val *coefficient = isl_constraint_get_coefficient_val(
			map_constraint, isl_dim_out, 0);
		char *text = isl_val_to_str(coefficient);
		printf("constraint.map-dims %ld %ld %s %d\n",
			(long)isl_constraint_dim(map_constraint, isl_dim_in),
			(long)isl_constraint_dim(map_constraint, isl_dim_out),
			text,
			isl_constraint_involves_dims(map_constraint,
				isl_dim_out, 0, 1));
		free(text);
		isl_val_free(coefficient);
	}

	isl_constraint_free(map_constraint);
	isl_constraint_free(from_inequality);
	isl_constraint_free(from_equality);
	isl_constraint_free(upper);
	isl_constraint_free(lower);
	isl_local_space_free(division_local);
	isl_constraint_free(inequality);
	isl_constraint_free(equality);
	isl_local_space_free(local);
}

static void exercise_point_surface(isl_ctx *ctx)
{
	isl_point *zero = isl_point_zero(
		isl_space_read_from_str(ctx, "[p] -> { S[i, j] }"));
	isl_point *point;

	print_point_value("point.zero", isl_point_copy(zero));
	printf("point.ctx %d\n", isl_point_get_ctx(zero) == ctx);
	print_space_value("point.space", isl_point_get_space(zero));
	{
		isl_val *p = isl_point_get_coordinate_val(zero,
			isl_dim_param, 0);
		isl_val *i = isl_point_get_coordinate_val(zero,
			isl_dim_set, 0);
		isl_val *j = isl_point_get_coordinate_val(zero,
			isl_dim_set, 1);
		char *p_text = isl_val_to_str(p);
		char *i_text = isl_val_to_str(i);
		char *j_text = isl_val_to_str(j);
		printf("point.zero-coordinates %s %s %s\n",
			p_text, i_text, j_text);
		free(p_text);
		free(i_text);
		free(j_text);
		isl_val_free(p);
		isl_val_free(i);
		isl_val_free(j);
	}
	point = isl_point_set_coordinate_val(isl_point_copy(zero),
		isl_dim_param, 0, isl_val_read_from_str(ctx, "2/3"));
	point = isl_point_set_coordinate_val(point, isl_dim_set, 0,
		isl_val_read_from_str(ctx, "-5/7"));
	point = isl_point_set_coordinate_val(point, isl_dim_set, 1,
		isl_val_read_from_str(ctx, "11/4"));
	print_point_value("point.set", isl_point_copy(point));
	{
		isl_val *p = isl_point_get_coordinate_val(point,
			isl_dim_param, 0);
		isl_val *i = isl_point_get_coordinate_val(point,
			isl_dim_set, 0);
		isl_val *j = isl_point_get_coordinate_val(point,
			isl_dim_set, 1);
		char *p_text = isl_val_to_str(p);
		char *i_text = isl_val_to_str(i);
		char *j_text = isl_val_to_str(j);
		printf("point.coordinates %s %s %s\n",
			p_text, i_text, j_text);
		free(p_text);
		free(i_text);
		free(j_text);
		isl_val_free(p);
		isl_val_free(i);
		isl_val_free(j);
	}
	print_multi_val_value("point.multi-val",
		isl_point_get_multi_val(point));

	isl_point_free(point);
	isl_point_free(zero);
}

static void exercise_multi_aff_surface(isl_ctx *ctx)
{
	isl_multi_aff *base = multi_aff(ctx);
	isl_multi_aff *other = multi_aff_other(ctx);
	isl_aff *component;
	isl_aff_list *list;
	isl_space *domain;
	isl_id *id;
	const char *name;

	print_multi_aff_value("multi-aff.from-components",
		isl_multi_aff_copy(base));
	print_multi_aff_value("multi-aff.from-aff",
		isl_multi_aff_from_aff(
			aff(ctx, "[p] -> { D[i, j] -> [(i - j + p)] }")));
	component = isl_multi_aff_get_at(base, 1);
	print_multi_aff_value("multi-aff.component",
		isl_multi_aff_from_aff(component));
	list = isl_multi_aff_get_list(base);
	printf("multi-aff.list %ld ", (long)isl_aff_list_size(list));
	{
		isl_size n = isl_aff_list_size(list);
		int i;
		for (i = 0; i < n; ++i) {
			isl_aff *item = isl_aff_list_get_at(list, i);
			char *text = isl_aff_to_str(item);
			if (i)
				printf(";");
			printf("%s", text);
			free(text);
			isl_aff_free(item);
		}
		printf("\n");
	}
	isl_aff_list_free(list);
	print_space_value("multi-aff.domain",
		isl_multi_aff_get_domain_space(base));
	id = isl_multi_aff_get_dim_id(base, isl_dim_param, 0);
	name = id ? isl_id_get_name(id) : NULL;
	printf("multi-aff.metadata %s ", name ? name : "-");
	isl_id_free(id);
	id = isl_id_alloc(ctx, "j", NULL);
	printf("%d ", isl_multi_aff_find_dim_by_id(base, isl_dim_in, id));
	isl_id_free(id);
	printf("%d ", isl_multi_aff_find_dim_by_name(base, isl_dim_out, "y"));
	name = isl_multi_aff_get_tuple_name(base, isl_dim_in);
	printf("%s ", name ? name : "-");
	name = isl_multi_aff_get_tuple_name(base, isl_dim_out);
	printf("%s %d %d ", name ? name : "-",
		isl_multi_aff_has_tuple_id(base, isl_dim_in),
		isl_multi_aff_has_range_tuple_id(base));
	id = isl_multi_aff_get_range_tuple_id(base);
	name = id ? isl_id_get_name(id) : NULL;
	printf("%s\n", name ? name : "-");
	isl_id_free(id);
	{
		isl_multi_aff *tuple_ids = isl_multi_aff_set_tuple_id(
			isl_multi_aff_copy(base), isl_dim_in,
			isl_id_alloc(ctx, "X-id", NULL));
		tuple_ids = isl_multi_aff_set_range_tuple_id(tuple_ids,
			isl_id_alloc(ctx, "Y-id", NULL));
		id = isl_multi_aff_get_tuple_id(tuple_ids, isl_dim_in);
		printf("multi-aff.tuple-ids %s ",
			id ? isl_id_get_name(id) : "-");
		isl_id_free(id);
		id = isl_multi_aff_get_range_tuple_id(tuple_ids);
		printf("%s\n", id ? isl_id_get_name(id) : "-");
		isl_id_free(id);
		isl_multi_aff_free(tuple_ids);
	}
	print_multi_val_value("multi-aff.constant",
		isl_multi_aff_get_constant_multi_val(base));
	{
		isl_bool output = isl_multi_aff_involves_dims(base,
			isl_dim_out, 0, 2);
		printf("multi-aff.involves %d%d%d%d%d\n",
		isl_multi_aff_involves_dims(base, isl_dim_param, 0, 1),
		isl_multi_aff_involves_dims(base, isl_dim_in, 0, 1),
		isl_multi_aff_involves_dims(base, isl_dim_in, 1, 1),
		output < 0,
		isl_multi_aff_involves_locals(base));
		isl_ctx_reset_error(ctx);
	}

	print_multi_aff_value("multi-aff.add",
		isl_multi_aff_add(isl_multi_aff_copy(base),
			isl_multi_aff_copy(other)));
	print_multi_aff_value("multi-aff.sub",
		isl_multi_aff_sub(isl_multi_aff_copy(base),
			isl_multi_aff_copy(other)));
	print_multi_aff_value("multi-aff.neg",
		isl_multi_aff_neg(isl_multi_aff_copy(base)));
	print_multi_aff_value("multi-aff.floor",
		isl_multi_aff_floor(isl_multi_aff_copy(other)));
	print_multi_aff_value("multi-aff.add-constant",
		isl_multi_aff_add_constant_val(isl_multi_aff_copy(base),
			isl_val_int_from_si(ctx, -2)));
	print_multi_aff_value("multi-aff.add-constant-multi",
		isl_multi_aff_add_constant_multi_val(
			isl_multi_aff_copy(base),
			multi_val(ctx, "[p] -> { R[2, -3] }")));
	print_multi_aff_value("multi-aff.scale",
		isl_multi_aff_scale_val(isl_multi_aff_copy(base),
			isl_val_read_from_str(ctx, "-7/3")));
	print_multi_aff_value("multi-aff.scale-multi",
		isl_multi_aff_scale_multi_val(isl_multi_aff_copy(base),
			multi_val(ctx, "[p] -> { R[2, -3] }")));
	print_multi_aff_value("multi-aff.scale-down",
		isl_multi_aff_scale_down_val(isl_multi_aff_copy(base),
			isl_val_read_from_str(ctx, "7/3")));
	print_multi_aff_value("multi-aff.scale-down-multi",
		isl_multi_aff_scale_down_multi_val(
			isl_multi_aff_copy(base),
			multi_val(ctx, "[p] -> { R[2, 3] }")));
	print_multi_aff_value("multi-aff.set",
		isl_multi_aff_set_at(isl_multi_aff_copy(base), 1,
			aff(ctx, "[p] -> { D[i, j] -> [(i - 2j)] }")));

	print_multi_aff_value("multi-aff.add-params",
		isl_multi_aff_add_dims(isl_multi_aff_copy(base),
			isl_dim_param, 2));
	print_multi_aff_value("multi-aff.add-domain",
		isl_multi_aff_add_dims(isl_multi_aff_copy(base),
			isl_dim_in, 2));
	print_multi_aff_value("multi-aff.insert-params",
		isl_multi_aff_insert_dims(isl_multi_aff_copy(base),
			isl_dim_param, 0, 2));
	print_multi_aff_value("multi-aff.insert-domain",
		isl_multi_aff_insert_dims(isl_multi_aff_copy(base),
			isl_dim_in, 1, 2));
	print_multi_aff_value("multi-aff.drop-params",
		isl_multi_aff_drop_dims(isl_multi_aff_copy(base),
			isl_dim_param, 0, 1));
	print_multi_aff_value("multi-aff.drop-domain",
		isl_multi_aff_drop_dims(isl_multi_aff_copy(base),
			isl_dim_in, 0, 1));
	print_multi_aff_value("multi-aff.drop-range",
		isl_multi_aff_drop_dims(isl_multi_aff_copy(base),
			isl_dim_out, 0, 1));
	print_multi_aff_value("multi-aff.move-param-domain",
		isl_multi_aff_move_dims(isl_multi_aff_copy(base),
			isl_dim_in, 1, isl_dim_param, 0, 1));
	print_multi_aff_value("multi-aff.move-domain-param",
		isl_multi_aff_move_dims(isl_multi_aff_copy(base),
			isl_dim_param, 1, isl_dim_in, 0, 1));
	print_multi_aff_value("multi-aff.align",
		isl_multi_aff_align_params(isl_multi_aff_copy(base),
			isl_space_read_from_str(ctx, "[q, p] -> { M[] }")));

	{
		isl_multi_aff *metadata = isl_multi_aff_set_dim_name(
			isl_multi_aff_copy(base), isl_dim_param, 0, "q");
		metadata = isl_multi_aff_set_dim_id(metadata, isl_dim_in, 0,
			isl_id_alloc(ctx, "u", NULL));
		metadata = isl_multi_aff_set_dim_name(metadata,
			isl_dim_out, 1, "v");
		metadata = isl_multi_aff_set_tuple_name(metadata,
			isl_dim_in, "X");
		metadata = isl_multi_aff_set_tuple_name(metadata,
			isl_dim_out, "Y");
		print_multi_aff_value("multi-aff.set-metadata",
			isl_multi_aff_copy(metadata));
		print_multi_aff_value("multi-aff.reset-tuples",
			isl_multi_aff_reset_range_tuple_id(
				isl_multi_aff_reset_tuple_id(
					isl_multi_aff_copy(metadata),
					isl_dim_in)));
		print_multi_aff_value("multi-aff.reset-user",
			isl_multi_aff_reset_user(metadata));
	}

	print_multi_aff_value("multi-aff.project-out",
		isl_multi_aff_project_out_map(
			isl_space_read_from_str(ctx,
				"[p] -> { D[i, j, k] }"),
			isl_dim_set, 1, 1));
	print_multi_aff_value("multi-aff.domain-reverse",
		isl_multi_aff_domain_reverse(
			isl_multi_aff_read_from_str(ctx,
				"[p] -> { [A[i] -> B[j, k]] -> "
				"R[p + i + 2j + 3k, i - j + k] }")));
	printf("multi-aff.compare %d %d\n",
		sign_int(isl_multi_aff_plain_cmp(base, base)),
		sign_int(isl_multi_aff_plain_cmp(base,
			isl_multi_aff_add_constant_val(
				isl_multi_aff_copy(base),
				isl_val_one(ctx)))));

	domain = isl_multi_aff_get_domain_space(base);
	isl_space_free(domain);
	isl_multi_aff_free(other);
	isl_multi_aff_free(base);
}

static void exercise_basic_relation_surface(isl_ctx *ctx)
{
	const char *set_text =
		"[p] -> { S[i, j] : j = p + 2i and i >= 0 and i <= 5 }";
	const char *map_text =
		"[p] -> { D[i, k] -> R[j, l] : "
		"l = k and j = p + 2i and i >= 0 }";
	isl_basic_set *set = basic_set(ctx, set_text);
	isl_basic_map *map;
	isl_id *id;
	isl_constraint *constraint;
	isl_constraint *lower;
	isl_constraint *upper;
	isl_space *space;
	isl_local_space *local;
	isl_basic_set *set_with_div;
	isl_basic_map *map_with_div;
	isl_basic_set *set_empty;
	isl_basic_set *set_universe;
	isl_basic_set *set_nat;
	isl_basic_map *map_empty;
	isl_basic_map *map_universe;
	isl_basic_map *map_nat;
	int found;

	print_basic_set_value("basic-set.fixture", isl_basic_set_copy(set));
	id = isl_basic_set_get_dim_id(set, isl_dim_param, 0);
	printf("basic-set.meta dims=%ld,%ld,%ld total=%ld ctx=%d "
		"id=%s names=%s,%s tuple=%s involves=%d,%d,%d wrapping=%d\n",
		(long)isl_basic_set_dim(set, isl_dim_param),
		(long)isl_basic_set_dim(set, isl_dim_set),
		(long)isl_basic_set_dim(set, isl_dim_div),
		(long)isl_basic_set_total_dim(set),
		isl_basic_set_get_ctx(set) == ctx,
		isl_id_get_name(id),
		isl_basic_set_get_dim_name(set, isl_dim_param, 0),
		isl_basic_set_get_dim_name(set, isl_dim_set, 1),
		isl_basic_set_get_tuple_name(set),
		isl_basic_set_involves_dims(set, isl_dim_param, 0, 1),
		isl_basic_set_involves_dims(set, isl_dim_set, 0, 1),
		isl_basic_set_involves_dims(set, isl_dim_div, 0, 0),
		isl_basic_set_is_wrapping(set));
	isl_id_free(id);
	{
		isl_basic_set *anonymous = isl_basic_set_universe(
			isl_space_set_alloc(ctx, 0, 1));
		isl_id *missing = isl_basic_set_get_dim_id(
			anonymous, isl_dim_set, 0);
		printf("basic-set.meta-unnamed id=%d name=%d\n",
			missing == NULL,
			isl_basic_set_get_dim_name(
				anonymous, isl_dim_set, 0) == NULL);
		isl_id_free(missing);
		isl_basic_set_free(anonymous);
		isl_ctx_reset_error(ctx);
	}
	print_space_value("basic-set.space", isl_basic_set_get_space(set));
	print_local_value("basic-set.local",
		isl_basic_set_get_local_space(set));
	print_basic_set_constraints("basic-set.constraints",
		isl_basic_set_copy(set));
	constraint = NULL;
	found = isl_basic_set_has_defining_equality(set, isl_dim_set, 1,
						    &constraint);
	print_optional_constraint("basic-set.defining-equality", found,
				  constraint);
	constraint = NULL;
	found = isl_basic_set_has_defining_equality(set, isl_dim_set, 0,
						    &constraint);
	print_optional_constraint("basic-set.defining-equality-none", found,
				  constraint);

	{
		isl_basic_set *bounded = basic_set(ctx,
			"{ S[i, j] : 2j - i >= 0 and 1 + i - 2j >= 0 }");
		lower = NULL;
		upper = NULL;
		found = isl_basic_set_has_defining_inequalities(bounded,
				isl_dim_set, 1, &lower, &upper);
		print_optional_constraint("basic-set.defining-inequalities-lower",
					  found, lower);
		print_optional_constraint("basic-set.defining-inequalities-upper",
					  found, upper);
		lower = NULL;
		upper = NULL;
		found = isl_basic_set_has_defining_inequalities(bounded,
				isl_dim_set, 0, &lower, &upper);
		printf("basic-set.defining-inequalities-none %d\n", found > 0);
		isl_constraint_free(lower);
		isl_constraint_free(upper);
		isl_basic_set_free(bounded);
	}

	set_with_div = isl_basic_set_from_constraint(isl_equality_from_aff(
		aff(ctx, "[p] -> { S[i, j] -> "
			"[(j - floor((1 + p + i)/3))] }")));
	print_mat("basic-set.div-raw-inequalities-matrix",
		isl_basic_set_inequalities_matrix(set_with_div,
			isl_dim_div, isl_dim_set, isl_dim_param, isl_dim_cst));
	print_basic_set_constraints("basic-set.div-constraints",
		isl_basic_set_copy(set_with_div));
	print_mat("basic-set.div-after-constraints-matrix",
		isl_basic_set_inequalities_matrix(set_with_div,
			isl_dim_div, isl_dim_set, isl_dim_param, isl_dim_cst));
	print_basic_set_value("basic-set.div-fixture",
			      isl_basic_set_copy(set_with_div));
	print_mat("basic-set.div-after-display-matrix",
		isl_basic_set_inequalities_matrix(set_with_div,
			isl_dim_div, isl_dim_set, isl_dim_param, isl_dim_cst));
	print_aff_value("basic-set.div", isl_basic_set_get_div(set_with_div, 0));
	{
		isl_basic_set *mixed =
			(isl_basic_set *)phase012_raw_mixed_div_basic_set(ctx);
		isl_aff *selected = isl_basic_set_get_div(mixed, 0);
		printf("basic-set.div-other-unknown-error %d\n",
			selected == NULL);
		isl_aff_free(selected);
		isl_basic_set_free(mixed);
		isl_ctx_reset_error(ctx);
	}
	print_mat("basic-set.equalities-matrix",
		isl_basic_set_equalities_matrix(set_with_div,
			isl_dim_div, isl_dim_set, isl_dim_param, isl_dim_cst));
	print_mat("basic-set.inequalities-matrix",
		isl_basic_set_inequalities_matrix(set_with_div,
			isl_dim_div, isl_dim_set, isl_dim_param, isl_dim_cst));
	isl_basic_set_free(set_with_div);

	print_basic_set_value("basic-set.from-constraint",
		isl_basic_set_from_constraint(isl_equality_from_aff(
			aff(ctx, "[p] -> { S[i] -> [(3 + p - 2i)] }"))));

	space = isl_space_read_from_str(ctx, "[p] -> { S[i, j] }");
	set_empty = isl_basic_set_empty(isl_space_copy(space));
	set_universe = isl_basic_set_universe(isl_space_copy(space));
	set_nat = isl_basic_set_nat_universe(space);
	printf("basic-set.plain empty=%d,%d,%d universe=%d,%d,%d "
		"equal=%d,%d,%d rational=%d,%d,%d\n",
		isl_basic_set_plain_is_empty(set_empty),
		isl_basic_set_plain_is_empty(set_universe),
		isl_basic_set_plain_is_empty(set),
		isl_basic_set_plain_is_universe(set_empty),
		isl_basic_set_plain_is_universe(set_universe),
		isl_basic_set_plain_is_universe(set_nat),
		isl_basic_set_plain_is_equal(set, set),
		isl_basic_set_plain_is_equal(set, basic_set(ctx, set_text)),
		isl_basic_set_plain_is_equal(set, basic_set(ctx,
			"[p] -> { S[i, j] : "
			"j = p + 2i and i >= 0 and i <= 4 }")),
		isl_basic_set_is_rational(set),
		isl_basic_set_is_rational(isl_basic_set_set_rational(
			isl_basic_set_copy(set))),
		isl_basic_set_is_rational(set_nat));
	print_basic_set_value("basic-set.nat-universe",
			      isl_basic_set_copy(set_nat));
	print_basic_set_value("basic-set.format-universe",
		isl_basic_set_universe(
			isl_space_read_from_str(ctx, "{ S[i] }")));
	print_basic_set_value("basic-set.format-empty",
		isl_basic_set_empty(
			isl_space_read_from_str(ctx, "{ S[i] }")));
	print_basic_set_value("basic-set.format-rational",
		isl_basic_set_set_rational(isl_basic_set_from_constraint(
			isl_inequality_from_aff(
				aff(ctx, "{ S[i] -> [(2i - 1)] }")))));
	print_basic_set_value("basic-set.format-modulo",
		isl_basic_set_from_constraint(isl_equality_from_aff(
			aff(ctx,
				"{ S[i] -> [(3 * floor((1 + i)/3) - i)] }"))));
	{
		isl_basic_set *format_chain = basic_set(ctx,
			"{ S[i] : 0 <= i < 5 }");
		print_basic_set_constraints("basic-set.format-chain-constraints",
			isl_basic_set_copy(format_chain));
		print_basic_set_value("basic-set.format-chain", format_chain);
	}
	{
		isl_basic_set *format_exists = basic_set(ctx,
			"{ S[i] : exists (q : 2q <= i and i <= 3q) }");
		print_basic_set_constraints("basic-set.format-exists-constraints",
			isl_basic_set_copy(format_exists));
		print_basic_set_value("basic-set.format-exists", format_exists);
	}
	printf("basic-set.wrapping %d %d\n",
		isl_basic_set_is_wrapping(
			basic_set(ctx, "{ [A[a] -> B[b]] }")),
		isl_basic_set_is_wrapping(basic_set(ctx, "{ A[a] }")));
	{
		isl_basic_set *unknown =
			(isl_basic_set *)phase012_raw_unknown_div_coeff_basic_set(ctx);
		printf("basic-set.involves-unknown-div-coeff %d\n",
			isl_basic_set_involves_dims(
				unknown, isl_dim_set, 0, 1));
		{
			isl_set *unknown_set = isl_set_from_basic_set(
				isl_basic_set_copy(unknown));
			printf("set.bounds-unknown-div-coeff %d%d%d%d%d\n",
				isl_set_dim_has_any_lower_bound(
					unknown_set, isl_dim_set, 0),
				isl_set_dim_has_any_upper_bound(
					unknown_set, isl_dim_set, 0),
				isl_set_dim_has_lower_bound(
					unknown_set, isl_dim_set, 0),
				isl_set_dim_has_upper_bound(
					unknown_set, isl_dim_set, 0),
				isl_set_dim_is_bounded(
					unknown_set, isl_dim_set, 0));
			isl_set_free(unknown_set);
		}
		isl_basic_set_free(unknown);
	}
	print_set_pieces("basic-set.union",
		isl_basic_set_union(
			basic_set(ctx, "{ S[i] : i = 0 }"),
			basic_set(ctx, "{ S[i] : i = 1 }")));
	{
		isl_set *mismatch = isl_basic_set_union(
			basic_set(ctx, "[p] -> { S[i] : i = 0 }"),
			basic_set(ctx, "[q] -> { S[i] : i = 1 }"));
		printf("basic-set.union-space-error %d\n", mismatch == NULL);
		isl_set_free(mismatch);
		isl_ctx_reset_error(ctx);
	}
	isl_basic_set_free(set_empty);
	isl_basic_set_free(set_universe);
	isl_basic_set_free(set_nat);
	isl_basic_set_free(set);

	map = basic_map(ctx, map_text);
	print_basic_map_value("basic-map.fixture", isl_basic_map_copy(map));
	printf("basic-map.meta dims=%ld,%ld,%ld,%ld total=%ld ctx=%d "
		"names=%s,%s,%s find=%d,%d ids=%d,%d,%d tuples=%s,%s "
		"involves=%d,%d,%d\n",
		(long)isl_basic_map_dim(map, isl_dim_param),
		(long)isl_basic_map_dim(map, isl_dim_in),
		(long)isl_basic_map_dim(map, isl_dim_out),
		(long)isl_basic_map_dim(map, isl_dim_div),
		(long)isl_basic_map_total_dim(map),
		isl_basic_map_get_ctx(map) == ctx,
		isl_basic_map_get_dim_name(map, isl_dim_param, 0),
		isl_basic_map_get_dim_name(map, isl_dim_in, 1),
		isl_basic_map_get_dim_name(map, isl_dim_out, 0),
		isl_basic_map_find_dim_by_name(map, isl_dim_out, "l"),
		isl_basic_map_find_dim_by_name(map, isl_dim_out, "missing"),
		isl_basic_map_has_dim_id(map, isl_dim_param, 0),
		isl_basic_map_has_dim_id(map, isl_dim_in, 0),
		isl_basic_map_has_dim_id(map, isl_dim_out, 1),
		isl_basic_map_get_tuple_name(map, isl_dim_in),
		isl_basic_map_get_tuple_name(map, isl_dim_out),
		isl_basic_map_involves_dims(map, isl_dim_param, 0, 1),
		isl_basic_map_involves_dims(map, isl_dim_in, 1, 1),
		isl_basic_map_involves_dims(map, isl_dim_out, 0, 2));
	print_space_value("basic-map.space", isl_basic_map_get_space(map));
	print_local_value("basic-map.local",
		isl_basic_map_get_local_space(map));
	print_basic_map_constraints("basic-map.constraints",
		isl_basic_map_copy(map));
	constraint = NULL;
	found = isl_basic_map_has_defining_equality(map, isl_dim_out, 1,
						    &constraint);
	print_optional_constraint("basic-map.defining-equality", found,
				  constraint);
	constraint = NULL;
	found = isl_basic_map_has_defining_equality(map, isl_dim_in, 0,
						    &constraint);
	print_optional_constraint("basic-map.defining-equality-none", found,
				  constraint);

	map_with_div = isl_basic_set_unwrap(
		isl_basic_set_from_constraint(isl_equality_from_aff(
			aff(ctx, "[p] -> { [D[i] -> R[j]] -> "
				"[(j - floor((1 + p + i)/3))] }"))));
	print_basic_map_value("basic-map.div-fixture",
			      isl_basic_map_copy(map_with_div));
	print_mat("basic-map.equalities-matrix",
		isl_basic_map_equalities_matrix(map_with_div,
			isl_dim_out, isl_dim_cst, isl_dim_div,
			isl_dim_in, isl_dim_param));
	print_mat("basic-map.inequalities-matrix",
		isl_basic_map_inequalities_matrix(map_with_div,
			isl_dim_out, isl_dim_cst, isl_dim_div,
			isl_dim_in, isl_dim_param));
	isl_basic_map_free(map_with_div);

	local = isl_local_space_from_space(isl_space_read_from_str(ctx,
			"[p] -> { D[i] -> R[j] }"));
	constraint = isl_constraint_alloc_inequality(local);
	constraint = isl_constraint_set_constant_si(constraint, 3);
	constraint = isl_constraint_set_coefficient_si(constraint,
			isl_dim_param, 0, 1);
	constraint = isl_constraint_set_coefficient_si(constraint,
			isl_dim_in, 0, 2);
	constraint = isl_constraint_set_coefficient_si(constraint,
			isl_dim_out, 0, -1);
	print_basic_map_value("basic-map.from-constraint",
		isl_basic_map_from_constraint(constraint));

	space = isl_space_read_from_str(ctx, "[p] -> { D[i] -> R[j] }");
	map_empty = isl_basic_map_empty(isl_space_copy(space));
	map_universe = isl_basic_map_universe(isl_space_copy(space));
	map_nat = isl_basic_map_nat_universe(space);
	printf("basic-map.plain empty=%d,%d,%d universe=%d,%d,%d "
		"rational=%d,%d,%d\n",
		isl_basic_map_plain_is_empty(map_empty),
		isl_basic_map_plain_is_empty(map_universe),
		isl_basic_map_plain_is_empty(map),
		isl_basic_map_plain_is_universe(map_empty),
		isl_basic_map_plain_is_universe(map_universe),
		isl_basic_map_plain_is_universe(map_nat),
		isl_basic_map_is_rational(map),
		isl_basic_map_is_rational(isl_basic_map_set_rational(
			isl_basic_map_copy(map))),
		isl_basic_map_is_rational(map_nat));
	{
		isl_constraint *fixed_constraint =
			isl_constraint_alloc_equality(
				isl_local_space_from_space(
					isl_space_read_from_str(ctx,
						"{ D[i] -> R[j] }")));
		isl_basic_map *fixed;
		fixed_constraint = isl_constraint_set_constant_si(
			fixed_constraint, -7);
		fixed_constraint = isl_constraint_set_coefficient_si(
			fixed_constraint, isl_dim_in, 0, 1);
		fixed = isl_basic_map_from_constraint(fixed_constraint);
		print_fixed_value("basic-map.fixed",
			isl_basic_map_plain_get_val_if_fixed(
				fixed, isl_dim_in, 0));
		print_fixed_value("basic-map.fixed-none",
			isl_basic_map_plain_get_val_if_fixed(
				fixed, isl_dim_out, 0));
		isl_basic_map_free(fixed);
	}
	{
		isl_basic_map *adversarial =
			phase012_raw_adversarial_basic_map(ctx);
		print_mat("basic-map.fixed-adversarial-matrix",
			isl_basic_map_equalities_matrix(adversarial,
				isl_dim_cst, isl_dim_in, isl_dim_out,
				isl_dim_param, isl_dim_div));
		print_fixed_value("basic-map.fixed-adversarial",
			isl_basic_map_plain_get_val_if_fixed(
				adversarial, isl_dim_out, 0));
		isl_basic_map_free(adversarial);
	}
	print_basic_map_value("basic-map.nat-universe",
			      isl_basic_map_copy(map_nat));
	{
		isl_local_space *format_local = isl_local_space_from_space(
			isl_space_read_from_str(ctx, "{ D[i] -> R[j] }"));
		isl_constraint *format_constraint =
			isl_constraint_alloc_inequality(format_local);
		format_constraint = isl_constraint_set_constant_si(
			format_constraint, -1);
		format_constraint = isl_constraint_set_coefficient_si(
			format_constraint, isl_dim_in, 0, 2);
		format_constraint = isl_constraint_set_coefficient_si(
			format_constraint, isl_dim_out, 0, -1);
		print_basic_map_value("basic-map.format-rational",
			isl_basic_map_set_rational(
				isl_basic_map_from_constraint(format_constraint)));
	}
	printf("basic-map.shape %d%d%d %d%d%d %d%d%d\n",
		isl_basic_map_can_curry(isl_basic_map_universe(
			isl_space_read_from_str(ctx,
				"{ [A[a] -> B[b]] -> C[c] }"))),
		isl_basic_map_can_uncurry(isl_basic_map_universe(
			isl_space_read_from_str(ctx,
				"{ A[a] -> [B[b] -> C[c]] }"))),
		isl_basic_map_can_zip(isl_basic_map_universe(
			isl_space_read_from_str(ctx,
				"{ [A[a] -> B[b]] -> [C[c] -> E[e]] }"))),
		isl_basic_map_can_curry(isl_basic_map_universe(
			isl_space_read_from_str(ctx, "{ A[a] -> C[c] }"))),
		isl_basic_map_can_uncurry(isl_basic_map_universe(
			isl_space_read_from_str(ctx, "{ A[a] -> C[c] }"))),
		isl_basic_map_can_zip(isl_basic_map_universe(
			isl_space_read_from_str(ctx, "{ A[a] -> C[c] }"))),
		isl_basic_map_has_dim_id(map, isl_dim_param, 0),
		isl_basic_map_has_dim_id(map, isl_dim_in, 0),
		isl_basic_map_has_dim_id(map, isl_dim_out, 0));
	print_map_pieces("basic-map.union",
		isl_basic_map_union(
			basic_map(ctx, "{ D[i] -> R[j] : j = i }"),
			basic_map(ctx, "{ D[i] -> R[j] : j = i + 1 }")));
	{
		isl_map *mismatch = isl_basic_map_union(
			basic_map(ctx, "[p] -> { D[i] -> R[j] : j = i }"),
			basic_map(ctx, "[q] -> { D[i] -> R[j] : j = i + 1 }"));
		printf("basic-map.union-space-error %d\n", mismatch == NULL);
		isl_map_free(mismatch);
		isl_ctx_reset_error(ctx);
	}
	isl_basic_map_free(map_empty);
	isl_basic_map_free(map_universe);
	isl_basic_map_free(map_nat);
	isl_basic_map_free(map);
}

static void print_set_bounds(const char *label, isl_set *set)
{
	printf("%s %d%d%d%d%d\n", label,
		isl_set_dim_has_any_lower_bound(set, isl_dim_set, 0),
		isl_set_dim_has_any_upper_bound(set, isl_dim_set, 0),
		isl_set_dim_has_lower_bound(set, isl_dim_set, 0),
		isl_set_dim_has_upper_bound(set, isl_dim_set, 0),
		isl_set_dim_is_bounded(set, isl_dim_set, 0));
	isl_set_free(set);
}

static isl_map *empty_map(isl_ctx *ctx, const char *space)
{
	return isl_map_empty(isl_space_read_from_str(ctx, space));
}

static void exercise_relation_surface(isl_ctx *ctx)
{
	isl_set *set = isl_set_from_basic_set(basic_set(ctx,
		"[p] -> { S[i, j] : j = p and 0 <= i <= 2 }"));
	isl_id *set_param_id = isl_set_get_dim_id(set, isl_dim_param, 0);
	isl_id *set_tuple_id = isl_set_get_tuple_id(set);
	isl_set *anonymous_set = isl_set_from_basic_set(
		isl_basic_set_universe(isl_space_read_from_str(ctx, "{ [i] }")));
	isl_set *other_set = isl_set_empty(
		isl_space_read_from_str(ctx, "[p] -> { T[i, j] }"));
	printf("set.meta dims=%ld,%ld total=%ld ctx=%d "
		"names=%s,%s,%s find=%d,%d,%d ids=%s,%d,%d "
		"tuple=%s tuple-id=%s has=%d,%d,%d,%d,%d "
		"equal-space=%d,%d wrapping=%d\n",
		(long) isl_set_dim(set, isl_dim_param),
		(long) isl_set_dim(set, isl_dim_set),
		(long) isl_set_dim(set, isl_dim_all),
		isl_set_get_ctx(set) == ctx,
		isl_set_get_dim_name(set, isl_dim_param, 0),
		isl_set_get_dim_name(set, isl_dim_set, 0),
		isl_set_get_dim_name(set, isl_dim_set, 1),
		isl_set_find_dim_by_id(set, isl_dim_param, set_param_id),
		isl_set_find_dim_by_name(set, isl_dim_set, "j"),
		isl_set_find_dim_by_name(set, isl_dim_set, "missing"),
		isl_id_get_name(set_param_id),
		isl_set_get_dim_id(set, isl_dim_set, 0) != NULL,
		isl_set_get_dim_id(set, isl_dim_set, 1) != NULL,
		isl_set_get_tuple_name(set),
		isl_id_get_name(set_tuple_id),
		isl_set_has_dim_id(set, isl_dim_param, 0),
		isl_set_has_dim_name(set, isl_dim_set, 0),
		isl_set_has_tuple_id(set),
		isl_set_has_tuple_name(set),
		isl_set_has_tuple_id(anonymous_set),
		isl_set_has_equal_space(set, set),
		isl_set_has_equal_space(set, other_set),
		isl_set_is_wrapping(set));
	isl_set_free(other_set);
	isl_set_free(anonymous_set);
	isl_id_free(set_tuple_id);
	isl_id_free(set_param_id);
	print_space_value("set.space", isl_set_get_space(set));
	{
		isl_set *local_set = isl_set_from_basic_set(basic_set(ctx,
			"{ S[i] : exists (q : i = 2q) }"));
		isl_set *empty = isl_set_empty(
			isl_space_read_from_str(ctx, "{ S[i] }"));
		printf("set.involves %d%d%d%d locals=%d,%d,%d\n",
			isl_set_involves_dims(set, isl_dim_param, 0, 1),
			isl_set_involves_dims(set, isl_dim_set, 0, 1),
			isl_set_involves_dims(set, isl_dim_set, 1, 1),
			isl_set_involves_dims(set, isl_dim_set, 0, 0),
			isl_set_involves_locals(set),
			isl_set_involves_locals(local_set),
			isl_set_involves_locals(empty));
		isl_set_free(empty);
		isl_set_free(local_set);
	}

	{
		isl_set *empty = isl_set_empty(
			isl_space_read_from_str(ctx, "{ S[i] }"));
		isl_set *empty_from_basic = isl_set_from_basic_set(
			isl_basic_set_empty(isl_space_read_from_str(ctx, "{ S[i] }")));
		isl_set *universe = isl_set_from_basic_set(
			isl_basic_set_universe(isl_space_read_from_str(ctx, "{ S[i] }")));
		isl_set *nonempty = isl_set_from_basic_set(
			basic_set(ctx, "{ S[i] : i = 3 }"));
		printf("set.plain empty=%d,%d,%d,%d universe=%d,%d,%d,%d "
			"pieces=%ld,%ld,%ld\n",
			isl_set_plain_is_empty(empty),
			isl_set_plain_is_empty(empty_from_basic),
			isl_set_plain_is_empty(universe),
			isl_set_plain_is_empty(nonempty),
			isl_set_plain_is_universe(empty),
			isl_set_plain_is_universe(empty_from_basic),
			isl_set_plain_is_universe(universe),
			isl_set_plain_is_universe(nonempty),
			(long) isl_set_n_basic_set(empty),
			(long) isl_set_n_basic_set(empty_from_basic),
			(long) isl_set_n_basic_set(nonempty));
		print_set_pieces("set.nat-universe",
			isl_set_nat_universe(isl_space_read_from_str(ctx,
				"[p] -> { S[i, j] }")));

		print_fixed_value("set.fixed-empty",
			isl_set_plain_get_val_if_fixed(empty, isl_dim_set, 0));
		print_fixed_value("set.fixed-one",
			isl_set_plain_get_val_if_fixed(nonempty, isl_dim_set, 0));
		{
			isl_set *same = isl_basic_set_union(
				basic_set(ctx, "{ S[i] : i = 3 }"),
				basic_set(ctx, "{ S[i] : i = 3 and i >= 0 }"));
			isl_set *different = isl_basic_set_union(
				basic_set(ctx, "{ S[i] : i = 3 }"),
				basic_set(ctx, "{ S[i] : i = 4 }"));
			print_fixed_value("set.fixed-multi-same",
				isl_set_plain_get_val_if_fixed(same,
					isl_dim_set, 0));
			print_fixed_value("set.fixed-multi-different",
				isl_set_plain_get_val_if_fixed(different,
					isl_dim_set, 0));
			isl_set_free(different);
			isl_set_free(same);
		}
		{
			isl_set *fixed = isl_set_from_basic_set(basic_set(ctx,
				"[p] -> { S[i, j] : i = 3 }"));
			print_multi_val_value("set.fixed-vector",
				isl_set_get_plain_multi_val_if_fixed(fixed));
			isl_set_free(fixed);
		}

		print_set_bounds("set.bounds-empty", isl_set_copy(empty));
		print_set_bounds("set.bounds-lower",
			isl_set_from_basic_set(
				basic_set(ctx, "{ S[i] : i >= 0 }")));
		print_set_bounds("set.bounds-upper",
			isl_set_from_basic_set(
				basic_set(ctx, "{ S[i] : i <= 4 }")));
		print_set_bounds("set.bounds-equality",
			isl_set_from_basic_set(
				basic_set(ctx, "{ S[i] : i = 2 }")));
		print_set_bounds("set.bounds-mixed-pieces",
			isl_basic_set_union(
				basic_set(ctx, "{ S[i] : i >= 0 }"),
				isl_basic_set_universe(
					isl_space_read_from_str(ctx,
						"{ S[i] }"))));
		print_set_bounds("set.bounds-known-div",
			isl_set_from_basic_set(
				isl_basic_set_from_constraint(
					isl_equality_from_aff(aff(ctx,
						"{ S[i] -> "
						"[(floor(i/2))] }")))));

		printf("set.box zero=%d box=%d fixed=%d coupled=%d "
			"local=%d multi=%d\n",
			isl_set_is_box(isl_set_from_basic_set(
				isl_basic_set_universe(
					isl_space_read_from_str(ctx,
						"{ S[] }")))),
			isl_set_is_box(isl_set_from_basic_set(basic_set(ctx,
				"{ S[i, j] : 0 <= i <= 1 and "
				"2 <= j <= 3 }"))),
			isl_set_is_box(isl_set_from_basic_set(basic_set(ctx,
				"{ S[i, j] : i = 1 and j = 2 }"))),
			isl_set_is_box(isl_set_from_basic_set(basic_set(ctx,
				"{ S[i, j] : 0 <= i <= 1 and "
				"0 <= j <= i }"))),
			isl_set_is_box(isl_set_from_basic_set(basic_set(ctx,
				"{ S[i] : exists (q : i = 2q) }"))),
			isl_set_is_box(isl_basic_set_union(
				basic_set(ctx, "{ S[i] : i = 0 }"),
				basic_set(ctx, "{ S[i] : i = 1 }"))));
		{
			isl_set *empty_a = isl_set_empty(
				isl_space_read_from_str(ctx, "{ A[i] }"));
			isl_set *empty_b = isl_set_empty(
				isl_space_read_from_str(ctx, "{ B[i, j] }"));
			isl_set *zero_a = isl_set_from_basic_set(
				basic_set(ctx, "{ S[i] : i = 0 }"));
			isl_set *zero_b = isl_set_from_basic_set(
				basic_set(ctx, "{ S[i] : i = 0 }"));
			isl_set *one = isl_set_from_basic_set(
				basic_set(ctx, "{ S[i] : i = 1 }"));
			isl_set *two = isl_basic_set_union(
				basic_set(ctx, "{ S[i] : i = 0 }"),
				basic_set(ctx, "{ S[i] : i = 1 }"));
			printf("set.cmp %d %d %d %d\n",
				sign_int(isl_set_plain_cmp(empty_a, empty_b)),
				sign_int(isl_set_plain_cmp(zero_a, zero_b)),
				sign_int(isl_set_plain_cmp(zero_a, one)),
				sign_int(isl_set_plain_cmp(two, zero_a)));
			isl_set_free(two);
			isl_set_free(one);
			isl_set_free(zero_b);
			isl_set_free(zero_a);
			isl_set_free(empty_b);
			isl_set_free(empty_a);
		}
		printf("set.wrapping %d %d\n",
			isl_set_is_wrapping(isl_set_empty(
				isl_space_read_from_str(ctx,
					"{ [A[a] -> B[b]] }"))),
			isl_set_is_wrapping(isl_set_empty(
				isl_space_read_from_str(ctx, "{ A[a] }"))));

		isl_set_free(nonempty);
		isl_set_free(universe);
		isl_set_free(empty_from_basic);
		isl_set_free(empty);
	}

	{
		isl_map *map = isl_map_from_basic_map(basic_map(ctx,
			"[p] -> { D[i, k] -> R[j, l] : j = p and l = k }"));
		isl_id *param_id = isl_map_get_dim_id(map, isl_dim_param, 0);
		isl_id *domain_id = isl_map_get_tuple_id(map, isl_dim_in);
		isl_id *range_id = isl_map_get_range_tuple_id(map);
		isl_id *input_id = isl_map_get_dim_id(map, isl_dim_in, 0);
		isl_map *other = isl_map_empty(isl_space_read_from_str(ctx,
			"[p] -> { X[i, k] -> R[j, l] }"));
		printf("map.meta dims=%ld,%ld,%ld total=%ld ctx=%d "
			"names=%s,%s,%s find=%d,%d,%d ids=%d,%d,%d "
			"tuples=%s,%s,%s,%s has=%d,%d,%d,%d,%d,%d,%d,%d "
			"equal-space=%d,%d\n",
			(long) isl_map_dim(map, isl_dim_param),
			(long) isl_map_dim(map, isl_dim_in),
			(long) isl_map_dim(map, isl_dim_out),
			(long) isl_map_dim(map, isl_dim_all),
			isl_map_get_ctx(map) == ctx,
			isl_map_get_dim_name(map, isl_dim_param, 0),
			isl_map_get_dim_name(map, isl_dim_in, 0),
			isl_map_get_dim_name(map, isl_dim_out, 1),
			isl_map_find_dim_by_id(map, isl_dim_param, param_id),
			isl_map_find_dim_by_name(map, isl_dim_out, "l"),
			isl_map_find_dim_by_name(map, isl_dim_out, "missing"),
			isl_map_has_dim_id(map, isl_dim_param, 0),
			input_id != NULL,
			isl_map_has_dim_name(map, isl_dim_param, 0),
			isl_map_get_tuple_name(map, isl_dim_in),
			isl_map_get_tuple_name(map, isl_dim_out),
			isl_id_get_name(domain_id),
			isl_id_get_name(range_id),
			isl_map_has_tuple_id(map, isl_dim_in),
			isl_map_has_tuple_id(map, isl_dim_out),
			isl_map_has_tuple_name(map, isl_dim_in),
			isl_map_has_tuple_name(map, isl_dim_out),
			isl_map_has_domain_tuple_id(map),
			isl_map_has_range_tuple_id(map),
			isl_map_get_domain_tuple_id(map) != NULL,
			isl_map_get_range_tuple_id(map) != NULL,
			isl_map_has_equal_space(map, map),
			isl_map_has_equal_space(map, other));
		isl_map_free(other);
		isl_id_free(input_id);
		isl_id_free(range_id);
		isl_id_free(domain_id);
		isl_id_free(param_id);
		print_space_value("map.space", isl_map_get_space(map));
		printf("map.involves %d%d%d%d\n",
			isl_map_involves_dims(map, isl_dim_param, 0, 1),
			isl_map_involves_dims(map, isl_dim_in, 0, 1),
			isl_map_involves_dims(map, isl_dim_out, 0, 1),
			isl_map_involves_dims(map, isl_dim_out, 1, 1));

		{
			isl_map *empty = empty_map(ctx, "{ D[i] -> R[j] }");
			isl_map *empty_from_basic = isl_map_from_basic_map(
				isl_basic_map_empty(isl_space_read_from_str(ctx,
					"{ D[i] -> R[j] }")));
			isl_map *universe = isl_map_from_basic_map(
				isl_basic_map_universe(isl_space_read_from_str(ctx,
					"{ D[i] -> R[j] }")));
			isl_map *nonempty = isl_map_from_basic_map(
				basic_map(ctx, "{ D[i] -> R[j] : j = 3 }"));
			printf("map.plain empty=%d,%d,%d,%d "
				"universe=%d,%d,%d,%d pieces=%ld,%ld,%ld\n",
				isl_map_plain_is_empty(empty),
				isl_map_plain_is_empty(empty_from_basic),
				isl_map_plain_is_empty(universe),
				isl_map_plain_is_empty(nonempty),
				isl_map_plain_is_universe(empty),
				isl_map_plain_is_universe(empty_from_basic),
				isl_map_plain_is_universe(universe),
				isl_map_plain_is_universe(nonempty),
				(long) isl_map_n_basic_map(empty),
				(long) isl_map_n_basic_map(empty_from_basic),
				(long) isl_map_n_basic_map(nonempty));
			print_map_pieces("map.nat-universe",
				isl_map_nat_universe(isl_space_read_from_str(ctx,
					"[p] -> { D[i] -> R[j] }")));
			print_fixed_value("map.fixed-empty",
				isl_map_plain_get_val_if_fixed(empty,
					isl_dim_out, 0));
			print_fixed_value("map.fixed-one",
				isl_map_plain_get_val_if_fixed(nonempty,
					isl_dim_out, 0));
			{
				isl_map *same = isl_basic_map_union(
					basic_map(ctx,
						"{ D[i] -> R[j] : j = 3 }"),
					basic_map(ctx,
						"{ D[i] -> R[j] : "
						"j = 3 and i >= 0 }"));
				isl_map *different = isl_basic_map_union(
					basic_map(ctx,
						"{ D[i] -> R[j] : j = 3 }"),
					basic_map(ctx,
						"{ D[i] -> R[j] : j = 4 }"));
				print_fixed_value("map.fixed-multi-same",
					isl_map_plain_get_val_if_fixed(same,
						isl_dim_out, 0));
				print_fixed_value("map.fixed-multi-different",
					isl_map_plain_get_val_if_fixed(different,
						isl_dim_out, 0));
				isl_map_free(different);
				isl_map_free(same);
			}
			{
				isl_map *functional = isl_map_from_basic_map(
					basic_map(ctx,
						"{ D[i] -> R[j] : "
						"j = i + 1 }"));
				isl_map *free = isl_map_from_basic_map(
					basic_map(ctx,
						"{ D[i] -> R[j] : j >= i }"));
				isl_map *div_map = isl_map_from_basic_map(
					phase012_raw_single_valued_div_map(ctx));
				isl_map *modulo = isl_map_from_basic_map(
					basic_map(ctx,
						"{ D[] -> R[j] : "
						"0 <= j <= 1 and "
						"j mod 2 = 0 }"));
				isl_map *multi = isl_basic_map_union(
					basic_map(ctx,
						"{ D[i] -> R[j] : j = i }"),
					basic_map(ctx,
						"{ D[i] -> R[j] : "
						"j = i + 1 }"));
				printf("map.single-valued "
					"empty=%d fixed=%d free=%d "
					"known-div=%d modulo=%d multi=%d\n",
					isl_map_plain_is_single_valued(empty),
					isl_map_plain_is_single_valued(
						functional),
					isl_map_plain_is_single_valued(free),
					isl_map_plain_is_single_valued(
						div_map),
					isl_map_plain_is_single_valued(
						modulo),
					isl_map_plain_is_single_valued(multi));
				isl_map_free(multi);
				isl_map_free(modulo);
				isl_map_free(div_map);
				isl_map_free(free);
				isl_map_free(functional);
			}
			isl_map_free(nonempty);
			isl_map_free(universe);
			isl_map_free(empty_from_basic);
			isl_map_free(empty);
		}

		{
			isl_map *curry = empty_map(ctx,
				"{ [A[a] -> B[b]] -> C[c] }");
			isl_map *uncurry = empty_map(ctx,
				"{ A[a] -> [B[b] -> C[c]] }");
			isl_map *range_curry = empty_map(ctx,
				"{ A[a] -> [[B[b] -> C[c]] -> D[d]] }");
			isl_map *zip = empty_map(ctx,
				"{ [A[a] -> B[b]] -> "
				"[C[c] -> D[d]] }");
			isl_map *flat = empty_map(ctx,
				"{ A[a] -> B[b] }");
			printf("map.shape curry=%d,%d,%d,%d,%d "
				"uncurry=%d,%d,%d,%d "
				"range-curry=%d,%d,%d,%d "
				"zip=%d,%d,%d,%d,%d\n",
				isl_map_can_curry(curry),
				isl_map_can_uncurry(curry),
				isl_map_can_range_curry(curry),
				isl_map_can_zip(curry),
				isl_map_domain_is_wrapping(curry),
				isl_map_can_curry(uncurry),
				isl_map_can_uncurry(uncurry),
				isl_map_can_range_curry(uncurry),
				isl_map_range_is_wrapping(uncurry),
				isl_map_can_curry(range_curry),
				isl_map_can_uncurry(range_curry),
				isl_map_can_range_curry(range_curry),
				isl_map_range_is_wrapping(range_curry),
				isl_map_can_curry(zip),
				isl_map_can_uncurry(zip),
				isl_map_can_zip(zip),
				isl_map_is_product(zip),
				isl_map_domain_is_wrapping(zip) &&
					isl_map_range_is_wrapping(zip));
			printf("map.shape-flat %d%d%d%d%d%d%d\n",
				isl_map_can_curry(flat),
				isl_map_can_uncurry(flat),
				isl_map_can_range_curry(flat),
				isl_map_can_zip(flat),
				isl_map_is_product(flat),
				isl_map_domain_is_wrapping(flat),
				isl_map_range_is_wrapping(flat));
			isl_map_free(flat);
			isl_map_free(zip);
			isl_map_free(range_curry);
			isl_map_free(uncurry);
			isl_map_free(curry);
		}
		isl_map_free(map);
	}
	isl_set_free(set);
}

int main(int argc, char **argv)
{
	static const char *val_cases[][2] = {
		{"NaN", "NaN"},
		{"NaN", "0"},
		{"0", "NaN"},
		{"0", "0"},
		{"0", "1"},
		{"infty", "infty"},
		{"infty", "-infty"},
		{"-7/3", "-7/3"},
		{"-7/3", "7/3"},
	};
	isl_ctx *left_ctx = isl_ctx_alloc();
	isl_ctx *right_ctx = isl_ctx_alloc();
	int i;

	if (argc == 2 && strcmp(argv[1], "dump") == 0) {
		exercise_dumps(left_ctx);
		isl_ctx_free(right_ctx);
		isl_ctx_free(left_ctx);
		return 0;
	}

	exercise_context_abort();
	exercise_context_options();
	exercise_id_hash(left_ctx);
	exercise_id_user_identity(left_ctx);
	exercise_sccs(left_ctx);
	exercise_vec_surface(left_ctx);
	exercise_mat_surface(left_ctx);
	exercise_space_surface(left_ctx);
	exercise_local_space_surface(left_ctx);
	exercise_multi_id_surface(left_ctx);
	exercise_multi_val_surface(left_ctx);
	exercise_aff_surface(left_ctx);
	exercise_constraint_surface(left_ctx);
	exercise_point_surface(left_ctx);
	exercise_multi_aff_surface(left_ctx);
	exercise_basic_relation_surface(left_ctx);
	exercise_relation_surface(left_ctx);

	printf("val.pow2-width %zu\n", sizeof(unsigned long));
	{
		static const char *exponents[] = {"-5", "-1", "0", "1", "12", "63"};
		for (i = 0; i < (int)(sizeof(exponents) / sizeof(exponents[0])); ++i) {
			isl_val *value = isl_val_read_from_str(left_ctx, exponents[i]);
			char *text;
			value = isl_val_pow2(value);
			text = isl_val_to_str(value);
			printf("val.pow2 %s %s\n", exponents[i], text);
			free(text);
			isl_val_free(value);
		}
	}
	{
		isl_val *invalid = isl_val_read_from_str(left_ctx, "1/2");
		invalid = isl_val_pow2(invalid);
		printf("val.pow2-invalid %d\n", invalid == NULL);
		isl_val_free(invalid);
		isl_ctx_reset_error(left_ctx);
	}
	print_val_double("val.get-d.zero", left_ctx, "0");
	print_val_double("val.get-d.third", left_ctx, "1/3");
	print_val_double("val.get-d.large", left_ctx,
		"123456789012345678901234567890/7");
	{
		isl_val *invalid = isl_val_infty(left_ctx);
		double result = isl_val_get_d(invalid);
		printf("val.get-d-invalid %d\n",
			result == 0 && isl_ctx_last_error(left_ctx) != isl_error_none);
		isl_val_free(invalid);
		isl_ctx_reset_error(left_ctx);
	}
	{
		static const unsigned char chunks[] = {
			0x01, 0x23, 0x45, 0x67, 0x89, 0xab, 0xcd, 0xef
		};
		print_val_from_chunks("val.from-chunks-1", left_ctx, 1, 8, chunks);
		print_val_from_chunks("val.from-chunks-2", left_ctx, 2, 4, chunks);
		print_val_from_chunks("val.from-chunks-4", left_ctx, 4, 2, chunks);
		print_val_from_chunks("val.from-chunks-empty", left_ctx, 4, 0, chunks);
	}
	print_abs_chunks("val.abs-chunks-zero", left_ctx, "0", 4);
	print_abs_chunks("val.abs-chunks-positive", left_ctx,
		"123456789012345678901234567890", 3);
	print_abs_chunks("val.abs-chunks-negative", left_ctx,
		"-123456789012345678901234567890", 4);
	print_abs_chunks("val.abs-chunks-invalid", left_ctx, "infty", 4);
	exercise_val_surface(left_ctx);
	{
		isl_val *value = isl_val_read_from_str(left_ctx, "4");
		isl_ctx *ctx = isl_val_get_ctx(value);
		char *text;
		value = isl_val_add(value, isl_val_one(ctx));
		text = isl_val_to_str(value);
		printf("val.ctx %s\n", text);
		free(text);
		isl_val_free(value);
	}
	print_id_prefix("parse.id-trailing", left_ctx, "name trailing");
	print_id_prefix("parse.id-quoted-trailing", left_ctx,
		"\"name with spaces\" trailing");
	print_id_prefix("parse.id-invalid", left_ctx, "");
	print_val_prefix("parse.val-trailing", left_ctx, "-7/3 trailing");
	print_val_prefix("parse.val-nan-trailing", left_ctx, "NaN trailing");
	print_val_prefix("parse.val-invalid", left_ctx, "-NaN");
	print_set_space("parse.space-trailing",
		isl_space_read_from_str(left_ctx, "{ S[i] } trailing"));
	print_multi_val_value("parse.multi-val-trailing",
		isl_multi_val_read_from_str(left_ctx, "{ S[1, 2] } trailing"));
	{
		isl_multi_id *multi =
			isl_multi_id_read_from_str(left_ctx, "{ S[x, y] } trailing");
		char *text = isl_multi_id_to_str(multi);
		printf("parse.multi-id-trailing %s\n", text);
		free(text);
		isl_multi_id_free(multi);
	}

	for (i = 0; i < (int)(sizeof(val_cases) / sizeof(val_cases[0])); ++i) {
		isl_val *left = isl_val_read_from_str(left_ctx, val_cases[i][0]);
		isl_val *right = isl_val_read_from_str(right_ctx, val_cases[i][1]);
		printf("val.eq-ne %d %d\n", isl_val_eq(left, right),
			isl_val_ne(left, right));
		isl_val_free(left);
		isl_val_free(right);
	}

	print_multi_val("multi-val.equal",
		multi_val(left_ctx, "{ A[1, 2] }"),
		multi_val(left_ctx, "{ A[1, 2] }"));
	{
		isl_multi_val *left = multi_val(left_ctx, "{ A[1, 2] }");
		isl_multi_val *right = multi_val(left_ctx, "{ A[1, 2] }");
		printf("multi-val.is-equal %d\n",
			isl_multi_val_is_equal(left, right));
		isl_multi_val_free(left);
		isl_multi_val_free(right);
	}
	print_multi_val("multi-val.count",
		multi_val(left_ctx, "{ A[1, 2] }"),
		multi_val(left_ctx, "{ A[1] }"));
	print_multi_val("multi-val.value",
		multi_val(left_ctx, "{ A[1, 2] }"),
		multi_val(left_ctx, "{ A[1, 3] }"));
	print_multi_val("multi-val.tuple",
		multi_val(left_ctx, "{ A[1, 2] }"),
		multi_val(left_ctx, "{ B[1, 2] }"));
	print_multi_val("multi-val.nan",
		multi_val(left_ctx, "{ [NaN] }"),
		multi_val(left_ctx, "{ [NaN] }"));
	{
		isl_multi_val *left = multi_val(left_ctx, "{ [NaN] }");
		isl_multi_val *right = multi_val(left_ctx, "{ [NaN] }");
		printf("multi-val.is-equal-nan %d\n",
			isl_multi_val_is_equal(left, right));
		isl_multi_val_free(left);
		isl_multi_val_free(right);
	}
	print_multi_val("multi-val.cross-anonymous",
		multi_val(left_ctx, "{ [1, 2] }"),
		multi_val(right_ctx, "{ [1, 2] }"));
	print_multi_val("multi-val.cross-named",
		multi_val(left_ctx, "{ A[1, 2] }"),
		multi_val(right_ctx, "{ A[1, 2] }"));
	{
		isl_multi_val *left = multi_val(left_ctx, "{ A[1, 2] }");
		isl_multi_val *right = multi_val(left_ctx, "{ A[1, 2] }");
		left = isl_multi_val_set_dim_name(left, isl_dim_out, 0, "left");
		right = isl_multi_val_set_dim_name(right, isl_dim_out, 0, "right");
		print_multi_val("multi-val.dim-metadata", left, right);
	}

	print_multi_id("multi-id.equal",
		multi_id(left_ctx, "{ [x, y] }"),
		multi_id(left_ctx, "{ [x, y] }"));
	print_multi_id("multi-id.count",
		multi_id(left_ctx, "{ [x, y] }"),
		multi_id(left_ctx, "{ [x] }"));
	print_multi_id("multi-id.value",
		multi_id(left_ctx, "{ [x, y] }"),
		multi_id(left_ctx, "{ [x, z] }"));
	print_multi_id("multi-id.cross-anonymous",
		multi_id(left_ctx, "{ [x, y] }"),
		multi_id(right_ctx, "{ [x, y] }"));
	print_multi_id("multi-id.cross-named",
		multi_id(left_ctx, "{ A[x, y] }"),
		multi_id(right_ctx, "{ A[x, y] }"));
	{
		int user;
		isl_id *id = isl_id_alloc(left_ctx, "x", &user);
		isl_multi_id *left = isl_multi_id_set_at(
			multi_id(left_ctx, "{ [x] }"), 0, isl_id_copy(id));
		isl_multi_id *right = isl_multi_id_set_at(
			multi_id(left_ctx, "{ [x] }"), 0, id);
		print_multi_id("multi-id.shared-payload", left, right);
	}
	{
		int left_user;
		int right_user;
		isl_multi_id *left = isl_multi_id_set_at(
			multi_id(left_ctx, "{ [x] }"), 0,
			isl_id_alloc(left_ctx, "x", &left_user));
		isl_multi_id *right = isl_multi_id_set_at(
			multi_id(left_ctx, "{ [x] }"), 0,
			isl_id_alloc(left_ctx, "x", &right_user));
		print_multi_id("multi-id.distinct-payload", left, right);
	}

	print_set_space("space.add-zero-name",
		isl_space_add_dims(
			isl_space_read_from_str(left_ctx, "{ S[i] }"),
			isl_dim_set, 0));
	print_set_space("space.add-zero-wrap",
		isl_space_add_dims(
			isl_space_read_from_str(left_ctx, "{ [A[i] -> B[j]] }"),
			isl_dim_set, 0));
	print_set_space("space.add-one",
		isl_space_add_dims(
			isl_space_read_from_str(left_ctx, "{ S[i] }"),
			isl_dim_set, 1));
	print_set_space("space.insert-zero-invalid-pos",
		isl_space_insert_dims(
			isl_space_read_from_str(left_ctx, "{ S[i] }"),
			isl_dim_set, (unsigned)-1, 0));
	print_set_space("space.insert-one",
		isl_space_insert_dims(
			isl_space_read_from_str(left_ctx, "{ S[a, b] }"),
			isl_dim_set, 1, 1));
	print_set_space("space.drop-zero-invalid-pos",
		isl_space_drop_dims(
			isl_space_read_from_str(left_ctx, "{ S[i] }"),
			isl_dim_set, (unsigned)-1, 0));
	print_set_space("space.drop-one",
		isl_space_drop_dims(
			isl_space_read_from_str(left_ctx, "{ S[a, b, c] }"),
			isl_dim_set, 1, 1));
	print_map_space("space.move-zero-invalid-pos",
		isl_space_move_dims(
			isl_space_read_from_str(left_ctx, "{ D[i] -> R[j] }"),
			isl_dim_out, (unsigned)-1, isl_dim_in, (unsigned)-1, 0));
	print_set_space("space.move-same-position",
		isl_space_move_dims(
			isl_space_read_from_str(left_ctx, "{ S[a, b] }"),
			isl_dim_set, 0, isl_dim_set, 0, 1));
	print_map_space("space.move-param-to-in",
		isl_space_move_dims(
			isl_space_read_from_str(left_ctx,
				"[p, q] -> { D[i] -> R[j] }"),
			isl_dim_in, 1, isl_dim_param, 0, 1));
	print_map_space("space.move-out-to-in",
		isl_space_move_dims(
			isl_space_read_from_str(left_ctx, "{ D[a] -> R[b, c] }"),
			isl_dim_in, 1, isl_dim_out, 0, 1));

	print_vec("vec.insert-zero-invalid-pos",
		isl_vec_insert_zero_els(test_vec(left_ctx), (unsigned)-1, 0));
	print_vec("vec.insert-two",
		isl_vec_insert_zero_els(test_vec(left_ctx), 1, 2));
	print_vec("vec.drop-zero-invalid-pos",
		isl_vec_drop_els(test_vec(left_ctx), (unsigned)-1, 0));
	print_vec("vec.drop-two",
		isl_vec_drop_els(test_vec(left_ctx), 1, 2));
	print_vec("vec.move-zero-invalid-pos",
		isl_vec_move_els(test_vec(left_ctx), (unsigned)-1,
				(unsigned)-1, 0));
	isl_ctx_reset_error(left_ctx);
	print_vec("vec.move-two", isl_vec_move_els(test_vec(left_ctx), 0, 2, 2));

	print_mat("mat.insert-rows-zero-invalid-pos",
		isl_mat_insert_zero_rows(test_mat(left_ctx), (unsigned)-1, 0));
	isl_ctx_reset_error(left_ctx);
	print_mat("mat.insert-cols-zero-invalid-pos",
		isl_mat_insert_zero_cols(test_mat(left_ctx), (unsigned)-1, 0));
	isl_ctx_reset_error(left_ctx);
	print_mat("mat.insert-row",
		isl_mat_insert_zero_rows(test_mat(left_ctx), 1, 1));
	print_mat("mat.insert-col",
		isl_mat_insert_zero_cols(test_mat(left_ctx), 1, 1));
	print_mat("mat.add-rows-zero",
		isl_mat_add_zero_rows(test_mat(left_ctx), 0));
	print_mat("mat.add-row", isl_mat_add_zero_rows(test_mat(left_ctx), 1));
	print_mat("mat.add-cols-zero",
		isl_mat_add_zero_cols(test_mat(left_ctx), 0));
	print_mat("mat.add-col", isl_mat_add_zero_cols(test_mat(left_ctx), 1));
	print_mat("mat.drop-cols-zero-invalid-pos",
		isl_mat_drop_cols(test_mat(left_ctx), (unsigned)-1, 0));
	print_mat("mat.drop-col", isl_mat_drop_cols(test_mat(left_ctx), 1, 1));
	print_mat("mat.drop-rows-zero-invalid-pos",
		isl_mat_drop_rows(test_mat(left_ctx), (unsigned)-1, 0));
	isl_ctx_reset_error(left_ctx);
	print_mat("mat.drop-row", isl_mat_drop_rows(test_mat(left_ctx), 1, 1));
	print_mat("mat.move-zero-invalid-pos",
		isl_mat_move_cols(test_mat(left_ctx), (unsigned)-1,
				  (unsigned)-1, 0));
	print_mat("mat.move-same-invalid-range",
		isl_mat_move_cols(test_mat(left_ctx), 9, 9, 20));
	print_mat("mat.move-two", isl_mat_move_cols(test_mat(left_ctx), 0, 2, 2));

	print_local_space("local.insert-zero-anonymous-invalid-pos",
		isl_local_space_insert_dims(
			isl_local_space_from_space(
				isl_space_read_from_str(left_ctx, "{ [i] }")),
			isl_dim_set, (unsigned)-1, 0));
	print_local_space("local.insert-zero-named-invalid-pos",
		isl_local_space_insert_dims(
			isl_local_space_from_space(
				isl_space_read_from_str(left_ctx, "{ S[i] }")),
			isl_dim_set, (unsigned)-1, 0));
	isl_ctx_reset_error(left_ctx);
	print_local_space("local.insert-zero-named-valid",
		isl_local_space_insert_dims(
			isl_local_space_from_space(
				isl_space_read_from_str(left_ctx, "{ S[i] }")),
			isl_dim_set, 0, 0));
	print_local_space("local.insert-one",
		isl_local_space_insert_dims(
			isl_local_space_from_space(
				isl_space_read_from_str(left_ctx, "{ S[a, b] }")),
			isl_dim_set, 1, 1));
	print_local_space("local.add-zero-named",
		isl_local_space_add_dims(
			isl_local_space_from_space(
				isl_space_read_from_str(left_ctx, "{ S[i] }")),
			isl_dim_set, 0));
	print_local_space("local.add-one",
		isl_local_space_add_dims(
			isl_local_space_from_space(
				isl_space_read_from_str(left_ctx, "{ S[i] }")),
			isl_dim_set, 1));
	print_local_space("local.drop-zero-anonymous-invalid-pos",
		isl_local_space_drop_dims(
			isl_local_space_from_space(
				isl_space_read_from_str(left_ctx, "{ [i] }")),
			isl_dim_set, (unsigned)-1, 0));
	print_local_space("local.drop-zero-named-invalid-pos",
		isl_local_space_drop_dims(
			isl_local_space_from_space(
				isl_space_read_from_str(left_ctx, "{ S[i] }")),
			isl_dim_set, (unsigned)-1, 0));
	isl_ctx_reset_error(left_ctx);
	print_local_space("local.drop-zero-named-valid",
		isl_local_space_drop_dims(
			isl_local_space_from_space(
				isl_space_read_from_str(left_ctx, "{ S[i] }")),
			isl_dim_set, 0, 0));
	print_local_space("local.drop-one",
		isl_local_space_drop_dims(
			isl_local_space_from_space(
				isl_space_read_from_str(left_ctx, "{ S[a, b] }")),
			isl_dim_set, 1, 1));

	{
		isl_multi_val *multi =
			multi_val(left_ctx, "[p] -> { S[1, 2] }");
		printf("multi-val.involves-zero-invalid-pos %d\n",
			isl_multi_val_involves_dims(multi, isl_dim_param,
						   (unsigned)-1, 0));
		isl_multi_val_free(multi);
	}
	print_multi_val_value("multi-val.insert-zero-invalid-pos",
		isl_multi_val_insert_dims(
			multi_val(left_ctx, "[p] -> { S[1, 2] }"),
			isl_dim_param, (unsigned)-1, 0));
	print_multi_val_value("multi-val.insert-one",
		isl_multi_val_insert_dims(
			multi_val(left_ctx, "[p] -> { S[1, 2] }"),
			isl_dim_param, 0, 1));
	print_multi_val_value("multi-val.add-zero",
		isl_multi_val_add_dims(
			multi_val(left_ctx, "[p] -> { S[1, 2] }"),
			isl_dim_param, 0));
	print_multi_val_value("multi-val.add-one",
		isl_multi_val_add_dims(
			multi_val(left_ctx, "[p] -> { S[1, 2] }"),
			isl_dim_param, 1));
	print_multi_val_value("multi-val.drop-zero-invalid-pos",
		isl_multi_val_drop_dims(
			multi_val(left_ctx, "[p] -> { S[1, 2] }"),
			isl_dim_param, (unsigned)-1, 0));
	isl_ctx_reset_error(left_ctx);
	print_multi_val_value("multi-val.drop-output-zero",
		isl_multi_val_drop_dims(
			multi_val(left_ctx, "[p] -> { S[1, 2] }"),
			isl_dim_out, 0, 0));
	print_multi_val_value("multi-val.drop-output-one",
		isl_multi_val_drop_dims(
			multi_val(left_ctx, "[p] -> { S[1, 2] }"),
			isl_dim_out, 0, 1));

	isl_ctx_free(left_ctx);
	isl_ctx_free(right_ctx);
	return 0;
}
