#include <isl/aff.h>
#include <isl/ctx.h>
#include <isl/map.h>
#include <isl/options.h>
#include <isl/polynomial.h>
#include <isl/schedule.h>
#include <isl/set.h>
#include <isl/union_map.h>
#include <isl/union_set.h>
#include <isl/val.h>
#include "isl_polynomial_private.h"
#include "isl_schedule_private.h"
#include "port-completion/reference_oracle_capabilities.h"

#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static char *read_text(const char *path)
{
	FILE *file;
	long size;
	char *text;

	file = fopen(path, "rb");
	if (!file)
		return NULL;
	if (fseek(file, 0, SEEK_END) < 0) {
		fclose(file);
		return NULL;
	}
	size = ftell(file);
	if (size < 0 || fseek(file, 0, SEEK_SET) < 0) {
		fclose(file);
		return NULL;
	}
	text = malloc((size_t)size + 1);
	if (!text) {
		fclose(file);
		return NULL;
	}
	if (fread(text, 1, (size_t)size, file) != (size_t)size) {
		free(text);
		fclose(file);
		return NULL;
	}
	text[size] = '\0';
	fclose(file);
	return text;
}

static int read_unsigned(const char *path, unsigned *value)
{
	char *text;
	char *end;
	unsigned long parsed;

	text = read_text(path);
	if (!text)
		return -1;
	errno = 0;
	parsed = strtoul(text, &end, 10);
	while (*end == ' ' || *end == '\t' || *end == '\r' || *end == '\n')
		++end;
	if (errno || end == text || *end != '\0' || parsed > (unsigned)-1) {
		free(text);
		return -1;
	}
	free(text);
	*value = (unsigned)parsed;
	return 0;
}

static int read_dim(const char *path, enum isl_dim_type *type)
{
	char *text;
	int result = 0;

	text = read_text(path);
	if (!text)
		return -1;
	text[strcspn(text, "\r\n")] = '\0';
	if (!strcmp(text, "param"))
		*type = isl_dim_param;
	else if (!strcmp(text, "set"))
		*type = isl_dim_set;
	else if (!strcmp(text, "in"))
		*type = isl_dim_in;
	else if (!strcmp(text, "out"))
		*type = isl_dim_out;
	else
		result = -1;
	free(text);
	return result;
}

#define DEFINE_IO(kind) \
static isl_##kind *parse_##kind(isl_ctx *ctx, const char *path) \
{ \
	char *text = read_text(path); \
	isl_##kind *object; \
	if (!text) \
		return NULL; \
	object = isl_##kind##_read_from_str(ctx, text); \
	free(text); \
	return object; \
} \
static int emit_##kind(isl_##kind *object) \
{ \
	char *text; \
	if (!object) \
		return 1; \
	text = isl_##kind##_to_str(object); \
	isl_##kind##_free(object); \
	if (!text) \
		return 1; \
	puts(text); \
	free(text); \
	return 0; \
}

DEFINE_IO(val)
DEFINE_IO(aff)
DEFINE_IO(pw_aff)
DEFINE_IO(pw_qpolynomial)
DEFINE_IO(multi_aff)
DEFINE_IO(pw_multi_aff)
DEFINE_IO(union_pw_aff)
DEFINE_IO(union_pw_multi_aff)
static isl_qpolynomial *parse_qpolynomial(isl_ctx *ctx, const char *path)
{
	return isl_pw_qpolynomial_as_qpolynomial(
		parse_pw_qpolynomial(ctx, path));
}

static int emit_qpolynomial(isl_qpolynomial *qpolynomial)
{
	return emit_pw_qpolynomial(
		isl_pw_qpolynomial_from_qpolynomial(qpolynomial));
}

struct term_eval_data {
	isl_point *point;
	isl_val *sum;
};

static isl_val *multiply_term_power(isl_val *factor, isl_val *value,
	int exponent)
{
	int i;

	for (i = 0; i < exponent && factor; ++i)
		factor = isl_val_mul(factor, isl_val_copy(value));
	isl_val_free(value);
	return factor;
}

static isl_stat evaluate_term(__isl_take isl_term *term, void *user)
{
	struct term_eval_data *data = user;
	enum isl_dim_type types[] = { isl_dim_param, isl_dim_set };
	isl_val *factor;
	int i;

	factor = isl_term_get_coefficient_val(term);
	for (i = 0; i < 2 && factor; ++i) {
		isl_size n = isl_term_dim(term, types[i]);
		int j;

		if (n < 0)
			goto error;
		for (j = 0; j < n && factor; ++j) {
			isl_size exponent = isl_term_get_exp(term, types[i], j);
			isl_val *value;

			if (exponent < 0)
				goto error;
			value = isl_point_get_coordinate_val(data->point,
				types[i], j);
			factor = multiply_term_power(factor, value, exponent);
		}
	}
	if (factor) {
		isl_size n = isl_term_dim(term, isl_dim_div);
		int j;

		if (n < 0)
			goto error;
		for (j = 0; j < n && factor; ++j) {
			isl_size exponent =
				isl_term_get_exp(term, isl_dim_div, j);
			isl_aff *aff;
			isl_val *value;

			if (exponent < 0)
				goto error;
			aff = isl_term_get_div(term, j);
			value = isl_aff_eval(aff,
				isl_point_copy(data->point));
			value = isl_val_floor(value);
			factor = multiply_term_power(factor, value, exponent);
		}
	}
	data->sum = isl_val_add(data->sum, factor);
	isl_term_free(term);
	return data->sum ? isl_stat_ok : isl_stat_error;
error:
	isl_val_free(factor);
	isl_term_free(term);
	return isl_stat_error;
}

static int emit_qpolynomial_term_evaluation(isl_qpolynomial *qpolynomial,
	isl_point *point)
{
	struct term_eval_data data;
	isl_stat status;

	if (!qpolynomial || !point)
		goto error;
	data.point = point;
	data.sum = isl_val_zero(isl_qpolynomial_get_ctx(qpolynomial));
	status = isl_qpolynomial_foreach_term(qpolynomial,
		&evaluate_term, &data);
	isl_qpolynomial_free(qpolynomial);
	isl_point_free(point);
	if (status < 0 || !data.sum) {
		isl_val_free(data.sum);
		return 1;
	}
	return emit_val(data.sum);
error:
	isl_qpolynomial_free(qpolynomial);
	isl_point_free(point);
	return 1;
}
struct div_term_data {
	isl_val *coefficient;
	isl_aff *division;
};

static isl_stat find_div_term(__isl_take isl_term *term, void *user)
{
	struct div_term_data *data = user;
	isl_size n;
	int i;

	if (data->coefficient) {
		isl_term_free(term);
		return isl_stat_ok;
	}
	n = isl_term_dim(term, isl_dim_div);
	if (n < 0)
		goto error;
	for (i = 0; i < n; ++i) {
		isl_size exponent = isl_term_get_exp(term, isl_dim_div, i);
		if (exponent < 0)
			goto error;
		if (exponent == 0)
			continue;
		data->coefficient = isl_term_get_coefficient_val(term);
		data->division = isl_term_get_div(term, i);
		break;
	}
	isl_term_free(term);
	return isl_stat_ok;
error:
	isl_term_free(term);
	return isl_stat_error;
}

static int emit_qpolynomial_div_term(isl_qpolynomial *qpolynomial,
	isl_point *point)
{
	struct div_term_data data = { NULL, NULL };
	isl_stat status;
	isl_val *value;

	if (!qpolynomial)
		goto error;
	status = isl_qpolynomial_foreach_term(qpolynomial,
		&find_div_term, &data);
	isl_qpolynomial_free(qpolynomial);
	if (status < 0 || !data.coefficient || !data.division)
		goto error_data;
	if (!point) {
		isl_aff_free(data.division);
		return emit_val(data.coefficient);
	}
	isl_val_free(data.coefficient);
	value = isl_aff_eval(data.division, point);
	return emit_val(value);
error_data:
	isl_val_free(data.coefficient);
	isl_aff_free(data.division);
	isl_point_free(point);
	return 1;
error:
	isl_qpolynomial_free(qpolynomial);
	isl_point_free(point);
	return 1;
}

DEFINE_IO(basic_set)
DEFINE_IO(set)
DEFINE_IO(basic_map)
DEFINE_IO(map)
DEFINE_IO(union_set)
DEFINE_IO(union_map)
static isl_pw_qpolynomial_fold *parse_pw_qpolynomial_fold(
	isl_ctx *ctx, const char *path)
{
	char *text = read_text(path);
	isl_pw_qpolynomial_fold *fold;

	if (!text)
		return NULL;
	fold = isl_pw_qpolynomial_fold_read_from_str(ctx, text);
	free(text);
	return fold;
}

static int emit_pw_qpolynomial_fold(isl_pw_qpolynomial_fold *fold)
{
	isl_printer *printer;
	char *text;

	if (!fold)
		return 1;
	printer = isl_printer_to_str(isl_pw_qpolynomial_fold_get_ctx(fold));
	printer = isl_printer_print_pw_qpolynomial_fold(printer, fold);
	isl_pw_qpolynomial_fold_free(fold);
	if (!printer)
		return 1;
	text = isl_printer_get_str(printer);
	isl_printer_free(printer);
	if (!text)
		return 1;
	puts(text);
	free(text);
	return 0;
}


static int emit_bool(isl_bool value)
{
	if (value < 0)
		return 1;
	puts(value ? "true" : "false");
	return 0;
}

#define BINARY_SAME(kind, name, function) \
	if (!strcmp(op, name) && argc == 5) \
		return emit_##kind(function(parse_##kind(ctx, argv[3]), \
			parse_##kind(ctx, argv[4])))

#define UNARY_SAME(kind, name, function) \
	if (!strcmp(op, name) && argc == 4) \
		return emit_##kind(function(parse_##kind(ctx, argv[3])))

#define BINARY_BOOL(kind, name, function) \
	if (!strcmp(op, name) && argc == 5) { \
		isl_##kind *left = parse_##kind(ctx, argv[3]); \
		isl_##kind *right = parse_##kind(ctx, argv[4]); \
		isl_bool value; \
		if (!left || !right) { \
			isl_##kind##_free(left); \
			isl_##kind##_free(right); \
			return 1; \
		} \
		value = function(left, right); \
		isl_##kind##_free(left); \
		isl_##kind##_free(right); \
		return emit_bool(value); \
	}

#define UNARY_BOOL(kind, name, function) \
	if (!strcmp(op, name) && argc == 4) { \
		isl_##kind *object = parse_##kind(ctx, argv[3]); \
		isl_bool value; \
		if (!object) \
			return 1; \
		value = function(object); \
		isl_##kind##_free(object); \
		return emit_bool(value); \
	}

static int set_sample_is_valid(isl_ctx *ctx, const char *path)
{
	isl_set *set = parse_set(ctx, path);
	isl_set *sample;
	isl_bool set_empty, sample_empty, subset, singleton;
	isl_bool valid;

	if (!set)
		return 1;
	sample = isl_set_from_basic_set(isl_set_sample(isl_set_copy(set)));
	if (!sample) {
		isl_set_free(set);
		return 1;
	}
	set_empty = isl_set_is_empty(set);
	sample_empty = isl_set_is_empty(sample);
	subset = isl_set_is_subset(sample, set);
	singleton = isl_set_is_singleton(sample);
	if (set_empty < 0 || sample_empty < 0 || subset < 0 || singleton < 0)
		valid = isl_bool_error;
	else
		valid = subset && set_empty == sample_empty &&
			(sample_empty || singleton);
	isl_set_free(sample);
	isl_set_free(set);
	return emit_bool(valid);
}

static int evaluate(isl_ctx *ctx, int argc, char **argv)
{
	const char *op;

	if (argc < 3 || strcmp(argv[1], "eval"))
		return 2;
	op = argv[2];
	if (!strcmp(op, "ctx.abort_resume") && argc == 3) {
		int aborted;
		int resumed;

		isl_ctx_abort(ctx);
		aborted = isl_ctx_aborted(ctx);
		isl_ctx_resume(ctx);
		resumed = !isl_ctx_aborted(ctx);
		return emit_bool(aborted && resumed ?
			isl_bool_true : isl_bool_false);
	}
	if (!strcmp(op, "ctx.schedule_max_coefficient") && argc == 4) {
		unsigned value;

		if (read_unsigned(argv[3], &value) < 0 ||
		    isl_options_set_schedule_max_coefficient(ctx, (int)value) < 0)
			return 1;
		return emit_bool(
			isl_options_get_schedule_max_coefficient(ctx) == (int)value ?
			isl_bool_true : isl_bool_false);
	}

	UNARY_SAME(val, "val.identity", isl_val_copy);
	UNARY_SAME(val, "val.abs", isl_val_abs);
	UNARY_SAME(val, "val.neg", isl_val_neg);
	UNARY_SAME(val, "val.inv", isl_val_inv);
	UNARY_SAME(val, "val.floor", isl_val_floor);
	UNARY_SAME(val, "val.ceil", isl_val_ceil);
	UNARY_SAME(val, "val.pow2", isl_val_pow2);
	BINARY_SAME(val, "val.add", isl_val_add);
	BINARY_SAME(val, "val.sub", isl_val_sub);
	BINARY_SAME(val, "val.mul", isl_val_mul);
	BINARY_SAME(val, "val.div", isl_val_div);
	BINARY_SAME(val, "val.mod", isl_val_mod);
	BINARY_SAME(val, "val.gcd", isl_val_gcd);
	BINARY_BOOL(val, "val.lt", isl_val_lt);
	BINARY_BOOL(val, "val.eq", isl_val_eq);

	UNARY_SAME(set, "set.identity", isl_set_copy);
	UNARY_SAME(set, "set.complement", isl_set_complement);
	UNARY_SAME(set, "set.coalesce", isl_set_coalesce);
	UNARY_SAME(set, "set.detect_equalities", isl_set_detect_equalities);
	UNARY_SAME(set, "set.remove_redundancies",
		isl_set_remove_redundancies);
	UNARY_SAME(set, "set.lexmin", isl_set_lexmin);
	UNARY_SAME(set, "set.lexmax", isl_set_lexmax);
	BINARY_SAME(set, "set.union", isl_set_union);
	BINARY_SAME(set, "set.intersect", isl_set_intersect);
	BINARY_SAME(set, "set.subtract", isl_set_subtract);
	BINARY_SAME(set, "set.product", isl_set_product);
	BINARY_SAME(set, "set.gist", isl_set_gist);
	BINARY_BOOL(set, "set.is_equal", isl_set_is_equal);
	BINARY_BOOL(set, "set.is_subset", isl_set_is_subset);
	BINARY_BOOL(set, "set.is_disjoint", isl_set_is_disjoint);
	UNARY_BOOL(set, "set.is_empty", isl_set_is_empty);
	if (!strcmp(op, "set.sample_valid") && argc == 4)
		return set_sample_is_valid(ctx, argv[3]);
	if (!strcmp(op, "set.affine_hull") && argc == 4)
		return emit_basic_set(isl_set_affine_hull(parse_set(ctx, argv[3])));
	if (!strcmp(op, "set.convex_hull") && argc == 4)
		return emit_basic_set(isl_set_convex_hull(parse_set(ctx, argv[3])));
	if (!strcmp(op, "set.count_val") && argc == 4) {
		isl_set *set = parse_set(ctx, argv[3]);
		isl_val *value;
		if (!set)
			return 1;
		value = isl_set_count_val(set);
		isl_set_free(set);
		return emit_val(value);
	}
	if (!strcmp(op, "set.project_out") && argc == 7) {
		enum isl_dim_type type;
		unsigned first, n;
		if (read_dim(argv[4], &type) < 0 ||
		    read_unsigned(argv[5], &first) < 0 ||
		    read_unsigned(argv[6], &n) < 0)
			return 1;
		return emit_set(isl_set_project_out(parse_set(ctx, argv[3]),
			type, first, n));
	}

	UNARY_SAME(map, "map.identity", isl_map_copy);
	UNARY_SAME(map, "map.reverse", isl_map_reverse);
	UNARY_SAME(map, "map.complement", isl_map_complement);
	UNARY_SAME(map, "map.coalesce", isl_map_coalesce);
	UNARY_SAME(map, "map.detect_equalities", isl_map_detect_equalities);
	UNARY_SAME(map, "map.remove_redundancies",
		isl_map_remove_redundancies);
	UNARY_SAME(map, "map.lexmin", isl_map_lexmin);
	UNARY_SAME(map, "map.lexmax", isl_map_lexmax);
	BINARY_SAME(map, "map.union", isl_map_union);
	BINARY_SAME(map, "map.intersect", isl_map_intersect);
	BINARY_SAME(map, "map.subtract", isl_map_subtract);
	BINARY_SAME(map, "map.apply_domain", isl_map_apply_domain);
	BINARY_SAME(map, "map.apply_range", isl_map_apply_range);
	BINARY_SAME(map, "map.product", isl_map_product);
	BINARY_SAME(map, "map.domain_product", isl_map_domain_product);
	BINARY_SAME(map, "map.range_product", isl_map_range_product);
	BINARY_SAME(map, "map.gist", isl_map_gist);
	BINARY_BOOL(map, "map.is_equal", isl_map_is_equal);
	BINARY_BOOL(map, "map.is_subset", isl_map_is_subset);
	BINARY_BOOL(map, "map.is_disjoint", isl_map_is_disjoint);
	UNARY_BOOL(map, "map.is_empty", isl_map_is_empty);
	if (!strcmp(op, "map.domain") && argc == 4)
		return emit_set(isl_map_domain(parse_map(ctx, argv[3])));
	if (!strcmp(op, "map.range") && argc == 4)
		return emit_set(isl_map_range(parse_map(ctx, argv[3])));
	if (!strcmp(op, "map.affine_hull") && argc == 4)
		return emit_basic_map(isl_map_affine_hull(parse_map(ctx, argv[3])));
	if (!strcmp(op, "map.convex_hull") && argc == 4)
		return emit_basic_map(isl_map_convex_hull(parse_map(ctx, argv[3])));
	if (!strcmp(op, "map.transitive_closure") && argc == 4)
		return emit_map(isl_map_transitive_closure(parse_map(ctx, argv[3]),
			NULL));
	if (!strcmp(op, "map.transitive_closure_exact") && argc == 4) {
		isl_bool exact = isl_bool_false;
		isl_map *closure = isl_map_transitive_closure(
			parse_map(ctx, argv[3]), &exact);
		isl_map_free(closure);
		return emit_bool(exact);
	}
	if (!strcmp(op, "map.project_out") && argc == 7) {
		enum isl_dim_type type;
		unsigned first, n;
		if (read_dim(argv[4], &type) < 0 ||
		    read_unsigned(argv[5], &first) < 0 ||
		    read_unsigned(argv[6], &n) < 0)
			return 1;
		return emit_map(isl_map_project_out(parse_map(ctx, argv[3]),
			type, first, n));
	}
	if (!strcmp(op, "map.move_dims") && argc == 9) {
		enum isl_dim_type dst_type, src_type;
		unsigned dst_pos, src_pos, n;
		if (read_dim(argv[4], &dst_type) < 0 ||
		    read_unsigned(argv[5], &dst_pos) < 0 ||
		    read_dim(argv[6], &src_type) < 0 ||
		    read_unsigned(argv[7], &src_pos) < 0 ||
		    read_unsigned(argv[8], &n) < 0)
			return 1;
		return emit_map(isl_map_move_dims(parse_map(ctx, argv[3]),
			dst_type, dst_pos, src_type, src_pos, n));
	}

	UNARY_SAME(union_set, "union_set.identity", isl_union_set_copy);
	UNARY_SAME(union_set, "union_set.coalesce", isl_union_set_coalesce);
	UNARY_SAME(union_set, "union_set.detect_equalities",
		isl_union_set_detect_equalities);
	UNARY_SAME(union_set, "union_set.lexmin", isl_union_set_lexmin);
	UNARY_SAME(union_set, "union_set.lexmax", isl_union_set_lexmax);
	BINARY_SAME(union_set, "union_set.union", isl_union_set_union);
	BINARY_SAME(union_set, "union_set.intersect", isl_union_set_intersect);
	BINARY_SAME(union_set, "union_set.subtract", isl_union_set_subtract);
	BINARY_SAME(union_set, "union_set.product", isl_union_set_product);
	BINARY_SAME(union_set, "union_set.gist", isl_union_set_gist);
	BINARY_BOOL(union_set, "union_set.is_equal", isl_union_set_is_equal);
	BINARY_BOOL(union_set, "union_set.is_subset", isl_union_set_is_subset);
	BINARY_BOOL(union_set, "union_set.is_disjoint", isl_union_set_is_disjoint);
	UNARY_BOOL(union_set, "union_set.is_empty", isl_union_set_is_empty);

	UNARY_SAME(union_map, "union_map.identity", isl_union_map_copy);
	UNARY_SAME(union_map, "union_map.reverse", isl_union_map_reverse);
	UNARY_SAME(union_map, "union_map.coalesce", isl_union_map_coalesce);
	UNARY_SAME(union_map, "union_map.detect_equalities",
		isl_union_map_detect_equalities);
	UNARY_SAME(union_map, "union_map.lexmin", isl_union_map_lexmin);
	UNARY_SAME(union_map, "union_map.lexmax", isl_union_map_lexmax);
	BINARY_SAME(union_map, "union_map.union", isl_union_map_union);
	BINARY_SAME(union_map, "union_map.intersect", isl_union_map_intersect);
	BINARY_SAME(union_map, "union_map.subtract", isl_union_map_subtract);
	BINARY_SAME(union_map, "union_map.apply_domain", isl_union_map_apply_domain);
	BINARY_SAME(union_map, "union_map.apply_range", isl_union_map_apply_range);
	BINARY_SAME(union_map, "union_map.product", isl_union_map_product);
	BINARY_SAME(union_map, "union_map.domain_product",
		isl_union_map_domain_product);
	BINARY_SAME(union_map, "union_map.range_product",
		isl_union_map_range_product);
	BINARY_SAME(union_map, "union_map.gist", isl_union_map_gist);
	BINARY_BOOL(union_map, "union_map.is_equal", isl_union_map_is_equal);
	BINARY_BOOL(union_map, "union_map.is_subset", isl_union_map_is_subset);
	BINARY_BOOL(union_map, "union_map.is_disjoint", isl_union_map_is_disjoint);
	UNARY_BOOL(union_map, "union_map.is_empty", isl_union_map_is_empty);
	if (!strcmp(op, "union_map.domain") && argc == 4)
		return emit_union_set(isl_union_map_domain(
			parse_union_map(ctx, argv[3])));
	if (!strcmp(op, "union_map.range") && argc == 4)
		return emit_union_set(isl_union_map_range(
			parse_union_map(ctx, argv[3])));

	UNARY_SAME(aff, "aff.identity", isl_aff_copy);
	BINARY_SAME(aff, "aff.add", isl_aff_add);
	BINARY_SAME(aff, "aff.sub", isl_aff_sub);
	BINARY_SAME(aff, "aff.mul", isl_aff_mul);
	BINARY_SAME(aff, "aff.div", isl_aff_div);
	if (!strcmp(op, "aff.gist") && argc == 5)
		return emit_aff(isl_aff_gist(parse_aff(ctx, argv[3]),
			parse_set(ctx, argv[4])));
	if (!strcmp(op, "aff.gist_params") && argc == 5)
		return emit_aff(isl_aff_gist_params(parse_aff(ctx, argv[3]),
			parse_set(ctx, argv[4])));
	if (!strcmp(op, "aff.eval") && argc == 5) {
		isl_set *set = parse_set(ctx, argv[4]);
		isl_point *point;
		if (!set)
			return 1;
		point = isl_set_sample_point(set);
		return emit_val(isl_aff_eval(parse_aff(ctx, argv[3]), point));
	}
	UNARY_SAME(multi_aff, "multi_aff.identity", isl_multi_aff_copy);
	BINARY_SAME(multi_aff, "multi_aff.add", isl_multi_aff_add);
	UNARY_SAME(pw_multi_aff, "pw_multi_aff.identity",
		isl_pw_multi_aff_copy);
	BINARY_SAME(pw_multi_aff, "pw_multi_aff.add", isl_pw_multi_aff_add);
	UNARY_SAME(union_pw_aff, "union_pw_aff.identity",
		isl_union_pw_aff_copy);
	BINARY_SAME(union_pw_aff, "union_pw_aff.add", isl_union_pw_aff_add);
	UNARY_SAME(union_pw_multi_aff, "union_pw_multi_aff.identity",
		isl_union_pw_multi_aff_copy);
	BINARY_SAME(union_pw_multi_aff, "union_pw_multi_aff.add",
		isl_union_pw_multi_aff_add);

	UNARY_SAME(pw_aff, "pw_aff.identity", isl_pw_aff_copy);
	UNARY_SAME(pw_aff, "pw_aff.neg", isl_pw_aff_neg);
	UNARY_SAME(pw_aff, "pw_aff.floor", isl_pw_aff_floor);
	UNARY_SAME(pw_aff, "pw_aff.ceil", isl_pw_aff_ceil);
	UNARY_SAME(pw_aff, "pw_aff.coalesce", isl_pw_aff_coalesce);
	BINARY_SAME(pw_aff, "pw_aff.add", isl_pw_aff_add);
	BINARY_SAME(pw_aff, "pw_aff.sub", isl_pw_aff_sub);
	BINARY_SAME(pw_aff, "pw_aff.mul", isl_pw_aff_mul);
	BINARY_SAME(pw_aff, "pw_aff.div", isl_pw_aff_div);
	BINARY_SAME(pw_aff, "pw_aff.min", isl_pw_aff_min);
	BINARY_SAME(pw_aff, "pw_aff.max", isl_pw_aff_max);
	BINARY_SAME(pw_aff, "pw_aff.tdiv_q", isl_pw_aff_tdiv_q);
	BINARY_SAME(pw_aff, "pw_aff.tdiv_r", isl_pw_aff_tdiv_r);
	BINARY_SAME(pw_aff, "pw_aff.union_add", isl_pw_aff_union_add);
	if (!strcmp(op, "pw_aff.cond") && argc == 6)
		return emit_pw_aff(isl_pw_aff_cond(
			parse_pw_aff(ctx, argv[3]),
			parse_pw_aff(ctx, argv[4]),
			parse_pw_aff(ctx, argv[5])));
	if (!strcmp(op, "pw_aff.gist") && argc == 5)
		return emit_pw_aff(isl_pw_aff_gist(parse_pw_aff(ctx, argv[3]),
			parse_set(ctx, argv[4])));
	if (!strcmp(op, "pw_aff.domain") && argc == 4)
		return emit_set(isl_pw_aff_domain(parse_pw_aff(ctx, argv[3])));

	UNARY_SAME(qpolynomial, "qpolynomial.identity",
		isl_qpolynomial_copy);
	UNARY_SAME(qpolynomial, "qpolynomial.neg",
		isl_qpolynomial_neg);
	BINARY_SAME(qpolynomial, "qpolynomial.add",
		isl_qpolynomial_add);
	BINARY_SAME(qpolynomial, "qpolynomial.sub",
		isl_qpolynomial_sub);
	BINARY_SAME(qpolynomial, "qpolynomial.mul",
		isl_qpolynomial_mul);
	if (!strcmp(op, "qpolynomial.pow") && argc == 5) {
		unsigned exponent;
		if (read_unsigned(argv[4], &exponent) < 0)
			return 1;
		return emit_qpolynomial(isl_qpolynomial_pow(
			parse_qpolynomial(ctx, argv[3]), exponent));
	}
	if (!strcmp(op, "qpolynomial.term_eval") && argc == 5) {
		isl_set *set = parse_set(ctx, argv[4]);
		isl_point *point;
		if (!set)
			return 1;
		point = isl_set_sample_point(set);
		return emit_qpolynomial_term_evaluation(
			parse_qpolynomial(ctx, argv[3]), point);
	}
	if (!strcmp(op, "qpolynomial.div_term_coefficient") && argc == 4)
		return emit_qpolynomial_div_term(
			parse_qpolynomial(ctx, argv[3]), NULL);
	if (!strcmp(op, "qpolynomial.div_term_definition_eval") && argc == 5) {
		isl_set *set = parse_set(ctx, argv[4]);
		isl_point *point;
		if (!set)
			return 1;
		point = isl_set_sample_point(set);
		return emit_qpolynomial_div_term(
			parse_qpolynomial(ctx, argv[3]), point);
	}

	UNARY_SAME(pw_qpolynomial, "pw_qpolynomial.identity",
		isl_pw_qpolynomial_copy);
	UNARY_SAME(pw_qpolynomial, "pw_qpolynomial.neg",
		isl_pw_qpolynomial_neg);
	UNARY_SAME(pw_qpolynomial, "pw_qpolynomial.coalesce",
		isl_pw_qpolynomial_coalesce);
	BINARY_SAME(pw_qpolynomial, "pw_qpolynomial.add",
		isl_pw_qpolynomial_add);
	BINARY_SAME(pw_qpolynomial, "pw_qpolynomial.sub",
		isl_pw_qpolynomial_sub);
	BINARY_SAME(pw_qpolynomial, "pw_qpolynomial.mul",
		isl_pw_qpolynomial_mul);
	if (!strcmp(op, "pw_qpolynomial.pow") && argc == 5) {
		unsigned exponent;
		if (read_unsigned(argv[4], &exponent) < 0)
			return 1;
		return emit_pw_qpolynomial(isl_pw_qpolynomial_pow(
			parse_pw_qpolynomial(ctx, argv[3]), exponent));
	}
	if (!strcmp(op, "pw_qpolynomial.gist") && argc == 5)
		return emit_pw_qpolynomial(isl_pw_qpolynomial_gist(
			parse_pw_qpolynomial(ctx, argv[3]),
			parse_set(ctx, argv[4])));
	if (!strcmp(op, "pw_qpolynomial.gist_params") && argc == 5)
		return emit_pw_qpolynomial(isl_pw_qpolynomial_gist_params(
			parse_pw_qpolynomial(ctx, argv[3]),
			parse_set(ctx, argv[4])));
	if (!strcmp(op, "pw_qpolynomial.eval") && argc == 5) {
		isl_set *set = parse_set(ctx, argv[4]);
		isl_point *point;
		if (!set)
			return 1;
		point = isl_set_sample_point(set);
		return emit_val(isl_pw_qpolynomial_eval(
			parse_pw_qpolynomial(ctx, argv[3]), point));
	}
	if (!strcmp(op, "pw_qpolynomial.min") && argc == 4)
		return emit_val(isl_pw_qpolynomial_min(
			parse_pw_qpolynomial(ctx, argv[3])));
	if (!strcmp(op, "pw_qpolynomial.max") && argc == 4)
		return emit_val(isl_pw_qpolynomial_max(
			parse_pw_qpolynomial(ctx, argv[3])));
	if (!strcmp(op, "pw_qpolynomial.bound_min") && argc == 4)
		return emit_pw_qpolynomial_fold(isl_pw_qpolynomial_bound(
			parse_pw_qpolynomial(ctx, argv[3]), isl_fold_min, NULL));
	if (!strcmp(op, "pw_qpolynomial.bound_max") && argc == 4)
		return emit_pw_qpolynomial_fold(isl_pw_qpolynomial_bound(
			parse_pw_qpolynomial(ctx, argv[3]), isl_fold_max, NULL));

	fprintf(stderr, "unknown or ill-formed operation: %s\n", op);
	return 2;
}

static isl_bool qpolynomial_is_equal(isl_qpolynomial *left,
	isl_qpolynomial *right)
{
	isl_bool left_nan = isl_qpolynomial_is_nan(left);
	isl_bool right_nan = isl_qpolynomial_is_nan(right);

	if (left_nan < 0 || right_nan < 0)
		return isl_bool_error;
	if (left_nan || right_nan)
		return left_nan && right_nan;
	return isl_qpolynomial_plain_is_equal(left, right);
}

static isl_bool pw_qpolynomial_all_special(
	__isl_keep isl_pw_qpolynomial *pwqp, int kind)
{
	int i;

	if (!pwqp || pwqp->n == 0)
		return isl_bool_false;
	for (i = 0; i < pwqp->n; ++i) {
		isl_bool special = kind > 0
			? isl_qpolynomial_is_infty(pwqp->p[i].qp)
			: isl_qpolynomial_is_neginfty(pwqp->p[i].qp);
		if (special <= 0)
			return special;
	}
	return isl_bool_true;
}

static isl_bool pw_qpolynomial_is_equal(isl_pw_qpolynomial *left,
	isl_pw_qpolynomial *right)
{
	int i;
	isl_pw_qpolynomial *difference;
	isl_bool left_special, right_special;
	isl_set *left_domain, *right_domain;

	for (int kind = -1; kind <= 1; kind += 2) {
		left_special = pw_qpolynomial_all_special(left, kind);
		right_special = pw_qpolynomial_all_special(right, kind);
		if (left_special < 0 || right_special < 0)
			return isl_bool_error;
		if (!left_special || !right_special)
			continue;
		left_domain = isl_pw_qpolynomial_domain(
			isl_pw_qpolynomial_copy(left));
		right_domain = isl_pw_qpolynomial_domain(
			isl_pw_qpolynomial_copy(right));
		isl_bool equal = isl_set_is_equal(left_domain, right_domain);
		isl_set_free(left_domain);
		isl_set_free(right_domain);
		return equal;
	}

	difference = isl_pw_qpolynomial_add(
		isl_pw_qpolynomial_copy(left),
		isl_pw_qpolynomial_neg(isl_pw_qpolynomial_copy(right)));
	if (!difference)
		return isl_bool_error;
	for (i = 0; i < difference->n; ++i) {
		isl_val *minimum, *maximum;
		isl_bool minimum_zero, maximum_zero;

		minimum = isl_qpolynomial_opt_on_domain(
			isl_qpolynomial_copy(difference->p[i].qp),
			isl_set_copy(difference->p[i].set), 0);
		maximum = isl_qpolynomial_opt_on_domain(
			isl_qpolynomial_copy(difference->p[i].qp),
			isl_set_copy(difference->p[i].set), 1);
		minimum_zero = isl_val_is_zero(minimum);
		maximum_zero = isl_val_is_zero(maximum);
		isl_val_free(minimum);
		isl_val_free(maximum);
		if (minimum_zero <= 0 || maximum_zero <= 0) {
			isl_pw_qpolynomial_free(difference);
			return minimum_zero < 0 || maximum_zero < 0
				? isl_bool_error : isl_bool_false;
		}
	}
	isl_pw_qpolynomial_free(difference);
	return isl_bool_true;
}

static isl_bool fold_covers_or_equals_on_domain(
	__isl_keep isl_set *set, __isl_keep isl_qpolynomial_fold *left,
	__isl_keep isl_qpolynomial_fold *right)
{
	int i, j;
	isl_size n_left, n_right;
	isl_qpolynomial_list *left_list, *right_list;
	enum isl_fold type;

	left_list = isl_qpolynomial_fold_peek_list(left);
	right_list = isl_qpolynomial_fold_peek_list(right);
	n_left = isl_qpolynomial_list_size(left_list);
	n_right = isl_qpolynomial_list_size(right_list);
	if (!set || n_left < 0 || n_right < 0)
		return isl_bool_error;
	type = isl_qpolynomial_fold_get_type(left);
	for (i = 0; i < n_right; ++i) {
		for (j = 0; j < n_left; ++j) {
			isl_qpolynomial *difference;
			isl_val *optimum;
			isl_bool dominates;

			difference = isl_qpolynomial_sub(
				isl_qpolynomial_list_get_at(left_list, j),
				isl_qpolynomial_list_get_at(right_list, i));
			optimum = isl_qpolynomial_opt_on_domain(difference,
				isl_set_copy(set), type == isl_fold_min);
			dominates = type == isl_fold_max
				? isl_val_is_nonneg(optimum)
				: isl_val_is_nonpos(optimum);
			isl_val_free(optimum);
			if (dominates < 0)
				return isl_bool_error;
			if (dominates)
				break;
		}
		if (j >= n_left)
			return isl_bool_false;
	}
	return isl_bool_true;
}

static isl_bool fold_covers_or_equals(
	__isl_keep isl_pw_qpolynomial_fold *left,
	__isl_keep isl_pw_qpolynomial_fold *right)
{
	int i, j;
	isl_set *left_domain, *right_domain;
	isl_bool subset;

	if (!left || !right)
		return isl_bool_error;
	if (right->n == 0)
		return isl_bool_true;
	if (left->n == 0)
		return isl_bool_false;
	left_domain = isl_pw_qpolynomial_fold_domain(
		isl_pw_qpolynomial_fold_copy(left));
	right_domain = isl_pw_qpolynomial_fold_domain(
		isl_pw_qpolynomial_fold_copy(right));
	subset = isl_set_is_subset(right_domain, left_domain);
	isl_set_free(left_domain);
	isl_set_free(right_domain);
	if (subset <= 0)
		return subset;
	for (i = 0; i < right->n; ++i) {
		for (j = 0; j < left->n; ++j) {
			isl_set *common;
			isl_bool empty, covers;

			common = isl_set_intersect(isl_set_copy(left->p[j].set),
				isl_set_copy(right->p[i].set));
			empty = isl_set_is_empty(common);
			if (empty < 0 || empty) {
				isl_set_free(common);
				if (empty < 0)
					return isl_bool_error;
				continue;
			}
			covers = fold_covers_or_equals_on_domain(common,
				left->p[j].fold, right->p[i].fold);
			isl_set_free(common);
			if (covers <= 0)
				return covers;
		}
	}
	return isl_bool_true;
}

static __isl_give isl_pw_qpolynomial *fold_as_pw_qpolynomial(
	__isl_keep isl_pw_qpolynomial_fold *fold)
{
	int i;
	isl_pw_qpolynomial *result = NULL;

	for (i = 0; i < fold->n; ++i) {
		isl_qpolynomial_list *list;
		isl_size n;
		isl_pw_qpolynomial *piece;

		list = isl_qpolynomial_fold_peek_list(fold->p[i].fold);
		n = isl_qpolynomial_list_size(list);
		if (n < 0 || n > 1) {
			isl_pw_qpolynomial_free(result);
			return NULL;
		}
		if (n == 0)
			continue;
		piece = isl_pw_qpolynomial_alloc(isl_set_copy(fold->p[i].set),
			isl_qpolynomial_list_get_at(list, 0));
		if (!result)
			result = piece;
		else
			result = isl_pw_qpolynomial_add_disjoint(result, piece);
	}
	if (!result)
		result = isl_pw_qpolynomial_zero(
			isl_pw_qpolynomial_fold_get_domain_space(fold));
	return result;
}

static isl_bool pw_qpolynomial_fold_is_equal(
	__isl_keep isl_pw_qpolynomial_fold *left,
	__isl_keep isl_pw_qpolynomial_fold *right)
{
	isl_bool covers;

	if (isl_pw_qpolynomial_fold_get_type(left) !=
	    isl_pw_qpolynomial_fold_get_type(right))
		return isl_bool_false;
	{
		isl_bool plain = isl_pw_qpolynomial_fold_plain_is_equal(left, right);
		isl_pw_qpolynomial *left_pw, *right_pw;

		if (plain != isl_bool_false)
			return plain;
		left_pw = fold_as_pw_qpolynomial(left);
		right_pw = fold_as_pw_qpolynomial(right);
		if (left_pw && right_pw) {
			isl_bool equal = pw_qpolynomial_is_equal(left_pw, right_pw);
			isl_pw_qpolynomial_free(left_pw);
			isl_pw_qpolynomial_free(right_pw);
			return equal;
		}
		isl_pw_qpolynomial_free(left_pw);
		isl_pw_qpolynomial_free(right_pw);
	}
	covers = fold_covers_or_equals(left, right);
	if (covers <= 0)
		return covers;
	return fold_covers_or_equals(right, left);
}

static isl_schedule *parse_schedule(isl_ctx *ctx, const char *path)
{
	char *text;
	isl_schedule *schedule;

	text = read_text(path);
	if (!text)
		return NULL;
	schedule = isl_schedule_read_from_str(ctx, text);
	free(text);
	return schedule;
}

static isl_bool schedule_tree_local_is_equal(
	__isl_keep isl_schedule_tree *left,
	__isl_keep isl_schedule_tree *right)
{
	isl_bool equal;

	if (!left || !right)
		return isl_bool_error;
	if (left->type != right->type)
		return isl_bool_false;
	if (left->anchored != right->anchored)
		return isl_bool_false;
	switch (left->type) {
	case isl_schedule_node_band:
		return isl_schedule_band_plain_is_equal(left->band, right->band);
	case isl_schedule_node_context:
		return isl_set_is_equal(left->context, right->context);
	case isl_schedule_node_domain:
		return isl_union_set_is_equal(left->domain, right->domain);
	case isl_schedule_node_expansion:
		equal = isl_union_map_is_equal(left->expansion, right->expansion);
		if (equal <= 0)
			return equal;
		return isl_union_pw_multi_aff_plain_is_equal(left->contraction,
			right->contraction);
	case isl_schedule_node_extension:
		return isl_union_map_is_equal(left->extension, right->extension);
	case isl_schedule_node_filter:
		return isl_union_set_is_equal(left->filter, right->filter);
	case isl_schedule_node_guard:
		return isl_set_is_equal(left->guard, right->guard);
	case isl_schedule_node_mark:
		return isl_bool_ok(left->mark == right->mark);
	case isl_schedule_node_leaf:
	case isl_schedule_node_sequence:
	case isl_schedule_node_set:
		return isl_bool_true;
	case isl_schedule_node_error:
		return isl_bool_error;
	}
	return isl_bool_error;
}

static isl_bool schedule_tree_is_equal(__isl_keep isl_schedule_tree *left,
	__isl_keep isl_schedule_tree *right);

static isl_bool schedule_set_children_are_equal(
	__isl_keep isl_schedule_tree *left,
	__isl_keep isl_schedule_tree *right, int n)
{
	int i;
	int *matched;

	matched = calloc((size_t)n, sizeof(*matched));
	if (!matched)
		return isl_bool_error;
	for (i = 0; i < n; ++i) {
		isl_schedule_tree *left_child;
		int found = 0;
		int j;

		left_child = isl_schedule_tree_get_child(left, i);
		if (!left_child) {
			free(matched);
			return isl_bool_error;
		}
		for (j = 0; j < n; ++j) {
			isl_bool equal;
			isl_schedule_tree *right_child;

			if (matched[j])
				continue;
			right_child = isl_schedule_tree_get_child(right, j);
			equal = schedule_tree_is_equal(left_child, right_child);
			isl_schedule_tree_free(right_child);
			if (equal < 0) {
				isl_schedule_tree_free(left_child);
				free(matched);
				return isl_bool_error;
			}
			if (!equal)
				continue;
			matched[j] = 1;
			found = 1;
			break;
		}
		isl_schedule_tree_free(left_child);
		if (!found) {
			free(matched);
			return isl_bool_false;
		}
	}
	free(matched);
	return isl_bool_true;
}

static isl_bool schedule_tree_is_equal(__isl_keep isl_schedule_tree *left,
	__isl_keep isl_schedule_tree *right)
{
	isl_bool equal;
	isl_size n_left;
	isl_size n_right;
	int i;

	equal = schedule_tree_local_is_equal(left, right);
	if (equal <= 0)
		return equal;
	n_left = isl_schedule_tree_n_children(left);
	n_right = isl_schedule_tree_n_children(right);
	if (n_left < 0 || n_right < 0)
		return isl_bool_error;
	if (n_left != n_right)
		return isl_bool_false;
	if (left->type == isl_schedule_node_set)
		return schedule_set_children_are_equal(left, right, n_left);
	for (i = 0; i < n_left; ++i) {
		isl_schedule_tree *left_child;
		isl_schedule_tree *right_child;

		left_child = isl_schedule_tree_get_child(left, i);
		right_child = isl_schedule_tree_get_child(right, i);
		equal = schedule_tree_is_equal(left_child, right_child);
		isl_schedule_tree_free(left_child);
		isl_schedule_tree_free(right_child);
		if (equal <= 0)
			return equal;
	}
	return isl_bool_true;
}

static int compare_schedule_structural(isl_ctx *ctx, const char *left_path,
	const char *right_path)
{
	isl_bool equal;
	isl_schedule *left;
	isl_schedule *right;

	left = parse_schedule(ctx, left_path);
	right = parse_schedule(ctx, right_path);
	if (!left || !right) {
		isl_schedule_free(left);
		isl_schedule_free(right);
		return 1;
	}
	equal = schedule_tree_is_equal(left->root, right->root);
	isl_schedule_free(left);
	isl_schedule_free(right);
	return equal == isl_bool_true ? 0 : 1;
}

#define COMPARE(kind, function) \
	if (!strcmp(argv[2], #kind)) { \
		isl_##kind *left = parse_##kind(ctx, argv[3]); \
		isl_##kind *right = parse_##kind(ctx, argv[4]); \
		isl_bool equal; \
		if (!left || !right) { \
			isl_##kind##_free(left); \
			isl_##kind##_free(right); \
			return 1; \
		} \
		equal = function(left, right); \
		isl_##kind##_free(left); \
		isl_##kind##_free(right); \
		return equal == isl_bool_true ? 0 : 1; \
	}

static int compare(isl_ctx *ctx, int argc, char **argv)
{
	if (argc != 5 || strcmp(argv[1], "compare"))
		return 2;
	if (!strcmp(argv[2], "schedule_structural"))
		return compare_schedule_structural(ctx, argv[3], argv[4]);
	COMPARE(val, isl_val_eq);
	COMPARE(aff, isl_aff_plain_is_equal);
	COMPARE(pw_aff, isl_pw_aff_is_equal);
	COMPARE(multi_aff, isl_multi_aff_plain_is_equal);
	COMPARE(pw_multi_aff, isl_pw_multi_aff_is_equal);
	COMPARE(union_pw_aff, isl_union_pw_aff_plain_is_equal);
	COMPARE(union_pw_multi_aff, isl_union_pw_multi_aff_plain_is_equal);
	COMPARE(basic_set, isl_basic_set_is_equal);
	COMPARE(set, isl_set_is_equal);
	COMPARE(basic_map, isl_basic_map_is_equal);
	COMPARE(map, isl_map_is_equal);
	COMPARE(union_set, isl_union_set_is_equal);
	COMPARE(union_map, isl_union_map_is_equal);
	COMPARE(qpolynomial, qpolynomial_is_equal);
	COMPARE(pw_qpolynomial, pw_qpolynomial_is_equal);
	COMPARE(pw_qpolynomial_fold, pw_qpolynomial_fold_is_equal);
	fprintf(stderr, "unknown result kind: %s\n", argv[2]);
	return 2;
}

static int list_capabilities(int argc)
{
	const char *name;

	if (argc != 2)
		return 2;
	puts("protocol\toracle-protocol-v1");
	for (name = operation_names; *name; name += strlen(name) + 1)
		printf("operation\t%s\n", name);
	for (name = comparator_names; *name; name += strlen(name) + 1)
		printf("comparator\t%s\n", name);
	return 0;
}

int main(int argc, char **argv)
{
	isl_ctx *ctx;
	int result;

	if (argc > 1 && !strcmp(argv[1], "list"))
		return list_capabilities(argc);
	ctx = isl_ctx_alloc();
	if (!ctx)
		return 1;
	isl_options_set_on_error(ctx, ISL_ON_ERROR_CONTINUE);
	if (argc > 1 && !strcmp(argv[1], "eval"))
		result = evaluate(ctx, argc, argv);
	else if (argc > 1 && !strcmp(argv[1], "compare"))
		result = compare(ctx, argc, argv);
	else {
		fprintf(stderr,
			"usage: %s list | eval OP ARG... | compare KIND LEFT RIGHT\n",
			argv[0]);
		result = 2;
	}
	isl_ctx_free(ctx);
	return result;
}
