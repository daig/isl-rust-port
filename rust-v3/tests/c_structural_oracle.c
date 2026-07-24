#include <isl/constraint.h>
#include <isl/ctx.h>
#include <isl/local_space.h>
#include <isl/map.h>
#include <isl/point.h>
#include <isl/space.h>
#include <isl/val.h>

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static long parse_long(const char *text) {
	char *end = NULL;
	long value = strtol(text, &end, 10);
	if (!end || *end != '\0') {
		fprintf(stderr, "invalid integer: %s\n", text);
		exit(2);
	}
	return value;
}

static enum isl_dim_type dim_type(long code) {
	switch (code) {
	case 0: return isl_dim_param;
	case 1: return isl_dim_in;
	case 2: return isl_dim_out;
	default:
		fprintf(stderr, "invalid dimension code: %ld\n", code);
		exit(2);
	}
}

static void require_ptr(const void *ptr, const char *operation) {
	if (!ptr) {
		fprintf(stderr, "%s failed\n", operation);
		exit(3);
	}
}

static isl_space *named_map_space(isl_ctx *ctx, unsigned nparam,
	unsigned n_in, unsigned n_out) {
	isl_space *space = isl_space_alloc(ctx, nparam, n_in, n_out);
	unsigned i;
	char name[32];
	require_ptr(space, "isl_space_alloc");
	space = isl_space_set_tuple_name(space, isl_dim_in, "D");
	space = isl_space_set_tuple_name(space, isl_dim_out, "R");
	for (i = 0; i < nparam; ++i) {
		snprintf(name, sizeof(name), "p%u", i);
		space = isl_space_set_dim_name(space, isl_dim_param, i, name);
	}
	for (i = 0; i < n_in; ++i) {
		snprintf(name, sizeof(name), "i%u", i);
		space = isl_space_set_dim_name(space, isl_dim_in, i, name);
	}
	for (i = 0; i < n_out; ++i) {
		snprintf(name, sizeof(name), "o%u", i);
		space = isl_space_set_dim_name(space, isl_dim_out, i, name);
	}
	require_ptr(space, "naming space");
	return space;
}

static void print_name(const char *name) {
	fputs(name ? name : "-", stdout);
}

static void print_dim_names(isl_space *space, enum isl_dim_type type) {
	isl_size count = isl_space_dim(space, type);
	isl_size i;
	for (i = 0; i < count; ++i) {
		if (i)
			putchar(',');
		print_name(isl_space_get_dim_name(space, type, (unsigned)i));
	}
}

static void print_space(isl_space *space) {
	printf("%ld,%ld,%ld|", (long)isl_space_dim(space, isl_dim_param),
		(long)isl_space_dim(space, isl_dim_in),
		(long)isl_space_dim(space, isl_dim_out));
	print_name(isl_space_get_tuple_name(space, isl_dim_in));
	putchar(',');
	print_name(isl_space_get_tuple_name(space, isl_dim_out));
	putchar('|');
	print_dim_names(space, isl_dim_param);
	putchar('|');
	print_dim_names(space, isl_dim_in);
	putchar('|');
	print_dim_names(space, isl_dim_out);
}

static isl_space *apply_space_operation(isl_space *space, const char *operation,
	enum isl_dim_type dst_type, unsigned dst_pos,
	enum isl_dim_type src_type, unsigned src_pos, unsigned count) {
	if (!strcmp(operation, "N"))
		return space;
	if (!strcmp(operation, "I"))
		return isl_space_insert_dims(space, dst_type, dst_pos, count);
	if (!strcmp(operation, "D"))
		return isl_space_drop_dims(space, dst_type, dst_pos, count);
	if (!strcmp(operation, "X")) {
		space = isl_space_insert_dims(space, dst_type, dst_pos, count);
		return isl_space_drop_dims(space, dst_type, dst_pos, count);
	}
	if (!strcmp(operation, "M"))
		return isl_space_move_dims(space, dst_type, dst_pos,
			src_type, src_pos, count);
	fprintf(stderr, "invalid operation: %s\n", operation);
	exit(2);
}

static isl_basic_map *basic_map_with_equality(isl_space *space) {
	isl_size nparam = isl_space_dim(space, isl_dim_param);
	isl_size n_in = isl_space_dim(space, isl_dim_in);
	isl_size n_out = isl_space_dim(space, isl_dim_out);
	isl_local_space *local = isl_local_space_from_space(isl_space_copy(space));
	isl_constraint *constraint;
	isl_basic_map *basic;
	isl_size i;
	require_ptr(local, "isl_local_space_from_space");
	constraint = isl_constraint_alloc_equality(local);
	require_ptr(constraint, "isl_constraint_alloc_equality");
	constraint = isl_constraint_set_constant_si(constraint, 7);
	for (i = 0; i < nparam; ++i)
		constraint = isl_constraint_set_coefficient_si(constraint,
			isl_dim_param, (int)i, 101 + (int)i);
	for (i = 0; i < n_in; ++i)
		constraint = isl_constraint_set_coefficient_si(constraint,
			isl_dim_in, (int)i, 201 + (int)i);
	for (i = 0; i < n_out; ++i)
		constraint = isl_constraint_set_coefficient_si(constraint,
			isl_dim_out, (int)i, 301 + (int)i);
	require_ptr(constraint, "setting constraint coefficients");
	basic = isl_basic_map_universe(space);
	basic = isl_basic_map_add_constraint(basic, constraint);
	require_ptr(basic, "isl_basic_map_add_constraint");
	return basic;
}

static isl_basic_map *apply_basic_map_operation(isl_basic_map *basic,
	const char *operation, enum isl_dim_type dst_type, unsigned dst_pos,
	enum isl_dim_type src_type, unsigned src_pos, unsigned count) {
	if (!strcmp(operation, "N"))
		return basic;
	if (!strcmp(operation, "I"))
		return isl_basic_map_insert_dims(basic, dst_type, dst_pos, count);
	if (!strcmp(operation, "D"))
		return isl_basic_map_remove_dims(basic, dst_type, dst_pos, count);
	if (!strcmp(operation, "X")) {
		basic = isl_basic_map_insert_dims(basic, dst_type, dst_pos, count);
		return isl_basic_map_remove_dims(basic, dst_type, dst_pos, count);
	}
	if (!strcmp(operation, "M"))
		return isl_basic_map_move_dims(basic, dst_type, dst_pos,
			src_type, src_pos, count);
	fprintf(stderr, "invalid operation: %s\n", operation);
	exit(2);
}

struct row_shape {
	unsigned nparam;
	unsigned n_in;
	unsigned n_out;
	int seen;
};

static void print_val(isl_val *value) {
	require_ptr(value, "reading value");
	printf("%ld/%ld", isl_val_get_num_si(value), isl_val_get_den_si(value));
	isl_val_free(value);
}

static isl_stat print_constraint(isl_constraint *constraint, void *user) {
	struct row_shape *shape = (struct row_shape *)user;
	unsigned i;
	if (shape->seen++)
		putchar(';');
	putchar(isl_constraint_is_equality(constraint) == isl_bool_true ? 'E' : 'I');
	putchar(':');
	print_val(isl_constraint_get_constant_val(constraint));
	for (i = 0; i < shape->nparam; ++i) {
		putchar(',');
		print_val(isl_constraint_get_coefficient_val(constraint,
			isl_dim_param, (int)i));
	}
	for (i = 0; i < shape->n_in; ++i) {
		putchar(',');
		print_val(isl_constraint_get_coefficient_val(constraint,
			isl_dim_in, (int)i));
	}
	for (i = 0; i < shape->n_out; ++i) {
		putchar(',');
		print_val(isl_constraint_get_coefficient_val(constraint,
			isl_dim_out, (int)i));
	}
	isl_constraint_free(constraint);
	return isl_stat_ok;
}

static void print_basic_map(isl_basic_map *basic) {
	isl_space *space = isl_basic_map_get_space(basic);
	struct row_shape shape;
	require_ptr(space, "isl_basic_map_get_space");
	print_space(space);
	shape.nparam = (unsigned)isl_space_dim(space, isl_dim_param);
	shape.n_in = (unsigned)isl_space_dim(space, isl_dim_in);
	shape.n_out = (unsigned)isl_space_dim(space, isl_dim_out);
	shape.seen = 0;
	fputs("|", stdout);
	if (isl_basic_map_foreach_constraint(basic, &print_constraint, &shape) < 0) {
		fprintf(stderr, "iterating constraints failed\n");
		exit(3);
	}
	isl_space_free(space);
}

static int run_space_or_row(int argc, char **argv, int row) {
	isl_ctx *ctx;
	isl_space *space;
	isl_basic_map *basic;
	unsigned nparam, n_in, n_out, dst_pos, src_pos, count;
	enum isl_dim_type dst_type, src_type;
	if (argc != 11) {
		fprintf(stderr, "SPACE/ROW expects 9 operands\n");
		return 2;
	}
	nparam = (unsigned)parse_long(argv[2]);
	n_in = (unsigned)parse_long(argv[3]);
	n_out = (unsigned)parse_long(argv[4]);
	dst_type = dim_type(parse_long(argv[6]));
	dst_pos = (unsigned)parse_long(argv[7]);
	src_type = dim_type(parse_long(argv[8]));
	src_pos = (unsigned)parse_long(argv[9]);
	count = (unsigned)parse_long(argv[10]);
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "isl_ctx_alloc");
	space = named_map_space(ctx, nparam, n_in, n_out);
	if (!row) {
		space = apply_space_operation(space, argv[5], dst_type, dst_pos,
			src_type, src_pos, count);
		require_ptr(space, "space operation");
		print_space(space);
		isl_space_free(space);
	} else {
		basic = basic_map_with_equality(space);
		basic = apply_basic_map_operation(basic, argv[5], dst_type,
			dst_pos, src_type, src_pos, count);
		require_ptr(basic, "basic-map operation");
		print_basic_map(basic);
		isl_basic_map_free(basic);
	}
	putchar('\n');
	isl_ctx_free(ctx);
	return 0;
}

static int run_align(int argc, char **argv) {
	isl_ctx *ctx;
	isl_space *space, *model;
	isl_basic_map *basic;
	unsigned count, i;
	char name[32];
	if (argc < 3)
		return 2;
	count = (unsigned)parse_long(argv[2]);
	if (argc != 3 + (int)count) {
		fprintf(stderr, "ALIGN permutation length mismatch\n");
		return 2;
	}
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "isl_ctx_alloc");
	space = named_map_space(ctx, count, 1, 1);
	basic = basic_map_with_equality(space);
	model = isl_space_params_alloc(ctx, count);
	for (i = 0; i < count; ++i) {
		unsigned source = (unsigned)parse_long(argv[3 + i]);
		snprintf(name, sizeof(name), "p%u", source);
		model = isl_space_set_dim_name(model, isl_dim_param, i, name);
	}
	require_ptr(model, "naming alignment model");
	basic = isl_basic_map_align_params(basic, model);
	require_ptr(basic, "isl_basic_map_align_params");
	print_basic_map(basic);
	putchar('\n');
	isl_basic_map_free(basic);
	isl_ctx_free(ctx);
	return 0;
}

static int run_point(int argc, char **argv) {
	isl_ctx *ctx;
	isl_space *space;
	isl_point *point;
	unsigned nparam, n_set, total, i;
	long denominator;
	if (argc < 5)
		return 2;
	nparam = (unsigned)parse_long(argv[2]);
	n_set = (unsigned)parse_long(argv[3]);
	denominator = parse_long(argv[4]);
	total = nparam + n_set;
	if (argc != 5 + (int)total) {
		fprintf(stderr, "POINT numerator length mismatch\n");
		return 2;
	}
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "isl_ctx_alloc");
	space = isl_space_set_alloc(ctx, nparam, n_set);
	point = isl_point_zero(space);
	require_ptr(point, "isl_point_zero");
	for (i = 0; i < total; ++i) {
		enum isl_dim_type type = i < nparam ? isl_dim_param : isl_dim_set;
		int position = i < nparam ? (int)i : (int)(i - nparam);
		isl_val *value = isl_val_int_from_si(ctx, parse_long(argv[5 + i]));
		value = isl_val_div(value, isl_val_int_from_si(ctx, denominator));
		point = isl_point_set_coordinate_val(point, type, position, value);
		require_ptr(point, "isl_point_set_coordinate_val");
	}
	fputs("POINT|", stdout);
	for (i = 0; i < total; ++i) {
		enum isl_dim_type type = i < nparam ? isl_dim_param : isl_dim_set;
		int position = i < nparam ? (int)i : (int)(i - nparam);
		if (i)
			putchar(',');
		print_val(isl_point_get_coordinate_val(point, type, position));
	}
	putchar('\n');
	isl_point_free(point);
	isl_ctx_free(ctx);
	return 0;
}

int main(int argc, char **argv) {
	if (argc < 2) {
		fprintf(stderr, "missing oracle mode\n");
		return 2;
	}
	if (!strcmp(argv[1], "SPACE"))
		return run_space_or_row(argc, argv, 0);
	if (!strcmp(argv[1], "ROW"))
		return run_space_or_row(argc, argv, 1);
	if (!strcmp(argv[1], "ALIGN"))
		return run_align(argc, argv);
	if (!strcmp(argv[1], "POINT"))
		return run_point(argc, argv);
	fprintf(stderr, "unknown oracle mode: %s\n", argv[1]);
	return 2;
}
