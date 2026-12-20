#include <isl/constraint.h>
#include <isl/ctx.h>
#include <isl/aff.h>
#include <isl/id.h>
#include <isl_id_private.h>
#include <isl/local_space.h>
#include <isl/map.h>

/* Preserve the public set type before private headers alias it to isl_map. */
typedef isl_set public_isl_set;
typedef isl_basic_set public_isl_basic_set;

#include <isl_map_private.h>
#include <isl_local_space_private.h>
#include <isl_local.h>
#include <isl_equalities.h>
#include <isl_lp_private.h>
#include <isl_basis_reduction.h>
#include <isl_ctx_private.h>
#include <isl/ilp.h>
#include <isl_space_private.h>
#include <isl_aff_private.h>
#include <isl_vec_private.h>
#include <isl_reordering.h>
#include <isl/point.h>
#include <isl/schedule.h>
#include <isl/schedule_node.h>
#include <isl_schedule_node_private.h>
#include <isl/polynomial.h>
#include <isl/stream.h>
#include <isl/obj.h>
#include <isl_polynomial_private.h>
#include <isl/set.h>
#include <isl/union_set.h>
#include <isl_union_set_private.h>
#include <isl/union_map.h>
#include <isl/space.h>
#include <isl/options.h>
#include <isl_options_private.h>
#include <isl/val.h>
#include <isl_seq.h>
#include <isl_mat_private.h>
#include <isl/mat.h>
#include <isl/vec.h>
#include <isl/ast.h>
#include <isl/ast_build.h>
#include <isl/flow.h>
#include <isl_ast_build_private.h>
#include <isl_ast_private.h>
#include <isl/vertices.h>
#include <isl_vertices_private.h>
#include <isl/fixed_box.h>
#include <isl/stride_info.h>
#include <isl_tarjan.h>

#include <limits.h>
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
	case 3: return isl_dim_div;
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

static isl_basic_map *basic_map_with_equality_constant(isl_space *space,
	long constant) {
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
	constraint = isl_constraint_set_constant_si(constraint, constant);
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

static isl_basic_map *basic_map_with_equality(isl_space *space) {
	return basic_map_with_equality_constant(space, 7);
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

struct iterate_state {
	int seen;
};

static isl_stat print_iterated_basic_map(isl_basic_map *basic, void *user) {
	struct iterate_state *state = (struct iterate_state *)user;
	if (state->seen++)
		putchar(';');
	print_basic_map(basic);
	isl_basic_map_free(basic);
	return isl_stat_ok;
}

static int run_iterate(int argc, char **argv) {
	static const long constants[] = { 7, 8, 9 };
	isl_ctx *ctx;
	isl_space *space;
	isl_map *map = NULL;
	struct iterate_state state;
	unsigned i;
	(void)argv;
	if (argc != 2)
		return 2;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "isl_ctx_alloc");
	space = named_map_space(ctx, 0, 1, 1);
	for (i = 0; i < sizeof(constants) / sizeof(constants[0]); ++i) {
		isl_basic_map *basic = basic_map_with_equality_constant(
			isl_space_copy(space), constants[i]);
		isl_map *single = isl_map_from_basic_map(basic);
		require_ptr(single, "isl_map_from_basic_map");
		map = map ? isl_map_union(map, single) : single;
		require_ptr(map, "isl_map_union");
	}
	printf("ITERATE|%ld|", (long)isl_map_n_basic_map(map));
	state.seen = 0;
	if (isl_map_foreach_basic_map(map, &print_iterated_basic_map, &state) < 0) {
		fprintf(stderr, "iterating basic maps failed\n");
		exit(3);
	}
	putchar('\n');
	isl_map_free(map);
	isl_space_free(space);
	isl_ctx_free(ctx);
	return 0;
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

static int run_align_duplicate(int argc, char **argv) {
	isl_ctx *ctx;
	isl_space *space, *model;
	isl_basic_map *basic;

	(void)argv;
	if (argc != 2)
		return 2;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "isl_ctx_alloc");
	space = named_map_space(ctx, 2, 1, 1);
	space = isl_space_set_dim_name(space, isl_dim_param, 0, "x");
	space = isl_space_set_dim_name(space, isl_dim_param, 1, "x");
	require_ptr(space, "naming duplicate parameters");
	basic = basic_map_with_equality(space);
	model = isl_space_params_alloc(ctx, 1);
	model = isl_space_set_dim_name(model, isl_dim_param, 0, "m");
	require_ptr(model, "naming duplicate alignment model");
	basic = isl_basic_map_align_params(basic, model);
	require_ptr(basic, "aligning duplicate parameters");
	print_basic_map(basic);
	putchar('\n');
	isl_basic_map_free(basic);
	isl_ctx_free(ctx);
	return 0;
}
static int run_space_add_param(int argc, char **argv) {
	isl_ctx *ctx;
	isl_space *space;
	isl_id *x, *y;

	(void)argv;
	if (argc != 2)
		return 2;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "isl_ctx_alloc");
	x = isl_id_alloc(ctx, "x", NULL);
	y = isl_id_alloc(ctx, "y", NULL);
	require_ptr(x, "allocating x parameter");
	require_ptr(y, "allocating y parameter");
	space = isl_space_params_alloc(ctx, 1);
	space = isl_space_set_dim_id(space, isl_dim_param, 0, isl_id_copy(x));
	space = isl_space_add_param_id(space, isl_id_copy(x));
	space = isl_space_add_param_id(space, isl_id_copy(y));
	require_ptr(space, "adding parameter IDs");
	printf("SPACEADDPARAM|%ld|", (long)isl_space_dim(space, isl_dim_param));
	print_dim_names(space, isl_dim_param);
	putchar('\n');
	isl_space_free(space);
	isl_id_free(x);
	isl_id_free(y);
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

static int run_id(int argc, char **argv) {
	isl_ctx *ctx;
	isl_id *first, *second;
	if (argc != 3)
		return 2;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "isl_ctx_alloc");
	first = isl_id_alloc(ctx, argv[2], NULL);
	second = isl_id_alloc(ctx, argv[2], NULL);
	require_ptr(first, "first isl_id_alloc");
	require_ptr(second, "second isl_id_alloc");
	printf("ID|%d|", first == second);
	print_name(isl_id_get_name(first));
	putchar('\n');
	isl_id_free(first);
	isl_id_free(second);
	isl_ctx_free(ctx);
	return 0;
}

static int run_id_cmp(int argc) {
	isl_ctx *ctx;
	char users[2];
	const char *names[] = {
		"Z", "same", "same", "same", "A", NULL, NULL, NULL, "same"
	};
	void *tokens[] = {
		NULL, NULL, &users[1], &users[0], &users[1],
		NULL, &users[1], &users[0], NULL
	};
	isl_id *ids[sizeof(names) / sizeof(names[0])];
	size_t count = sizeof(ids) / sizeof(ids[0]);
	size_t i, j;
	if (argc != 2)
		return 2;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "isl_ctx_alloc");
	for (i = 0; i < count; ++i) {
		ids[i] = isl_id_alloc(ctx, names[i], tokens[i]);
		require_ptr(ids[i], "isl_id_alloc");
	}
	fputs("IDCMP|", stdout);
	for (i = 0; i < count; ++i) {
		for (j = 0; j < count; ++j) {
			int cmp = isl_id_cmp(ids[i], ids[j]);
			if (i || j)
				putchar(',');
			printf("%d", (cmp > 0) - (cmp < 0));
		}
	}
	putchar('\n');
	for (i = 0; i < count; ++i)
		isl_id_free(ids[i]);
	isl_ctx_free(ctx);
	return 0;
}

static const char *schedule_type(enum isl_schedule_node_type type) {
	switch (type) {
	case isl_schedule_node_domain: return "domain";
	case isl_schedule_node_leaf: return "leaf";
	default: return "other";
	}
}

static int run_schedule(int argc, char **argv) {
	isl_ctx *ctx;
	isl_schedule *schedule;
	isl_schedule_node *root, *child, *parent, *reroot;
	(void)argv;
	if (argc != 2)
		return 2;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "isl_ctx_alloc");
	schedule = isl_schedule_from_domain(
		isl_union_set_empty(isl_space_params_alloc(ctx, 0)));
	require_ptr(schedule, "isl_schedule_from_domain");
	root = isl_schedule_get_root(schedule);
	require_ptr(root, "isl_schedule_get_root");
	child = isl_schedule_node_child(isl_schedule_node_copy(root), 0);
	require_ptr(child, "isl_schedule_node_child");
	parent = isl_schedule_node_parent(isl_schedule_node_copy(child));
	reroot = isl_schedule_node_root(isl_schedule_node_copy(child));
	require_ptr(parent, "isl_schedule_node_parent");
	require_ptr(reroot, "isl_schedule_node_root");
	printf("SCHEDULE|%s,%ld,%d|%s,%ld,%d,%ld|%d,%d\n",
		schedule_type(isl_schedule_node_get_type(root)),
		(long)isl_schedule_node_n_children(root),
		(int)isl_schedule_node_has_parent(root),
		schedule_type(isl_schedule_node_get_type(child)),
		(long)isl_schedule_node_n_children(child),
		(int)isl_schedule_node_has_parent(child),
		(long)isl_schedule_node_get_child_position(child),
		(int)isl_schedule_node_is_equal(root, parent),
		(int)isl_schedule_node_is_equal(root, reroot));
	isl_schedule_node_free(root);
	isl_schedule_node_free(child);
	isl_schedule_node_free(parent);
	isl_schedule_node_free(reroot);
	isl_schedule_free(schedule);
	isl_ctx_free(ctx);
	return 0;
}

static isl_multi_union_pw_aff *schedule_test_partial(isl_ctx *ctx) {
	return isl_multi_union_pw_aff_read_from_str(ctx,
		"[{ S[i] -> [(i)] }, { S[i] -> [(i)] }, { S[i] -> [(i)] }, { S[i] -> [(i)] }]");
}

static int run_schedule_invariants(int argc) {
	isl_ctx *ctx;
	isl_schedule_node *root, *extension, *context, *bad, *band, *sequence, *left, *right, *shared, *reset;
	isl_schedule *extension_schedule;
	isl_union_set *domain, *options, *expected, *actual;
	isl_union_set_list *filters;
	int root_rejected, extension_domain_rejected, anchored_rejected, filter_rejected;
	int i;
	if (argc != 2)
		return 2;
	ctx = isl_ctx_alloc();
	isl_options_set_on_error(ctx, ISL_ON_ERROR_CONTINUE);
	root = isl_schedule_node_from_domain(isl_union_set_read_from_str(ctx, "{ S[i] }"));
	require_ptr(root, "schedule root");
	bad = isl_schedule_node_insert_mark(isl_schedule_node_copy(root), isl_id_alloc(ctx, "outside", NULL));
	root_rejected = !bad;
	isl_schedule_node_free(bad);
	isl_ctx_reset_error(ctx);
	extension = isl_schedule_node_from_extension(isl_union_map_read_from_str(ctx, "{ [] -> S[i] : i = 0 }"));
	require_ptr(extension, "extension root");
	extension_schedule = isl_schedule_node_get_schedule(extension);
	domain = isl_schedule_get_domain(extension_schedule);
	extension_domain_rejected = !domain;
	isl_union_set_free(domain);
	isl_ctx_reset_error(ctx);
	context = isl_schedule_node_insert_context(isl_schedule_node_child(isl_schedule_node_copy(root), 0),
		isl_set_read_from_str(ctx, "{ : }"));
	require_ptr(context, "context node");
	bad = isl_schedule_node_insert_partial_schedule(isl_schedule_node_copy(context), schedule_test_partial(ctx));
	anchored_rejected = !bad;
	isl_schedule_node_free(bad);
	isl_ctx_reset_error(ctx);
	printf("ROOT|%d,%d,%d,%d,%d\n", root_rejected,
		isl_schedule_node_get_type(extension) == isl_schedule_node_extension,
		extension_domain_rejected, isl_schedule_node_is_subtree_anchored(extension), anchored_rejected);

	band = isl_schedule_node_insert_partial_schedule(isl_schedule_node_child(isl_schedule_node_copy(root), 0), schedule_test_partial(ctx));
	require_ptr(band, "band node");
	filters = isl_union_set_list_alloc(ctx, 2);
	filters = isl_union_set_list_add(filters, isl_union_set_read_from_str(ctx, "{ S[i] : i <= 0 }"));
	filters = isl_union_set_list_add(filters, isl_union_set_read_from_str(ctx, "{ S[i] : i > 0 }"));
	sequence = isl_schedule_node_insert_sequence(isl_schedule_node_child(isl_schedule_node_copy(band), 0), filters);
	require_ptr(sequence, "sequence node");
	left = isl_schedule_node_child(isl_schedule_node_child(isl_schedule_node_copy(sequence), 0), 0);
	right = isl_schedule_node_child(isl_schedule_node_child(isl_schedule_node_copy(sequence), 1), 0);
	shared = isl_schedule_node_get_shared_ancestor(left, right);
	bad = isl_schedule_node_insert_mark(isl_schedule_node_child(isl_schedule_node_copy(sequence), 0), isl_id_alloc(ctx, "between", NULL));
	filter_rejected = !bad;
	isl_schedule_node_free(bad);
	isl_ctx_reset_error(ctx);
	printf("CHILDREN|%d,%d,%ld,%ld,%ld\n", filter_rejected,
		isl_schedule_node_is_equal(shared, sequence),
		(long)isl_schedule_node_get_ancestor_child_position(left, sequence),
		(long)isl_schedule_node_get_ancestor_child_position(right, sequence),
		(long)isl_schedule_node_get_schedule_depth(left));
	isl_schedule_node_free(shared);
	isl_schedule_node_free(left);
	isl_schedule_node_free(right);
	isl_schedule_node_free(sequence);

	options = isl_union_set_read_from_str(ctx, "{ unroll[i] : 0 <= i <= 1; separate[3]; [isolate[] -> atomic[i]] : 1 <= i <= 2; isolate[[] -> [i]]; other[i] }");
	expected = isl_union_set_copy(options);
	band = isl_schedule_node_band_set_ast_build_options(band, options);
	require_ptr(band, "band with build options");
	printf("OPTIONS|");
	for (i = 0; i < 4; ++i)
		printf("%d,%d,", isl_schedule_node_band_member_get_ast_loop_type(band, i),
			isl_schedule_node_band_member_get_isolate_ast_loop_type(band, i));
	actual = isl_schedule_node_band_get_ast_build_options(band);
	printf("%d,%d\n", isl_schedule_node_is_subtree_anchored(band), isl_union_set_is_equal(actual, expected));
	isl_union_set_free(expected);
	isl_union_set_free(actual);
	reset = isl_schedule_node_band_set_ast_build_options(isl_schedule_node_copy(band), isl_union_set_read_from_str(ctx, "{ }"));
	require_ptr(reset, "reset band options");
	actual = isl_schedule_node_band_get_ast_build_options(reset);
	printf("RESET|%d,%d\n", isl_union_set_is_empty(actual), !isl_schedule_node_is_subtree_anchored(reset));
	isl_union_set_free(actual);
	isl_schedule_node_free(reset);
	band = isl_schedule_node_band_member_set_ast_loop_type(band, 1, isl_ast_loop_atomic);
	band = isl_schedule_node_band_member_set_isolate_ast_loop_type(band, 2, isl_ast_loop_default);
	actual = isl_schedule_node_band_get_ast_build_options(band);
	expected = isl_union_set_read_from_str(ctx, "{ unroll[0]; atomic[1]; separate[3]; [isolate[] -> atomic[1]]; isolate[[] -> [i]]; other[i] }");
	printf("CHANGED|%d,", isl_union_set_is_equal(actual, expected));
	isl_union_set_free(actual);
	isl_union_set_free(expected);
	bad = isl_schedule_node_band_set_ast_build_options(isl_schedule_node_copy(band),
		isl_union_set_read_from_str(ctx, "{ unroll[0]; atomic[0] }"));
	printf("%d\n", !bad);
	isl_schedule_node_free(bad);
	isl_ctx_reset_error(ctx);
	isl_schedule_node_free(band);
	isl_schedule_node_free(context);
	isl_schedule_free(extension_schedule);
	isl_schedule_node_free(extension);
	isl_schedule_node_free(root);
	isl_ctx_free(ctx);
	return 0;
}

static isl_space *union_set_space(isl_ctx *ctx, unsigned position) {
	char name[32];
	isl_space *space = isl_space_set_alloc(ctx, 0, 1);
	snprintf(name, sizeof(name), "S%u", position);
	space = isl_space_set_tuple_name(space, isl_dim_set, name);
	require_ptr(space, "union set space");
	return space;
}

static isl_space *union_map_space(isl_ctx *ctx, unsigned position) {
	char name[32];
	isl_space *space = isl_space_alloc(ctx, 0, 1, 1);
	snprintf(name, sizeof(name), "D%u", position);
	space = isl_space_set_tuple_name(space, isl_dim_in, name);
	space = isl_space_set_tuple_name(space, isl_dim_out, "R");
	require_ptr(space, "union map space");
	return space;
}

static isl_pw_multi_aff *point_pw_multi_aff(isl_ctx *ctx,
	const char *range, long point) {
	char text[128];
	snprintf(text, sizeof(text), "{ D[i] -> %s[] : i = %ld }",
		range, point);
	return isl_pw_multi_aff_read_from_str(ctx, text);
}

static int q_then_p(isl_space *space) {
	int match = isl_space_dim(space, isl_dim_param) == 2 &&
		!strcmp(isl_space_get_dim_name(space, isl_dim_param, 0), "q") &&
		!strcmp(isl_space_get_dim_name(space, isl_dim_param, 1), "p");
	isl_space_free(space);
	return match;
}

static isl_union_pw_qpolynomial_fold *read_fold_pair(isl_ctx *ctx,
	const char *first, const char *second) {
	isl_pw_qpolynomial_fold *part = isl_pw_qpolynomial_fold_from_pw_qpolynomial(
		isl_fold_max, isl_pw_qpolynomial_read_from_str(ctx, first));
	isl_union_pw_qpolynomial_fold *fold =
		isl_union_pw_qpolynomial_fold_from_pw_qpolynomial_fold(part);
	return isl_union_pw_qpolynomial_fold_fold_pw_qpolynomial_fold(fold,
		isl_pw_qpolynomial_fold_from_pw_qpolynomial(isl_fold_max,
			isl_pw_qpolynomial_read_from_str(ctx, second)));
}

static int run_union_equality(isl_ctx *ctx) {
	isl_union_set *s1 = isl_union_set_read_from_str(ctx,
		"[p,q] -> { A[i]; B[i] }");
	isl_union_set *s2 = isl_union_set_read_from_str(ctx,
		"[q,p] -> { B[i]; A[i] }");
	isl_union_map *m1 = isl_union_map_read_from_str(ctx,
		"[p,q] -> { A[i] -> X[j]; B[i] -> Y[j] }");
	isl_union_map *m2 = isl_union_map_read_from_str(ctx,
		"[q,p] -> { B[i] -> Y[j]; A[i] -> X[j] }");
	isl_union_pw_aff *a1 = isl_union_pw_aff_read_from_str(ctx,
		"[p,q] -> { A[i] -> [(p+2*q+i)]; B[i] -> [(5)] }");
	isl_union_pw_aff *a2 = isl_union_pw_aff_read_from_str(ctx,
		"[q,p] -> { B[i] -> [(5)]; A[i] -> [(p+2*q+i)] }");
	isl_union_pw_multi_aff *ma1 = isl_union_pw_multi_aff_read_from_str(ctx,
		"[p,q] -> { A[i] -> X[] : i = 0; A[i] -> Y[] : i = 1; B[i] -> Z[] : i = 0 }");
	isl_union_pw_multi_aff *ma2 = isl_union_pw_multi_aff_read_from_str(ctx,
		"[q,p] -> { B[i] -> Z[] : i = 0; A[i] -> Y[] : i = 1; A[i] -> X[] : i = 0 }");
	isl_union_pw_qpolynomial *qp1 = isl_union_pw_qpolynomial_read_from_str(ctx,
		"[p,q] -> { A[i] -> 3; B[i] -> 5 }");
	isl_union_pw_qpolynomial *qp2 = isl_union_pw_qpolynomial_read_from_str(ctx,
		"[q,p] -> { B[i] -> 5; A[i] -> 3 }");
	isl_union_pw_qpolynomial_fold *f1 = read_fold_pair(ctx,
		"[p,q] -> { A[i] -> 3 }", "[p,q] -> { B[i] -> 5 }");
	isl_union_pw_qpolynomial_fold *f2 = read_fold_pair(ctx,
		"[q,p] -> { B[i] -> 5 }", "[q,p] -> { A[i] -> 3 }");
	printf("UNIONEQ|%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d\n",
		isl_union_set_is_equal(s1, s2), isl_union_set_is_equal(s2, s1),
		isl_union_map_is_equal(m1, m2), isl_union_map_is_equal(m2, m1),
		isl_union_pw_aff_plain_is_equal(a1, a2), isl_union_pw_aff_plain_is_equal(a2, a1),
		isl_union_pw_multi_aff_plain_is_equal(ma1, ma2), isl_union_pw_multi_aff_plain_is_equal(ma2, ma1),
		isl_union_pw_qpolynomial_plain_is_equal(qp1, qp2), isl_union_pw_qpolynomial_plain_is_equal(qp2, qp1),
		isl_union_pw_qpolynomial_fold_plain_is_equal(f1, f2), isl_union_pw_qpolynomial_fold_plain_is_equal(f2, f1));
	isl_union_set_free(s1);
	isl_union_set_free(s2);
	isl_union_map_free(m1);
	isl_union_map_free(m2);
	isl_union_pw_aff_free(a1);
	isl_union_pw_aff_free(a2);
	isl_union_pw_multi_aff_free(ma1);
	isl_union_pw_multi_aff_free(ma2);
	isl_union_pw_qpolynomial_free(qp1);
	isl_union_pw_qpolynomial_free(qp2);
	isl_union_pw_qpolynomial_fold_free(f1);
	isl_union_pw_qpolynomial_fold_free(f2);
	return 0;
}

static int run_union_policy(isl_ctx *ctx) {
	isl_union_set *s = isl_union_set_read_from_str(ctx, "[p] -> { A[i] }");
	s = isl_union_set_add_set(s, isl_set_read_from_str(ctx, "[q,p] -> { B[i] }"));
	isl_union_map *m = isl_union_map_read_from_str(ctx, "[p] -> { A[i] -> X[j] }");
	m = isl_union_map_add_map(m, isl_map_read_from_str(ctx, "[q,p] -> { B[i] -> Y[j] }"));
	isl_union_pw_aff *a = isl_union_pw_aff_read_from_str(ctx, "[p] -> { A[i] -> [(p)] }");
	a = isl_union_pw_aff_add_pw_aff(a, isl_pw_aff_read_from_str(ctx, "[q,p] -> { B[i] -> [(q)] }"));
	isl_union_pw_multi_aff *ma = isl_union_pw_multi_aff_read_from_str(ctx, "[p] -> { A[i] -> X[(p)] }");
	ma = isl_union_pw_multi_aff_add_pw_multi_aff(ma,
		isl_pw_multi_aff_read_from_str(ctx, "[q,p] -> { B[i] -> Y[(q)] }"));
	isl_union_pw_qpolynomial *qp = isl_union_pw_qpolynomial_read_from_str(ctx, "[p] -> { A[i] -> p }");
	qp = isl_union_pw_qpolynomial_add_pw_qpolynomial(qp,
		isl_pw_qpolynomial_read_from_str(ctx, "[q,p] -> { B[i] -> q }"));
	printf("UNIONPOLICY|%d,%d,%d,%d,%d",
		q_then_p(isl_union_set_get_space(s)), q_then_p(isl_union_map_get_space(m)),
		q_then_p(isl_union_pw_aff_get_space(a)), q_then_p(isl_union_pw_multi_aff_get_space(ma)),
		q_then_p(isl_union_pw_qpolynomial_get_space(qp)));
	isl_union_set_free(s);
	isl_union_map_free(m);
	isl_union_pw_aff_free(a);
	isl_union_pw_multi_aff_free(ma);
	isl_union_pw_qpolynomial_free(qp);

	isl_options_set_on_error(ctx, ISL_ON_ERROR_CONTINUE);
	a = isl_union_pw_aff_read_from_str(ctx, "{ D[i] -> [(2)] : i = 0 }");
	a = isl_union_pw_aff_add_pw_aff(a, isl_pw_aff_read_from_str(ctx, "{ D[i] -> [(3)] : i = 1 }"));
	printf(",%d", a == NULL);
	isl_union_pw_aff_free(a);
	isl_ctx_reset_error(ctx);
	qp = isl_union_pw_qpolynomial_read_from_str(ctx, "{ D[i] -> 2 : i = 0 }");
	qp = isl_union_pw_qpolynomial_add_pw_qpolynomial(qp,
		isl_pw_qpolynomial_read_from_str(ctx, "{ D[i] -> 3 : i = 1 }"));
	printf(",%d", qp == NULL);
	isl_union_pw_qpolynomial_free(qp);
	isl_ctx_reset_error(ctx);
	ma = isl_union_pw_multi_aff_from_pw_multi_aff(point_pw_multi_aff(ctx, "X", 0));
	ma = isl_union_pw_multi_aff_add_pw_multi_aff(ma, point_pw_multi_aff(ctx, "Y", 0));
	printf(",%d", ma == NULL);
	isl_union_pw_multi_aff_free(ma);
	isl_ctx_reset_error(ctx);
	ma = isl_union_pw_multi_aff_from_pw_multi_aff(point_pw_multi_aff(ctx, "X", 0));
	ma = isl_union_pw_multi_aff_add_pw_multi_aff(ma, point_pw_multi_aff(ctx, "Y", 1));
	printf(",%ld\n", (long)isl_union_pw_multi_aff_n_pw_multi_aff(ma));
	isl_union_pw_multi_aff_free(ma);
	return 0;
}

static int run_union_drop_params(isl_ctx *ctx) {
	isl_union_set *s1 = isl_union_set_read_from_str(ctx, "[unused] -> { A[i] }");
	isl_union_set *s2 = isl_union_set_read_from_str(ctx, "{ A[i] }");
	isl_union_pw_aff *a1 = isl_union_pw_aff_read_from_str(ctx, "[unused] -> { A[i] -> [(0)] }");
	isl_union_pw_aff *a2 = isl_union_pw_aff_read_from_str(ctx, "{ A[i] -> [(0)] }");
	isl_union_pw_multi_aff *ma1 = isl_union_pw_multi_aff_read_from_str(ctx, "[unused] -> { A[i] -> X[(0)] }");
	isl_union_pw_multi_aff *ma2 = isl_union_pw_multi_aff_read_from_str(ctx, "{ A[i] -> X[(0)] }");
	isl_union_map *m1 = isl_union_map_read_from_str(ctx, "[unused] -> { A[i] -> X[j] }");
	isl_union_map *m2 = isl_union_map_read_from_str(ctx, "{ A[i] -> X[j] }");
	m1 = isl_union_map_project_out(m1, isl_dim_param, 0, 1);
	s1 = isl_union_set_project_out(s1, isl_dim_param, 0, 1);
	a1 = isl_union_pw_aff_drop_dims(a1, isl_dim_param, 0, 1);
	ma1 = isl_union_pw_multi_aff_drop_dims(ma1, isl_dim_param, 0, 1);
	printf("UNIONDROP|%d,%d,%d,%d\n", isl_union_set_is_equal(s1, s2),
		isl_union_map_is_equal(m1, m2),
		isl_union_pw_aff_plain_is_equal(a1, a2), isl_union_pw_multi_aff_plain_is_equal(ma1, ma2));
	isl_union_map_free(m1);
	isl_union_map_free(m2);
	isl_union_set_free(s1);
	isl_union_set_free(s2);
	isl_union_pw_aff_free(a1);
	isl_union_pw_aff_free(a2);
	isl_union_pw_multi_aff_free(ma1);
	isl_union_pw_multi_aff_free(ma2);
	return 0;
}

static int run_union_nan(isl_ctx *ctx) {
	isl_aff *nan = isl_aff_nan_on_domain(isl_local_space_from_space(isl_space_set_alloc(ctx, 0, 1)));
	isl_pw_aff *part = isl_pw_aff_from_aff(isl_aff_copy(nan));
	isl_union_pw_aff *a1 = isl_union_pw_aff_from_pw_aff(isl_pw_aff_copy(part));
	isl_union_pw_aff *a2 = isl_union_pw_aff_from_pw_aff(part);
	isl_pw_multi_aff *multi = isl_pw_multi_aff_from_multi_aff(isl_multi_aff_from_aff(nan));
	isl_union_pw_multi_aff *ma1 = isl_union_pw_multi_aff_from_pw_multi_aff(isl_pw_multi_aff_copy(multi));
	isl_union_pw_multi_aff *ma2 = isl_union_pw_multi_aff_from_pw_multi_aff(multi);
	isl_pw_qpolynomial *qp = isl_pw_qpolynomial_from_qpolynomial(
		isl_qpolynomial_nan_on_domain(isl_space_set_alloc(ctx, 0, 1)));
	isl_union_pw_qpolynomial *qp1 = isl_union_pw_qpolynomial_from_pw_qpolynomial(isl_pw_qpolynomial_copy(qp));
	isl_union_pw_qpolynomial *qp2 = isl_union_pw_qpolynomial_from_pw_qpolynomial(isl_pw_qpolynomial_copy(qp));
	isl_pw_qpolynomial_fold *fold = isl_pw_qpolynomial_fold_from_pw_qpolynomial(isl_fold_max, qp);
	isl_union_pw_qpolynomial_fold *f1 = isl_union_pw_qpolynomial_fold_from_pw_qpolynomial_fold(isl_pw_qpolynomial_fold_copy(fold));
	isl_union_pw_qpolynomial_fold *f2 = isl_union_pw_qpolynomial_fold_from_pw_qpolynomial_fold(fold);
	printf("UNIONNAN|%d,%d,%d,%d,%d,%d,%d,%d\n",
		isl_union_pw_aff_plain_is_equal(a1, a1), isl_union_pw_aff_plain_is_equal(a1, a2),
		isl_union_pw_multi_aff_plain_is_equal(ma1, ma1), isl_union_pw_multi_aff_plain_is_equal(ma1, ma2),
		isl_union_pw_qpolynomial_plain_is_equal(qp1, qp1), isl_union_pw_qpolynomial_plain_is_equal(qp1, qp2),
		isl_union_pw_qpolynomial_fold_plain_is_equal(f1, f1), isl_union_pw_qpolynomial_fold_plain_is_equal(f1, f2));
	isl_union_pw_aff_free(a1);
	isl_union_pw_aff_free(a2);
	isl_union_pw_multi_aff_free(ma1);
	isl_union_pw_multi_aff_free(ma2);
	isl_union_pw_qpolynomial_free(qp1);
	isl_union_pw_qpolynomial_free(qp2);
	isl_union_pw_qpolynomial_fold_free(f1);
	isl_union_pw_qpolynomial_fold_free(f2);
	return 0;
}

static int run_piecewise_semantics(void) {
	isl_ctx *ctx = isl_ctx_alloc();

	isl_pw_aff *a0 = isl_pw_aff_read_from_str(ctx, "{ [x] -> [(3)] : x = 0 }");
	isl_pw_aff *a2 = isl_pw_aff_read_from_str(ctx, "{ [x] -> [(3)] : x = 2 }");
	isl_pw_aff *a_split = isl_pw_aff_add_disjoint(isl_pw_aff_copy(a0), isl_pw_aff_copy(a2));
	isl_pw_aff *a_reverse = isl_pw_aff_add_disjoint(isl_pw_aff_copy(a2), isl_pw_aff_copy(a0));
	isl_pw_aff *a_merged = isl_pw_aff_read_from_str(ctx, "{ [x] -> [(3)] : x = 0 or x = 2 }");
	isl_pw_aff *a_empty = isl_pw_aff_read_from_str(ctx, "{ [x] -> [(3)] : false }");
	isl_pw_aff *a_zero = isl_pw_aff_read_from_str(ctx, "{ [x] -> [(0)] }");
	isl_pw_aff *a_named = isl_pw_aff_set_tuple_id(isl_pw_aff_copy(a_merged),
		isl_dim_out, isl_id_alloc(ctx, "R", NULL));
	printf("AFF|%d,%d,%d,%ld,%ld\n", isl_pw_aff_plain_is_equal(a_split, a_reverse),
		isl_pw_aff_plain_is_equal(a_split, a_merged),
		isl_pw_aff_plain_is_equal(a_merged, a_named),
		(long)isl_pw_aff_n_piece(a_empty), (long)isl_pw_aff_n_piece(a_zero));

	isl_pw_multi_aff *m0 = isl_pw_multi_aff_read_from_str(ctx, "{ [x] -> [(3)] : x = 0 }");
	isl_pw_multi_aff *m2 = isl_pw_multi_aff_read_from_str(ctx, "{ [x] -> [(3)] : x = 2 }");
	isl_pw_multi_aff *m_split = isl_pw_multi_aff_add_disjoint(isl_pw_multi_aff_copy(m0), isl_pw_multi_aff_copy(m2));
	isl_pw_multi_aff *m_reverse = isl_pw_multi_aff_add_disjoint(isl_pw_multi_aff_copy(m2), isl_pw_multi_aff_copy(m0));
	isl_pw_multi_aff *m_merged = isl_pw_multi_aff_read_from_str(ctx, "{ [x] -> [(3)] : x = 0 or x = 2 }");
	isl_pw_multi_aff *m_empty = isl_pw_multi_aff_read_from_str(ctx, "{ [x] -> [(3)] : false }");
	isl_pw_multi_aff *m_zero = isl_pw_multi_aff_drop_dims(isl_pw_multi_aff_copy(m_split), isl_dim_out, 0, 1);
	isl_set *m_domain = (isl_set *)isl_pw_multi_aff_domain(isl_pw_multi_aff_copy(m_zero));
	isl_set *expected_domain = isl_set_read_from_str(ctx, "{ [x] : x = 0 or x = 2 }");
	printf("MULTI|%d,%d,%ld,%ld,%d\n",
		isl_pw_multi_aff_plain_is_equal(m_split, m_reverse),
		isl_pw_multi_aff_plain_is_equal(m_split, m_merged),
		(long)isl_pw_multi_aff_n_piece(m_empty),
		(long)isl_pw_multi_aff_n_piece(m_zero),
		isl_set_is_equal(m_domain, expected_domain));

	isl_pw_qpolynomial *q0 = isl_pw_qpolynomial_read_from_str(ctx, "{ [x] -> 3 : x = 0 }");
	isl_pw_qpolynomial *q2 = isl_pw_qpolynomial_read_from_str(ctx, "{ [x] -> 3 : x = 2 }");
	isl_pw_qpolynomial *q_split = isl_pw_qpolynomial_add_disjoint(isl_pw_qpolynomial_copy(q0), isl_pw_qpolynomial_copy(q2));
	isl_pw_qpolynomial *q_reverse = isl_pw_qpolynomial_add_disjoint(isl_pw_qpolynomial_copy(q2), isl_pw_qpolynomial_copy(q0));
	isl_pw_qpolynomial *q_merged = isl_pw_qpolynomial_read_from_str(ctx, "{ [x] -> 3 : x = 0 or x = 2 }");
	isl_pw_qpolynomial *q_empty = isl_pw_qpolynomial_read_from_str(ctx, "{ [x] -> 3 : false }");
	isl_pw_qpolynomial *q_zero = isl_pw_qpolynomial_from_qpolynomial(
		isl_qpolynomial_zero_on_domain(isl_space_set_alloc(ctx, 0, 1)));
	printf("POLY|%d,%d,%ld,%ld\n",
		isl_pw_qpolynomial_plain_is_equal(q_split, q_reverse),
		isl_pw_qpolynomial_plain_is_equal(q_split, q_merged),
		(long)isl_pw_qpolynomial_n_piece(q_empty), (long)isl_pw_qpolynomial_n_piece(q_zero));

	isl_pw_qpolynomial_fold *f0 = isl_pw_qpolynomial_fold_from_pw_qpolynomial(isl_fold_max, isl_pw_qpolynomial_copy(q0));
	isl_pw_qpolynomial_fold *f2 = isl_pw_qpolynomial_fold_from_pw_qpolynomial(isl_fold_max, isl_pw_qpolynomial_copy(q2));
	isl_pw_qpolynomial_fold *f_split = isl_pw_qpolynomial_fold_add_disjoint(isl_pw_qpolynomial_fold_copy(f0), isl_pw_qpolynomial_fold_copy(f2));
	isl_pw_qpolynomial_fold *f_reverse = isl_pw_qpolynomial_fold_add_disjoint(isl_pw_qpolynomial_fold_copy(f2), isl_pw_qpolynomial_fold_copy(f0));
	isl_pw_qpolynomial_fold *f_merged = isl_pw_qpolynomial_fold_from_pw_qpolynomial(isl_fold_max, isl_pw_qpolynomial_copy(q_merged));
	isl_pw_qpolynomial_fold *f_empty_domain = isl_pw_qpolynomial_fold_alloc(isl_fold_max,
		isl_set_empty(isl_space_set_alloc(ctx, 0, 1)),
		isl_qpolynomial_fold_alloc(isl_fold_max,
			isl_qpolynomial_val_on_domain(isl_space_set_alloc(ctx, 0, 1), isl_val_int_from_si(ctx, 3))));
	isl_pw_qpolynomial_fold *f_empty_value = isl_pw_qpolynomial_fold_alloc(isl_fold_max,
		isl_set_universe(isl_space_set_alloc(ctx, 0, 1)),
		isl_qpolynomial_fold_empty(isl_fold_max, isl_space_set_alloc(ctx, 0, 1)));
	printf("FOLD|%d,%d,%ld,%ld\n",
		isl_pw_qpolynomial_fold_plain_is_equal(f_split, f_reverse),
		isl_pw_qpolynomial_fold_plain_is_equal(f_split, f_merged),
		(long)isl_pw_qpolynomial_fold_n_piece(f_empty_domain),
		(long)isl_pw_qpolynomial_fold_n_piece(f_empty_value));

	isl_pw_aff_free(a0);
	isl_pw_aff_free(a2);
	isl_pw_aff_free(a_split);
	isl_pw_aff_free(a_reverse);
	isl_pw_aff_free(a_merged);
	isl_pw_aff_free(a_empty);
	isl_pw_aff_free(a_zero);
	isl_pw_aff_free(a_named);
	isl_pw_multi_aff_free(m0);
	isl_pw_multi_aff_free(m2);
	isl_pw_multi_aff_free(m_split);
	isl_pw_multi_aff_free(m_reverse);
	isl_pw_multi_aff_free(m_merged);
	isl_pw_multi_aff_free(m_empty);
	isl_pw_multi_aff_free(m_zero);
	isl_set_free(m_domain);
	isl_set_free(expected_domain);
	isl_pw_qpolynomial_free(q0);
	isl_pw_qpolynomial_free(q2);
	isl_pw_qpolynomial_free(q_split);
	isl_pw_qpolynomial_free(q_reverse);
	isl_pw_qpolynomial_free(q_merged);
	isl_pw_qpolynomial_free(q_empty);
	isl_pw_qpolynomial_free(q_zero);
	isl_pw_qpolynomial_fold_free(f0);
	isl_pw_qpolynomial_fold_free(f2);
	isl_pw_qpolynomial_fold_free(f_split);
	isl_pw_qpolynomial_fold_free(f_reverse);
	isl_pw_qpolynomial_fold_free(f_merged);
	isl_pw_qpolynomial_fold_free(f_empty_domain);
	isl_pw_qpolynomial_fold_free(f_empty_value);
	isl_ctx_free(ctx);
	return 0;
}

static int run_piecewise_spaces(void) {
	isl_ctx *ctx = isl_ctx_alloc();
	isl_space *params = isl_space_params_alloc(ctx, 1);
	params = isl_space_set_dim_name(params, isl_dim_param, 0, "p");
	isl_space *range = isl_space_set_from_params(isl_space_copy(params));
	range = isl_space_add_dims(range, isl_dim_set, 1);
	isl_pw_aff *aff = isl_pw_aff_from_aff(isl_aff_var_on_domain(
		isl_local_space_from_space(isl_space_copy(params)), isl_dim_param, 0));
	isl_space *space = isl_pw_aff_get_space(aff);
	isl_space *domain = isl_pw_aff_get_domain_space(aff);
	isl_pw_aff *named = isl_pw_aff_set_tuple_id(isl_pw_aff_copy(aff),
		isl_dim_out, isl_id_alloc(ctx, "V", NULL));
	printf("AFFSPACE|%d,%d,%d,%ld\n",
		isl_space_is_equal(space, range), isl_space_is_equal(domain, params),
		isl_pw_aff_plain_is_equal(aff, named), (long)isl_pw_aff_n_piece(aff));
	isl_space_free(space);
	isl_space_free(domain);
	isl_pw_aff *moved_aff = isl_pw_aff_move_dims(isl_pw_aff_copy(aff),
		isl_dim_in, 0, isl_dim_param, 0, 1);
	space = isl_pw_aff_get_space(moved_aff);
	printf("AFFMOVE|%d,%ld,%ld,%d\n", isl_space_is_map(space),
		(long)isl_space_dim(space, isl_dim_param),
		(long)isl_space_dim(space, isl_dim_in),
		!isl_space_has_tuple_id(space, isl_dim_out));
	isl_space_free(space);
	isl_pw_aff_free(moved_aff);
	isl_pw_aff_free(aff);
	isl_pw_aff_free(named);

	isl_multi_aff *multi = isl_multi_aff_read_from_str(ctx, "[p] -> { R[(p), (p+1)] }");
	isl_space *multi_space = isl_multi_aff_get_space(multi);
	isl_pw_multi_aff *piecewise = isl_pw_multi_aff_from_multi_aff(isl_multi_aff_copy(multi));
	isl_space *piece_space = isl_pw_multi_aff_get_space(piecewise);
	isl_multi_pw_aff *elements = isl_multi_pw_aff_from_multi_aff(multi);
	isl_space *element_space = isl_multi_pw_aff_get_space(elements);
	isl_pw_multi_aff *zero = isl_pw_multi_aff_drop_dims(isl_pw_multi_aff_copy(piecewise), isl_dim_out, 0, 2);
	isl_set *zero_domain = (isl_set *)isl_pw_multi_aff_domain(isl_pw_multi_aff_copy(zero));
	isl_multi_pw_aff *zero_elements = isl_multi_pw_aff_drop_dims(isl_multi_pw_aff_copy(elements), isl_dim_out, 0, 2);
	isl_set *element_domain = (isl_set *)isl_multi_pw_aff_domain(isl_multi_pw_aff_copy(zero_elements));
	isl_set *universe = isl_set_universe(isl_space_copy(params));
	printf("MULTISPACE|%d,%d,%d,%ld,%ld,%ld,%d,%d\n",
		isl_space_is_set(multi_space), isl_space_is_equal(multi_space, piece_space),
		isl_space_is_equal(multi_space, element_space), (long)isl_pw_multi_aff_n_piece(piecewise),
		(long)isl_pw_multi_aff_n_piece(zero), (long)isl_multi_pw_aff_size(zero_elements),
		isl_set_is_equal(zero_domain, universe), isl_set_is_equal(element_domain, universe));
	isl_space_free(multi_space);
	isl_space_free(piece_space);
	isl_space_free(element_space);
	isl_pw_multi_aff_free(piecewise);
	isl_pw_multi_aff_free(zero);
	isl_multi_pw_aff_free(elements);
	isl_multi_pw_aff_free(zero_elements);
	isl_set_free(zero_domain);
	isl_set_free(element_domain);
	isl_set_free(universe);

	isl_pw_qpolynomial *q = isl_pw_qpolynomial_zero(isl_space_copy(range));
	isl_pw_qpolynomial *q_named = isl_pw_qpolynomial_zero(
		isl_space_set_tuple_name(isl_space_copy(range), isl_dim_set, "V"));
	space = isl_pw_qpolynomial_get_space(q);
	domain = isl_pw_qpolynomial_get_domain_space(q);
	isl_pw_qpolynomial_fold *f = isl_pw_qpolynomial_fold_zero(isl_space_copy(range), isl_fold_max);
	isl_pw_qpolynomial_fold *f_named = isl_pw_qpolynomial_fold_zero(
		isl_space_set_tuple_name(isl_space_copy(range), isl_dim_set, "V"), isl_fold_max);
	isl_space *fold_space = isl_pw_qpolynomial_fold_get_space(f);
	isl_space *fold_domain = isl_pw_qpolynomial_fold_get_domain_space(f);
	printf("POLYSPACE|%d,%d,%d,%d,%d,%d\n",
		isl_space_is_equal(space, range), isl_space_is_equal(domain, params),
		isl_pw_qpolynomial_plain_is_equal(q, q_named),
		isl_space_is_equal(fold_space, range), isl_space_is_equal(fold_domain, params),
		isl_pw_qpolynomial_fold_plain_is_equal(f, f_named));
	isl_space_free(space);
	isl_space_free(domain);
	isl_space_free(fold_space);
	isl_space_free(fold_domain);
	isl_pw_qpolynomial_free(q);
	isl_pw_qpolynomial_free(q_named);
	isl_pw_qpolynomial_fold_free(f);
	isl_pw_qpolynomial_fold_free(f_named);
	isl_space_free(range);
	isl_space_free(params);
	isl_ctx_free(ctx);
	return 0;
}

/* These template-generated functions are exported by libisl but are not
 * declared in the installed headers. */
extern isl_pw_multi_aff *isl_pw_multi_aff_insert_dims(isl_pw_multi_aff *,
	enum isl_dim_type, unsigned, unsigned);
extern isl_multi_union_pw_aff *isl_multi_union_pw_aff_align_params(
	isl_multi_union_pw_aff *, isl_space *);

static int pw_multi_matches(isl_ctx *ctx, isl_pw_multi_aff *value,
	const char *text, int unnamed_parameter) {
	isl_pw_multi_aff *expected = isl_pw_multi_aff_read_from_str(ctx, text);
	int unnamed = 1;
	if (unnamed_parameter >= 0) {
		isl_space *space = isl_pw_multi_aff_get_space(value);
		unnamed = isl_space_has_dim_id(space, isl_dim_param, unnamed_parameter) == isl_bool_false;
		isl_space_free(space);
		value = isl_pw_multi_aff_set_dim_id(value, isl_dim_param, unnamed_parameter,
			isl_id_alloc(ctx, "d", NULL));
	}
	int equal = isl_pw_multi_aff_plain_is_equal(value, expected);
	isl_pw_multi_aff_free(expected);
	isl_pw_multi_aff_free(value);
	return equal == isl_bool_true && unnamed;
}

static int run_pw_multi_surgery(isl_ctx *ctx) {
	isl_pw_multi_aff *value = isl_pw_multi_aff_read_from_str(ctx,
		"[p, q] -> { [i] -> [(1 + 2*p + 3*q + 5*i)] }");
	isl_pw_multi_aff *moved = isl_pw_multi_aff_move_dims(
		isl_pw_multi_aff_copy(value), isl_dim_in, 0, isl_dim_param, 1, 1);
	isl_space *model = isl_space_set_dim_name(
		isl_space_set_dim_name(isl_space_params_alloc(ctx, 2), isl_dim_param, 0, "q"),
		isl_dim_param, 1, "p");

	printf("PWSURGERY|%d,%d,%d,%d,%d\n",
		pw_multi_matches(ctx, isl_pw_multi_aff_insert_dims(isl_pw_multi_aff_copy(value),
			isl_dim_param, 1, 1), "[p, d, q] -> { [i] -> [(1 + 2*p + 3*q + 5*i)] }", 1),
		pw_multi_matches(ctx, isl_pw_multi_aff_insert_dims(isl_pw_multi_aff_copy(value),
			isl_dim_in, 0, 1), "[p, q] -> { [j, i] -> [(1 + 2*p + 3*q + 5*i)] }", -1),
		pw_multi_matches(ctx, isl_pw_multi_aff_copy(moved),
			"[p] -> { [q, i] -> [(1 + 2*p + 3*q + 5*i)] }", -1),
		pw_multi_matches(ctx, isl_pw_multi_aff_move_dims(moved, isl_dim_param, 1,
			isl_dim_in, 0, 1), "[p, q] -> { [i] -> [(1 + 2*p + 3*q + 5*i)] }", -1),
		pw_multi_matches(ctx, isl_pw_multi_aff_align_params(isl_pw_multi_aff_copy(value), model),
			"[q, p] -> { [i] -> [(1 + 2*p + 3*q + 5*i)] }", -1));
	isl_pw_multi_aff_free(value);
	return 0;
}

static int run_multi_union_template(isl_ctx *ctx) {
	isl_multi_union_pw_aff *left = isl_multi_union_pw_aff_read_from_str(ctx,
		"[p, q] -> [{ A[i] -> [(i + 2*p)]; B[i] -> [(i + 2*p)] }]");
	isl_multi_union_pw_aff *right = isl_multi_union_pw_aff_read_from_str(ctx,
		"[p, q] -> [{ B[i] -> [(i + 2*p)]; A[i] -> [(i + 2*p)] }]");
	isl_multi_union_pw_aff *reordered = isl_multi_union_pw_aff_read_from_str(ctx,
		"[q, p] -> [{ B[i] -> [(i + 2*p)]; A[i] -> [(i + 2*p)] }]");
	isl_space *model = isl_multi_union_pw_aff_get_space(reordered);
	isl_multi_union_pw_aff *aligned = isl_multi_union_pw_aff_align_params(
		isl_multi_union_pw_aff_copy(left), model);

	isl_multi_union_pw_aff *zero = isl_multi_union_pw_aff_drop_dims(
		isl_multi_union_pw_aff_copy(left), isl_dim_out, 0, 1);
	isl_multi_union_pw_aff *zero_reordered = isl_multi_union_pw_aff_drop_dims(
		isl_multi_union_pw_aff_copy(reordered), isl_dim_out, 0, 1);
	isl_multi_union_pw_aff *zero_aligned = isl_multi_union_pw_aff_align_params(
		isl_multi_union_pw_aff_copy(zero), isl_multi_union_pw_aff_get_space(zero_reordered));
	isl_union_set *empty = isl_union_set_empty(isl_multi_union_pw_aff_get_space(zero));
	isl_multi_union_pw_aff *zero_empty = isl_multi_union_pw_aff_intersect_domain(
		isl_multi_union_pw_aff_copy(zero), empty);

	printf("MULTIUNION|%d,%d,%d,%d\n", isl_multi_union_pw_aff_plain_is_equal(left, right),
		isl_multi_union_pw_aff_plain_is_equal(aligned, reordered),
		isl_multi_union_pw_aff_plain_is_equal(zero_aligned, zero_reordered),
		isl_multi_union_pw_aff_plain_is_equal(zero, zero_empty));
	isl_multi_union_pw_aff_free(zero);
	isl_multi_union_pw_aff_free(zero_reordered);
	isl_multi_union_pw_aff_free(zero_aligned);
	isl_multi_union_pw_aff_free(zero_empty);
	isl_multi_union_pw_aff_free(left);
	isl_multi_union_pw_aff_free(right);
	isl_multi_union_pw_aff_free(reordered);
	isl_multi_union_pw_aff_free(aligned);
	return 0;
}

static int run_union_polynomial_drop(isl_ctx *ctx) {
	isl_space *params = isl_space_set_dim_name(
		isl_space_set_dim_name(isl_space_params_alloc(ctx, 2), isl_dim_param, 0, "q"),
		isl_dim_param, 1, "p");
	isl_union_pw_qpolynomial *value = isl_union_pw_qpolynomial_zero(isl_space_copy(params));
	isl_union_pw_qpolynomial_fold *fold = isl_union_pw_qpolynomial_fold_zero(params, isl_fold_max);
	isl_space *expected = isl_space_set_dim_name(isl_space_params_alloc(ctx, 1),
		isl_dim_param, 0, "q");
	value = isl_union_pw_qpolynomial_drop_dims(value, isl_dim_param, 1, 1);
	fold = isl_union_pw_qpolynomial_fold_drop_dims(fold, isl_dim_param, 1, 1);
	isl_space *value_space = isl_union_pw_qpolynomial_get_space(value);
	isl_space *fold_space = isl_union_pw_qpolynomial_fold_get_space(fold);
	printf("UNIONPOLYDROP|%d,%d\n", isl_space_is_equal(value_space, expected),
		isl_space_is_equal(fold_space, expected));
	isl_union_pw_qpolynomial_free(value);
	isl_union_pw_qpolynomial_fold_free(fold);
	isl_space_free(value_space);
	isl_space_free(fold_space);
	isl_space_free(expected);
	return 0;
}

static int run_union_semantics(int argc, char **argv) {
	isl_ctx *ctx;
	int result;
	if (argc != 3)
		return 2;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "isl_ctx_alloc");
	if (!strcmp(argv[2], "equal"))
		result = run_union_equality(ctx);
	else if (!strcmp(argv[2], "policy"))
		result = run_union_policy(ctx);
	else if (!strcmp(argv[2], "drop"))
		result = run_union_drop_params(ctx);
	else if (!strcmp(argv[2], "nan"))
		result = run_union_nan(ctx);
	else if (!strcmp(argv[2], "pw_surgery"))
		result = run_pw_multi_surgery(ctx);
	else if (!strcmp(argv[2], "multi_template"))
		result = run_multi_union_template(ctx);
	else if (!strcmp(argv[2], "poly_drop"))
		result = run_union_polynomial_drop(ctx);
	else
		result = 2;
	isl_ctx_free(ctx);
	return result;
}

static int run_unions(int argc, char **argv) {
	isl_ctx *ctx;
	isl_union_set *uset;
	isl_union_map *umap;
	isl_union_pw_aff *upa;
	isl_union_pw_multi_aff *upma;
	isl_union_pw_multi_aff *merged_upma;
	isl_union_pw_multi_aff *grouped_upma;
	isl_union_pw_qpolynomial *upwqp;
	isl_union_pw_qpolynomial_fold *upwf;
	unsigned count, i;
	if (argc != 3)
		return 2;
	count = (unsigned)parse_long(argv[2]);
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "isl_ctx_alloc");
	uset = isl_union_set_empty(isl_space_params_alloc(ctx, 0));
	umap = isl_union_map_empty(isl_space_params_alloc(ctx, 0));
	upa = isl_union_pw_aff_empty(isl_space_params_alloc(ctx, 0));
	upma = isl_union_pw_multi_aff_empty(isl_space_params_alloc(ctx, 0));
	upwqp = isl_union_pw_qpolynomial_zero_space(
		isl_space_params_alloc(ctx, 0));
	upwf = isl_union_pw_qpolynomial_fold_zero_space(
		isl_space_params_alloc(ctx, 0), isl_fold_max);
	merged_upma = isl_union_pw_multi_aff_empty(
		isl_space_params_alloc(ctx, 0));
	grouped_upma = isl_union_pw_multi_aff_empty(
		isl_space_params_alloc(ctx, 0));
	merged_upma = isl_union_pw_multi_aff_add_pw_multi_aff(merged_upma,
		point_pw_multi_aff(ctx, "R", 0));
	merged_upma = isl_union_pw_multi_aff_add_pw_multi_aff(merged_upma,
		point_pw_multi_aff(ctx, "R", 1));
	grouped_upma = isl_union_pw_multi_aff_add_pw_multi_aff(grouped_upma,
		point_pw_multi_aff(ctx, "R", 0));
	grouped_upma = isl_union_pw_multi_aff_add_pw_multi_aff(grouped_upma,
		point_pw_multi_aff(ctx, "U", 1));
	require_ptr(uset, "isl_union_set_empty");
	require_ptr(umap, "isl_union_map_empty");
	require_ptr(upa, "isl_union_pw_aff_empty");
	require_ptr(upma, "isl_union_pw_multi_aff_empty");
	require_ptr(upwqp, "isl_union_pw_qpolynomial_zero_space");
	require_ptr(upwf, "isl_union_pw_qpolynomial_fold_zero_space");
	require_ptr(merged_upma, "same-key union pw-multi-aff merge");
	require_ptr(grouped_upma, "grouped union pw-multi-aff insertion");
	for (i = 0; i < count; ++i) {
		isl_set *set = isl_set_universe(union_set_space(ctx, i));
		isl_map *map = isl_map_universe(union_map_space(ctx, i));
		isl_aff *aff = isl_aff_zero_on_domain(
			isl_local_space_from_space(union_set_space(ctx, i)));
		isl_pw_aff *pa = isl_pw_aff_from_aff(aff);
		isl_pw_multi_aff *pma =
			isl_pw_multi_aff_zero(union_map_space(ctx, i));
		isl_qpolynomial *qp = isl_qpolynomial_one_on_domain(
			union_set_space(ctx, i));
		isl_pw_qpolynomial *pwqp =
			isl_pw_qpolynomial_from_qpolynomial(qp);
		isl_qpolynomial *fold_qp = isl_qpolynomial_one_on_domain(
			union_set_space(ctx, i));
		isl_pw_qpolynomial *fold_pwqp =
			isl_pw_qpolynomial_from_qpolynomial(fold_qp);
		isl_pw_qpolynomial_fold *pwf =
			isl_pw_qpolynomial_fold_from_pw_qpolynomial(
				isl_fold_max, fold_pwqp);
		require_ptr(set, "isl_set_universe");
		require_ptr(map, "isl_map_universe");
		require_ptr(pa, "isl_pw_aff_from_aff");
		require_ptr(pma, "isl_pw_multi_aff_zero");
		require_ptr(pwqp, "isl_pw_qpolynomial_from_qpolynomial");
		require_ptr(pwf, "isl_pw_qpolynomial_fold_from_pw_qpolynomial");
		if (i == 0) {
			uset = isl_union_set_add_set(uset, isl_set_copy(set));
			umap = isl_union_map_add_map(umap, isl_map_copy(map));
		}
		uset = isl_union_set_add_set(uset, set);
		umap = isl_union_map_add_map(umap, map);
		upa = isl_union_pw_aff_add_pw_aff(upa, pa);
		upma = isl_union_pw_multi_aff_add_pw_multi_aff(upma, pma);
		upwqp = isl_union_pw_qpolynomial_add_pw_qpolynomial(
			upwqp, pwqp);
		upwf = isl_union_pw_qpolynomial_fold_fold_pw_qpolynomial_fold(
			upwf, pwf);
		require_ptr(uset, "isl_union_set_add_set");
		require_ptr(umap, "isl_union_map_add_map");
		require_ptr(upa, "isl_union_pw_aff_add_pw_aff");
		require_ptr(upma, "isl_union_pw_multi_aff_add_pw_multi_aff");
		require_ptr(upwqp,
			"isl_union_pw_qpolynomial_add_pw_qpolynomial");
		require_ptr(upwf,
			"isl_union_pw_qpolynomial_fold_fold_pw_qpolynomial_fold");
	}
	uset = isl_union_set_add_set(uset,
		isl_set_empty(union_set_space(ctx, count)));
	umap = isl_union_map_add_map(umap,
		isl_map_empty(union_map_space(ctx, count)));
	upa = isl_union_pw_aff_add_pw_aff(upa,
		isl_pw_aff_empty(union_set_space(ctx, count)));
	upma = isl_union_pw_multi_aff_add_pw_multi_aff(upma,
		isl_pw_multi_aff_empty(union_map_space(ctx, count)));
	upwqp = isl_union_pw_qpolynomial_add_pw_qpolynomial(upwqp,
		isl_pw_qpolynomial_zero(union_set_space(ctx, count)));
	require_ptr(uset, "adding empty union set member");
	require_ptr(umap, "adding empty union map member");
	require_ptr(upa, "adding empty union pw-aff member");
	require_ptr(upma, "adding empty union pw-multi-aff member");
	require_ptr(upwqp, "adding zero union polynomial member");
	printf("UNIONS|%ld,%ld,%ld,%ld,%ld,%ld,%ld,%ld\n",
		(long)isl_union_set_n_set(uset),
		(long)isl_union_map_n_map(umap),
		(long)isl_union_pw_aff_n_pw_aff(upa),
		(long)isl_union_pw_multi_aff_n_pw_multi_aff(upma),
		(long)isl_union_pw_qpolynomial_n_pw_qpolynomial(upwqp),
		(long)isl_union_pw_qpolynomial_fold_n_pw_qpolynomial_fold(upwf),
		(long)isl_union_pw_multi_aff_n_pw_multi_aff(merged_upma),
		(long)isl_union_pw_multi_aff_n_pw_multi_aff(grouped_upma));
	isl_union_set_free(uset);
	isl_union_map_free(umap);
	isl_union_pw_aff_free(upa);
	isl_union_pw_multi_aff_free(upma);
	isl_union_pw_multi_aff_free(merged_upma);
	isl_union_pw_multi_aff_free(grouped_upma);
	isl_union_pw_qpolynomial_free(upwqp);
	isl_union_pw_qpolynomial_fold_free(upwf);
	isl_ctx_free(ctx);
	return 0;
}

static isl_qpolynomial_fold *fold_elements(enum isl_fold kind,
	isl_space *space, isl_qpolynomial **elements, size_t n) {
	isl_qpolynomial_fold *fold = isl_qpolynomial_fold_empty(kind,
		isl_space_copy(space));
	for (size_t i = 0; i < n; ++i)
		fold = isl_qpolynomial_fold_fold(fold,
			isl_qpolynomial_fold_alloc(kind,
				isl_qpolynomial_copy(elements[i])));
	require_ptr(fold, "qpolynomial fold");
	return fold;
}

static int run_qpolynomial_folds(void) {
	isl_ctx *ctx = isl_ctx_alloc();
	isl_space *space = isl_space_set_alloc(ctx, 0, 1);
	isl_qpolynomial *one = isl_qpolynomial_one_on_domain(isl_space_copy(space));
	isl_qpolynomial *variable = isl_qpolynomial_var_on_domain(
		isl_space_copy(space), isl_dim_set, 0);
	isl_qpolynomial *div_two = isl_qpolynomial_from_aff(
		isl_aff_read_from_str(ctx, "{ [x] -> [(floor(x/2))] }"));
	isl_qpolynomial *div_three = isl_qpolynomial_from_aff(
		isl_aff_read_from_str(ctx, "{ [x] -> [(floor(x/3))] }"));
	isl_qpolynomial *fraction = isl_qpolynomial_val_on_domain(
		isl_space_copy(space), isl_val_read_from_str(ctx, "-1/3"));
	isl_qpolynomial *positive = isl_qpolynomial_infty_on_domain(isl_space_copy(space));
	isl_qpolynomial *negative = isl_qpolynomial_neginfty_on_domain(isl_space_copy(space));
	isl_qpolynomial *nan = isl_qpolynomial_nan_on_domain(isl_space_copy(space));
	require_ptr(variable, "polynomial variable");
	require_ptr(div_two, "floor(x/2)");
	require_ptr(div_three, "floor(x/3)");
	isl_qpolynomial *coefficient = isl_qpolynomial_coeff(variable, isl_dim_in, 0, 1);
	isl_poly_rec *rec = isl_poly_as_rec(variable->poly);
	require_ptr(coefficient, "polynomial coefficient");
	require_ptr(rec, "recursive polynomial");
	if (coefficient->poly != rec->p[1]) {
		fprintf(stderr, "C coefficient did not share the original node\n");
		return 3;
	}
	printf("COEFFICIENT|%d\n", isl_qpolynomial_plain_is_equal(coefficient, one));
	printf("SPECIAL|%d,%d,%d,%d,%d,%d\n",
		isl_poly_is_cst(nan->poly), isl_qpolynomial_is_nan(nan),
		isl_poly_is_cst(positive->poly), isl_qpolynomial_is_infty(positive),
		isl_poly_is_cst(negative->poly), isl_qpolynomial_is_neginfty(negative));

	isl_qpolynomial *elements[] = {
		one, variable, div_two, div_three, one, fraction, positive, negative
	};
	isl_qpolynomial *reordered[] = {
		negative, div_three, fraction, one, positive, variable, div_two, one
	};
	isl_qpolynomial *different[] = {
		negative, div_three, fraction, variable, positive, variable, div_two, one
	};
	isl_qpolynomial_fold *left = fold_elements(isl_fold_max, space, elements, 8);
	isl_qpolynomial_fold *right = fold_elements(isl_fold_max, space, reordered, 8);
	isl_qpolynomial_fold *changed = fold_elements(isl_fold_max, space, different, 8);
	isl_qpolynomial_fold *list = fold_elements(isl_fold_list, space, reordered, 8);
	isl_qpolynomial_fold *empty1 = isl_qpolynomial_fold_empty(isl_fold_min,
		isl_space_copy(space));
	isl_qpolynomial_fold *empty2 = isl_qpolynomial_fold_empty(isl_fold_max,
		isl_space_set_alloc(ctx, 0, 2));
	printf("FOLD|%d,%d,%d,%d,%d,%d\n",
		isl_qpolynomial_fold_plain_is_equal(left, right),
		isl_qpolynomial_fold_plain_is_equal(left, changed),
		isl_qpolynomial_fold_plain_is_equal(left, list),
		isl_qpolynomial_fold_get_type(list) == isl_fold_list,
		isl_qpolynomial_fold_plain_is_equal(empty1, empty2),
		isl_qpolynomial_fold_plain_is_equal(left, empty1));

	isl_qpolynomial_fold *nan_fold = isl_qpolynomial_fold_alloc(
		isl_fold_max, isl_qpolynomial_copy(nan));
	isl_set *domain = isl_set_universe(isl_space_copy(space));
	isl_qpolynomial_fold *collapsed = isl_qpolynomial_fold_fold_on_domain(
		domain, isl_qpolynomial_fold_copy(left), isl_qpolynomial_fold_copy(nan_fold));
	collapsed = isl_qpolynomial_fold_fold_on_domain(domain, collapsed,
		isl_qpolynomial_fold_copy(right));
	printf("NANFOLD|%ld,%d,%d,%ld\n",
		(long)isl_qpolynomial_list_size(collapsed->list),
		isl_qpolynomial_fold_is_nan(collapsed),
		isl_qpolynomial_fold_plain_is_equal(collapsed, collapsed),
		(long)isl_qpolynomial_list_size(left->list));

	isl_qpolynomial_fold_free(collapsed);
	isl_qpolynomial_fold_free(nan_fold);
	isl_set_free(domain);
	isl_qpolynomial_fold_free(left);
	isl_qpolynomial_fold_free(right);
	isl_qpolynomial_fold_free(changed);
	isl_qpolynomial_fold_free(list);
	isl_qpolynomial_fold_free(empty1);
	isl_qpolynomial_fold_free(empty2);
	isl_qpolynomial_free(coefficient);
	isl_qpolynomial_free(one);
	isl_qpolynomial_free(variable);
	isl_qpolynomial_free(div_two);
	isl_qpolynomial_free(div_three);
	isl_qpolynomial_free(fraction);
	isl_qpolynomial_free(positive);
	isl_qpolynomial_free(negative);
	isl_qpolynomial_free(nan);
	isl_space_free(space);
	isl_ctx_free(ctx);
	return 0;
}

static int run_equality(int argc, char **argv) {
	isl_ctx *ctx;
	isl_aff *finite, *finite_copy, *nan, *nan_copy;
	isl_aff *separate_left, *separate_right, *different_left, *different_right;
	isl_pw_aff *piecewise_nan, *piecewise_nan_copy;
	isl_qpolynomial *polynomial_nan, *polynomial_nan_copy;
	int finite_clone, nan_clone, separate_equal, late_mismatch;
	int piecewise_nan_clone, polynomial_nan_clone;
	(void)argv;
	if (argc != 2)
		return 2;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "isl_ctx_alloc");

	finite = isl_aff_zero_on_domain(
		isl_local_space_from_space(isl_space_set_alloc(ctx, 0, 1)));
	finite_copy = isl_aff_copy(finite);
	nan = isl_aff_nan_on_domain(
		isl_local_space_from_space(isl_space_set_alloc(ctx, 0, 1)));
	nan_copy = isl_aff_copy(nan);
	separate_left = isl_aff_zero_on_domain(
		isl_local_space_from_space(isl_space_set_alloc(ctx, 0, 1)));
	separate_right = isl_aff_zero_on_domain(
		isl_local_space_from_space(isl_space_set_alloc(ctx, 0, 1)));
	different_left = isl_aff_set_coefficient_si(
		isl_aff_zero_on_domain(
			isl_local_space_from_space(isl_space_set_alloc(ctx, 0, 1))),
		isl_dim_in, 0, 1);
	different_right = isl_aff_set_coefficient_si(
		isl_aff_zero_on_domain(
			isl_local_space_from_space(isl_space_set_alloc(ctx, 0, 1))),
		isl_dim_in, 0, 2);
	piecewise_nan = isl_pw_aff_from_aff(isl_aff_nan_on_domain(
		isl_local_space_from_space(isl_space_set_alloc(ctx, 0, 1))));
	piecewise_nan_copy = isl_pw_aff_copy(piecewise_nan);
	polynomial_nan = isl_qpolynomial_nan_on_domain(
		isl_space_set_alloc(ctx, 0, 1));
	polynomial_nan_copy = isl_qpolynomial_copy(polynomial_nan);
	require_ptr(finite, "finite aff");
	require_ptr(finite_copy, "finite aff copy");
	require_ptr(nan, "NaN aff");
	require_ptr(nan_copy, "NaN aff copy");
	require_ptr(separate_left, "separate left aff");
	require_ptr(separate_right, "separate right aff");
	require_ptr(different_left, "different left aff");
	require_ptr(different_right, "different right aff");
	require_ptr(piecewise_nan, "piecewise NaN");
	require_ptr(piecewise_nan_copy, "piecewise NaN copy");
	require_ptr(polynomial_nan, "polynomial NaN");
	require_ptr(polynomial_nan_copy, "polynomial NaN copy");

	finite_clone = isl_aff_plain_is_equal(finite, finite_copy);
	nan_clone = isl_aff_plain_is_equal(nan, nan_copy);
	separate_equal = isl_aff_plain_is_equal(separate_left, separate_right);
	late_mismatch = isl_aff_plain_is_equal(different_left, different_right);
	piecewise_nan_clone =
		isl_pw_aff_plain_is_equal(piecewise_nan, piecewise_nan_copy);
	polynomial_nan_clone = isl_qpolynomial_plain_is_equal(
		polynomial_nan, polynomial_nan_copy);
	printf("EQUALITY|%d,%d,%d,%d,%d,%d\n", finite_clone, nan_clone,
		separate_equal, late_mismatch, piecewise_nan_clone,
		polynomial_nan_clone);

	isl_aff_free(finite);
	isl_aff_free(finite_copy);
	isl_aff_free(nan);
	isl_aff_free(nan_copy);
	isl_aff_free(separate_left);
	isl_aff_free(separate_right);
	isl_aff_free(different_left);
	isl_aff_free(different_right);
	isl_pw_aff_free(piecewise_nan);
	isl_pw_aff_free(piecewise_nan_copy);
	isl_qpolynomial_free(polynomial_nan);
	isl_qpolynomial_free(polynomial_nan_copy);
	isl_ctx_free(ctx);
	return 0;
}


static void print_val_token(__isl_keep isl_val *v) {
	if (!v) {
		fputs("null", stdout);
		return;
	}
	if (isl_val_is_nan(v)) {
		fputs("nan", stdout);
		return;
	}
	if (isl_val_is_infty(v)) {
		fputs("+inf", stdout);
		return;
	}
	if (isl_val_is_neginfty(v)) {
		fputs("-inf", stdout);
		return;
	}
	if (isl_val_is_rat(v)) {
		char *text = isl_val_to_str(v);
		require_ptr(text, "isl_val_to_str");
		fputs(text, stdout);
		free(text);
		return;
	}
	fputs("non-rational", stdout);
}

static int is_named_val(const char *name) {
	return !strcmp(name, "nan") || !strcmp(name, "pos_inf")
		|| !strcmp(name, "neg_inf") || !strcmp(name, "zero")
		|| !strcmp(name, "one") || !strcmp(name, "neg_one")
		|| !strcmp(name, "two") || !strcmp(name, "neg_two")
		|| !strcmp(name, "half") || !strcmp(name, "neg_half")
		|| !strcmp(name, "third") || !strcmp(name, "neg_third");
}

static isl_val *named_val(isl_ctx *ctx, const char *name) {
	isl_val *value;
	long numerator = 0, denominator = 1;

	if (!strcmp(name, "nan"))
		return isl_val_nan(ctx);
	if (!strcmp(name, "pos_inf"))
		return isl_val_infty(ctx);
	if (!strcmp(name, "neg_inf"))
		return isl_val_neginfty(ctx);
	if (!strcmp(name, "zero"))
		numerator = 0;
	else if (!strcmp(name, "one"))
		numerator = 1;
	else if (!strcmp(name, "neg_one"))
		numerator = -1;
	else if (!strcmp(name, "two"))
		numerator = 2;
	else if (!strcmp(name, "neg_two"))
		numerator = -2;
	else if (!strcmp(name, "half")) {
		numerator = 1;
		denominator = 2;
	} else if (!strcmp(name, "neg_half")) {
		numerator = -1;
		denominator = 2;
	} else if (!strcmp(name, "third")) {
		numerator = 1;
		denominator = 3;
	} else if (!strcmp(name, "neg_third")) {
		numerator = -1;
		denominator = 3;
	} else {
		return NULL;
	}
	value = isl_val_int_from_si(ctx, numerator);
	if (denominator != 1)
		value = isl_val_div(value,
			isl_val_int_from_si(ctx, denominator));
	return value;
}

static void print_named_val_binary(isl_ctx *ctx,
	const char *left, const char *right,
	isl_val *(*operation)(isl_val *, isl_val *)) {
	isl_val *result = operation(named_val(ctx, left),
		named_val(ctx, right));
	require_ptr(result, "named val binary operation");
	print_val_token(result);
	isl_val_free(result);
}


static int run_named_val(isl_ctx *ctx, int argc, char **argv) {
	isl_val *a, *b = NULL, *r;
	const char *op = argv[2];

	a = named_val(ctx, argv[3]);
	require_ptr(a, "named val");
	if (!strcmp(op, "query")) {
		int sign = isl_val_is_nan(a) ? 9 : isl_val_sgn(a);
		printf("VALQ|");
		print_val_token(a);
		printf("|%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d|%d",
			isl_val_is_zero(a), isl_val_is_one(a),
			isl_val_is_negone(a), isl_val_is_nonneg(a),
			isl_val_is_nonpos(a), isl_val_is_pos(a),
			isl_val_is_neg(a), isl_val_is_int(a),
			isl_val_is_rat(a), isl_val_is_nan(a),
			isl_val_is_infty(a), isl_val_is_neginfty(a), sign);
		if (isl_val_is_rat(a)) {
			isl_val *denominator = isl_val_get_den_val(a);
			double approximate = isl_val_get_d(a);
			unsigned long long bits = 0;
			memcpy(&bits, &approximate, sizeof(approximate));
			printf("|%ld|%ld|", isl_val_get_num_si(a),
				isl_val_get_den_si(a));
			print_val_token(denominator);
			printf("|%016llx", bits);
			isl_val_free(denominator);
		} else {
			fputs("|-|-|-|-", stdout);
		}
		printf("|%d\n", isl_val_get_ctx(a) == ctx);
		isl_val_free(a);
		return 0;
	}
	if (argc == 4) {
		if (!strcmp(op, "floor"))
			r = isl_val_floor(a);
		else if (!strcmp(op, "ceil"))
			r = isl_val_ceil(a);
		else if (!strcmp(op, "trunc"))
			r = isl_val_trunc(a);
		else if (!strcmp(op, "abs"))
			r = isl_val_abs(a);
		else if (!strcmp(op, "inv"))
			r = isl_val_inv(a);
		else if (!strcmp(op, "pow2"))
			r = isl_val_pow2(a);
		else if (!strcmp(op, "neg"))
			r = isl_val_neg(a);
		else {
			isl_val_free(a);
			return 2;
		}
		fputs("VAL|", stdout);
		print_val_token(r);
		putchar('\n');
		isl_val_free(r);
		return 0;
	}
	b = named_val(ctx, argv[4]);
	require_ptr(b, "second named val");
	if (!strcmp(op, "all")) {
		isl_val_free(a);
		isl_val_free(b);
		fputs("VALALL|", stdout);
		print_named_val_binary(ctx, argv[3], argv[4], &isl_val_add);
		putchar('|');
		print_named_val_binary(ctx, argv[3], argv[4], &isl_val_sub);
		putchar('|');
		print_named_val_binary(ctx, argv[3], argv[4], &isl_val_mul);
		putchar('|');
		print_named_val_binary(ctx, argv[3], argv[4], &isl_val_div);
		putchar('|');
		print_named_val_binary(ctx, argv[3], argv[4], &isl_val_min);
		putchar('|');
		print_named_val_binary(ctx, argv[3], argv[4], &isl_val_max);
		a = named_val(ctx, argv[3]);
		b = named_val(ctx, argv[4]);
		printf("|%d,%d,%d,%d,%d,%d,%d\n",
			isl_val_lt(a, b), isl_val_le(a, b),
			isl_val_gt(a, b), isl_val_ge(a, b),
			isl_val_eq(a, b), isl_val_ne(a, b),
			isl_val_abs_eq(a, b));
		isl_val_free(a);
		isl_val_free(b);
		return 0;
	}
	if (!strcmp(op, "cmp")) {
		printf("VALCMP|%d,%d,%d,%d,%d,%d,%d\n",
			isl_val_lt(a, b), isl_val_le(a, b),
			isl_val_gt(a, b), isl_val_ge(a, b),
			isl_val_eq(a, b), isl_val_ne(a, b),
			isl_val_abs_eq(a, b));
		isl_val_free(a);
		isl_val_free(b);
		return 0;
	}
	if (!strcmp(op, "divisible")) {
		printf("VALBOOL|%d\n", isl_val_is_divisible_by(a, b));
		isl_val_free(a);
		isl_val_free(b);
		return 0;
	}
	if (!strcmp(op, "add"))
		r = isl_val_add(a, b);
	else if (!strcmp(op, "sub"))
		r = isl_val_sub(a, b);
	else if (!strcmp(op, "mul"))
		r = isl_val_mul(a, b);
	else if (!strcmp(op, "div"))
		r = isl_val_div(a, b);
	else if (!strcmp(op, "min"))
		r = isl_val_min(a, b);
	else if (!strcmp(op, "max"))
		r = isl_val_max(a, b);
	else if (!strcmp(op, "mod"))
		r = isl_val_mod(a, b);
	else if (!strcmp(op, "gcd"))
		r = isl_val_gcd(a, b);
	else {
		isl_val_free(a);
		isl_val_free(b);
		return 2;
	}
	fputs("VAL|", stdout);
	print_val_token(r);
	putchar('\n');
	isl_val_free(r);
	return 0;
}


static int run_val(int argc, char **argv) {
	isl_ctx *ctx;
	isl_val *a, *b = NULL, *r;
	const char *op;
	if (argc < 3)
		return 2;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "ctx");
	op = argv[2];
	if ((argc == 4 && is_named_val(argv[3]))
		|| (argc == 5 && is_named_val(argv[3])
			&& is_named_val(argv[4]))) {
		int result = run_named_val(ctx, argc, argv);
		isl_ctx_free(ctx);
		return result;
	}
	if (argc == 4 && !strcmp(op, "to_f64")) {
		double value;
		unsigned long long bits = 0;

		a = isl_val_read_from_str(ctx, argv[3]);
		require_ptr(a, "rational value");
		value = isl_val_get_d(a);
		memcpy(&bits, &value, sizeof(value));
		printf("VALF64|%016llx\n", bits);
		isl_val_free(a);
		isl_ctx_free(ctx);
		return 0;
	}
	if (!strcmp(op, "add") || !strcmp(op, "sub") || !strcmp(op, "mul")) {
		if (argc != 5) {
			isl_ctx_free(ctx);
			return 2;
		}
		a = isl_val_read_from_str(ctx, argv[3]);
		b = isl_val_read_from_str(ctx, argv[4]);
		require_ptr(a, "first val");
		require_ptr(b, "second val");
		if (!strcmp(op, "add")) r = isl_val_add(a, b);
		else if (!strcmp(op, "sub")) r = isl_val_sub(a, b);
		else r = isl_val_mul(a, b);
		printf("VAL|");
		print_val_token(r);
		putchar('\n');
		isl_val_free(r);
		isl_ctx_free(ctx);
		return 0;
	}
	if (!strcmp(op, "floor") || !strcmp(op, "ceil") || !strcmp(op, "trunc")
		|| !strcmp(op, "abs") || !strcmp(op, "inv") || !strcmp(op, "pow2")
		|| !strcmp(op, "neg")) {
		long n, d;
		if (argc != 5)
			return 2;
		n = parse_long(argv[3]);
		d = parse_long(argv[4]);
		a = isl_val_int_from_si(ctx, n);
		if (d != 1) {
			b = isl_val_int_from_si(ctx, d);
			a = isl_val_div(a, b);
		}
		require_ptr(a, "val");
		if (!strcmp(op, "floor")) r = isl_val_floor(a);
		else if (!strcmp(op, "ceil")) r = isl_val_ceil(a);
		else if (!strcmp(op, "trunc")) r = isl_val_trunc(a);
		else if (!strcmp(op, "abs")) r = isl_val_abs(a);
		else if (!strcmp(op, "inv")) r = isl_val_inv(a);
		else if (!strcmp(op, "pow2")) r = isl_val_pow2(a);
		else r = isl_val_neg(a);
		printf("VAL|");
		print_val_token(r);
		putchar('\n');
		isl_val_free(r);
		isl_ctx_free(ctx);
		return 0;
	}
	if (!strcmp(op, "gcdext")) {
		isl_val *x, *y;
		long n1, n2;
		if (argc != 5)
			return 2;
		n1 = parse_long(argv[3]);
		n2 = parse_long(argv[4]);
		a = isl_val_int_from_si(ctx, n1);
		b = isl_val_int_from_si(ctx, n2);
		r = isl_val_gcdext(a, b, &x, &y);
		printf("VALEXT|");
		print_val_token(r);
		putchar('|');
		print_val_token(x);
		putchar('|');
		print_val_token(y);
		putchar('\n');
		isl_val_free(r);
		isl_val_free(x);
		isl_val_free(y);
		isl_ctx_free(ctx);
		return 0;
	}
	if (!strcmp(op, "mod") || !strcmp(op, "gcd") || !strcmp(op, "min") || !strcmp(op, "max")) {
		long n1, n2;
		if (argc != 5)
			return 2;
		n1 = parse_long(argv[3]);
		n2 = parse_long(argv[4]);
		a = isl_val_int_from_si(ctx, n1);
		b = isl_val_int_from_si(ctx, n2);
		if (!strcmp(op, "mod")) r = isl_val_mod(a, b);
		else if (!strcmp(op, "gcd")) r = isl_val_gcd(a, b);
		else if (!strcmp(op, "min")) r = isl_val_min(a, b);
		else r = isl_val_max(a, b);
		printf("VAL|");
		print_val_token(r);
		putchar('\n');
		isl_val_free(r);
		isl_ctx_free(ctx);
		return 0;
	}
	if (!strcmp(op, "sign")) {
		long n, d;
		if (argc != 5)
			return 2;
		n = parse_long(argv[3]);
		d = parse_long(argv[4]);
		a = isl_val_int_from_si(ctx, n);
		if (d != 1) {
			b = isl_val_int_from_si(ctx, d);
			a = isl_val_div(a, b);
		}
		printf("VAL|%d\n", isl_val_sgn(a));
		isl_val_free(a);
		isl_ctx_free(ctx);
		return 0;
	}
	fprintf(stderr, "unknown val op %s\n", op);
	isl_ctx_free(ctx);
	return 2;
}

static int hex_digit(char byte) {
	if (byte >= '0' && byte <= '9')
		return byte - '0';
	if (byte >= 'a' && byte <= 'f')
		return byte - 'a' + 10;
	if (byte >= 'A' && byte <= 'F')
		return byte - 'A' + 10;
	return -1;
}

static int run_val_chunks(int argc, char **argv) {
	isl_ctx *ctx;
	isl_val *value;
	unsigned char *input = NULL, *output = NULL;
	long parsed_size, parsed_negative;
	size_t text_len, byte_count, chunk_size, n_chunks, output_bytes, i;
	isl_size output_chunks;

	if (argc != 5)
		return 2;
	parsed_size = parse_long(argv[2]);
	parsed_negative = parse_long(argv[4]);
	if (parsed_size <= 0 || (parsed_negative != 0 && parsed_negative != 1))
		return 2;
	chunk_size = (size_t)parsed_size;
	text_len = strlen(argv[3]);
	if (text_len % 2)
		return 2;
	byte_count = text_len / 2;
	if (byte_count % chunk_size)
		return 2;
	if (byte_count) {
		input = malloc(byte_count);
		if (!input)
			return 3;
	}
	for (i = 0; i < byte_count; ++i) {
		int high = hex_digit(argv[3][2 * i]);
		int low = hex_digit(argv[3][2 * i + 1]);
		if (high < 0 || low < 0) {
			free(input);
			return 2;
		}
		input[i] = (unsigned char)(16 * high + low);
	}
	n_chunks = byte_count / chunk_size;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "ctx");
	value = isl_val_int_from_chunks(ctx, n_chunks, chunk_size, input);
	require_ptr(value, "isl_val_int_from_chunks");
	if (parsed_negative)
		value = isl_val_neg(value);
	output_chunks = isl_val_n_abs_num_chunks(value, chunk_size);
	if (output_chunks < 0)
		return 3;
	output_bytes = (size_t)output_chunks * chunk_size;
	output = malloc(output_bytes);
	if (output_bytes && !output)
		return 3;
	if (isl_val_get_abs_num_chunks(value, chunk_size, output) < 0)
		return 3;
	printf("VALCHUNKS|%ld|", (long)output_chunks);
	for (i = 0; i < output_bytes; ++i)
		printf("%02x", output[i]);
	putchar('\n');
	free(input);
	free(output);
	isl_val_free(value);
	isl_ctx_free(ctx);
	return 0;
}




static int run_space_product(int argc, char **argv) {
	isl_ctx *ctx;
	isl_space *a, *b, *p;
	unsigned np, na, nb;
	if (argc != 6)
		return 2;
	np = (unsigned)parse_long(argv[2]);
	na = (unsigned)parse_long(argv[3]);
	nb = (unsigned)parse_long(argv[4]);
	/* argv[5] unused marker */
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "ctx");
	a = isl_space_set_alloc(ctx, np, na);
	b = isl_space_set_alloc(ctx, np, nb);
	require_ptr(a, "a");
	require_ptr(b, "b");
	a = isl_space_set_tuple_name(a, isl_dim_set, "A");
	b = isl_space_set_tuple_name(b, isl_dim_set, "B");
	p = isl_space_product(a, b);
	require_ptr(p, "product");
	printf("SPROD|%d|%u|%s\n",
		isl_space_is_wrapping(p) == isl_bool_true,
		(unsigned)isl_space_dim(p, isl_dim_set),
		isl_space_get_tuple_name(p, isl_dim_set) ? isl_space_get_tuple_name(p, isl_dim_set) : "-");
	isl_space_free(p);
	isl_ctx_free(ctx);
	return 0;
}

static int run_vec_mat_product(int argc, char **argv) {
	isl_ctx *ctx;
	isl_vec *vector, *product;
	isl_mat *matrix;
	long vector_size_long, rows_long, columns_long, expected;
	int vector_size, rows, columns, row, column, index;

	if (argc < 5)
		return 2;
	vector_size_long = parse_long(argv[2]);
	rows_long = parse_long(argv[3]);
	columns_long = parse_long(argv[4]);
	if (vector_size_long < 0 || rows_long < 0 || columns_long < 0 ||
	    vector_size_long > INT_MAX ||
	    rows_long > INT_MAX || columns_long > INT_MAX)
		return 2;
	expected = 5 + vector_size_long + rows_long * columns_long;
	if (argc != expected)
		return 2;
	vector_size = (int)vector_size_long;
	rows = (int)rows_long;
	columns = (int)columns_long;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "ctx");
	vector = isl_vec_alloc(ctx, vector_size);
	matrix = isl_mat_alloc(ctx, rows, columns);
	require_ptr(vector, "isl_vec_alloc");
	require_ptr(matrix, "isl_mat_alloc");
	index = 5;
	for (row = 0; row < vector_size; ++row) {
		isl_val *value = isl_val_read_from_str(ctx, argv[index++]);
		vector = isl_vec_set_element_val(vector, row, value);
		require_ptr(vector, "isl_vec_set_element_val");
	}
	for (row = 0; row < rows; ++row) {
		for (column = 0; column < columns; ++column) {
			isl_val *value = isl_val_read_from_str(ctx, argv[index++]);
			matrix = isl_mat_set_element_val(matrix, row, column, value);
			require_ptr(matrix, "isl_mat_set_element_val");
		}
	}
	product = isl_vec_mat_product(vector, matrix);
	if (!product) {
		fputs("VECPROD|invalid\n", stdout);
		isl_ctx_free(ctx);
		return 0;
	}
	printf("VECPROD|%ld|", (long)isl_vec_size(product));
	for (column = 0; column < isl_vec_size(product); ++column) {
		isl_val *value = isl_vec_get_element_val(product, column);
		if (column)
			putchar(',');
		print_val_token(value);
		isl_val_free(value);
	}
	putchar('\n');
	isl_vec_free(product);
	isl_ctx_free(ctx);
	return 0;
}

static int run_vec_ceil(int argc, char **argv) {
	isl_ctx *ctx;
	isl_vec *vector;
	long size_long;
	int size, position;

	if (argc < 3)
		return 2;
	size_long = parse_long(argv[2]);
	if (size_long < 0 || size_long > INT_MAX || argc != 3 + size_long)
		return 2;
	size = (int)size_long;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "ctx");
	vector = isl_vec_alloc(ctx, size);
	require_ptr(vector, "isl_vec_alloc");
	for (position = 0; position < size; ++position) {
		isl_val *value = isl_val_read_from_str(ctx, argv[3 + position]);
		vector = isl_vec_set_element_val(vector, position, value);
		require_ptr(vector, "isl_vec_set_element_val");
	}
	vector = isl_vec_ceil(vector);
	require_ptr(vector, "isl_vec_ceil");
	printf("VECCEIL|%ld|", (long)isl_vec_size(vector));
	for (position = 0; position < isl_vec_size(vector); ++position) {
		isl_val *value = isl_vec_get_element_val(vector, position);
		if (position)
			putchar(',');
		print_val_token(value);
		isl_val_free(value);
	}
	putchar('\n');
	isl_vec_free(vector);
	isl_ctx_free(ctx);
	return 0;
}
static void print_seq_fixture(const char *name, isl_int *values, unsigned n) {
	unsigned i;
	printf("%s|", name);
	for (i = 0; i < n; ++i) {
		if (i)
			putchar(',');
		printf("%ld", (long)isl_int_get_si(values[i]));
	}
	putchar('\n');
}

static int run_seq_core(int argc) {
	isl_ctx *ctx;
	isl_int a[4], b[4], dst[4], affine[5], subs[3], lcm[3];
	isl_int factor, two, six, negative_five, negative_three;
	long av[] = {-12, 0, 18, -6};
	long bv[] = {3, -2, 3, 0};
	long affv[] = {3, 5, 2, -4, 7};
	long subsv[] = {2, 6, 1};
	long lcmv[] = {6, -9, 15};
	unsigned i;

	if (argc != 2)
		return 2;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "ctx");
	for (i = 0; i < 4; ++i) {
		isl_int_init(a[i]);
		isl_int_init(b[i]);
		isl_int_init(dst[i]);
		isl_int_set_si(a[i], av[i]);
		isl_int_set_si(b[i], bv[i]);
	}
	for (i = 0; i < 5; ++i) {
		isl_int_init(affine[i]);
		isl_int_set_si(affine[i], affv[i]);
	}
	for (i = 0; i < 3; ++i) {
		isl_int_init(subs[i]);
		isl_int_init(lcm[i]);
		isl_int_set_si(subs[i], subsv[i]);
		isl_int_set_si(lcm[i], lcmv[i]);
	}
	isl_int_init(factor);
	isl_int_init(two);
	isl_int_init(six);
	isl_int_init(negative_five);
	isl_int_init(negative_three);
	isl_int_set_si(two, 2);
	isl_int_set_si(six, 6);
	isl_int_set_si(negative_five, -5);
	isl_int_set_si(negative_three, -3);

	isl_seq_set(dst, two, 4);
	print_seq_fixture("set", dst, 4);
	isl_seq_clr(dst, 4);
	print_seq_fixture("clr", dst, 4);
	isl_seq_neg(dst, a, 4);
	print_seq_fixture("neg", dst, 4);
	if (!isl_seq_is_neg(a, dst, 4))
		exit(3);
	isl_seq_cpy(dst, a, 4);
	isl_seq_sub(dst, b, 4);
	print_seq_fixture("sub", dst, 4);
	isl_seq_cpy(dst, a, 4);
	isl_seq_addmul(dst, two, b, 4);
	print_seq_fixture("addmul", dst, 4);
	isl_seq_cpy(dst, a, 4);
	isl_seq_submul(dst, two, b, 4);
	print_seq_fixture("submul", dst, 4);
	isl_seq_scale(dst, a, two, 4);
	print_seq_fixture("scale", dst, 4);
	isl_seq_scale_down(dst, a, six, 4);
	print_seq_fixture("scale_down", dst, 4);
	isl_seq_cdiv_q(dst, a, negative_five, 4);
	print_seq_fixture("ceil", dst, 4);
	isl_seq_fdiv_q(dst, a, negative_five, 4);
	print_seq_fixture("floor", dst, 4);
	isl_seq_fdiv_r(dst, a, negative_five, 4);
	print_seq_fixture("remainder", dst, 4);
	isl_seq_combine(dst, negative_three, a, two, b, 4);
	print_seq_fixture("combine", dst, 4);
	isl_seq_cpy(dst, a, 4);
	isl_int_set_si(factor, 3);
	isl_seq_elim(dst, b, 0, 4, &factor);
	print_seq_fixture("elim", dst, 4);
	print_seq_fixture("factor", &factor, 1);
	isl_seq_cpy(dst, a, 4);
	isl_seq_normalize(ctx, dst, 4);
	print_seq_fixture("normalize", dst, 4);
	isl_seq_gcd(a, 4, &factor);
	print_seq_fixture("gcd", &factor, 1);
	isl_seq_lcm(lcm, 3, &factor);
	print_seq_fixture("lcm", &factor, 1);
	isl_seq_abs_max(a, 4, &factor);
	print_seq_fixture("max", &factor, 1);
	isl_seq_inner_product(a, b, 4, &factor);
	print_seq_fixture("product", &factor, 1);
	printf("positions|%d,%d,%d,%d\n", isl_seq_first_non_zero(a, 4),
		isl_seq_last_non_zero(a, 4), isl_seq_abs_min_non_zero(a, 4),
		isl_seq_any_non_zero(a, 4));
	printf("cmp|%d\n", isl_seq_cmp(a, b, 4) < 0 ? -1 : 0);
	isl_seq_substitute(affine, 2, subs, 5, 3, factor);
	print_seq_fixture("substitute", affine, 5);

	for (i = 0; i < 4; ++i) {
		isl_int_clear(a[i]);
		isl_int_clear(b[i]);
		isl_int_clear(dst[i]);
	}
	for (i = 0; i < 5; ++i)
		isl_int_clear(affine[i]);
	for (i = 0; i < 3; ++i) {
		isl_int_clear(subs[i]);
		isl_int_clear(lcm[i]);
	}
	isl_int_clear(factor);
	isl_int_clear(two);
	isl_int_clear(six);
	isl_int_clear(negative_five);
	isl_int_clear(negative_three);
	isl_ctx_free(ctx);
	return 0;
}

static int run_mat_product(int argc, char **argv) {

	/* MATPROD rows cols data... * rows2 cols2 data... */
	isl_ctx *ctx;
	isl_mat *a, *b, *p;
	int r1, c1, r2, c2, i, j, idx;
	if (argc < 6)
		return 2;
	r1 = (int)parse_long(argv[2]);
	c1 = (int)parse_long(argv[3]);
	idx = 4;
	ctx = isl_ctx_alloc();
	a = isl_mat_alloc(ctx, r1, c1);
	require_ptr(a, "a");
	for (i = 0; i < r1; ++i)
		for (j = 0; j < c1; ++j)
			a = isl_mat_set_element_si(a, i, j, parse_long(argv[idx++]));
	r2 = (int)parse_long(argv[idx++]);
	c2 = (int)parse_long(argv[idx++]);
	b = isl_mat_alloc(ctx, r2, c2);
	require_ptr(b, "b");
	for (i = 0; i < r2; ++i)
		for (j = 0; j < c2; ++j)
			b = isl_mat_set_element_si(b, i, j, parse_long(argv[idx++]));
	p = isl_mat_product(a, b);
	require_ptr(p, "product");
	printf("MATPROD|%d|%d|", isl_mat_rows(p), isl_mat_cols(p));
	for (i = 0; i < isl_mat_rows(p); ++i) {
		for (j = 0; j < isl_mat_cols(p); ++j) {
			isl_val *v = isl_mat_get_element_val(p, i, j);
			if (i || j) putchar(',');
			printf("%ld", (long)isl_val_get_num_si(v));
			isl_val_free(v);
		}
	}
	putchar('\n');
	isl_mat_free(p);
	isl_ctx_free(ctx);
	return 0;
}


static isl_mat *read_matrix_values(isl_ctx *ctx, int rows, int columns,
	char **argv, int *index) {
	isl_mat *matrix = isl_mat_alloc(ctx, rows, columns);
	int row, column;

	require_ptr(matrix, "isl_mat_alloc");
	for (row = 0; row < rows; ++row) {
		for (column = 0; column < columns; ++column) {
			isl_val *value = isl_val_read_from_str(ctx, argv[(*index)++]);
			matrix = isl_mat_set_element_val(matrix, row, column, value);
			require_ptr(matrix, "isl_mat_set_element_val");
		}
	}
	return matrix;
}

static void print_matrix_payload(__isl_keep isl_mat *matrix) {
	int row, column;

	printf("%d|%d|", isl_mat_rows(matrix), isl_mat_cols(matrix));
	for (row = 0; row < isl_mat_rows(matrix); ++row) {
		for (column = 0; column < isl_mat_cols(matrix); ++column) {
			isl_val *value = isl_mat_get_element_val(matrix, row, column);
			if (row || column)
				putchar(',');
			print_val_token(value);
			isl_val_free(value);
		}
	}
}

static int run_mat_sub_transform(int argc) {
	isl_ctx *ctx;
	isl_mat *matrix, *transform;
	long input[2][3] = {{10, 1, 2}, {20, 3, 4}};
	long coeffs[2][3] = {{2, -1, 4}, {3, 0, 5}};
	int i, j;

	if (argc != 2)
		return 2;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "ctx");
	matrix = isl_mat_zero(ctx, 2, 4);
	transform = isl_mat_zero(ctx, 2, 3);
	require_ptr(matrix, "matrix");
	require_ptr(transform, "transform");
	for (i = 0; i < 2; ++i)
		for (j = 0; j < 3; ++j) {
			isl_int_set_si(matrix->row[i][j], input[i][j]);
			isl_int_set_si(transform->row[i][j], coeffs[i][j]);
		}
	matrix->n_col = 3;
	if (isl_mat_sub_transform(matrix->row, 2, 1, transform) < 0)
		exit(3);
	matrix->n_col = 4;
	fputs("MATSUBTRANSFORM|", stdout);
	print_matrix_payload(matrix);
	putchar('\n');
	isl_mat_free(matrix);
	isl_ctx_free(ctx);
	return 0;
}


static void print_vector_payload(__isl_keep isl_vec *vector) {
	int position;

	printf("%ld|", (long)isl_vec_size(vector));
	for (position = 0; position < isl_vec_size(vector); ++position) {
		isl_val *value = isl_vec_get_element_val(vector, position);
		if (position)
			putchar(',');
		print_val_token(value);
		isl_val_free(value);
	}
}

static int run_vec_exact_ops(int argc, char **argv) {
	isl_ctx *ctx;
	isl_vec *vector, *scaled, *down, *affine;
	isl_int factor;
	long size_long, factor_long;
	int size, position;

	if (argc < 4)
		return 2;
	size_long = parse_long(argv[2]);
	factor_long = parse_long(argv[3]);
	if (size_long < 0 || size_long > INT_MAX || factor_long == 0 ||
	    argc != 4 + size_long)
		return 2;
	size = (int)size_long;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "ctx");
	vector = isl_vec_alloc(ctx, size);
	require_ptr(vector, "isl_vec_alloc");
	for (position = 0; position < size; ++position) {
		isl_val *value = isl_val_read_from_str(ctx, argv[4 + position]);
		vector = isl_vec_set_element_val(vector, position, value);
		require_ptr(vector, "isl_vec_set_element_val");
	}

	isl_int_init(factor);
	isl_int_set_si(factor, factor_long);
	scaled = isl_vec_cow(isl_vec_copy(vector));
	require_ptr(scaled, "isl_vec_cow");
	isl_seq_scale(scaled->el, scaled->el, factor, scaled->size);
	down = isl_vec_cow(isl_vec_copy(vector));
	require_ptr(down, "isl_vec_cow");
	isl_seq_scale_down(down->el, down->el, factor, down->size);
	affine = isl_vec_alloc(ctx, size + 1);
	require_ptr(affine, "isl_vec_alloc");
	isl_int_set_si(affine->el[0], 0);
	isl_seq_cpy(affine->el + 1, vector->el, size);

	printf("VECEXACT|%d|", isl_vec_is_zero(vector) == isl_bool_true);
	print_vector_payload(scaled);
	putchar('|');
	print_vector_payload(down);
	putchar('|');
	print_vector_payload(affine);
	putchar('\n');

	isl_int_clear(factor);
	isl_vec_free(vector);
	isl_vec_free(scaled);
	isl_vec_free(down);
	isl_vec_free(affine);
	isl_ctx_free(ctx);
	return 0;
}

static int run_mat_exact_ops(int argc, char **argv) {
	isl_ctx *ctx;
	isl_mat *matrix, *negated;
	long rows_long, columns_long, row_long;
	int rows, columns, index;
	isl_bool scaled_identity;

	if (argc < 5)
		return 2;
	rows_long = parse_long(argv[2]);
	columns_long = parse_long(argv[3]);
	row_long = parse_long(argv[4]);
	if (rows_long < 0 || rows_long > INT_MAX ||
	    columns_long < 0 || columns_long > INT_MAX ||
	    row_long < -1 || row_long >= rows_long ||
	    argc != 5 + rows_long * columns_long)
		return 2;
	rows = (int)rows_long;
	columns = (int)columns_long;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "ctx");
	index = 5;
	matrix = read_matrix_values(ctx, rows, columns, argv, &index);
	scaled_identity = isl_mat_is_scaled_identity(matrix);
	if (row_long >= 0)
		negated = isl_mat_row_neg(isl_mat_copy(matrix), (int)row_long);
	else
		negated = isl_mat_copy(matrix);
	require_ptr(negated, "isl_mat_row_neg");

	printf("MATEXACT|%d|", scaled_identity == isl_bool_true);
	print_matrix_payload(negated);
	putchar('\n');

	isl_mat_free(matrix);
	isl_mat_free(negated);
	isl_ctx_free(ctx);
	return 0;
}

static int run_vec_move(int argc, char **argv) {
	isl_ctx *ctx;
	isl_vec *vector;
	long size_long, dst_long, src_long, count_long;
	unsigned size, dst, src, count, position;

	if (argc != 6)
		return 2;
	size_long = parse_long(argv[2]);
	dst_long = parse_long(argv[3]);
	src_long = parse_long(argv[4]);
	count_long = parse_long(argv[5]);
	if (size_long < 0 || size_long > INT_MAX ||
	    dst_long < 0 || dst_long > INT_MAX ||
	    src_long < 0 || src_long > INT_MAX ||
	    count_long < 0 || count_long > INT_MAX)
		return 2;
	size = (unsigned)size_long;
	dst = (unsigned)dst_long;
	src = (unsigned)src_long;
	count = (unsigned)count_long;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "isl_ctx_alloc");
	vector = isl_vec_alloc(ctx, size);
	require_ptr(vector, "isl_vec_alloc");
	for (position = 0; position < size; ++position) {
		vector = isl_vec_set_element_si(vector, (int)position, (int)position);
		require_ptr(vector, "isl_vec_set_element_si");
	}
	vector = isl_vec_move_els(vector, dst, src, count);
	require_ptr(vector, "isl_vec_move_els");
	printf("VECMOVE|%ld|", (long)isl_vec_size(vector));
	for (position = 0; position < size; ++position) {
		isl_val *value = isl_vec_get_element_val(vector, (int)position);
		if (position)
			putchar(',');
		print_val_token(value);
		isl_val_free(value);
	}
	putchar('\n');
	isl_vec_free(vector);
	isl_ctx_free(ctx);
	return 0;
}

static int run_mat_move(int argc, char **argv) {
	isl_ctx *ctx;
	isl_mat *matrix;
	long rows_long, columns_long, dst_long, src_long, count_long;
	int rows, columns, row, column;
	unsigned dst, src, count;

	if (argc != 7)
		return 2;
	rows_long = parse_long(argv[2]);
	columns_long = parse_long(argv[3]);
	dst_long = parse_long(argv[4]);
	src_long = parse_long(argv[5]);
	count_long = parse_long(argv[6]);
	if (rows_long < 0 || rows_long > INT_MAX ||
	    columns_long < 0 || columns_long > INT_MAX ||
	    dst_long < 0 || dst_long > INT_MAX ||
	    src_long < 0 || src_long > INT_MAX ||
	    count_long < 0 || count_long > INT_MAX)
		return 2;
	rows = (int)rows_long;
	columns = (int)columns_long;
	dst = (unsigned)dst_long;
	src = (unsigned)src_long;
	count = (unsigned)count_long;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "isl_ctx_alloc");
	matrix = isl_mat_alloc(ctx, rows, columns);
	require_ptr(matrix, "isl_mat_alloc");
	for (row = 0; row < rows; ++row) {
		for (column = 0; column < columns; ++column) {
			matrix = isl_mat_set_element_si(matrix, row, column,
				row * columns + column);
			require_ptr(matrix, "isl_mat_set_element_si");
		}
	}
	matrix = isl_mat_move_cols(matrix, dst, src, count);
	require_ptr(matrix, "isl_mat_move_cols");
	fputs("MATMOVE|", stdout);
	print_matrix_payload(matrix);
	putchar('\n');
	isl_mat_free(matrix);
	isl_ctx_free(ctx);
	return 0;
}

static int run_mat_inverse_product(int argc, char **argv) {
	isl_ctx *ctx;
	isl_mat *left, *right, *result;
	long size_long, columns_long, expected;
	int size, columns, index, row, column;

	if (argc < 4)
		return 2;
	size_long = parse_long(argv[2]);
	columns_long = parse_long(argv[3]);
	if (size_long < 0 || columns_long < 0 ||
	    size_long > INT_MAX || columns_long > INT_MAX)
		return 2;
	expected = 4 + size_long * size_long + size_long * columns_long;
	if (argc != expected)
		return 2;
	size = (int)size_long;
	columns = (int)columns_long;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "ctx");
	index = 4;
	left = read_matrix_values(ctx, size, size, argv, &index);
	right = read_matrix_values(ctx, size, columns, argv, &index);
	result = isl_mat_inverse_product(left, right);
	if (!result) {
		fputs("MATINV|invalid\n", stdout);
		isl_ctx_free(ctx);
		return 0;
	}
	printf("MATINV|%d|%d|", isl_mat_rows(result), isl_mat_cols(result));
	for (row = 0; row < isl_mat_rows(result); ++row) {
		for (column = 0; column < isl_mat_cols(result); ++column) {
			isl_val *value = isl_mat_get_element_val(result, row, column);
			if (row || column)
				putchar(',');
			print_val_token(value);
			isl_val_free(value);
		}
	}
	putchar('\n');
	isl_mat_free(result);
	isl_ctx_free(ctx);
	return 0;
}

static int run_mat_vec_inverse_product(int argc, char **argv) {
	isl_ctx *ctx;
	isl_mat *matrix;
	isl_vec *vector, *result;
	long size_long, expected;
	int size, index, position;

	if (argc < 3)
		return 2;
	size_long = parse_long(argv[2]);
	if (size_long < 0 || size_long > INT_MAX)
		return 2;
	expected = 3 + size_long * size_long + size_long;
	if (argc != expected)
		return 2;
	size = (int)size_long;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "ctx");
	index = 3;
	matrix = read_matrix_values(ctx, size, size, argv, &index);
	vector = isl_vec_alloc(ctx, size);
	require_ptr(vector, "isl_vec_alloc");
	for (position = 0; position < size; ++position) {
		isl_val *value = isl_val_read_from_str(ctx, argv[index++]);
		vector = isl_vec_set_element_val(vector, position, value);
		require_ptr(vector, "isl_vec_set_element_val");
	}
	result = isl_mat_vec_inverse_product(matrix, vector);
	if (!result) {
		fputs("MATVECINV|invalid\n", stdout);
		isl_ctx_free(ctx);
		return 0;
	}
	printf("MATVECINV|%ld|", (long)isl_vec_size(result));
	for (position = 0; position < isl_vec_size(result); ++position) {
		isl_val *value = isl_vec_get_element_val(result, position);
		if (position)
			putchar(',');
		print_val_token(value);
		isl_val_free(value);
	}
	putchar('\n');
	isl_vec_free(result);
	isl_ctx_free(ctx);
	return 0;
}

static int run_mat_right_inverse(int argc, char **argv) {
	isl_ctx *ctx;
	isl_mat *matrix, *result;
	long rows_long, columns_long, expected;
	int rows, columns, index, row, column;

	if (argc < 4)
		return 2;
	rows_long = parse_long(argv[2]);
	columns_long = parse_long(argv[3]);
	if (rows_long < 0 || columns_long < 0 ||
	    rows_long > INT_MAX || columns_long > INT_MAX)
		return 2;
	expected = 4 + rows_long * columns_long;
	if (argc != expected)
		return 2;
	rows = (int)rows_long;
	columns = (int)columns_long;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "ctx");
	index = 4;
	matrix = read_matrix_values(ctx, rows, columns, argv, &index);
	result = isl_mat_right_inverse(matrix);
	if (!result) {
		fputs("MATRINV|invalid\n", stdout);
		isl_ctx_free(ctx);
		return 0;
	}
	printf("MATRINV|%d|%d|", isl_mat_rows(result), isl_mat_cols(result));
	for (row = 0; row < isl_mat_rows(result); ++row) {
		for (column = 0; column < isl_mat_cols(result); ++column) {
			isl_val *value = isl_mat_get_element_val(result, row, column);
			if (row || column)
				putchar(',');
			print_val_token(value);
			isl_val_free(value);
		}
	}
	putchar('\n');
	isl_mat_free(result);
	isl_ctx_free(ctx);
	return 0;
}

static int run_mat_decomposition(int argc, char **argv) {
	isl_ctx *ctx;
	isl_mat *matrix, *hermite, *unimodular, *inverse, *kernel;
	isl_size rank;
	long rows_long, columns_long, neg_long, expected;
	int rows, columns, index;

	if (argc < 5)
		return 2;
	rows_long = parse_long(argv[2]);
	columns_long = parse_long(argv[3]);
	neg_long = parse_long(argv[4]);
	if (rows_long < 0 || columns_long < 0 ||
	    rows_long > INT_MAX || columns_long > INT_MAX ||
	    (neg_long != 0 && neg_long != 1))
		return 2;
	expected = 5 + rows_long * columns_long;
	if (argc != expected)
		return 2;
	rows = (int)rows_long;
	columns = (int)columns_long;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "ctx");
	index = 5;
	matrix = read_matrix_values(ctx, rows, columns, argv, &index);
	rank = isl_mat_rank(matrix);
	if (rank < 0)
		exit(3);
	hermite = isl_mat_left_hermite(isl_mat_copy(matrix), (int)neg_long,
		&unimodular, &inverse);
	require_ptr(hermite, "isl_mat_left_hermite");
	require_ptr(unimodular, "left Hermite unimodular matrix");
	require_ptr(inverse, "left Hermite inverse matrix");
	kernel = isl_mat_right_kernel(isl_mat_copy(matrix));
	require_ptr(kernel, "isl_mat_right_kernel");
	printf("MATDECOMP|%ld|H|", (long)rank);
	print_matrix_payload(hermite);
	fputs("|U|", stdout);
	print_matrix_payload(unimodular);
	fputs("|Q|", stdout);
	print_matrix_payload(inverse);
	fputs("|K|", stdout);
	print_matrix_payload(kernel);
	putchar('\n');
	isl_mat_free(matrix);
	isl_mat_free(hermite);
	isl_mat_free(unimodular);
	isl_mat_free(inverse);
	isl_mat_free(kernel);
	isl_ctx_free(ctx);
	return 0;
}

static int run_mat_unimodular_complete(int argc, char **argv) {
	isl_ctx *ctx;
	isl_mat *matrix;
	long size_long, rows_long, expected;
	int size, rows, index, row, column;

	if (argc < 4)
		return 2;
	size_long = parse_long(argv[2]);
	rows_long = parse_long(argv[3]);
	if (size_long < 0 || rows_long < 0 ||
	    size_long > INT_MAX || rows_long > INT_MAX)
		return 2;
	expected = 4 + size_long * size_long;
	if (argc != expected)
		return 2;
	size = (int)size_long;
	rows = (int)rows_long;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "ctx");
	index = 4;
	matrix = read_matrix_values(ctx, size, size, argv, &index);
	matrix = isl_mat_unimodular_complete(matrix, rows);
	if (!matrix) {
		fputs("MATCOMPLETE|invalid\n", stdout);
		isl_ctx_free(ctx);
		return 0;
	}
	printf("MATCOMPLETE|%d|%d|", isl_mat_rows(matrix), isl_mat_cols(matrix));
	for (row = 0; row < isl_mat_rows(matrix); ++row) {
		for (column = 0; column < isl_mat_cols(matrix); ++column) {
			isl_val *value = isl_mat_get_element_val(matrix, row, column);
			if (row || column)
				putchar(',');
			print_val_token(value);
			isl_val_free(value);
		}
	}
	putchar('\n');
	isl_mat_free(matrix);
	isl_ctx_free(ctx);
	return 0;
}

static int run_mat_basis(int argc, char **argv) {
	isl_ctx *ctx;
	isl_mat *matrix;
	long rows_long, columns_long, expected;
	int rows, columns, index, row, column;

	if (argc < 5)
		return 2;
	rows_long = parse_long(argv[3]);
	columns_long = parse_long(argv[4]);
	if (rows_long < 0 || columns_long < 0 ||
	    rows_long > INT_MAX || columns_long > INT_MAX)
		return 2;
	index = (int)(5 + rows_long * columns_long);
	if (index > argc)
		return 2;
	rows = (int)rows_long;
	columns = (int)columns_long;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "ctx");
	index = 5;
	matrix = read_matrix_values(ctx, rows, columns, argv, &index);
	if (!strcmp(argv[2], "basis")) {
		if (index != argc) {
			isl_mat_free(matrix);
			isl_ctx_free(ctx);
			return 2;
		}
		matrix = isl_mat_row_basis(matrix);
	} else if (!strcmp(argv[2], "extension")) {
		long second_rows_long, second_columns_long;
		int second_rows, second_columns;
		isl_mat *second;

		if (index + 2 > argc)
			return 2;
		second_rows_long = parse_long(argv[index]);
		second_columns_long = parse_long(argv[index + 1]);
		if (second_rows_long < 0 || second_columns_long < 0 ||
		    second_rows_long > INT_MAX || second_columns_long > INT_MAX)
			return 2;
		expected = index + 2 + second_rows_long * second_columns_long;
		if (argc != expected)
			return 2;
		second_rows = (int)second_rows_long;
		second_columns = (int)second_columns_long;
		index += 2;
		second = read_matrix_values(ctx, second_rows, second_columns,
			argv, &index);
		matrix = isl_mat_row_basis_extension(matrix, second);
	} else {
		isl_mat_free(matrix);
		isl_ctx_free(ctx);
		return 2;
	}
	if (!matrix) {
		fputs("MATBASIS|invalid\n", stdout);
		isl_ctx_free(ctx);
		return 0;
	}
	rows = isl_mat_rows(matrix);
	columns = isl_mat_cols(matrix);
	printf("MATBASIS|%d|%d|", rows, columns);
	for (row = 0; row < rows; ++row) {
		for (column = 0; column < columns; ++column) {
			isl_val *value = isl_mat_get_element_val(matrix, row, column);
			if (row || column)
				putchar(',');
			print_val_token(value);
			isl_val_free(value);
		}
	}
	putchar('\n');
	isl_mat_free(matrix);
	isl_ctx_free(ctx);
	return 0;
}

static int run_mat_concat(int argc, char **argv) {
	isl_ctx *ctx;
	isl_mat *top, *bottom, *matrix;
	long top_rows_long, top_columns_long;
	long bottom_rows_long, bottom_columns_long, expected;
	int top_rows, top_columns, bottom_rows, bottom_columns;
	int index, row, column;

	if (argc < 6)
		return 2;
	top_rows_long = parse_long(argv[2]);
	top_columns_long = parse_long(argv[3]);
	if (top_rows_long < 0 || top_columns_long < 0 ||
	    top_rows_long > INT_MAX || top_columns_long > INT_MAX)
		return 2;
	index = (int)(4 + top_rows_long * top_columns_long);
	if (index + 2 > argc)
		return 2;
	bottom_rows_long = parse_long(argv[index]);
	bottom_columns_long = parse_long(argv[index + 1]);
	if (bottom_rows_long < 0 || bottom_columns_long < 0 ||
	    bottom_rows_long > INT_MAX || bottom_columns_long > INT_MAX)
		return 2;
	expected = index + 2 + bottom_rows_long * bottom_columns_long;
	if (argc != expected)
		return 2;
	top_rows = (int)top_rows_long;
	top_columns = (int)top_columns_long;
	bottom_rows = (int)bottom_rows_long;
	bottom_columns = (int)bottom_columns_long;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "ctx");
	index = 4;
	top = read_matrix_values(ctx, top_rows, top_columns, argv, &index);
	index += 2;
	bottom = read_matrix_values(ctx, bottom_rows, bottom_columns, argv, &index);
	matrix = isl_mat_concat(top, bottom);
	if (!matrix) {
		fputs("MATCONCAT|invalid\n", stdout);
		isl_ctx_free(ctx);
		return 0;
	}
	printf("MATCONCAT|%ld|%ld|", (long)isl_mat_rows(matrix),
		(long)isl_mat_cols(matrix));
	for (row = 0; row < isl_mat_rows(matrix); ++row) {
		for (column = 0; column < isl_mat_cols(matrix); ++column) {
			isl_val *value = isl_mat_get_element_val(matrix, row, column);
			if (row || column)
				putchar(',');
			print_val_token(value);
			isl_val_free(value);
		}
	}
	putchar('\n');
	isl_mat_free(matrix);
	isl_ctx_free(ctx);
	return 0;
}

static int run_mat_transform(int argc, char **argv) {
	isl_ctx *ctx;
	isl_mat *matrix;
	long rows_long, columns_long, expected;
	int rows, columns, index, row, column;

	if (argc < 5)
		return 2;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "ctx");
	if (!strcmp(argv[2], "lin") || !strcmp(argv[2], "aff")) {
		rows_long = parse_long(argv[3]);
		columns_long = parse_long(argv[4]);
		if (rows_long < 0 || columns_long < 0 ||
		    rows_long > INT_MAX || columns_long > INT_MAX)
			return 2;
		expected = 5 + rows_long * columns_long;
		if (argc != expected)
			return 2;
		rows = (int)rows_long;
		columns = (int)columns_long;
		index = 5;
		matrix = read_matrix_values(ctx, rows, columns, argv, &index);
		if (!strcmp(argv[2], "lin"))
			matrix = isl_mat_lin_to_aff(matrix);
		else if (rows < 1 || columns < 1) {
			isl_mat_free(matrix);
			matrix = NULL;
		} else {
			matrix = isl_mat_drop_rows(matrix, 0, 1);
			matrix = isl_mat_drop_cols(matrix, 0, 1);
		}
	} else if (!strcmp(argv[2], "direct")) {
		long right_rows_long, right_columns_long;
		int right_rows, right_columns;
		isl_mat *right;

		if (argc < 7)
			return 2;
		rows_long = parse_long(argv[3]);
		columns_long = parse_long(argv[4]);
		if (rows_long < 0 || columns_long < 0 ||
		    rows_long > INT_MAX || columns_long > INT_MAX)
			return 2;
		index = (int)(5 + rows_long * columns_long);
		if (index + 2 > argc)
			return 2;
		right_rows_long = parse_long(argv[index]);
		right_columns_long = parse_long(argv[index + 1]);
		if (right_rows_long < 0 || right_columns_long < 0 ||
		    right_rows_long > INT_MAX || right_columns_long > INT_MAX)
			return 2;
		expected = index + 2 + right_rows_long * right_columns_long;
		if (argc != expected)
			return 2;
		rows = (int)rows_long;
		columns = (int)columns_long;
		right_rows = (int)right_rows_long;
		right_columns = (int)right_columns_long;
		index = 5;
		matrix = read_matrix_values(ctx, rows, columns, argv, &index);
		index += 2;
		right = read_matrix_values(ctx, right_rows, right_columns,
			argv, &index);
		matrix = isl_mat_aff_direct_sum(matrix, right);
	} else {
		isl_ctx_free(ctx);
		return 2;
	}
	if (!matrix) {
		fputs("MATTRANS|invalid\n", stdout);
		isl_ctx_free(ctx);
		return 0;
	}
	rows = isl_mat_rows(matrix);
	columns = isl_mat_cols(matrix);
	printf("MATTRANS|%d|%d|", rows, columns);
	for (row = 0; row < rows; ++row) {
		for (column = 0; column < columns; ++column) {
			isl_val *value = isl_mat_get_element_val(matrix, row, column);
			if (row || column)
				putchar(',');
			print_val_token(value);
			isl_val_free(value);
		}
	}
	putchar('\n');
	isl_mat_free(matrix);
	isl_ctx_free(ctx);
	return 0;
}

static int run_mat_normalize(int argc, char **argv) {
	isl_ctx *ctx;
	isl_mat *matrix;
	long rows_long, columns_long, expected;
	int rows, columns, row, column, index, selected_row;

	if (argc < 6)
		return 2;
	selected_row = (int)parse_long(argv[3]);
	rows_long = parse_long(argv[4]);
	columns_long = parse_long(argv[5]);
	if (rows_long < 0 || columns_long < 0 ||
	    rows_long > INT_MAX || columns_long > INT_MAX)
		return 2;
	expected = 6 + rows_long * columns_long;
	if (argc != expected)
		return 2;
	rows = (int)rows_long;
	columns = (int)columns_long;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "ctx");
	matrix = isl_mat_alloc(ctx, rows, columns);
	require_ptr(matrix, "isl_mat_alloc");
	index = 6;
	for (row = 0; row < rows; ++row) {
		for (column = 0; column < columns; ++column) {
			isl_val *value = isl_val_read_from_str(ctx, argv[index++]);
			matrix = isl_mat_set_element_val(matrix, row, column, value);
			require_ptr(matrix, "isl_mat_set_element_val");
		}
	}
	if (!strcmp(argv[2], "all"))
		matrix = isl_mat_normalize(matrix);
	else if (!strcmp(argv[2], "row"))
		matrix = isl_mat_normalize_row(matrix, selected_row);
	else {
		isl_mat_free(matrix);
		isl_ctx_free(ctx);
		return 2;
	}
	require_ptr(matrix, "matrix normalization");
	printf("MATNORM|%ld|%ld|", (long)isl_mat_rows(matrix),
		(long)isl_mat_cols(matrix));
	for (row = 0; row < rows; ++row) {
		for (column = 0; column < columns; ++column) {
			isl_val *value = isl_mat_get_element_val(matrix, row, column);
			if (row || column)
				putchar(',');
			print_val_token(value);
			isl_val_free(value);
		}
	}
	putchar('\n');
	isl_mat_free(matrix);
	isl_ctx_free(ctx);
	return 0;
}

static int run_lift(int argc, char **argv) {
	/* LIFT n_set n_div known_flags...  for set space; one known div: den c set0 */
	isl_ctx *ctx;
	isl_space *space;
	isl_local_space *ls;
	isl_basic_map *lift;
	unsigned n_set, n_div, i;
	if (argc < 4) return 2;
	n_set = (unsigned)parse_long(argv[2]);
	n_div = (unsigned)parse_long(argv[3]);
	ctx = isl_ctx_alloc();
	space = isl_space_set_alloc(ctx, 0, n_set);
	ls = isl_local_space_from_space(space);
	for (i = 0; i < n_div; ++i) {
		ls = isl_local_space_add_dims(ls, isl_dim_div, 1);
	}
	/* optional known first div: LIFT n_set 1 den c s0 */
	if (n_div >= 1 && argc >= 7) {
		isl_aff *aff;
		long den = parse_long(argv[4]);
		long c0 = parse_long(argv[5]);
		long s0 = parse_long(argv[6]);
		/* Build known div via local space set div - use floor aff */
		/* simpler: create ls with div from aff */
		isl_local_space_free(ls);
		space = isl_space_set_alloc(ctx, 0, n_set);
		ls = isl_local_space_from_space(isl_space_copy(space));
		aff = isl_aff_val_on_domain(isl_local_space_copy(ls),
			isl_val_int_from_si(ctx, c0));
		if (n_set > 0) {
			aff = isl_aff_set_coefficient_si(aff, isl_dim_in, 0, (int)s0);
		}
		aff = isl_aff_scale_down_val(aff, isl_val_int_from_si(ctx, den));
		/* floor */
		/* Use isl_local_space_add_div */
		/* Fallback: dump lifting of empty divs only if can't construct */
		isl_aff_free(aff);
		ls = isl_local_space_from_space(space);
		/* manually set div matrix via adding known using constraint path */
	}
	lift = isl_local_space_lifting(ls);
	require_ptr(lift, "lifting");
	printf("LIFT|%d|%d|%d\n",
		(int)isl_basic_map_dim(lift, isl_dim_in),
		(int)isl_basic_map_dim(lift, isl_dim_out),
		(int)isl_basic_map_n_inequality(lift));
	isl_basic_map_free(lift);
	isl_ctx_free(ctx);
	return 0;
}

static int run_hermite(int argc, char **argv) {
	/* HERMITE rows cols data... */
	isl_ctx *ctx;
	isl_mat *m, *h, *u, *q;
	int r, c, i, j, idx=2;
	if (argc < 4) return 2;
	r = (int)parse_long(argv[idx++]);
	c = (int)parse_long(argv[idx++]);
	ctx = isl_ctx_alloc();
	m = isl_mat_alloc(ctx, r, c);
	for (i=0;i<r;i++) for (j=0;j<c;j++)
		m = isl_mat_set_element_si(m, i, j, parse_long(argv[idx++]));
	h = isl_mat_left_hermite(isl_mat_copy(m), 0, &u, &q);
	require_ptr(h, "H");
	/* verify M*U=H and H*Q=M */
	{
		isl_mat *mu = isl_mat_product(isl_mat_copy(m), isl_mat_copy(u));
		isl_mat *hq = isl_mat_product(isl_mat_copy(h), isl_mat_copy(q));
		int ok1 = isl_mat_is_equal(mu, h);
		int ok2 = isl_mat_is_equal(hq, m);
		printf("HERMITE|%d|%d\n", ok1 == isl_bool_true, ok2 == isl_bool_true);
		isl_mat_free(mu); isl_mat_free(hq);
	}
	isl_mat_free(m); isl_mat_free(h); isl_mat_free(u); isl_mat_free(q);
	isl_ctx_free(ctx);
	return 0;
}

static int run_kernel(int argc, char **argv) {
	isl_ctx *ctx;
	isl_mat *m, *k, *prod;
	int r, c, i, j, idx=2, ok=1;
	if (argc < 4) return 2;
	r = (int)parse_long(argv[idx++]);
	c = (int)parse_long(argv[idx++]);
	ctx = isl_ctx_alloc();
	m = isl_mat_alloc(ctx, r, c);
	for (i=0;i<r;i++) for (j=0;j<c;j++)
		m = isl_mat_set_element_si(m, i, j, parse_long(argv[idx++]));
	k = isl_mat_right_kernel(isl_mat_copy(m));
	require_ptr(k, "K");
	prod = isl_mat_product(m, isl_mat_copy(k));
	for (i=0;i<isl_mat_rows(prod) && ok;i++)
		for (j=0;j<isl_mat_cols(prod);j++) {
			isl_val *v = isl_mat_get_element_val(prod, i, j);
			if (!isl_val_is_zero(v)) ok = 0;
			isl_val_free(v);
		}
	printf("KERNEL|%d|%d|%d\n", isl_mat_rows(k), isl_mat_cols(k), ok);
	isl_mat_free(k); isl_mat_free(prod);
	isl_ctx_free(ctx);
	return 0;
}



static void print_ls_divs(__isl_keep isl_local_space *ls) {
	unsigned i, j;
	isl_mat *div;
	if (!ls) exit(3);
	div = ls->div;
	printf("DIVS|%u|%u", (unsigned)div->n_row, (unsigned)div->n_col);
	for (i = 0; i < (unsigned)div->n_row; ++i) {
		putchar(';');
		for (j = 0; j < (unsigned)div->n_col; ++j) {
			if (j) putchar(',');
			printf("%ld", (long)isl_int_get_si(div->row[i][j]));
		}
	}
	putchar('\n');
}

static void print_bmap_constraints(__isl_keep isl_basic_map *bmap);

static isl_local_space *read_set_local_space(isl_ctx *ctx,
	unsigned nparam, unsigned nset, unsigned ndiv, char **argv, int *index)
{
	isl_local_space *ls;
	unsigned div, column;

	ls = isl_local_space_from_space(isl_space_set_alloc(ctx, nparam, nset));
	require_ptr(ls, "isl_local_space_from_space");
	for (div = 0; div < ndiv; ++div) {
		unsigned width = 2 + nparam + nset + div;
		long denominator = parse_long(argv[*index]);
		if (denominator == 0) {
			for (column = 0; column < width; ++column)
				if (parse_long(argv[*index + column]) != 0)
					exit(2);
			ls = isl_local_space_add_dims(ls, isl_dim_div, 1);
		} else {
			isl_vec *row = isl_vec_alloc(ctx, width);
			require_ptr(row, "isl_vec_alloc");
			for (column = 0; column < width; ++column)
				row = isl_vec_set_element_si(row, column,
					parse_long(argv[*index + column]));
			ls = isl_local_space_add_div(ls, row);
		}
		require_ptr(ls, "adding local division");
		*index += width;
	}
	return ls;
}

static int run_aff_nan_on_domain(int argc)
{
	isl_ctx *ctx;
	char *known[] = { "2", "0", "1" };
	char *unknown[] = { "0", "0", "0" };
	char *known_chain[] = { "2", "0", "1", "3", "0", "0", "1" };
	char *unknown_chain[] = { "0", "0", "0", "3", "0", "0", "1" };
	struct {
		unsigned ndiv;
		char **rows;
	} fixtures[] = {
		{ 0, NULL },
		{ 1, known },
		{ 1, unknown },
		{ 2, known_chain },
		{ 2, unknown_chain }
	};
	size_t fixture_count = sizeof(fixtures) / sizeof(fixtures[0]);
	isl_local_space *spaces[sizeof(fixtures) / sizeof(fixtures[0]) + 2];
	size_t i;

	if (argc != 2)
		return 2;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "isl_ctx_alloc");
	isl_options_set_on_error(ctx, ISL_ON_ERROR_CONTINUE);
	for (i = 0; i < fixture_count; ++i) {
		int index = 0;
		spaces[i] = read_set_local_space(ctx, 0, 1,
			fixtures[i].ndiv, fixtures[i].rows, &index);
	}
	spaces[i++] = isl_local_space_from_space(isl_space_params_alloc(ctx, 1));
	spaces[i] = isl_local_space_from_space(isl_space_alloc(ctx, 0, 1, 1));
	fputs("AFFNAN", stdout);
	for (i = 0; i < fixture_count + 2; ++i) {
		isl_aff *aff;

		require_ptr(spaces[i], "isl_local_space_from_space");
		aff = isl_aff_nan_on_domain(isl_local_space_copy(spaces[i]));
		if (!aff) {
			if (isl_ctx_last_error(ctx) != isl_error_invalid)
				exit(3);
			isl_ctx_reset_error(ctx);
			fputs("|0", stdout);
		} else {
			isl_local_space *domain = isl_aff_get_domain_local_space(aff);
			if (isl_aff_is_nan(aff) != isl_bool_true ||
			    isl_local_space_is_equal(domain, spaces[i]) != isl_bool_true)
				exit(3);
			isl_local_space_free(domain);
			isl_aff_free(aff);
			fputs("|1", stdout);
		}
		isl_local_space_free(spaces[i]);
	}
	putchar('\n');
	isl_ctx_free(ctx);
	return 0;
}

static int run_local_space_equal(int argc)
{
	isl_ctx *ctx;
	char *known[] = { "2", "0", "1" };
	char *different[] = { "3", "1", "1" };
	char *unknown[] = { "0", "0", "0" };
	char *unknown_chain[] = { "0", "0", "0", "3", "0", "0", "1" };
	char *known_chain[] = { "2", "0", "1", "3", "0", "0", "1" };
	struct {
		unsigned nset, ndiv;
		char **rows;
	} fixtures[] = {
		{ 1, 0, NULL },
		{ 1, 1, known },
		{ 1, 1, known },
		{ 1, 1, different },
		{ 1, 1, unknown },
		{ 1, 1, unknown },
		{ 1, 2, unknown_chain },
		{ 1, 2, unknown_chain },
		{ 1, 2, known_chain },
		{ 2, 0, NULL }
	};
	isl_local_space *spaces[sizeof(fixtures) / sizeof(fixtures[0])];
	size_t i, j;
	size_t count = sizeof(spaces) / sizeof(spaces[0]);

	if (argc != 2)
		return 2;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "isl_ctx_alloc");
	for (i = 0; i < count; ++i) {
		int index = 0;
		spaces[i] = read_set_local_space(ctx, 0, fixtures[i].nset,
			fixtures[i].ndiv, fixtures[i].rows, &index);
	}
	fputs("LSEQUAL", stdout);
	for (i = 0; i < count; ++i) {
		putchar('|');
		for (j = 0; j < count; ++j) {
			isl_bool equal = isl_local_space_is_equal(spaces[i], spaces[j]);
			if (equal < 0)
				exit(3);
			printf("%d", equal);
		}
	}
	putchar('\n');
	for (i = 0; i < count; ++i)
		isl_local_space_free(spaces[i]);
	isl_ctx_free(ctx);
	return 0;
}

static int run_local_space_intersect(int argc, char **argv)
{
	isl_ctx *ctx;
	isl_local_space *left, *right, *result;
	long nparam_long, nset_long, left_long, right_long, expected;
	unsigned nparam, nset, nleft, nright, div;
	int index;

	if (argc < 6)
		return 2;
	nparam_long = parse_long(argv[2]);
	nset_long = parse_long(argv[3]);
	left_long = parse_long(argv[4]);
	right_long = parse_long(argv[5]);
	if (nparam_long < 0 || nset_long < 0 || left_long < 0 ||
	    right_long < 0 || nparam_long > UINT_MAX ||
	    nset_long > UINT_MAX || left_long > UINT_MAX ||
	    right_long > UINT_MAX)
		return 2;
	nparam = (unsigned)nparam_long;
	nset = (unsigned)nset_long;
	nleft = (unsigned)left_long;
	nright = (unsigned)right_long;
	expected = 6;
	for (div = 0; div < nleft; ++div)
		expected += 2 + nparam + nset + div;
	for (div = 0; div < nright; ++div)
		expected += 2 + nparam + nset + div;
	if (argc != expected)
		return 2;

	ctx = isl_ctx_alloc();
	require_ptr(ctx, "ctx");
	index = 6;
	left = read_set_local_space(ctx, nparam, nset, nleft, argv, &index);
	right = read_set_local_space(ctx, nparam, nset, nright, argv, &index);
	if (!strcmp(argv[1], "LSMERGE")) {
		int *exp1 = calloc(nleft ? nleft : 1, sizeof(*exp1));
		int *exp2 = calloc(nright ? nright : 1, sizeof(*exp2));
		isl_mat *divs;
		require_ptr(exp1, "left expansion allocation");
		require_ptr(exp2, "right expansion allocation");
		divs = isl_merge_divs(left->div, right->div, exp1, exp2);
		require_ptr(divs, "isl_merge_divs");
		fputs("LSMERGE|", stdout);
		for (div = 0; div < nleft; ++div)
			printf("%s%d", div ? "," : "", exp1[div]);
		putchar('|');
		for (div = 0; div < nright; ++div)
			printf("%s%d", div ? "," : "", exp2[div]);
		putchar('\n');
		free(exp1);
		free(exp2);
		isl_mat_free(divs);
		isl_local_space_free(left);
		isl_local_space_free(right);
		isl_ctx_free(ctx);
		return 0;
	}
	result = isl_local_space_intersect(left, right);
	require_ptr(result, "isl_local_space_intersect");
	print_ls_divs(result);
	isl_local_space_free(result);
	isl_ctx_free(ctx);
	return 0;
}

static int run_local_space_extract(int argc, char **argv) {
	isl_ctx *ctx;
	isl_space *space;
	isl_local_space *ls;
	isl_basic_map *lift;
	long nparam_long, n_in_long, n_out_long, n_div_long, expected;
	unsigned nparam, n_in, n_out, n_div, i, j;
	int index;

	if (argc < 7)
		return 2;
	if (strcmp(argv[2], "domain") && strcmp(argv[2], "range"))
		return 2;
	nparam_long = parse_long(argv[3]);
	n_in_long = parse_long(argv[4]);
	n_out_long = parse_long(argv[5]);
	n_div_long = parse_long(argv[6]);
	if (nparam_long < 0 || n_in_long < 0 || n_out_long < 0 ||
	    n_div_long < 0 || nparam_long > UINT_MAX ||
	    n_in_long > UINT_MAX || n_out_long > UINT_MAX ||
	    n_div_long > UINT_MAX)
		return 2;
	nparam = (unsigned)nparam_long;
	n_in = (unsigned)n_in_long;
	n_out = (unsigned)n_out_long;
	n_div = (unsigned)n_div_long;
	expected = 7;
	for (i = 0; i < n_div; ++i)
		expected += 2 + nparam + n_in + n_out + i;
	if (argc != expected)
		return 2;

	ctx = isl_ctx_alloc();
	require_ptr(ctx, "ctx");
	space = isl_space_alloc(ctx, nparam, n_in, n_out);
	require_ptr(space, "isl_space_alloc");
	ls = isl_local_space_from_space(space);
	require_ptr(ls, "isl_local_space_from_space");
	index = 7;
	for (i = 0; i < n_div; ++i) {
		unsigned width = (unsigned)ls->div->n_col;
		long denominator = parse_long(argv[index]);
		if (denominator == 0) {
			for (j = 0; j < width; ++j)
				if (parse_long(argv[index + j]) != 0)
					return 2;
			ls = isl_local_space_add_dims(ls, isl_dim_div, 1);
		} else {
			isl_vec *row = isl_vec_alloc(ctx, width);
			require_ptr(row, "isl_vec_alloc");
			row = isl_vec_clr(row);
			for (j = 0; j < width; ++j)
				row = isl_vec_set_element_si(row, j,
					parse_long(argv[index + j]));
			ls = isl_local_space_add_div(ls, row);
		}
		require_ptr(ls, "adding local division");
		index += width;
	}

	if (!strcmp(argv[2], "domain"))
		ls = isl_local_space_domain(ls);
	else
		ls = isl_local_space_range(ls);
	require_ptr(ls, "extracting local space tuple");

	printf("LSEXTRACT|%ld|%ld|%ld|%u|%u",
		(long)isl_local_space_dim(ls, isl_dim_param),
		(long)isl_local_space_dim(ls, isl_dim_in),
		(long)isl_local_space_dim(ls, isl_dim_out),
		(unsigned)ls->div->n_row, (unsigned)ls->div->n_col);
	for (i = 0; i < (unsigned)ls->div->n_row; ++i) {
		putchar(';');
		for (j = 0; j < (unsigned)ls->div->n_col; ++j) {
			if (j)
				putchar(',');
			printf("%ld", (long)isl_int_get_si(ls->div->row[i][j]));
		}
	}
	putchar('\n');

	fputs("AFFS", stdout);
	for (i = 0; i < (unsigned)ls->div->n_row; ++i) {
		isl_aff *aff;
		if (!isl_local_space_div_is_known(ls, i))
			continue;
		aff = isl_local_space_get_div(ls, i);
		require_ptr(aff, "isl_local_space_get_div");
		printf(";%u,%u", i, (unsigned)aff->v->size);
		for (j = 0; j < (unsigned)aff->v->size; ++j)
			printf(",%ld", (long)isl_int_get_si(aff->v->el[j]));
		isl_aff_free(aff);
	}
	putchar('\n');

	lift = isl_local_space_lifting(isl_local_space_copy(ls));
	require_ptr(lift, "isl_local_space_lifting");
	print_bmap_constraints(lift);
	isl_basic_map_free(lift);
	isl_local_space_free(ls);
	isl_ctx_free(ctx);
	return 0;
}

static int run_basic_set_div(int argc, char **argv) {
	isl_ctx *ctx;
	isl_space *space;
	isl_local_space *local_space;
	isl_vec *division;
	isl_basic_set *basic_set;
	isl_aff *aff;
	unsigned i;
	int unknown_sibling;

	if (argc != 3)
		return 2;
	unknown_sibling = (int)parse_long(argv[2]);
	if (unknown_sibling != 0 && unknown_sibling != 1)
		return 2;

	ctx = isl_ctx_alloc();
	isl_options_set_on_error(ctx, ISL_ON_ERROR_CONTINUE);
	space = isl_space_set_alloc(ctx, 1, 2);
	local_space = isl_local_space_from_space(space);
	division = isl_vec_alloc(ctx, local_space->div->n_col);
	require_ptr(division, "isl_vec_alloc");
	division = isl_vec_clr(division);
	division = isl_vec_set_element_si(division, 0, 3);
	division = isl_vec_set_element_si(division, 1, 1);
	division = isl_vec_set_element_si(division, 2, 1);
	division = isl_vec_set_element_si(division, 3, 1);
	local_space = isl_local_space_add_div(local_space, division);
	require_ptr(local_space, "isl_local_space_add_div");
	if (unknown_sibling)
		local_space = isl_local_space_add_dims(local_space, isl_dim_div, 1);
	require_ptr(local_space, "isl_local_space_add_dims");

	basic_set = isl_basic_map_from_local_space(local_space);
	require_ptr(basic_set, "isl_basic_map_from_local_space");
	aff = isl_basic_set_get_div(basic_set, 0);
	if (!aff) {
		puts("ERR");
	} else {
		fputs("AFF", stdout);
		for (i = 0; i < aff->v->size; ++i)
			printf("|%ld", (long)isl_int_get_si(aff->v->el[i]));
		putchar('\n');
	}

	isl_aff_free(aff);
	isl_basic_set_free(basic_set);
	isl_ctx_free(ctx);
	return 0;
}

static int run_div_insert(int argc, char **argv) {
	/* DIVINSERT pos n */
	isl_ctx *ctx;
	isl_space *space;
	isl_local_space *ls;
	isl_vec *v;
	unsigned pos, n;
	if (argc != 4) return 2;
	pos = (unsigned)parse_long(argv[2]);
	n = (unsigned)parse_long(argv[3]);
	ctx = isl_ctx_alloc();
	space = isl_space_set_alloc(ctx, 0, 1);
	ls = isl_local_space_from_space(space);
	/* d0: den=2, cst=1, x=3 */
	v = isl_vec_alloc(ctx, ls->div->n_col);
	require_ptr(v, "vec");
	v = isl_vec_clr(v);
	v = isl_vec_set_element_si(v, 0, 2);
	v = isl_vec_set_element_si(v, 1, 1);
	v = isl_vec_set_element_si(v, 2, 3);
	ls = isl_local_space_add_div(ls, v);
	/* d1: den=3, cst=5, x=7, d0=11 */
	v = isl_vec_alloc(ctx, ls->div->n_col);
	require_ptr(v, "vec2");
	v = isl_vec_clr(v);
	v = isl_vec_set_element_si(v, 0, 3);
	v = isl_vec_set_element_si(v, 1, 5);
	v = isl_vec_set_element_si(v, 2, 7);
	v = isl_vec_set_element_si(v, 3, 11);
	ls = isl_local_space_add_div(ls, v);
	ls = isl_local_space_insert_dims(ls, isl_dim_div, pos, n);
	print_ls_divs(ls);
	isl_local_space_free(ls);
	isl_ctx_free(ctx);
	return 0;
}


static void print_bmap_constraints(__isl_keep isl_basic_map *bmap) {
	unsigned i, j;
	isl_size nparam, n_in, n_out, n_div, total;
	if (!bmap) exit(3);
	nparam = isl_basic_map_dim(bmap, isl_dim_param);
	n_in = isl_basic_map_dim(bmap, isl_dim_in);
	n_out = isl_basic_map_dim(bmap, isl_dim_out);
	n_div = isl_basic_map_dim(bmap, isl_dim_div);
	total = 1 + nparam + n_in + n_out + n_div;
	printf("BMAP|%d|%d|%d|%d|%u|%u", (int)nparam, (int)n_in, (int)n_out, (int)n_div,
		(unsigned)bmap->n_eq, (unsigned)bmap->n_ineq);
	for (i = 0; i < (unsigned)bmap->n_eq; ++i) {
		fputs(";E", stdout);
		for (j = 0; j < (unsigned)total; ++j)
			printf(",%ld", (long)isl_int_get_si(bmap->eq[i][j]));
	}
	for (i = 0; i < (unsigned)bmap->n_ineq; ++i) {
		fputs(";I", stdout);
		for (j = 0; j < (unsigned)total; ++j)
			printf(",%ld", (long)isl_int_get_si(bmap->ineq[i][j]));
	}
	putchar('\n');
}

static int run_relation_data(int argc) {
	isl_ctx *ctx;
	isl_basic_map *bmap;
	isl_local_space *local;
	int i, j, k;
	if (argc != 2) return 2;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "isl_ctx_alloc");
	bmap = isl_basic_map_alloc_space(isl_space_set_alloc(ctx, 1, 2), 8, 2, 3);
	require_ptr(bmap, "alloc basic relation");
	for (i = 0; i < 2; ++i) {
		k = isl_basic_map_alloc_equality(bmap);
		if (k != i) exit(3);
		isl_int_set_si(bmap->eq[i][0], 7 + i);
		for (j = 1; j < 4; ++j)
			isl_int_set_si(bmap->eq[i][j], i + j);
	}
	for (i = 0; i < 3; ++i) {
		k = isl_basic_map_alloc_inequality(bmap);
		if (k != i) exit(3);
		isl_int_set_si(bmap->ineq[i][0], 11 + i);
		for (j = 1; j < 4; ++j)
			isl_int_set_si(bmap->ineq[i][j], i + j);
	}
	isl_basic_map_inequality_to_equality(bmap, 1);
	for (i = 0; i < 5; ++i) {
		k = isl_basic_map_alloc_div(bmap);
		if (k != i) exit(3);
		isl_seq_clr(bmap->div[i], 6 + i);
		if (i % 2 == 0) {
			isl_int_set_si(bmap->div[i][0], 2);
			isl_int_set_si(bmap->div[i][1], 1);
			isl_int_set_si(bmap->div[i][2], 3);
			isl_int_set_si(bmap->div[i][4], 1);
			if (i > 0) isl_int_set_si(bmap->div[i][5 + i - 1], 1);
			isl_int_set_si(bmap->eq[0][4 + i], 9);
			isl_int_set_si(bmap->ineq[1][4 + i], -7);
		}
	}
	print_bmap_constraints(bmap);
	local = isl_basic_map_get_local_space(bmap);
	require_ptr(local, "basic relation local space");
	print_ls_divs(local);
	isl_local_space_free(local);
	isl_basic_map_free(bmap);
	isl_ctx_free(ctx);
	return 0;
}

static int run_empty_relation(int argc, char **argv) {
	isl_ctx *ctx;
	isl_space *space;
	isl_basic_map *bmap, *sibling;
	isl_constraint *constraint;
	isl_local_space *local;
	if (argc != 4) return 2;
	ctx = isl_ctx_alloc();
	if (!strcmp(argv[2], "params"))
		space = isl_space_params_alloc(ctx, 2);
	else if (!strcmp(argv[2], "zero"))
		space = isl_space_set_alloc(ctx, 0, 0);
	else if (!strcmp(argv[2], "set"))
		space = isl_space_set_alloc(ctx, 1, 2);
	else if (!strcmp(argv[2], "map"))
		space = isl_space_alloc(ctx, 1, 2, 2);
	else {
		isl_ctx_free(ctx);
		return 2;
	}
	bmap = isl_basic_map_empty(isl_space_copy(space));
	require_ptr(bmap, "empty basic relation");
	sibling = isl_basic_map_copy(bmap);
	local = isl_local_space_from_space(space);
	if (!strcmp(argv[3], "eq"))
		constraint = isl_constraint_alloc_equality(local);
	else
		constraint = isl_constraint_alloc_inequality(local);
	constraint = isl_constraint_set_constant_si(constraint, 2);
	bmap = isl_basic_map_add_constraint(bmap, constraint);
	require_ptr(bmap, "empty relation after constraint insertion");
	printf("EMPTY|%d|%d\n", isl_basic_map_plain_is_empty(bmap),
		bmap == sibling);
	print_bmap_constraints(bmap);
	isl_basic_map_free(sibling);
	isl_basic_map_free(bmap);
	isl_ctx_free(ctx);
	return 0;
}

static int run_relation_flags(int argc) {
	isl_ctx *ctx;
	isl_basic_map *bmap, *sibling;
	isl_map *map, *dup;
	if (argc != 2) return 2;
	ctx = isl_ctx_alloc();
	bmap = isl_basic_map_universe(isl_space_set_alloc(ctx, 0, 1));
	require_ptr(bmap, "universe basic relation");
	bmap->flags = ISL_BASIC_MAP_FINAL | ISL_BASIC_MAP_RATIONAL |
		ISL_BASIC_MAP_SORTED;
	bmap->sample = isl_vec_alloc(ctx, 2);
	bmap->sample = isl_vec_set_element_si(bmap->sample, 0, 1);
	bmap->sample = isl_vec_set_element_si(bmap->sample, 1, 0);
	sibling = isl_basic_map_copy(bmap);
	bmap = isl_basic_map_cow(bmap);
	require_ptr(bmap, "basic relation COW");
	printf("COW|%u|%u|%d|%d\n", bmap->flags, sibling->flags,
		bmap->sample != NULL, sibling->sample != NULL);
	isl_basic_map_free(sibling);
	bmap->flags |= ISL_BASIC_MAP_FINAL;
	bmap = isl_basic_map_cow(bmap);
	require_ptr(bmap, "unique basic relation COW");
	printf("UNIQUE|%u|%d\n", bmap->flags, bmap->sample != NULL);

	map = isl_map_from_basic_map(bmap);
	require_ptr(map, "map from basic relation");
	map->cached_simple_hull[0] = isl_basic_map_copy(map->p[0]);
	map->cached_simple_hull[1] = isl_basic_map_copy(map->p[0]);
	dup = isl_map_dup(map);
	require_ptr(dup, "duplicate map");
	printf("HULL|%d%d|%d%d\n", dup->cached_simple_hull[0] != NULL,
		dup->cached_simple_hull[1] != NULL, map->cached_simple_hull[0] != NULL,
		map->cached_simple_hull[1] != NULL);
	isl_map_free(dup);
	map = isl_map_cow(map);
	require_ptr(map, "unique map COW");
	printf("UNIQUEHULL|%d%d\n", map->cached_simple_hull[0] != NULL,
		map->cached_simple_hull[1] != NULL);
	isl_map_free(map);

	/* Dimension transforms invalidate the same coordinate-dependent facts
	 * as a Rust coordinate permutation. */
	bmap = isl_basic_map_universe(isl_space_set_alloc(ctx, 0, 1));
	bmap->flags = (1u << 9) - 1;
	bmap = isl_basic_map_transform_dims(bmap, isl_dim_out, 0,
		isl_mat_identity(ctx, 1));
	require_ptr(bmap, "transform basic relation");
	printf("TRANSFORM|%u\n", bmap->flags);
	isl_basic_map_free(bmap);

	bmap = isl_basic_map_alloc_space(isl_space_set_alloc(ctx, 0, 1), 1, 1, 1);
	require_ptr(bmap, "raw relation allocation");
	if (isl_basic_map_alloc_inequality(bmap) != 0) exit(3);
	bmap->flags = ((1u << 9) - 1) & ~ISL_BASIC_MAP_FINAL;
	isl_basic_map_inequality_to_equality(bmap, 0);
	printf("PROMOTE|%u\n", bmap->flags);
	bmap->flags = ((1u << 9) - 1) & ~ISL_BASIC_MAP_FINAL;
	if (isl_basic_map_alloc_div(bmap) != 0) exit(3);
	printf("DIV|%u\n", bmap->flags);
	isl_basic_map_free(bmap);
	isl_ctx_free(ctx);
	return 0;
}

static int run_lift_dump(int argc, char **argv) {
	/* LIFTDUMP kind: 0=zero-div set(0,2); 1=one known; 2=two known with dep; 3=unknown+known */
	isl_ctx *ctx;
	isl_space *space;
	isl_local_space *ls;
	isl_basic_map *lift;
	isl_vec *v;
	int kind;
	if (argc != 3) return 2;
	kind = (int)parse_long(argv[2]);
	ctx = isl_ctx_alloc();
	if (kind == 0) {
		space = isl_space_set_alloc(ctx, 0, 2);
		ls = isl_local_space_from_space(space);
	} else if (kind == 1) {
		space = isl_space_set_alloc(ctx, 0, 1);
		ls = isl_local_space_from_space(space);
		v = isl_vec_alloc(ctx, ls->div->n_col);
		v = isl_vec_clr(v);
		v = isl_vec_set_element_si(v, 0, 2);
		v = isl_vec_set_element_si(v, 1, 1);
		v = isl_vec_set_element_si(v, 2, 3);
		ls = isl_local_space_add_div(ls, v);
	} else if (kind == 2) {
		space = isl_space_set_alloc(ctx, 0, 1);
		ls = isl_local_space_from_space(space);
		v = isl_vec_alloc(ctx, ls->div->n_col);
		v = isl_vec_clr(v);
		v = isl_vec_set_element_si(v, 0, 2);
		v = isl_vec_set_element_si(v, 1, 1);
		v = isl_vec_set_element_si(v, 2, 3);
		ls = isl_local_space_add_div(ls, v);
		v = isl_vec_alloc(ctx, ls->div->n_col);
		v = isl_vec_clr(v);
		v = isl_vec_set_element_si(v, 0, 3);
		v = isl_vec_set_element_si(v, 1, 5);
		v = isl_vec_set_element_si(v, 2, 7);
		v = isl_vec_set_element_si(v, 3, 11);
		ls = isl_local_space_add_div(ls, v);
	} else {
		space = isl_space_set_alloc(ctx, 1, 1);
		ls = isl_local_space_from_space(space);
		/* unknown div via zero den row through insert */
		ls = isl_local_space_add_dims(ls, isl_dim_div, 1);
		v = isl_vec_alloc(ctx, ls->div->n_col);
		v = isl_vec_clr(v);
		v = isl_vec_set_element_si(v, 0, 4);
		v = isl_vec_set_element_si(v, 1, 2); /* cst */
		v = isl_vec_set_element_si(v, 2, 1); /* param */
		v = isl_vec_set_element_si(v, 3, 5); /* set */
		/* local0 unknown stays 0 */
		ls = isl_local_space_add_div(ls, v);
	}
	lift = isl_local_space_lifting(ls);
	print_bmap_constraints(lift);
	isl_basic_map_free(lift);
	isl_ctx_free(ctx);
	return 0;
}

static isl_space *named_set_space(isl_ctx *ctx, unsigned nparam,
	unsigned n_set, const char *tuple, const char *prefix,
	unsigned parameter_style) {
	isl_space *space;
	unsigned i;
	char name[32];

	space = isl_space_set_alloc(ctx, nparam, n_set);
	require_ptr(space, "isl_space_set_alloc");
	space = isl_space_set_tuple_name(space, isl_dim_set, tuple);
	if (parameter_style != 2) {
		for (i = 0; i < nparam; ++i) {
			unsigned label = parameter_style == 1 ?
				nparam - 1 - i : i;
			snprintf(name, sizeof(name), "p%u", label);
			space = isl_space_set_dim_name(space, isl_dim_param,
				i, name);
		}
	}
	for (i = 0; i < n_set; ++i) {
		snprintf(name, sizeof(name), "%s%u", prefix, i);
		space = isl_space_set_dim_name(space, isl_dim_set, i, name);
	}
	require_ptr(space, "naming set space");
	return space;
}

static isl_space *anonymous_metadata_set_space(isl_ctx *ctx,
	unsigned n_set, unsigned identity_offset) {
	static char identities[32];
	isl_space *space;
	unsigned i;

	if (identity_offset + n_set >= sizeof(identities))
		exit(3);
	space = isl_space_set_alloc(ctx, 0, n_set);
	require_ptr(space, "isl_space_set_alloc");
	space = isl_space_set_tuple_id(space, isl_dim_set,
		isl_id_alloc(ctx, NULL, &identities[identity_offset]));
	for (i = 0; i < n_set; ++i)
		space = isl_space_set_dim_id(space, isl_dim_set, i,
			isl_id_alloc(ctx, NULL,
				&identities[identity_offset + 1 + i]));
	require_ptr(space, "anonymous metadata set space");
	return space;
}

static int run_multi_from_range(int argc, char **argv) {
	isl_ctx *ctx;
	isl_space *space;
	isl_size n, i;
	unsigned nparam, first, parameter_style;
	long second;

	if (argc != 7)
		return 2;
	nparam = (unsigned)parse_long(argv[3]);
	first = (unsigned)parse_long(argv[4]);
	second = parse_long(argv[5]);
	parameter_style = (unsigned)parse_long(argv[6]);
	if (parameter_style > 2)
		return 2;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "ctx");
	space = named_set_space(ctx, nparam, first,
		second < 0 ? "R" : "B", second < 0 ? "r" : "b",
		parameter_style);
	if (second >= 0) {
		isl_space *right = named_set_space(ctx, nparam,
			(unsigned)second, "C", "c", parameter_style);
		space = isl_space_product(space, right);
		require_ptr(space, "isl_space_product");
	}
	n = isl_space_dim(space, isl_dim_set);
	if (n < 0)
		return 3;

	if (!strcmp(argv[2], "val")) {
		isl_val_list *list = isl_val_list_alloc(ctx, (int)n);
		isl_multi_val *multi;
		for (i = 0; i < n; ++i)
			list = isl_val_list_add(list,
				isl_val_int_from_si(ctx, (long)i + 1));
		multi = isl_multi_val_from_val_list(space, list);
		require_ptr(multi, "isl_multi_val_from_val_list");
		multi = isl_multi_val_from_range(multi);
		require_ptr(multi, "isl_multi_val_from_range");
		space = isl_multi_val_get_space(multi);
		printf("MULTIFROM|val|%d|",
			isl_space_range_is_wrapping(space) == isl_bool_true);
		print_space(space);
		putchar('|');
		for (i = 0; i < n; ++i) {
			isl_val *value = isl_multi_val_get_at(multi, (int)i);
			if (i)
				putchar(',');
			print_val_token(value);
			isl_val_free(value);
		}
		putchar('\n');
		isl_space_free(space);
		isl_multi_val_free(multi);
	} else if (!strcmp(argv[2], "id")) {
		isl_id_list *list = isl_id_list_alloc(ctx, (int)n);
		isl_multi_id *multi;
		char name[32];
		for (i = 0; i < n; ++i) {
			snprintf(name, sizeof(name), "id%ld", (long)i);
			list = isl_id_list_add(list, isl_id_alloc(ctx, name, NULL));
		}
		multi = isl_multi_id_from_id_list(space, list);
		require_ptr(multi, "isl_multi_id_from_id_list");
		multi = isl_multi_id_from_range(multi);
		require_ptr(multi, "isl_multi_id_from_range");
		space = isl_multi_id_get_space(multi);
		printf("MULTIFROM|id|%d|",
			isl_space_range_is_wrapping(space) == isl_bool_true);
		print_space(space);
		putchar('|');
		for (i = 0; i < n; ++i) {
			isl_id *id = isl_multi_id_get_at(multi, (int)i);
			if (i)
				putchar(',');
			print_name(isl_id_get_name(id));
			isl_id_free(id);
		}
		putchar('\n');
		isl_space_free(space);
		isl_multi_id_free(multi);
	} else {
		isl_space_free(space);
		isl_ctx_free(ctx);
		return 2;
	}
	isl_ctx_free(ctx);
	return 0;
}

static void print_space_tree(__isl_keep isl_space *space);

static void print_tree_dimensions(__isl_keep isl_space *space,
	enum isl_dim_type type) {
	isl_size count = isl_space_dim(space, type);
	isl_size i;

	printf("%ld[", (long)count);
	for (i = 0; i < count; ++i) {
		if (i)
			putchar(',');
		print_name(isl_space_get_dim_name(space, type, (unsigned)i));
	}
	putchar(']');
	fputs("I[", stdout);
	for (i = 0; i < count; ++i) {
		if (i)
			putchar(',');
		printf("%d", isl_space_has_dim_id(space, type, (unsigned)i)
			== isl_bool_true);
	}
	putchar(']');
}

static void print_tree_tuple(__isl_keep isl_space *space,
	enum isl_dim_type type) {
	int nested = type == isl_dim_in ? 0 : 1;

	fputs("T[", stdout);
	print_name(isl_space_get_tuple_name(space, type));
	printf("]I%dD", isl_space_has_tuple_id(space, type)
		== isl_bool_true);
	print_tree_dimensions(space, type);
	fputs("N[", stdout);
	if (space->nested[nested])
		print_space_tree(space->nested[nested]);
	else
		putchar('-');
	putchar(']');
}

static void print_space_tree(__isl_keep isl_space *space) {
	if (isl_space_is_set(space) == isl_bool_true) {
		fputs("S{P", stdout);
		print_tree_dimensions(space, isl_dim_param);
		fputs(";S{", stdout);
		print_tree_tuple(space, isl_dim_set);
		fputs("}}", stdout);
	} else {
		fputs("M{P", stdout);
		print_tree_dimensions(space, isl_dim_param);
		fputs(";I{", stdout);
		print_tree_tuple(space, isl_dim_in);
		fputs("};O{", stdout);
		print_tree_tuple(space, isl_dim_out);
		fputs("}}", stdout);
	}
}

static int run_local_space_flatten_range(int argc, char **argv) {
	isl_ctx *ctx;
	isl_space *space, *inner, *domain, *range;
	isl_local_space *local_space;
	isl_vec *division;
	isl_bool is_set;
	isl_size size;
	const char *operation;
	int column;

	if (argc != 3)
		return 2;
	operation = argv[2];
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "ctx");
	if (!strcmp(operation, "set_range")) {
		space = isl_space_wrap(named_map_space(ctx, 1, 1, 2));
		space = isl_space_set_tuple_name(space, isl_dim_set, "Wrapped");
	} else if (!strcmp(operation, "set_range_zero")) {
		space = isl_space_wrap(named_map_space(ctx, 0, 0, 0));
		space = isl_space_set_tuple_name(space, isl_dim_set, "ZeroWrap");
	} else if (!strcmp(operation, "map_domain")) {
		inner = named_map_space(ctx, 1, 1, 2);
		range = isl_space_range(isl_space_copy(inner));
		domain = isl_space_wrap(inner);
		domain = isl_space_set_tuple_name(domain, isl_dim_set,
			"OuterDomain");
		range = isl_space_set_tuple_name(range, isl_dim_set,
			"OuterRange");
		space = isl_space_map_from_domain_and_range(domain, range);
	} else if (!strcmp(operation, "map_range")) {
		inner = named_map_space(ctx, 1, 2, 1);
		domain = isl_space_domain(isl_space_copy(inner));
		range = isl_space_wrap(inner);
		domain = isl_space_set_tuple_name(domain, isl_dim_set,
			"OuterDomain");
		range = isl_space_set_tuple_name(range, isl_dim_set,
			"OuterRange");
		space = isl_space_map_from_domain_and_range(domain, range);
	} else if (!strcmp(operation, "map_domain_both") ||
	    !strcmp(operation, "map_range_both")) {
		inner = named_map_space(ctx, 2, 1, 1);
		domain = isl_space_wrap(isl_space_copy(inner));
		range = isl_space_wrap(inner);
		domain = isl_space_set_tuple_name(domain, isl_dim_set,
			"DomainWrap");
		range = isl_space_set_tuple_name(range, isl_dim_set,
			"RangeWrap");
		space = isl_space_map_from_domain_and_range(domain, range);
	} else if (!strcmp(operation, "project_params")) {
		space = named_map_space(ctx, 2, 1, 2);
	} else {
		isl_ctx_free(ctx);
		return 2;
	}
	require_ptr(space, "local-space flatten fixture");
	is_set = isl_space_is_set(space);
	if (is_set == isl_bool_true)
		size = 2 + isl_space_dim(space, isl_dim_param) +
			isl_space_dim(space, isl_dim_set);
	else
		size = 2 + isl_space_dim(space, isl_dim_param) +
			isl_space_dim(space, isl_dim_in) +
			isl_space_dim(space, isl_dim_out);
	if (is_set < 0 || size < 0) {
		isl_space_free(space);
		isl_ctx_free(ctx);
		return 3;
	}
	local_space = isl_local_space_from_space(space);
	require_ptr(local_space, "isl_local_space_from_space");
	division = isl_vec_alloc(ctx, (unsigned)size);
	require_ptr(division, "isl_vec_alloc");
	for (column = 0; column < size; ++column) {
		long value = size == 2 ? 1 : column == 0 ? 2 : 2 * column + 1;
		division = isl_vec_set_element_si(division, column, value);
	}
	local_space = isl_local_space_add_div(local_space, division);
	require_ptr(local_space, "isl_local_space_add_div");
	if (!strcmp(operation, "project_params"))
		local_space = isl_local_space_drop_dims(local_space,
			isl_dim_param, 0, 2);
	else if (strstr(operation, "domain"))
		local_space = isl_local_space_flatten_domain(local_space);
	else
		local_space = isl_local_space_flatten_range(local_space);
	require_ptr(local_space, "isl_local_space flatten");
	space = isl_local_space_get_space(local_space);
	require_ptr(space, "isl_local_space_get_space");
	fputs("LSFLAT|", stdout);
	print_space_tree(space);
	putchar('\n');
	print_ls_divs(local_space);
	isl_space_free(space);
	isl_local_space_free(local_space);
	isl_ctx_free(ctx);
	return 0;
}

static int run_local_space_align(int argc, char **argv) {
	isl_ctx *ctx;
	isl_space *space, *model;
	isl_local_space *local_space;
	isl_reordering *reordering;
	isl_vec *division;

	(void)argv;
	if (argc != 2)
		return 2;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "ctx");
	space = named_set_space(ctx, 2, 1, "S", "s", 0);
	local_space = isl_local_space_from_space(space);
	require_ptr(local_space, "isl_local_space_from_space");
	division = isl_vec_alloc(ctx, 5);
	require_ptr(division, "isl_vec_alloc");
	division = isl_vec_set_element_si(division, 0, 1);
	division = isl_vec_set_element_si(division, 1, 0);
	division = isl_vec_set_element_si(division, 2, 2);
	division = isl_vec_set_element_si(division, 3, 3);
	division = isl_vec_set_element_si(division, 4, 4);
	local_space = isl_local_space_add_div(local_space, division);
	require_ptr(local_space, "isl_local_space_add_div");

	model = isl_space_params_alloc(ctx, 3);
	model = isl_space_set_dim_name(model, isl_dim_param, 0, "p1");
	model = isl_space_set_dim_name(model, isl_dim_param, 1, "p0");
	model = isl_space_set_dim_name(model, isl_dim_param, 2, "p2");
	require_ptr(model, "parameter alignment model");
	space = isl_local_space_get_space(local_space);
	require_ptr(space, "isl_local_space_get_space");
	reordering = isl_parameter_alignment_reordering(space, model);
	require_ptr(reordering, "isl_parameter_alignment_reordering");
	reordering = isl_reordering_extend(reordering, 1);
	require_ptr(reordering, "isl_reordering_extend");
	local_space = isl_local_space_realign(local_space, reordering);
	require_ptr(local_space, "isl_local_space_realign");
	isl_space_free(space);
	isl_space_free(model);

	space = isl_local_space_get_space(local_space);
	require_ptr(space, "aligned local space");
	fputs("LSALIGN|", stdout);
	print_space_tree(space);
	putchar('\n');
	print_ls_divs(local_space);
	isl_space_free(space);
	isl_local_space_free(local_space);
	isl_ctx_free(ctx);
	return 0;
}

static int run_local_space_move(int argc, char **argv) {
	isl_ctx *ctx;
	isl_space *space;
	isl_local_space *local_space;
	isl_vec *division;
	enum isl_dim_type destination, source;
	long destination_position, source_position, count;
	int column;
	const long values[] = {
		1, 100, 200, 201, 202, 300, 301, 302, 400, 401, 402
	};

	if (argc != 7)
		return 2;
	destination = dim_type(parse_long(argv[2]));
	destination_position = parse_long(argv[3]);
	source = dim_type(parse_long(argv[4]));
	source_position = parse_long(argv[5]);
	count = parse_long(argv[6]);
	if (destination_position < 0 || source_position < 0 || count < 0 ||
	    destination_position > UINT_MAX || source_position > UINT_MAX ||
	    count > UINT_MAX)
		return 2;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "ctx");
	local_space = isl_local_space_from_space(named_map_space(ctx, 3, 3, 3));
	require_ptr(local_space, "isl_local_space_from_space");
	division = isl_vec_alloc(ctx, 11);
	require_ptr(division, "isl_vec_alloc");
	for (column = 0; column < 11; ++column)
		division = isl_vec_set_element_si(division, column, values[column]);
	local_space = isl_local_space_add_div(local_space, division);
	require_ptr(local_space, "isl_local_space_add_div");
	local_space = isl_local_space_move_dims(local_space,
		destination, (unsigned)destination_position,
		source, (unsigned)source_position, (unsigned)count);
	require_ptr(local_space, "isl_local_space_move_dims");
	space = isl_local_space_get_space(local_space);
	require_ptr(space, "isl_local_space_get_space");
	fputs("LSMOVE|", stdout);
	print_space_tree(space);
	putchar('\n');
	print_ls_divs(local_space);
	isl_space_free(space);
	isl_local_space_free(local_space);
	isl_ctx_free(ctx);
	return 0;
}

static int run_params_space(void) {
	isl_ctx *ctx = isl_ctx_alloc();
	isl_space *params = isl_space_set_dim_name(
		isl_space_set_dim_name(isl_space_params_alloc(ctx, 2),
			isl_dim_param, 0, "p"), isl_dim_param, 1, "q");
	isl_space *other = isl_space_params_alloc(ctx, 1);
	isl_space *proper = isl_space_set_from_params(isl_space_copy(params));
	isl_space *spaces[] = {
		isl_space_unit(ctx),
		isl_space_copy(params),
		isl_space_copy(proper),
		isl_space_insert_dims(isl_space_copy(params), isl_dim_param, 1, 1),
		isl_space_insert_dims(isl_space_copy(params), isl_dim_set, 0, 2),
		isl_space_insert_dims(isl_space_copy(params), isl_dim_set, 0, 0),
		isl_space_drop_dims(isl_space_copy(params), isl_dim_set, 0, 0),
		isl_space_move_dims(isl_space_copy(params), isl_dim_set, 0,
			isl_dim_param, 0, 1),
		isl_space_set_tuple_name(isl_space_copy(params), isl_dim_set, "Z"),
		isl_space_set_tuple_id(isl_space_copy(params), isl_dim_set,
			isl_id_alloc(ctx, "ID", NULL)),
		isl_space_reset_tuple_id(isl_space_copy(params), isl_dim_set),
		isl_space_from_domain(isl_space_copy(params)),
	};
	size_t i;
	printf("TUPLES|%d%d%d%d%d\n", isl_space_has_equal_tuples(params, other),
		isl_space_has_equal_tuples(params, proper),
		isl_space_tuple_is_equal(params, isl_dim_set, other, isl_dim_set),
		isl_space_tuple_is_equal(params, isl_dim_set, proper, isl_dim_set),
		isl_space_get_tuple_hash(params) == isl_space_get_tuple_hash(other));
	for (i = 0; i < sizeof(spaces) / sizeof(spaces[0]); ++i) {
		isl_space *space = spaces[i];
		require_ptr(space, "parameter space operation");
		printf("%d%d%d|%ld|%ld|", isl_space_is_set(space),
			isl_space_is_params(space), isl_space_is_map(space),
			(long)isl_space_dim(space, isl_dim_param),
			(long)isl_space_dim(space, isl_dim_set));
		if (isl_space_is_params(space))
			puts("-");
		else {
			print_space_tree(space);
			putchar('\n');
		}
		isl_space_free(space);
	}
	isl_space_free(params);
	isl_space_free(other);
	isl_space_free(proper);
	isl_ctx_free(ctx);
	return 0;
}

static int run_parameter_domains(void) {
	isl_ctx *ctx = isl_ctx_alloc();
	isl_space *params = isl_space_set_dim_name(
		isl_space_set_dim_name(isl_space_params_alloc(ctx, 2),
			isl_dim_param, 0, "p"), isl_dim_param, 1, "q");
	isl_basic_set *basic = isl_basic_set_universe(isl_space_copy(params));
	isl_set *set = isl_set_from_basic_set(isl_basic_set_copy(basic));
	isl_union_set *uset = isl_union_set_from_set(isl_set_copy(set));
	isl_set *proper = isl_set_universe(isl_space_set_from_params(isl_space_copy(params)));
	isl_union_set *mixed = isl_union_set_add_set(isl_union_set_copy(uset), proper);
	isl_space *basic_space = isl_basic_set_get_space(basic);
	isl_point *point = isl_point_zero(isl_space_copy(params));
	isl_aff *aff = isl_aff_var_on_domain(isl_local_space_from_space(isl_space_copy(params)),
		isl_dim_param, 1);
	isl_space *point_space;
	isl_space *aff_space;
	isl_union_pw_aff *upa;
	isl_multi_union_pw_aff *mupa;
	isl_union_set *explicit_domain;
	isl_schedule_constraints *sc;
	isl_set *context;
	isl_ast_build *build;
	isl_set *ast_domain;

	require_ptr(params, "parameter space");
	require_ptr(basic, "parameter basic set");
	require_ptr(set, "parameter set");
	require_ptr(uset, "parameter union set");
	require_ptr(mixed, "mixed parameter and proper set union");
	printf("SET|%d|%d|%d|%ld|%d|%ld|%ld\n",
		isl_space_is_equal(params, basic_space), isl_basic_set_is_universe(basic),
		isl_set_is_params(set), (long)isl_set_n_basic_set(set),
		isl_union_set_is_params(uset), (long)isl_union_set_n_set(uset),
		(long)isl_union_set_n_set(mixed));
	point = isl_point_set_coordinate_val(point, isl_dim_param, 0, isl_val_int_from_si(ctx, 2));
	point = isl_point_set_coordinate_val(point, isl_dim_param, 1, isl_val_int_from_si(ctx, -3));
	require_ptr(point, "point in parameter space");
	point_space = isl_point_get_space(point);
	printf("POINT|%d|", isl_space_is_equal(params, point_space));
	print_val(isl_point_get_coordinate_val(point, isl_dim_param, 0));
	putchar('|');
	print_val(isl_point_get_coordinate_val(point, isl_dim_param, 1));
	putchar('\n');
	aff = isl_aff_set_constant_si(aff, 5);
	require_ptr(aff, "affine on parameter space");
	aff_space = isl_aff_get_domain_space(aff);
	printf("AFF|%d|", isl_space_is_equal(params, aff_space));
	print_val(isl_aff_get_constant_val(aff));
	putchar('|');
	print_val(isl_aff_get_coefficient_val(aff, isl_dim_param, 0));
	putchar('|');
	print_val(isl_aff_get_coefficient_val(aff, isl_dim_param, 1));
	putchar('\n');

	upa = isl_union_pw_aff_read_from_str(ctx, "[p, q] -> { S[i] -> [(i + p)] }");
	mupa = isl_multi_union_pw_aff_from_union_pw_aff(upa);
	mupa = isl_multi_union_pw_aff_drop_dims(mupa, isl_dim_set, 0, 1);
	require_ptr(mupa, "multi union affine drop output dimensions");
	printf("MULTI|%ld|", (long)isl_multi_union_pw_aff_size(mupa));
	explicit_domain = isl_multi_union_pw_aff_domain(mupa);
	require_ptr(explicit_domain, "explicit domain");
	printf("%d|%d\n", isl_union_set_is_params(explicit_domain),
		isl_union_set_is_equal(explicit_domain, uset));

	sc = isl_schedule_constraints_on_domain(isl_union_set_copy(mixed));
	require_ptr(sc, "schedule constraints");
	context = isl_schedule_constraints_get_context(sc);
	require_ptr(context, "schedule parameter context");
	printf("SCHEDULE|%d|%d\n", isl_set_is_params(context), isl_set_is_equal(context, set));
	build = isl_ast_build_from_context(isl_set_copy(set));
	require_ptr(build, "AST build from parameter context");
	ast_domain = isl_ast_build_get_domain(build);
	require_ptr(ast_domain, "AST build domain");
	printf("AST|%ld|%d\n", (long)isl_ast_build_get_depth(build), isl_set_is_equal(ast_domain, set));

	isl_set_free(ast_domain);
	isl_ast_build_free(build);
	isl_set_free(context);
	isl_schedule_constraints_free(sc);
	isl_union_set_free(explicit_domain);
	isl_space_free(aff_space);
	isl_aff_free(aff);
	isl_space_free(point_space);
	isl_point_free(point);
	isl_space_free(basic_space);
	isl_union_set_free(mixed);
	isl_union_set_free(uset);
	isl_set_free(set);
	isl_basic_set_free(basic);
	isl_space_free(params);
	isl_ctx_free(ctx);
	return 0;
}

static isl_stat print_parameter_term(isl_term *term, void *user) {
	(void)user;
	printf("TERM|%ld|%ld|%ld|%ld|", (long)isl_term_dim(term, isl_dim_param),
		(long)isl_term_dim(term, isl_dim_set), (long)isl_term_get_exp(term, isl_dim_param, 0),
		(long)isl_term_get_exp(term, isl_dim_param, 1));
	print_val(isl_term_get_coefficient_val(term));
	putchar('\n');
	isl_term_free(term);
	return isl_stat_ok;
}

static int run_parameter_polynomial(void) {
	isl_ctx *ctx = isl_ctx_alloc();
	isl_space *params = isl_space_params_alloc(ctx, 2);
	isl_qpolynomial *constant = isl_qpolynomial_val_on_domain(isl_space_copy(params), isl_val_int_from_si(ctx, 3));
	isl_qpolynomial *variable = isl_qpolynomial_var_on_domain(isl_space_copy(params), isl_dim_param, 1);
	isl_space *constant_space = isl_qpolynomial_get_domain_space(constant);
	isl_space *variable_space = isl_qpolynomial_get_domain_space(variable);
	isl_stat result;
	printf("POLY|%d|%d|", isl_space_is_equal(constant_space, params),
		isl_space_is_equal(variable_space, params));
	print_val(isl_qpolynomial_get_constant_val(constant));
	putchar('\n');
	result = isl_qpolynomial_foreach_term(variable, &print_parameter_term, NULL);
	isl_space_free(constant_space);
	isl_space_free(variable_space);
	isl_qpolynomial_free(constant);
	isl_qpolynomial_free(variable);
	isl_space_free(params);
	isl_ctx_free(ctx);
	return result < 0 ? 3 : 0;
}

static isl_stat print_vertex_activity_domain(isl_vertex *vertex, void *user) {
	isl_basic_set *domain = isl_vertex_get_domain(vertex);
	isl_space *space = isl_basic_set_get_space(domain);
	printf("VERTEX|%d\n", isl_space_is_equal(space, user));
	isl_space_free(space);
	isl_basic_set_free(domain);
	isl_vertex_free(vertex);
	return isl_stat_ok;
}

static isl_stat print_cell_activity_domain(isl_cell *cell, void *user) {
	isl_basic_set *domain = isl_cell_get_domain(cell);
	isl_space *space = isl_basic_set_get_space(domain);
	printf("CELL|%d\n", isl_space_is_equal(space, user));
	isl_space_free(space);
	isl_basic_set_free(domain);
	isl_cell_free(cell);
	return isl_stat_ok;
}

static int run_parameter_vertex_domains(void) {
	isl_ctx *ctx = isl_ctx_alloc();
	isl_basic_set *source = isl_basic_set_read_from_str(ctx, "[p] -> { [x] : x = p }");
	isl_space *params = isl_space_params(isl_basic_set_get_space(source));
	isl_vertices *vertices = isl_basic_set_compute_vertices(source);
	isl_stat result;
	require_ptr(vertices, "vertices on parametric singleton");
	result = isl_vertices_foreach_vertex(vertices, &print_vertex_activity_domain, params);
	if (result >= 0)
		result = isl_vertices_foreach_cell(vertices, &print_cell_activity_domain, params);
	isl_vertices_free(vertices);
	isl_space_free(params);
	isl_basic_set_free(source);
	isl_ctx_free(ctx);
	return result < 0 ? 3 : 0;
}

static void print_fixed_box_fixture(isl_fixed_box *box) {
	isl_multi_aff *offset;
	isl_multi_val *size;
	isl_space *offset_space, *size_space, *expected;
	isl_val *extent;
	require_ptr(box, "fixed box fixture");
	offset = isl_fixed_box_get_offset(box);
	size = isl_fixed_box_get_size(box);
	offset_space = isl_multi_aff_get_space(offset);
	size_space = isl_multi_val_get_space(size);
	expected = isl_space_drop_all_params(isl_space_range(
		isl_space_copy(offset_space)));
	extent = isl_multi_val_get_at(size, 0);
	printf("BOX|%d,%d,%ld,%ld,%d,", isl_fixed_box_is_valid(box),
		isl_space_is_map(offset_space),
		(long)isl_space_dim(offset_space, isl_dim_param),
		(long)isl_space_dim(size_space, isl_dim_param),
		isl_space_is_equal(expected, size_space));
	print_val_token(extent);
	putchar('\n');
	isl_val_free(extent);
	isl_space_free(expected);
	isl_space_free(offset_space);
	isl_space_free(size_space);
	isl_multi_aff_free(offset);
	isl_multi_val_free(size);
	isl_fixed_box_free(box);
}

static void print_derived_cell(isl_cell *cell, const char *label) {
	isl_basic_set *domain = isl_cell_get_domain(cell);
	isl_space *space = isl_basic_set_get_space(domain);
	int i, valid_ids = 1;
	for (i = 0; i < cell->n_vertices; ++i) {
		int j;
		if (cell->ids[i] < 0 || cell->ids[i] >= cell->vertices->n_vertices)
			valid_ids = 0;
		for (j = 0; j < i; ++j)
			if (cell->ids[i] == cell->ids[j])
				valid_ids = 0;
	}
	printf("%s|%d,%d,%d,%d\n", label,
		isl_space_is_params(space), isl_basic_set_is_rational(domain),
		cell->n_vertices, valid_ids);
	isl_space_free(space);
	isl_basic_set_free(domain);
}

static isl_stat print_derived_chamber(isl_cell *cell, void *user) {
	(void)user;
	print_derived_cell(cell, "CELL");
	isl_cell_free(cell);
	return isl_stat_ok;
}

static isl_stat print_derived_simplex(isl_cell *cell, void *user) {
	(void)user;
	print_derived_cell(cell, "SIMPLEX");
	isl_cell_free(cell);
	return isl_stat_ok;
}

static isl_stat print_derived_disjoint_cell(isl_cell *cell, void *user) {
	(void)user;
	print_derived_cell(cell, "DISJOINT");
	return isl_cell_foreach_simplex(cell, &print_derived_simplex, NULL);
}

static int run_derived_geometry(void) {
	isl_ctx *ctx = isl_ctx_alloc();
	isl_map *bounded = isl_map_read_from_str(ctx,
		"[p] -> { D[x] -> R[y] : p + x <= y <= p + x + 3 }");
	isl_map *unbounded = isl_map_read_from_str(ctx,
		"[p] -> { D[x] -> R[y] : p + x <= y }");
	isl_set *set = isl_set_read_from_str(ctx,
		"[p] -> { R[y] : p <= y <= p + 3 }");
	isl_set *strided = isl_set_read_from_str(ctx, "{ [x] : x mod 3 = 0 }");
	isl_basic_set *square = isl_basic_set_read_from_str(ctx,
		"[p] -> { [x, y] : 0 <= x <= p and 0 <= y <= p }");
	isl_stride_info *stride;
	isl_val *step;
	isl_aff *shift;
	isl_vertices *vertices;
	int i, absent = 0;
	isl_stat result;
	print_fixed_box_fixture(isl_map_get_range_simple_fixed_box_hull(bounded));
	print_fixed_box_fixture(isl_fixed_box_read_from_str(ctx,
		"{ offset: \"[p] -> { D[x] -> R[(0)] }\", size: \"{ R[0] }\" }"));
	print_fixed_box_fixture(isl_map_get_range_simple_fixed_box_hull(unbounded));
	print_fixed_box_fixture(isl_set_get_simple_fixed_box_hull(set));

	stride = isl_set_get_stride_info(strided, 0);
	require_ptr(stride, "stride fixture");
	step = isl_stride_info_get_stride(stride);
	shift = isl_stride_info_get_offset(stride);
	printf("STRIDE|%d,%d,", isl_val_is_int(step), isl_aff_is_nan(shift));
	print_val_token(step);
	putchar('\n');
	isl_val_free(step);
	isl_aff_free(shift);
	isl_stride_info_free(stride);

	vertices = isl_basic_set_compute_vertices(square);
	require_ptr(vertices, "square vertex fixture");
	for (i = 0; i < vertices->n_vertices; ++i)
		absent += vertices->v[i].dom == NULL;
	printf("VERTICES|%d,%d,%d\n", vertices->n_vertices,
		vertices->n_chambers, absent);
	result = isl_vertices_foreach_cell(vertices, &print_derived_chamber, NULL);
	if (result >= 0)
		result = isl_vertices_foreach_disjoint_cell(vertices,
			&print_derived_disjoint_cell, NULL);
	isl_vertices_free(vertices);
	isl_basic_set_free(square);
	isl_set_free(strided);
	isl_set_free(set);
	isl_map_free(unbounded);
	isl_map_free(bounded);
	isl_ctx_free(ctx);
	return result < 0 ? 3 : 0;
}

static int run_space_tuple_builder(int argc, char **argv) {
	isl_ctx *ctx;
	isl_space *space;
	long named, arity;

	ctx = isl_ctx_alloc();
	require_ptr(ctx, "ctx");
	if (argc == 3 && !strcmp(argv[2], "unit")) {
		space = isl_space_unit(ctx);
		require_ptr(space, "isl_space_unit");
		printf("SPACETUPLE|P|%ld\n",
			(long)isl_space_dim(space, isl_dim_param));
		isl_space_free(space);
		isl_ctx_free(ctx);
		return 0;
	}
	if (argc != 5)
		return 2;
	named = parse_long(argv[3]);
	arity = parse_long(argv[4]);
	if ((named != 0 && named != 1) || arity < 0)
		return 2;
	space = isl_space_params_alloc(ctx, 2);
	space = isl_space_set_dim_name(space, isl_dim_param, 0, "p");
	space = isl_space_set_dim_name(space, isl_dim_param, 1, "q");
	if (!strcmp(argv[2], "set") || !strcmp(argv[2], "map")) {
		space = isl_space_set_from_params(space);
		space = isl_space_add_dims(space, isl_dim_set, 2);
		space = isl_space_set_tuple_name(space, isl_dim_set, "Base");
		space = isl_space_set_dim_name(space, isl_dim_set, 0, "x");
		space = isl_space_set_dim_name(space, isl_dim_set, 1, "y");
	}
	if (!strcmp(argv[2], "map"))
		space = isl_space_add_unnamed_tuple_ui(space, 1);
	else if (strcmp(argv[2], "params") && strcmp(argv[2], "set"))
		return 2;
	if (named)
		space = isl_space_add_named_tuple_id_ui(space,
			isl_id_alloc(ctx, "Added", NULL), (unsigned)arity);
	else
		space = isl_space_add_unnamed_tuple_ui(space, (unsigned)arity);
	require_ptr(space, "space tuple builder");
	fputs("SPACETUPLE|", stdout);
	print_space_tree(space);
	putchar('\n');
	isl_space_free(space);
	isl_ctx_free(ctx);
	return 0;
}


static isl_space *build_flatten_space(isl_ctx *ctx, int kind) {
	isl_space *inner, *domain, *range, *space;

	switch (kind) {
	case 0:
		space = isl_space_wrap(named_map_space(ctx, 1, 1, 2));
		return isl_space_set_tuple_name(space, isl_dim_set, "Wrapped");
	case 1:
		inner = named_map_space(ctx, 1, 1, 2);
		range = isl_space_range(isl_space_copy(inner));
		domain = isl_space_wrap(inner);
		domain = isl_space_set_tuple_name(domain, isl_dim_set,
			"OuterDomain");
		range = isl_space_set_tuple_name(range, isl_dim_set,
			"OuterRange");
		return isl_space_map_from_domain_and_range(domain, range);
	case 2:
		inner = named_map_space(ctx, 1, 2, 1);
		domain = isl_space_domain(isl_space_copy(inner));
		range = isl_space_wrap(inner);
		domain = isl_space_set_tuple_name(domain, isl_dim_set,
			"OuterDomain");
		range = isl_space_set_tuple_name(range, isl_dim_set,
			"OuterRange");
		return isl_space_map_from_domain_and_range(domain, range);
	case 3:
		inner = named_map_space(ctx, 2, 1, 1);
		domain = isl_space_wrap(isl_space_copy(inner));
		range = isl_space_wrap(inner);
		domain = isl_space_set_tuple_name(domain, isl_dim_set,
			"DomainWrap");
		range = isl_space_set_tuple_name(range, isl_dim_set,
			"RangeWrap");
		return isl_space_map_from_domain_and_range(domain, range);
	case 4:
		space = isl_space_wrap(named_map_space(ctx, 0, 0, 0));
		return isl_space_set_tuple_name(space, isl_dim_set, "ZeroWrap");
	case 5:
		inner = named_map_space(ctx, 1, 1, 1);
		range = isl_space_range(isl_space_copy(inner));
		domain = isl_space_wrap(inner);
		space = isl_space_map_from_domain_and_range(domain, range);
		space = isl_space_set_tuple_name(space, isl_dim_in,
			"MidDomain");
		space = isl_space_set_tuple_name(space, isl_dim_out,
			"MidRange");
		space = isl_space_wrap(space);
		return isl_space_set_tuple_name(space, isl_dim_set, "TopWrap");
	case 6:
		space = isl_space_set_alloc(ctx, 1, 2);
		space = isl_space_set_tuple_name(space, isl_dim_set, "PlainSet");
		space = isl_space_set_dim_name(space, isl_dim_param, 0, "p0");
		space = isl_space_set_dim_name(space, isl_dim_set, 0, "s0");
		return isl_space_set_dim_name(space, isl_dim_set, 1, "s1");
	case 7:
		return named_map_space(ctx, 1, 2, 3);
	default:
		return NULL;
	}
}

static int run_space_flatten(int argc, char **argv) {
	isl_ctx *ctx;
	isl_space *space;
	int kind;

	if (argc != 4)
		return 2;
	kind = (int)parse_long(argv[3]);
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "ctx");
	space = build_flatten_space(ctx, kind);
	require_ptr(space, "building flatten space");
	if (!strcmp(argv[2], "set"))
		space = isl_space_flatten(space);
	else if (!strcmp(argv[2], "domain"))
		space = isl_space_flatten_domain(space);
	else if (!strcmp(argv[2], "range"))
		space = isl_space_flatten_range(space);
	else if (!strcmp(argv[2], "both")) {
		space = isl_space_flatten_domain(space);
		space = isl_space_flatten_range(space);
	} else {
		isl_space_free(space);
		isl_ctx_free(ctx);
		return 2;
	}
	require_ptr(space, "flattening space");
	fputs("SPACEFLAT|", stdout);
	print_space_tree(space);
	putchar('\n');
	isl_space_free(space);
	isl_ctx_free(ctx);
	return 0;
}

static isl_space *transform_right_map(isl_ctx *ctx) {
	isl_space *space = named_map_space(ctx, 1, 2, 1);
	space = isl_space_set_tuple_name(space, isl_dim_in, "E");
	space = isl_space_set_tuple_name(space, isl_dim_out, "F");
	space = isl_space_set_dim_name(space, isl_dim_in, 0, "e0");
	space = isl_space_set_dim_name(space, isl_dim_in, 1, "e1");
	return isl_space_set_dim_name(space, isl_dim_out, 0, "f0");
}

static isl_space *transform_domain_product_right(isl_ctx *ctx) {
	isl_space *space = named_map_space(ctx, 1, 2, 3);
	space = isl_space_set_tuple_name(space, isl_dim_in, "E");
	space = isl_space_set_dim_name(space, isl_dim_in, 0, "e0");
	return isl_space_set_dim_name(space, isl_dim_in, 1, "e1");
}

static isl_space *transform_range_product_right(isl_ctx *ctx) {
	isl_space *space = named_map_space(ctx, 1, 2, 1);
	space = isl_space_set_tuple_name(space, isl_dim_out, "F");
	return isl_space_set_dim_name(space, isl_dim_out, 0, "f0");
}

static isl_space *transform_join_right(isl_ctx *ctx) {
	isl_space *space = named_map_space(ctx, 1, 3, 1);
	space = isl_space_set_tuple_name(space, isl_dim_in, "R");
	space = isl_space_set_tuple_name(space, isl_dim_out, "Q");
	space = isl_space_set_dim_name(space, isl_dim_in, 0, "o0");
	space = isl_space_set_dim_name(space, isl_dim_in, 1, "o1");
	space = isl_space_set_dim_name(space, isl_dim_in, 2, "o2");
	return isl_space_set_dim_name(space, isl_dim_out, 0, "q0");
}

static isl_space *transform_range_curry_space(isl_ctx *ctx) {
	isl_space *nested = build_flatten_space(ctx, 1);
	isl_space *range = isl_space_wrap(nested);
	isl_space *domain = isl_space_domain(named_map_space(ctx, 1, 1, 1));
	domain = isl_space_set_tuple_name(domain, isl_dim_set, "OuterA");
	range = isl_space_set_tuple_name(range, isl_dim_set, "OuterNested");
	return isl_space_map_from_domain_and_range(domain, range);
}

static int run_space_transform(int argc, char **argv) {
	const char *operation;
	isl_ctx *ctx;
	isl_space *space, *right;
	int kind;

	if (argc != 4)
		return 2;
	operation = argv[2];
	kind = (int)parse_long(argv[3]);
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "ctx");

	if (!strcmp(operation, "product_map") ||
	    !strcmp(operation, "domain_product") ||
	    !strcmp(operation, "range_product") ||
	    !strcmp(operation, "factor_domain") ||
	    !strcmp(operation, "factor_range")) {
		space = named_map_space(ctx, 1, 2, 3);
		right = transform_right_map(ctx);
		if (!strcmp(operation, "domain_product")) {
			isl_space_free(right);
			right = transform_domain_product_right(ctx);
		} else if (!strcmp(operation, "range_product")) {
			isl_space_free(right);
			right = transform_range_product_right(ctx);
		}
		if (!strcmp(operation, "domain_product"))
			space = isl_space_domain_product(space, right);
		else if (!strcmp(operation, "range_product"))
			space = isl_space_range_product(space, right);
		else {
			space = isl_space_product(space, right);
			if (!strcmp(operation, "factor_domain"))
				space = isl_space_factor_domain(space);
			else if (!strcmp(operation, "factor_range"))
				space = isl_space_factor_range(space);
		}
	} else if (!strcmp(operation, "product_set")) {
		space = named_set_space(ctx, 1, 2, "L", "l", 0);
		right = named_set_space(ctx, 1, 3, "R", "r", 0);
		space = isl_space_product(space, right);
	} else if (!strcmp(operation, "join")) {
		space = isl_space_join(named_map_space(ctx, 1, 2, 3),
			transform_join_right(ctx));
	} else if (!strcmp(operation, "map_from_domain_range")) {
		space = named_set_space(ctx, 1, 2, "A", "a", 0);
		right = named_set_space(ctx, 1, 3, "B", "b", 0);
		space = isl_space_map_from_domain_and_range(space, right);
	} else if (!strcmp(operation, "map_from_set")) {
		space = isl_space_map_from_set(
			named_set_space(ctx, 1, 2, "S", "s", 0));
	} else if (!strcmp(operation, "set_from_params")) {
		space = isl_space_params_alloc(ctx, 2);
		space = isl_space_set_dim_name(space, isl_dim_param, 0, "p0");
		space = isl_space_set_dim_name(space, isl_dim_param, 1, "p1");
		space = isl_space_set_from_params(space);
	} else if (!strcmp(operation, "range_curry")) {
		space = isl_space_range_curry(transform_range_curry_space(ctx));
	} else {
		space = kind == 8 ? transform_range_curry_space(ctx) :
			build_flatten_space(ctx, kind);
		require_ptr(space, "building transform space");
		if (!strcmp(operation, "predicates")) {
			printf("SPACEXFORM|Q%d,%d,%d,%d,%d,%d,%d,%d\n",
				isl_space_can_zip(space) == isl_bool_true,
				isl_space_can_curry(space) == isl_bool_true,
				isl_space_can_uncurry(space) == isl_bool_true,
				isl_space_can_range_curry(space) == isl_bool_true,
				isl_space_is_product(space) == isl_bool_true,
				isl_space_is_wrapping(space) == isl_bool_true,
				isl_space_domain_is_wrapping(space) == isl_bool_true,
				isl_space_range_is_wrapping(space) == isl_bool_true);
			isl_space_free(space);
			isl_ctx_free(ctx);
			return 0;
		}
		if (!strcmp(operation, "reverse"))
			space = isl_space_reverse(space);
		else if (!strcmp(operation, "wrap"))
			space = isl_space_wrap(space);
		else if (!strcmp(operation, "unwrap"))
			space = isl_space_unwrap(space);
		else if (!strcmp(operation, "domain"))
			space = isl_space_domain(space);
		else if (!strcmp(operation, "range"))
			space = isl_space_range(space);
		else if (!strcmp(operation, "from_domain"))
			space = isl_space_from_domain(space);
		else if (!strcmp(operation, "from_range"))
			space = isl_space_from_range(space);
		else if (!strcmp(operation, "params"))
			space = isl_space_params(space);
		else if (!strcmp(operation, "drop_all_params"))
			space = isl_space_drop_all_params(space);
		else if (!strcmp(operation, "domain_map"))
			space = isl_space_domain_map(space);
		else if (!strcmp(operation, "range_map"))
			space = isl_space_range_map(space);
		else if (!strcmp(operation, "factor_set_domain"))
			space = isl_space_factor_domain(space);
		else if (!strcmp(operation, "factor_set_range"))
			space = isl_space_factor_range(space);
		else if (!strcmp(operation, "domain_factor_domain"))
			space = isl_space_domain_factor_domain(space);
		else if (!strcmp(operation, "domain_factor_range"))
			space = isl_space_domain_factor_range(space);
		else if (!strcmp(operation, "range_factor_domain"))
			space = isl_space_range_factor_domain(space);
		else if (!strcmp(operation, "range_factor_range"))
			space = isl_space_range_factor_range(space);
		else if (!strcmp(operation, "domain_wrapped_domain"))
			space = isl_space_domain_wrapped_domain(space);
		else if (!strcmp(operation, "domain_wrapped_range"))
			space = isl_space_domain_wrapped_range(space);
		else if (!strcmp(operation, "range_wrapped_domain"))
			space = isl_space_range_wrapped_domain(space);
		else if (!strcmp(operation, "range_wrapped_range"))
			space = isl_space_range_wrapped_range(space);
		else if (!strcmp(operation, "wrapped_reverse"))
			space = isl_space_wrapped_reverse(space);
		else if (!strcmp(operation, "domain_reverse"))
			space = isl_space_domain_reverse(space);
		else if (!strcmp(operation, "range_reverse"))
			space = isl_space_range_reverse(space);
		else if (!strcmp(operation, "curry"))
			space = isl_space_curry(space);
		else if (!strcmp(operation, "uncurry"))
			space = isl_space_uncurry(space);
		else if (!strcmp(operation, "zip"))
			space = isl_space_zip(space);
		else {
			isl_space_free(space);
			isl_ctx_free(ctx);
			return 2;
		}
	}
	require_ptr(space, "space transform");
	fputs("SPACEXFORM|", stdout);
	if (isl_space_is_params(space) == isl_bool_true)
		printf("P%ld", (long)isl_space_dim(space, isl_dim_param));
	else
		print_space_tree(space);
	putchar('\n');
	isl_space_free(space);
	isl_ctx_free(ctx);
	return 0;
}


static isl_multi_val *multi_val_sequence(__isl_take isl_space *space,
	long first) {
	isl_ctx *ctx;
	isl_size n, i;
	isl_val_list *list;

	require_ptr(space, "multi-value space");
	ctx = isl_space_get_ctx(space);
	n = isl_space_dim(space, isl_dim_out);
	if (n < 0)
		exit(3);
	list = isl_val_list_alloc(ctx, (int)n);
	require_ptr(list, "isl_val_list_alloc");
	for (i = 0; i < n; ++i)
		list = isl_val_list_add(list,
			isl_val_int_from_si(ctx, first + (long)i));
	return isl_multi_val_from_val_list(space, list);
}

static isl_multi_val *multi_val_fraction_fixture(isl_ctx *ctx, int right) {
	static const long left_num[] = { 3, -7, 5 };
	static const long left_den[] = { 2, 3, 1 };
	static const long right_num[] = { 1, 4, -2 };
	static const long right_den[] = { 2, 3, 1 };
	const long *num = right ? right_num : left_num;
	const long *den = right ? right_den : left_den;
	isl_space *space;
	isl_val_list *list;
	unsigned i;

	space = named_set_space(ctx, 0, 3, "V", "v", 0);
	list = isl_val_list_alloc(ctx, 3);
	require_ptr(list, "isl_val_list_alloc");
	for (i = 0; i < 3; ++i) {
		isl_val *value = isl_val_int_from_si(ctx, num[i]);
		if (den[i] != 1)
			value = isl_val_div(value,
				isl_val_int_from_si(ctx, den[i]));
		list = isl_val_list_add(list, value);
	}
	return isl_multi_val_from_val_list(space, list);
}

static isl_multi_val *map_multi_val(isl_ctx *ctx, unsigned nparam,
	unsigned n_in, unsigned n_out, const char *range_name,
	const char *range_prefix, unsigned parameter_style, long first) {
	isl_space *range;
	isl_multi_val *multi;
	unsigned i;
	char name[32];

	range = named_set_space(ctx, nparam, n_out, range_name,
		range_prefix, parameter_style);
	multi = multi_val_sequence(range, first);
	multi = isl_multi_val_from_range(multi);
	if (n_in)
		multi = isl_multi_val_insert_dims(multi, isl_dim_in, 0, n_in);
	multi = isl_multi_val_set_tuple_name(multi, isl_dim_in, "A");
	for (i = 0; i < n_in; ++i) {
		snprintf(name, sizeof(name), "a%u", i);
		multi = isl_multi_val_set_dim_name(multi, isl_dim_in, i, name);
	}
	return multi;
}

static void print_multi_val_tree(__isl_keep isl_multi_val *multi) {
	isl_space *space;
	isl_size n, i;

	require_ptr(multi, "multi-value result");
	space = isl_multi_val_get_space(multi);
	require_ptr(space, "isl_multi_val_get_space");
	fputs("MVAL|", stdout);
	print_space_tree(space);
	n = isl_multi_val_size(multi);
	printf("|%ld|", (long)n);
	for (i = 0; i < n; ++i) {
		isl_val *value = isl_multi_val_get_at(multi, (int)i);
		if (i)
			putchar(',');
		print_val_token(value);
		isl_val_free(value);
	}
	putchar('\n');
	isl_space_free(space);
}

static isl_multi_val *apply_multi_val_arithmetic(isl_ctx *ctx,
	const char *operation) {
	isl_multi_val *left, *right;

	if (!strcmp(operation, "mod")) {
		left = multi_val_sequence(
			named_set_space(ctx, 0, 3, "V", "v", 0), -5);
		return isl_multi_val_mod_val(left, isl_val_int_from_si(ctx, 2));
	}
	if (!strcmp(operation, "mod_multi")) {
		left = multi_val_sequence(
			named_set_space(ctx, 0, 3, "V", "v", 0), -5);
		right = multi_val_sequence(
			named_set_space(ctx, 0, 3, "V", "v", 0), 2);
		return isl_multi_val_mod_multi_val(left, right);
	}

	left = multi_val_fraction_fixture(ctx, 0);

	if (!strcmp(operation, "neg"))
		return isl_multi_val_neg(left);
	if (!strcmp(operation, "add_constant"))
		return isl_multi_val_add_val(left,
			isl_val_div(isl_val_int_from_si(ctx, 2),
				isl_val_int_from_si(ctx, 3)));
	if (!strcmp(operation, "scale"))
		return isl_multi_val_scale_val(left,
			isl_val_div(isl_val_int_from_si(ctx, -2),
				isl_val_int_from_si(ctx, 3)));
	if (!strcmp(operation, "scale_down"))
		return isl_multi_val_scale_down_val(left,
			isl_val_div(isl_val_int_from_si(ctx, -2),
				isl_val_int_from_si(ctx, 3)));
	right = multi_val_fraction_fixture(ctx, 1);
	if (!strcmp(operation, "add"))
		return isl_multi_val_add(left, right);
	if (!strcmp(operation, "sub"))
		return isl_multi_val_sub(left, right);
	if (!strcmp(operation, "min"))
		return isl_multi_val_min(left, right);
	if (!strcmp(operation, "max"))
		return isl_multi_val_max(left, right);
	if (!strcmp(operation, "scale_multi"))
		return isl_multi_val_scale_multi_val(left, right);
	if (!strcmp(operation, "scale_down_multi"))
		return isl_multi_val_scale_down_multi_val(left, right);
	isl_multi_val_free(left);
	isl_multi_val_free(right);
	return NULL;
}

static isl_multi_val *apply_multi_val_operation(isl_ctx *ctx,
	const char *operation) {
	isl_multi_val *left, *right;
	isl_space *space;

	if (!strcmp(operation, "base")) {
		space = named_set_space(ctx, 2, 3, "R", "r", 0);
		return multi_val_sequence(space, 1);
	}
	if (!strcmp(operation, "zero")) {
		space = named_set_space(ctx, 1, 3, "R", "r", 0);
		return isl_multi_val_zero(space);
	}
	if (!strcmp(operation, "from_range")) {
		space = named_set_space(ctx, 1, 3, "R", "r", 0);
		return isl_multi_val_from_range(multi_val_sequence(space, 1));
	}
	if (!strcmp(operation, "set_at")) {
		left = multi_val_sequence(
			named_set_space(ctx, 1, 3, "R", "r", 0), 1);
		return isl_multi_val_set_at(left, 1,
			isl_val_int_from_si(ctx, 41));
	}
	if (!strcmp(operation, "metadata")) {
		left = multi_val_sequence(
			named_set_space(ctx, 1, 3, "R", "r", 0), 1);
		left = isl_multi_val_set_tuple_name(left, isl_dim_set,
			"Changed");
		left = isl_multi_val_set_dim_name(left, isl_dim_param, 0,
			"q");
		left = isl_multi_val_set_dim_name(left, isl_dim_set, 1,
			"middle");
		return left;
	}
	if (!strcmp(operation, "metadata_ids") ||
	    !strcmp(operation, "reset_metadata_ids")) {
		static char anonymous_identity;
		left = map_multi_val(ctx, 1, 2, 3, "R", "r", 0, 1);
		left = isl_multi_val_set_tuple_id(left, isl_dim_in,
			isl_id_alloc(ctx, "InputId", NULL));
		left = isl_multi_val_set_range_tuple_id(left,
			isl_id_alloc(ctx, "RangeId", NULL));
		left = isl_multi_val_set_dim_id(left, isl_dim_param, 0,
			isl_id_alloc(ctx, "parameter", NULL));
		left = isl_multi_val_set_dim_id(left, isl_dim_in, 1,
			isl_id_alloc(ctx, "input", NULL));
		left = isl_multi_val_set_dim_id(left, isl_dim_out, 2,
			isl_id_alloc(ctx, NULL, &anonymous_identity));
		if (!strcmp(operation, "reset_metadata_ids")) {
			left = isl_multi_val_reset_tuple_id(left, isl_dim_in);
			left = isl_multi_val_reset_range_tuple_id(left);
		}
		return left;
	}
	if (!strcmp(operation, "insert_domain_zero")) {
		left = multi_val_sequence(
			named_set_space(ctx, 1, 3, "R", "r", 0), 1);
		return isl_multi_val_insert_dims(left, isl_dim_in, 0, 0);
	}
	if (!strcmp(operation, "insert_domain_zero_map")) {
		left = map_multi_val(ctx, 1, 2, 3, "R", "r", 0, 1);
		return isl_multi_val_insert_dims(left, isl_dim_in, 1, 0);
	}
	if (!strcmp(operation, "insert_domain_zero_unnamed_set")) {
		left = multi_val_sequence(isl_space_set_alloc(ctx, 0, 3), 1);
		return isl_multi_val_insert_dims(left, isl_dim_in,
			(unsigned)-1, 0);
	}
	if (!strcmp(operation, "insert_domain_zero_named_map_invalid_pos")) {
		left = map_multi_val(ctx, 1, 2, 3, "R", "r", 0, 1);
		return isl_multi_val_insert_dims(left, isl_dim_in,
			(unsigned)-1, 0);
	}
	if (!strcmp(operation, "insert_params")) {
		left = map_multi_val(ctx, 2, 2, 3, "R", "r", 0, 1);
		return isl_multi_val_insert_dims(left, isl_dim_param, 1, 2);
	}
	if (!strcmp(operation, "add_params")) {
		left = map_multi_val(ctx, 2, 2, 3, "R", "r", 0, 1);
		return isl_multi_val_add_dims(left, isl_dim_param, 2);
	}
	if (!strcmp(operation, "insert_domain")) {
		left = map_multi_val(ctx, 1, 2, 3, "R", "r", 0, 1);
		return isl_multi_val_insert_dims(left, isl_dim_in, 1, 2);
	}
	if (!strcmp(operation, "add_domain")) {
		left = map_multi_val(ctx, 1, 2, 3, "R", "r", 0, 1);
		return isl_multi_val_add_dims(left, isl_dim_in, 2);
	}
	if (!strcmp(operation, "drop_params")) {
		left = map_multi_val(ctx, 3, 2, 3, "R", "r", 0, 1);
		return isl_multi_val_drop_dims(left, isl_dim_param, 1, 1);
	}
	if (!strcmp(operation, "drop_domain")) {
		left = map_multi_val(ctx, 1, 3, 3, "R", "r", 0, 1);
		return isl_multi_val_drop_dims(left, isl_dim_in, 1, 1);
	}
	if (!strcmp(operation, "drop_range")) {
		left = map_multi_val(ctx, 1, 2, 4, "R", "r", 0, 1);
		return isl_multi_val_drop_dims(left, isl_dim_out, 1, 2);
	}
	if (!strcmp(operation, "project_domain_params")) {
		left = map_multi_val(ctx, 1, 2, 3, "R", "r", 0, 1);
		return isl_multi_val_project_domain_on_params(left);
	}
	if (!strcmp(operation, "range_product_zero_left")) {
		left = multi_val_sequence(
			named_set_space(ctx, 0, 0, "B", "b", 0), 1);
		right = multi_val_sequence(
			named_set_space(ctx, 0, 2, "D", "d", 0), 10);
		return isl_multi_val_range_product(left, right);
	}
	if (!strcmp(operation, "range_product_zero_right") ||
	    !strcmp(operation, "flatten_range_zero_right") ||
	    !strcmp(operation, "factor_range_zero_right") ||
	    !strcmp(operation, "product_zero_right")) {
		left = multi_val_sequence(
			named_set_space(ctx, 0, 2, "B", "b", 0), 1);
		right = multi_val_sequence(
			named_set_space(ctx, 0, 0, "D", "d", 0), 10);
		if (!strcmp(operation, "product_zero_right"))
			return isl_multi_val_product(left, right);
		left = isl_multi_val_range_product(left, right);
		if (!strcmp(operation, "range_product_zero_right"))
			return left;
		if (!strcmp(operation, "flatten_range_zero_right"))
			return isl_multi_val_flatten_range(left);
		return isl_multi_val_factor_range(left);
	}
	if (!strcmp(operation, "range_product_anonymous_metadata") ||
	    !strcmp(operation, "flatten_range_anonymous_metadata") ||
	    !strcmp(operation, "factor_range_anonymous_metadata")) {
		left = multi_val_sequence(
			anonymous_metadata_set_space(ctx, 2, 0), 1);
		right = multi_val_sequence(
			anonymous_metadata_set_space(ctx, 3, 8), 10);
		left = isl_multi_val_range_product(left, right);
		if (!strcmp(operation, "range_product_anonymous_metadata"))
			return left;
		if (!strcmp(operation, "flatten_range_anonymous_metadata"))
			return isl_multi_val_flatten_range(left);
		return isl_multi_val_factor_range(left);
	}
	if (!strcmp(operation, "range_product_nested_inputs") ||
	    !strcmp(operation, "flatten_range_nested_inputs") ||
	    !strcmp(operation, "factor_range_nested_inputs")) {
		left = multi_val_sequence(
			isl_space_wrap(named_map_space(ctx, 0, 1, 2)), 1);
		right = multi_val_sequence(
			isl_space_wrap(named_map_space(ctx, 0, 2, 1)), 10);
		left = isl_multi_val_range_product(left, right);
		if (!strcmp(operation, "range_product_nested_inputs"))
			return left;
		if (!strcmp(operation, "flatten_range_nested_inputs"))
			return isl_multi_val_flatten_range(left);
		return isl_multi_val_factor_range(left);
	}
	if (!strcmp(operation, "range_product_set") ||
	    !strcmp(operation, "flat_range_product_set") ||
	    !strcmp(operation, "product_set") ||
	    !strcmp(operation, "factor_range") ||
	    !strcmp(operation, "range_factor_domain_set") ||
	    !strcmp(operation, "range_factor_range_set")) {
		left = multi_val_sequence(
			named_set_space(ctx, 1, 2, "B", "b", 0), 1);
		right = multi_val_sequence(
			named_set_space(ctx, 1, 3, "D", "d", 0), 10);
		if (!strcmp(operation, "product_set"))
			return isl_multi_val_product(left, right);
		left = isl_multi_val_range_product(left, right);
		if (!strcmp(operation, "range_product_set"))
			return left;
		if (!strcmp(operation, "flat_range_product_set"))
			return isl_multi_val_flatten_range(left);
		if (!strcmp(operation, "factor_range"))
			return isl_multi_val_factor_range(left);
		if (!strcmp(operation, "range_factor_domain_set"))
			return isl_multi_val_range_factor_domain(left);
		return isl_multi_val_range_factor_range(left);
	}
	if (!strcmp(operation, "range_product_map") ||
	    !strcmp(operation, "flat_range_product_map") ||
	    !strcmp(operation, "product_map") ||
	    !strcmp(operation, "factor_range_map") ||
	    !strcmp(operation, "range_factor_domain_map") ||
	    !strcmp(operation, "range_factor_range_map")) {
		left = map_multi_val(ctx, 1, 2, 2, "B", "b", 0, 1);
		right = map_multi_val(ctx, 1, 2, 3, "D", "d", 0, 10);
		if (!strcmp(operation, "product_map"))
			return isl_multi_val_product(left, right);
		left = isl_multi_val_range_product(left, right);
		if (!strcmp(operation, "range_product_map"))
			return left;
		if (!strcmp(operation, "flat_range_product_map"))
			return isl_multi_val_flatten_range(left);
		if (!strcmp(operation, "factor_range_map"))
			return isl_multi_val_factor_range(left);
		if (!strcmp(operation, "range_factor_domain_map"))
			return isl_multi_val_range_factor_domain(left);
		return isl_multi_val_range_factor_range(left);
	}
	if (!strcmp(operation, "range_splice_set_start") ||
	    !strcmp(operation, "range_splice_set_end")) {
		left = multi_val_sequence(
			named_set_space(ctx, 1, 3, "B", "b", 0), 1);
		right = multi_val_sequence(
			named_set_space(ctx, 1, 2, "D", "d", 0), 10);
		return isl_multi_val_range_splice(left,
			!strcmp(operation, "range_splice_set_start") ? 0 : 3,
			right);
	}
	if (!strcmp(operation, "range_splice_set_zero")) {
		left = multi_val_sequence(
			named_set_space(ctx, 0, 3, "B", "b", 0), 1);
		right = multi_val_sequence(
			named_set_space(ctx, 0, 0, "D", "d", 0), 10);
		return isl_multi_val_range_splice(left, 1, right);
	}
	if (!strcmp(operation, "range_splice_anonymous_metadata")) {
		left = multi_val_sequence(
			anonymous_metadata_set_space(ctx, 3, 0), 1);
		right = multi_val_sequence(
			anonymous_metadata_set_space(ctx, 2, 8), 10);
		return isl_multi_val_range_splice(left, 1, right);
	}
	if (!strcmp(operation, "range_splice_nested_inputs")) {
		left = multi_val_sequence(
			isl_space_wrap(named_map_space(ctx, 0, 1, 2)), 1);
		right = multi_val_sequence(
			isl_space_wrap(named_map_space(ctx, 0, 1, 1)), 10);
		return isl_multi_val_range_splice(left, 1, right);
	}
	if (!strcmp(operation, "range_splice_map_end")) {
		left = map_multi_val(ctx, 1, 2, 3, "B", "b", 0, 1);
		right = map_multi_val(ctx, 1, 2, 2, "D", "d", 0, 10);
		return isl_multi_val_range_splice(left, 3, right);
	}
	if (!strcmp(operation, "range_splice_align")) {
		left = map_multi_val(ctx, 2, 2, 3, "B", "b", 0, 1);
		right = map_multi_val(ctx, 2, 2, 2, "D", "d", 1, 10);
		return isl_multi_val_range_splice(left, 1, right);
	}
	if (!strcmp(operation, "range_splice_set")) {
		left = multi_val_sequence(
			named_set_space(ctx, 1, 3, "B", "b", 0), 1);
		right = multi_val_sequence(
			named_set_space(ctx, 1, 2, "D", "d", 0), 10);
		return isl_multi_val_range_splice(left, 1, right);
	}
	if (!strcmp(operation, "range_splice_map")) {
		left = map_multi_val(ctx, 1, 2, 3, "B", "b", 0, 1);
		right = map_multi_val(ctx, 1, 2, 2, "D", "d", 0, 10);
		return isl_multi_val_range_splice(left, 1, right);
	}
	if (!strcmp(operation, "splice_start") ||
	    !strcmp(operation, "splice_end")) {
		left = map_multi_val(ctx, 1, 2, 3, "B", "b", 0, 1);
		right = map_multi_val(ctx, 1, 1, 2, "D", "d", 0, 10);
		return isl_multi_val_splice(left,
			!strcmp(operation, "splice_start") ? 0 : 2,
			!strcmp(operation, "splice_start") ? 0 : 3,
			right);
	}
	if (!strcmp(operation, "splice_zero")) {
		left = map_multi_val(ctx, 1, 2, 3, "B", "b", 0, 1);
		right = map_multi_val(ctx, 1, 0, 0, "D", "d", 0, 10);
		return isl_multi_val_splice(left, 1, 1, right);
	}
	if (!strcmp(operation, "splice_align")) {
		left = map_multi_val(ctx, 2, 2, 3, "B", "b", 0, 1);
		right = map_multi_val(ctx, 2, 1, 2, "D", "d", 1, 10);
		return isl_multi_val_splice(left, 1, 2, right);
	}
	if (!strcmp(operation, "splice_set")) {
		left = multi_val_sequence(
			named_set_space(ctx, 1, 3, "B", "b", 0), 1);
		right = multi_val_sequence(
			named_set_space(ctx, 1, 2, "D", "d", 0), 10);
		return isl_multi_val_splice(left, 0, 1, right);
	}
	if (!strcmp(operation, "splice")) {
		left = map_multi_val(ctx, 1, 2, 3, "B", "b", 0, 1);
		right = map_multi_val(ctx, 1, 1, 2, "D", "d", 0, 10);
		return isl_multi_val_splice(left, 1, 2, right);
	}
	if (!strcmp(operation, "align_add")) {
		left = multi_val_sequence(
			named_set_space(ctx, 2, 2, "R", "r", 0), 1);
		right = multi_val_sequence(
			named_set_space(ctx, 2, 2, "R", "r", 1), 10);
		return isl_multi_val_add(left, right);
	}
	if (!strcmp(operation, "align_range_product")) {
		left = multi_val_sequence(
			named_set_space(ctx, 2, 2, "B", "b", 0), 1);
		right = multi_val_sequence(
			named_set_space(ctx, 2, 2, "D", "d", 1), 10);
		return isl_multi_val_range_product(left, right);
	}
	if (!strcmp(operation, "anonymous_equal")) {
		left = multi_val_sequence(isl_space_set_alloc(ctx, 2, 2), 1);
		right = multi_val_sequence(isl_space_set_alloc(ctx, 2, 2), 10);
		return isl_multi_val_add(left, right);
	}
	return apply_multi_val_arithmetic(ctx, operation);
}

static int run_multi_val_operation(int argc, char **argv) {
	isl_ctx *ctx;
	isl_multi_val *multi;

	if (argc != 3)
		return 2;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "ctx");
	multi = apply_multi_val_operation(ctx, argv[2]);
	require_ptr(multi, "multi-value operation");
	print_multi_val_tree(multi);
	isl_multi_val_free(multi);
	isl_ctx_free(ctx);
	return 0;
}

static int run_multi_val_query(int argc, char **argv) {
	isl_ctx *ctx;

	if (argc != 3)
		return 2;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "ctx");
	if (!strcmp(argv[2], "access")) {
		isl_multi_val *multi;
		isl_space *space, *domain;
		isl_id *dim_id, *tuple_id, *range_id;
		isl_size size, i;
		isl_size by_id, by_name;

		multi = map_multi_val(ctx, 1, 2, 3, "R", "r", 0, 1);
		space = isl_multi_val_get_space(multi);
		domain = isl_multi_val_get_domain_space(multi);
		dim_id = isl_multi_val_get_dim_id(multi, isl_dim_out, 1);
		tuple_id = isl_multi_val_get_tuple_id(multi, isl_dim_in);
		range_id = isl_multi_val_get_range_tuple_id(multi);
		require_ptr(space, "multi-value space");
		require_ptr(domain, "multi-value domain");
		require_ptr(dim_id, "multi-value dimension id");
		require_ptr(tuple_id, "multi-value tuple id");
		require_ptr(range_id, "multi-value range id");
		size = isl_multi_val_size(multi);
		by_id = isl_multi_val_find_dim_by_id(multi, isl_dim_out,
			dim_id);
		by_name = isl_multi_val_find_dim_by_name(multi, isl_dim_out,
			"r1");
		printf("MVALQ|ACCESS|C%d|S%ld|E%d|D%ld,%ld,%ld,%ld|V",
			isl_multi_val_get_ctx(multi) == ctx, (long)size,
			size == 0,
			(long)isl_multi_val_dim(multi, isl_dim_param),
			(long)isl_multi_val_dim(multi, isl_dim_in),
			(long)isl_multi_val_dim(multi, isl_dim_out),
			(long)isl_multi_val_dim(multi, isl_dim_all));
		for (i = 0; i < size; ++i) {
			isl_val *value = isl_multi_val_get_at(multi, (int)i);
			if (i)
				putchar(',');
			printf("%ld", isl_val_get_num_si(value));
			isl_val_free(value);
		}
		printf("|F%ld,%ld|T", (long)by_id, (long)by_name);
		print_name(isl_id_get_name(tuple_id));
		putchar(',');
		print_name(isl_multi_val_get_tuple_name(multi, isl_dim_in));
		putchar(',');
		print_name(isl_id_get_name(range_id));
		printf("|H%d,%d|SPACE",
			isl_multi_val_has_tuple_id(multi, isl_dim_in)
				== isl_bool_true,
			isl_multi_val_has_range_tuple_id(multi)
				== isl_bool_true);
		print_space_tree(space);
		fputs("|DOMAIN", stdout);
		print_space_tree(domain);
		putchar('\n');
		isl_id_free(range_id);
		isl_id_free(tuple_id);
		isl_id_free(dim_id);
		isl_space_free(domain);
		isl_space_free(space);
		isl_multi_val_free(multi);
		isl_ctx_free(ctx);
		return 0;
	}
	if (!strcmp(argv[2], "predicates")) {
		isl_multi_val *zero, *nonzero, *equal, *nan, *empty;
		isl_val_list *list;

		zero = isl_multi_val_zero(
			named_set_space(ctx, 0, 2, "R", "r", 0));
		nonzero = multi_val_sequence(
			named_set_space(ctx, 0, 2, "R", "r", 0), 1);
		equal = multi_val_sequence(
			named_set_space(ctx, 0, 2, "R", "r", 0), 1);
		list = isl_val_list_alloc(ctx, 1);
		list = isl_val_list_add(list, isl_val_nan(ctx));
		nan = isl_multi_val_from_val_list(
			named_set_space(ctx, 0, 1, "N", "n", 0), list);
		empty = isl_multi_val_zero(
			named_set_space(ctx, 0, 0, "E", "e", 0));
		require_ptr(zero, "zero multi-value");
		require_ptr(nonzero, "nonzero multi-value");
		require_ptr(equal, "equal multi-value");
		require_ptr(nan, "NaN multi-value");
		require_ptr(empty, "empty multi-value");
		printf("MVALQ|PRED|Z%d,%d|N%d,%d|EQ%d,%d,%d|I%d|E%d\n",
			isl_multi_val_is_zero(zero) == isl_bool_true,
			isl_multi_val_is_zero(nonzero) == isl_bool_true,
			isl_multi_val_involves_nan(nonzero) == isl_bool_true,
			isl_multi_val_involves_nan(nan) == isl_bool_true,
			isl_multi_val_plain_is_equal(nonzero, equal)
				== isl_bool_true,
			isl_multi_val_is_equal(nonzero, equal)
				== isl_bool_true,
			isl_multi_val_plain_is_equal(nan, nan)
				== isl_bool_true,
			isl_multi_val_involves_dims(nonzero, isl_dim_out, 0, 2)
				== isl_bool_true,
			isl_multi_val_size(empty) == 0);
		isl_multi_val_free(empty);
		isl_multi_val_free(nan);
		isl_multi_val_free(equal);
		isl_multi_val_free(nonzero);
		isl_multi_val_free(zero);
		isl_ctx_free(ctx);
		return 0;
	}
	isl_ctx_free(ctx);
	return 2;
}

static int run_multi_val_generated(int argc, char **argv) {
	isl_ctx *ctx;
	isl_multi_val *left, *right, *multi = NULL;
	if (argc < 3)
		return 2;

	ctx = isl_ctx_alloc();
	require_ptr(ctx, "ctx");
	if ((!strcmp(argv[2], "range_product") ||
	     !strcmp(argv[2], "flatten_range") ||
	     !strcmp(argv[2], "factor_range")) && argc == 5) {
		unsigned n_left = (unsigned)parse_long(argv[3]);
		unsigned n_right = (unsigned)parse_long(argv[4]);
		left = multi_val_sequence(
			named_set_space(ctx, 0, n_left, "B", "b", 0), 1);
		right = multi_val_sequence(
			named_set_space(ctx, 0, n_right, "D", "d", 0), 10);
		multi = isl_multi_val_range_product(left, right);
		if (!strcmp(argv[2], "flatten_range"))
			multi = isl_multi_val_flatten_range(multi);
		else if (!strcmp(argv[2], "factor_range"))
			multi = isl_multi_val_factor_range(multi);
	} else if (!strcmp(argv[2], "range_splice") && argc == 6) {
		unsigned n_left = (unsigned)parse_long(argv[3]);
		unsigned n_right = (unsigned)parse_long(argv[4]);
		unsigned position = (unsigned)parse_long(argv[5]);
		left = multi_val_sequence(
			named_set_space(ctx, 0, n_left, "B", "b", 0), 1);
		right = multi_val_sequence(
			named_set_space(ctx, 0, n_right, "D", "d", 0), 10);
		multi = isl_multi_val_range_splice(left, position, right);
	} else if (!strcmp(argv[2], "splice") && argc == 9) {
		unsigned left_in = (unsigned)parse_long(argv[3]);
		unsigned left_out = (unsigned)parse_long(argv[4]);
		unsigned right_in = (unsigned)parse_long(argv[5]);
		unsigned right_out = (unsigned)parse_long(argv[6]);
		unsigned in_pos = (unsigned)parse_long(argv[7]);
		unsigned out_pos = (unsigned)parse_long(argv[8]);
		left = map_multi_val(ctx, 0, left_in, left_out,
			"B", "b", 0, 1);
		right = map_multi_val(ctx, 0, right_in, right_out,
			"D", "d", 0, 10);
		multi = isl_multi_val_splice(left, in_pos, out_pos, right);
	} else if (!strcmp(argv[2], "surgery") && argc == 9) {
		unsigned nparam = (unsigned)parse_long(argv[4]);
		unsigned n_in = (unsigned)parse_long(argv[5]);
		unsigned n_out = (unsigned)parse_long(argv[6]);
		unsigned position = (unsigned)parse_long(argv[7]);
		unsigned count = (unsigned)parse_long(argv[8]);
		multi = map_multi_val(ctx, nparam, n_in, n_out,
			"R", "r", 0, 1);
		if (!strcmp(argv[3], "insert_param"))
			multi = isl_multi_val_insert_dims(multi, isl_dim_param,
				position, count);
		else if (!strcmp(argv[3], "insert_domain"))
			multi = isl_multi_val_insert_dims(multi, isl_dim_in,
				position, count);
		else if (!strcmp(argv[3], "drop_param"))
			multi = isl_multi_val_drop_dims(multi, isl_dim_param,
				position, count);
		else if (!strcmp(argv[3], "drop_domain"))
			multi = isl_multi_val_drop_dims(multi, isl_dim_in,
				position, count);
		else if (!strcmp(argv[3], "drop_range"))
			multi = isl_multi_val_drop_dims(multi, isl_dim_out,
				position, count);
		else {
			isl_multi_val_free(multi);
			multi = NULL;
		}
	} else if (!strcmp(argv[2], "arithmetic") && argc == 7) {
		unsigned n = (unsigned)parse_long(argv[4]);
		long left_first = parse_long(argv[5]);
		long right_first = parse_long(argv[6]);
		left = multi_val_sequence(
			named_set_space(ctx, 0, n, "V", "v", 0),
			left_first);
		right = multi_val_sequence(
			named_set_space(ctx, 0, n, "V", "v", 0),
			right_first);
		if (!strcmp(argv[3], "add"))
			multi = isl_multi_val_add(left, right);
		else if (!strcmp(argv[3], "sub"))
			multi = isl_multi_val_sub(left, right);
		else if (!strcmp(argv[3], "min"))
			multi = isl_multi_val_min(left, right);
		else if (!strcmp(argv[3], "max"))
			multi = isl_multi_val_max(left, right);
		else if (!strcmp(argv[3], "neg")) {
			isl_multi_val_free(right);
			multi = isl_multi_val_neg(left);
		} else if (!strcmp(argv[3], "scale")) {
			isl_multi_val_free(right);
			multi = isl_multi_val_scale_val(left,
				isl_val_int_from_si(ctx, right_first));
		} else if (!strcmp(argv[3], "mod")) {
			isl_multi_val_free(right);
			multi = isl_multi_val_mod_val(left,
				isl_val_int_from_si(ctx, right_first));
		} else {
			isl_multi_val_free(right);
			isl_multi_val_free(left);
		}
	}
	require_ptr(multi, "generated multi-value operation");
	print_multi_val_tree(multi);
	isl_multi_val_free(multi);
	isl_ctx_free(ctx);
	return 0;
}

static isl_multi_id *multi_id_sequence(__isl_take isl_space *space,
	const char *prefix) {
	isl_ctx *ctx;
	isl_size n, i;
	isl_id_list *list;
	char name[32];

	require_ptr(space, "multi-id space");
	ctx = isl_space_get_ctx(space);
	n = isl_space_dim(space, isl_dim_out);
	if (n < 0)
		exit(3);
	list = isl_id_list_alloc(ctx, (int)n);
	require_ptr(list, "isl_id_list_alloc");
	for (i = 0; i < n; ++i) {
		snprintf(name, sizeof(name), "%s%ld", prefix, (long)i);
		list = isl_id_list_add(list, isl_id_alloc(ctx, name, NULL));
	}
	return isl_multi_id_from_id_list(space, list);
}

static void print_multi_id_tree(__isl_keep isl_multi_id *multi) {
	isl_space *space;
	isl_size n, i;
	isl_bool wrapping;

	require_ptr(multi, "multi-id result");
	space = isl_multi_id_get_space(multi);
	require_ptr(space, "isl_multi_id_get_space");
	fputs("MID|", stdout);
	print_space_tree(space);
	n = isl_multi_id_size(multi);
	printf("|%ld|", (long)n);
	for (i = 0; i < n; ++i) {
		isl_id *id = isl_multi_id_get_at(multi, (int)i);
		if (i)
			putchar(',');
		fputs(isl_id_get_name(id), stdout);
		isl_id_free(id);
	}
	wrapping = isl_multi_id_range_is_wrapping(multi);
	if (wrapping < 0)
		exit(3);
	printf("|W%d\n", wrapping == isl_bool_true);
	isl_space_free(space);
}

static isl_multi_id *map_multi_id(isl_ctx *ctx, unsigned nparam,
	unsigned n_out, const char *range_name, const char *range_prefix,
	unsigned parameter_style, const char *id_prefix) {
	isl_multi_id *multi;

	multi = multi_id_sequence(named_set_space(ctx, nparam, n_out,
			range_name, range_prefix, parameter_style), id_prefix);
	return isl_multi_id_from_range(multi);
}

static isl_multi_id *apply_multi_id_operation(isl_ctx *ctx,
	const char *operation) {
	isl_multi_id *left, *right;
	isl_space *model;

	if (!strcmp(operation, "base"))
		return multi_id_sequence(
			named_set_space(ctx, 2, 3, "R", "r", 0), "x");
	if (!strcmp(operation, "from_range"))
		return map_multi_id(ctx, 1, 3, "R", "r", 0, "x");
	if (!strcmp(operation, "set_at")) {
		left = multi_id_sequence(
			named_set_space(ctx, 1, 3, "R", "r", 0), "x");
		return isl_multi_id_set_at(left, 1,
			isl_id_alloc(ctx, "changed", NULL));
	}
	if (!strcmp(operation, "align")) {
		left = multi_id_sequence(
			named_set_space(ctx, 2, 2, "R", "r", 0), "x");
		model = named_set_space(ctx, 2, 1, "M", "m", 1);
		return isl_multi_id_align_params(left, model);
	}
	if (!strcmp(operation, "range_product_zero_left")) {
		left = multi_id_sequence(
			named_set_space(ctx, 0, 0, "B", "b", 0), "x");
		right = multi_id_sequence(
			named_set_space(ctx, 0, 2, "D", "d", 0), "y");
		return isl_multi_id_range_product(left, right);
	}
	if (!strcmp(operation, "range_product_zero_right") ||
	    !strcmp(operation, "flatten_range_zero_right") ||
	    !strcmp(operation, "factor_range_zero_right")) {
		left = multi_id_sequence(
			named_set_space(ctx, 0, 2, "B", "b", 0), "x");
		right = multi_id_sequence(
			named_set_space(ctx, 0, 0, "D", "d", 0), "y");
		left = isl_multi_id_range_product(left, right);
		if (!strcmp(operation, "range_product_zero_right"))
			return left;
		if (!strcmp(operation, "flatten_range_zero_right"))
			return isl_multi_id_flatten_range(left);
		return isl_multi_id_factor_range(left);
	}
	if (!strcmp(operation, "range_product_anonymous_metadata") ||
	    !strcmp(operation, "flatten_range_anonymous_metadata") ||
	    !strcmp(operation, "factor_range_anonymous_metadata")) {
		left = multi_id_sequence(
			anonymous_metadata_set_space(ctx, 2, 0), "x");
		right = multi_id_sequence(
			anonymous_metadata_set_space(ctx, 3, 8), "y");
		left = isl_multi_id_range_product(left, right);
		if (!strcmp(operation, "range_product_anonymous_metadata"))
			return left;
		if (!strcmp(operation, "flatten_range_anonymous_metadata"))
			return isl_multi_id_flatten_range(left);
		return isl_multi_id_factor_range(left);
	}
	if (!strcmp(operation, "range_product_nested_inputs") ||
	    !strcmp(operation, "flatten_range_nested_inputs") ||
	    !strcmp(operation, "factor_range_nested_inputs")) {
		left = multi_id_sequence(
			isl_space_wrap(named_map_space(ctx, 0, 1, 2)), "x");
		right = multi_id_sequence(
			isl_space_wrap(named_map_space(ctx, 0, 2, 1)), "y");
		left = isl_multi_id_range_product(left, right);
		if (!strcmp(operation, "range_product_nested_inputs"))
			return left;
		if (!strcmp(operation, "flatten_range_nested_inputs"))
			return isl_multi_id_flatten_range(left);
		return isl_multi_id_factor_range(left);
	}
	if (!strcmp(operation, "range_product_set") ||
	    !strcmp(operation, "flat_range_product_set") ||
	    !strcmp(operation, "factor_range") ||
	    !strcmp(operation, "range_factor_domain_set") ||
	    !strcmp(operation, "range_factor_range_set")) {
		left = multi_id_sequence(
			named_set_space(ctx, 1, 2, "B", "b", 0), "x");
		right = multi_id_sequence(
			named_set_space(ctx, 1, 3, "D", "d", 0), "y");
		left = isl_multi_id_range_product(left, right);
		if (!strcmp(operation, "range_product_set"))
			return left;
		if (!strcmp(operation, "flat_range_product_set"))
			return isl_multi_id_flatten_range(left);
		if (!strcmp(operation, "factor_range"))
			return isl_multi_id_factor_range(left);
		if (!strcmp(operation, "range_factor_domain_set"))
			return isl_multi_id_range_factor_domain(left);
		return isl_multi_id_range_factor_range(left);
	}
	if (!strcmp(operation, "range_product_map") ||
	    !strcmp(operation, "flat_range_product_map") ||
	    !strcmp(operation, "factor_range_map") ||
	    !strcmp(operation, "range_factor_domain_map") ||
	    !strcmp(operation, "range_factor_range_map")) {
		left = map_multi_id(ctx, 1, 2, "B", "b", 0, "x");
		right = map_multi_id(ctx, 1, 3, "D", "d", 0, "y");
		left = isl_multi_id_range_product(left, right);
		if (!strcmp(operation, "range_product_map"))
			return left;
		if (!strcmp(operation, "flat_range_product_map"))
			return isl_multi_id_flatten_range(left);
		if (!strcmp(operation, "factor_range_map"))
			return isl_multi_id_factor_range(left);
		if (!strcmp(operation, "range_factor_domain_map"))
			return isl_multi_id_range_factor_domain(left);
		return isl_multi_id_range_factor_range(left);
	}
	if (!strcmp(operation, "range_splice_set_start") ||
	    !strcmp(operation, "range_splice_set_end")) {
		left = multi_id_sequence(
			named_set_space(ctx, 1, 3, "B", "b", 0), "x");
		right = multi_id_sequence(
			named_set_space(ctx, 1, 2, "D", "d", 0), "y");
		return isl_multi_id_range_splice(left,
			!strcmp(operation, "range_splice_set_start") ? 0 : 3,
			right);
	}
	if (!strcmp(operation, "range_splice_set_zero")) {
		left = multi_id_sequence(
			named_set_space(ctx, 0, 3, "B", "b", 0), "x");
		right = multi_id_sequence(
			named_set_space(ctx, 0, 0, "D", "d", 0), "y");
		return isl_multi_id_range_splice(left, 1, right);
	}
	if (!strcmp(operation, "range_splice_anonymous_metadata")) {
		left = multi_id_sequence(
			anonymous_metadata_set_space(ctx, 3, 0), "x");
		right = multi_id_sequence(
			anonymous_metadata_set_space(ctx, 2, 8), "y");
		return isl_multi_id_range_splice(left, 1, right);
	}
	if (!strcmp(operation, "range_splice_nested_inputs")) {
		left = multi_id_sequence(
			isl_space_wrap(named_map_space(ctx, 0, 1, 2)), "x");
		right = multi_id_sequence(
			isl_space_wrap(named_map_space(ctx, 0, 1, 1)), "y");
		return isl_multi_id_range_splice(left, 1, right);
	}
	if (!strcmp(operation, "range_splice_map_end")) {
		left = map_multi_id(ctx, 1, 3, "B", "b", 0, "x");
		right = map_multi_id(ctx, 1, 2, "D", "d", 0, "y");
		return isl_multi_id_range_splice(left, 3, right);
	}
	if (!strcmp(operation, "range_splice_align")) {
		left = map_multi_id(ctx, 2, 3, "B", "b", 0, "x");
		right = map_multi_id(ctx, 2, 2, "D", "d", 1, "y");
		return isl_multi_id_range_splice(left, 1, right);
	}
	if (!strcmp(operation, "range_splice_set")) {
		left = multi_id_sequence(
			named_set_space(ctx, 1, 3, "B", "b", 0), "x");
		right = multi_id_sequence(
			named_set_space(ctx, 1, 2, "D", "d", 0), "y");
		return isl_multi_id_range_splice(left, 1, right);
	}
	if (!strcmp(operation, "range_splice_map")) {
		left = map_multi_id(ctx, 1, 3, "B", "b", 0, "x");
		right = map_multi_id(ctx, 1, 2, "D", "d", 0, "y");
		return isl_multi_id_range_splice(left, 1, right);
	}
	if (!strcmp(operation, "align_range_product")) {
		left = multi_id_sequence(
			named_set_space(ctx, 2, 2, "B", "b", 0), "x");
		right = multi_id_sequence(
			named_set_space(ctx, 2, 2, "D", "d", 1), "y");
		return isl_multi_id_range_product(left, right);
	}
	return NULL;
}

static int run_multi_id_operation(int argc, char **argv) {
	isl_ctx *ctx;
	isl_multi_id *multi;

	if (argc != 3)
		return 2;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "ctx");
	multi = apply_multi_id_operation(ctx, argv[2]);
	require_ptr(multi, "multi-id operation");
	print_multi_id_tree(multi);
	isl_multi_id_free(multi);
	isl_ctx_free(ctx);
	return 0;
}


static int run_multi_id_query(int argc, char **argv) {
	static char first_identity;
	static char second_identity;
	isl_ctx *ctx;
	isl_multi_id *multi, *copy, *equal, *first, *second, *empty;
	isl_id_list *list;
	isl_space *space, *domain;
	isl_size size, i;

	if (argc != 3 || strcmp(argv[2], "access"))
		return 2;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "ctx");
	multi = map_multi_id(ctx, 1, 3, "R", "r", 0, "x");
	copy = isl_multi_id_copy(multi);
	equal = map_multi_id(ctx, 1, 3, "R", "r", 0, "x");
	list = isl_id_list_alloc(ctx, 1);
	list = isl_id_list_add(list,
		isl_id_alloc(ctx, NULL, &first_identity));
	first = isl_multi_id_from_id_list(
		named_set_space(ctx, 0, 1, "A", "a", 0), list);
	list = isl_id_list_alloc(ctx, 1);
	list = isl_id_list_add(list,
		isl_id_alloc(ctx, NULL, &second_identity));
	second = isl_multi_id_from_id_list(
		named_set_space(ctx, 0, 1, "A", "a", 0), list);
	empty = multi_id_sequence(
		named_set_space(ctx, 0, 0, "E", "e", 0), "z");
	space = isl_multi_id_get_space(multi);
	domain = isl_multi_id_get_domain_space(multi);
	require_ptr(multi, "multi-id");
	require_ptr(copy, "multi-id copy");
	require_ptr(equal, "equal multi-id");
	require_ptr(first, "first anonymous multi-id");
	require_ptr(second, "second anonymous multi-id");
	require_ptr(empty, "empty multi-id");
	require_ptr(space, "multi-id space");
	require_ptr(domain, "multi-id domain");
	size = isl_multi_id_size(multi);
	printf("MIDQ|ACCESS|C%d|S%ld|E%d|V",
		isl_multi_id_get_ctx(multi) == ctx, (long)size, size == 0);
	for (i = 0; i < size; ++i) {
		isl_id *id = isl_multi_id_get_at(multi, (int)i);
		if (i)
			putchar(',');
		print_name(isl_id_get_name(id));
		isl_id_free(id);
	}
	printf("|EQ%d,%d,%d|SPACE",
		isl_multi_id_plain_is_equal(multi, copy) == isl_bool_true,
		isl_multi_id_plain_is_equal(multi, equal) == isl_bool_true,
		isl_multi_id_plain_is_equal(first, second) == isl_bool_true);
	print_space_tree(space);
	fputs("|DOMAIN", stdout);
	print_space_tree(domain);
	printf("|EMPTY%d\n", isl_multi_id_size(empty) == 0);
	isl_space_free(domain);
	isl_space_free(space);
	isl_multi_id_free(empty);
	isl_multi_id_free(second);
	isl_multi_id_free(first);
	isl_multi_id_free(equal);
	isl_multi_id_free(copy);
	isl_multi_id_free(multi);
	isl_ctx_free(ctx);
	return 0;
}

static int run_multi_id_generated(int argc, char **argv) {
	isl_ctx *ctx;
	isl_multi_id *left, *right, *multi = NULL;

	if (argc < 3)
		return 2;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "ctx");
	if ((!strcmp(argv[2], "range_product") ||
	     !strcmp(argv[2], "flatten_range") ||
	     !strcmp(argv[2], "factor_range")) && argc == 5) {
		unsigned n_left = (unsigned)parse_long(argv[3]);
		unsigned n_right = (unsigned)parse_long(argv[4]);
		left = multi_id_sequence(
			named_set_space(ctx, 0, n_left, "B", "b", 0), "x");
		right = multi_id_sequence(
			named_set_space(ctx, 0, n_right, "D", "d", 0), "y");
		multi = isl_multi_id_range_product(left, right);
		if (!strcmp(argv[2], "flatten_range"))
			multi = isl_multi_id_flatten_range(multi);
		else if (!strcmp(argv[2], "factor_range"))
			multi = isl_multi_id_factor_range(multi);
	} else if (!strcmp(argv[2], "range_splice") && argc == 6) {
		unsigned n_left = (unsigned)parse_long(argv[3]);
		unsigned n_right = (unsigned)parse_long(argv[4]);
		unsigned position = (unsigned)parse_long(argv[5]);
		left = multi_id_sequence(
			named_set_space(ctx, 0, n_left, "B", "b", 0), "x");
		right = multi_id_sequence(
			named_set_space(ctx, 0, n_right, "D", "d", 0), "y");
		multi = isl_multi_id_range_splice(left, position, right);
	}
	require_ptr(multi, "generated multi-id operation");
	print_multi_id_tree(multi);
	isl_multi_id_free(multi);
	isl_ctx_free(ctx);
	return 0;
}

struct scc_oracle_data {
	int len;
	const char *edges;
	int *log;
	size_t calls;
};

static isl_bool scc_follows(int i, int j, void *user) {
	struct scc_oracle_data *data = user;

	data->log[2 * data->calls] = i;
	data->log[2 * data->calls + 1] = j;
	data->calls++;
	return data->edges[i * data->len + j] == '1'
		? isl_bool_true : isl_bool_false;
}

static int run_scc(int argc, char **argv) {
	isl_ctx *ctx;
	struct isl_tarjan_graph *graph;
	struct scc_oracle_data data;
	long parsed;
	int len, i, root = -1;
	size_t expected, component, member;

	if (argc != 4 && argc != 5)
		return 2;
	parsed = parse_long(argv[2]);
	if (parsed < 0 || parsed > INT_MAX)
		return 2;
	len = (int)parsed;
	if (argc == 5) {
		parsed = parse_long(argv[4]);
		if (parsed < 0 || parsed >= len)
			return 2;
		root = (int)parsed;
	}
	expected = (size_t)len * (size_t)len;
	if (strlen(argv[3]) != expected)
		return 2;
	for (i = 0; i < (int)expected; ++i)
		if (argv[3][i] != '0' && argv[3][i] != '1')
			return 2;
	data.len = len;
	data.edges = argv[3];
	data.log = expected
		? malloc(2 * expected * sizeof(*data.log))
		: NULL;
	if (expected && !data.log)
		return 3;
	data.calls = 0;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "ctx");
	if (root < 0)
		graph = isl_tarjan_graph_init(ctx, len, &scc_follows, &data);
	else
		graph = isl_tarjan_graph_component(ctx, len, root, &scc_follows,
			&data);
	require_ptr(graph, "isl_tarjan_graph");
	fputs("SCC|", stdout);
	component = 0;
	member = 0;
	for (i = 0; i < graph->op; ++i) {
		int node = graph->order[i];
		if (node < 0) {
			component++;
			member = 0;
			continue;
		}
		if (!member && component)
			putchar(';');
		else if (member)
			putchar(',');
		printf("%d", node);
		member++;
	}
	fputs("|LOG", stdout);
	for (i = 0; i < (int)data.calls; ++i)
		printf("%c%d,%d", i ? ';' : '|',
			data.log[2 * i], data.log[2 * i + 1]);
	putchar('\n');
	isl_tarjan_graph_free(graph);
	isl_ctx_free(ctx);
	free(data.log);
	return 0;
}

static int run_option_defaults(int argc, char **argv) {
	isl_ctx *ctx;
	const struct isl_options *options;
	int values[37];
	size_t i;

	if (argc != 2 && (argc != 3 || strcmp(argv[2], "polynomial")))
		return 2;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "ctx");
	options = isl_ctx_options(ctx);
	values[0] = isl_options_get_ast_always_print_block(ctx);
	values[1] = isl_options_get_ast_build_allow_else(ctx);
	values[2] = isl_options_get_ast_build_allow_or(ctx);
	values[3] = isl_options_get_ast_build_atomic_upper_bound(ctx);
	values[4] = isl_options_get_ast_build_detect_min_max(ctx);
	values[5] = isl_options_get_ast_build_exploit_nested_bounds(ctx);
	values[6] = isl_options_get_ast_build_group_coscheduled(ctx);
	values[7] = isl_options_get_ast_build_prefer_pdiv(ctx);
	values[8] = isl_options_get_ast_build_scale_strides(ctx);
	values[9] = isl_options_get_ast_print_macro_once(ctx);
	values[10] = isl_options_get_ast_print_outermost_block(ctx);
	values[11] = isl_options_get_coalesce_bounded_wrapping(ctx);
	values[12] = isl_options_get_coalesce_preserve_locals(ctx);
	values[13] = isl_options_get_gbr_only_first(ctx);
	values[14] = isl_options_get_pip_symmetry(ctx);
	values[15] = isl_options_get_schedule_carry_self_first(ctx);
	values[16] = isl_options_get_schedule_maximize_band_depth(ctx);
	values[17] = isl_options_get_schedule_maximize_coincidence(ctx);
	values[18] = isl_options_get_schedule_outer_coincidence(ctx);
	values[19] = isl_options_get_schedule_separate_components(ctx);
	values[20] = isl_options_get_schedule_serialize_sccs(ctx);
	values[21] = isl_options_get_schedule_split_scaled(ctx);
	values[22] = isl_options_get_schedule_treat_coalescing(ctx);
	values[23] = isl_options_get_schedule_whole_component(ctx);
	values[24] = isl_options_get_tile_scale_tile_loops(ctx);
	values[25] = isl_options_get_tile_shift_point_loops(ctx);
	values[26] = isl_options_get_ast_build_separation_bounds(ctx);
	values[27] = isl_options_get_schedule_algorithm(ctx);
	values[28] = isl_options_get_schedule_max_coefficient(ctx);
	values[29] = isl_options_get_schedule_max_constant_term(ctx);
	values[30] = options->context;
	values[31] = options->gbr;
	values[32] = options->closure;
	values[33] = options->convex;
	values[34] = options->schedule_parametric;
	values[35] = options->on_error;
	values[36] = options->print_stats;
	fputs("OPTIONS|", stdout);
	for (i = 0; i < sizeof(values) / sizeof(values[0]); ++i) {
		if (i)
			putchar(',');
		printf("%d", values[i]);
	}
	if (argc == 3)
		printf(",%d,%d,%d", isl_options_get_bound(ctx),
			options->bernstein_recurse, options->bernstein_triangulate);
	printf("|%lu|%s", isl_ctx_get_max_operations(ctx),
		isl_options_get_ast_iterator_type(ctx));
	putchar('\n');
	isl_ctx_free(ctx);
	return 0;
}
static int run_space_helpers(void) {
	isl_ctx *ctx = isl_ctx_alloc();
	isl_space *base = isl_space_alloc(ctx, 1, 1, 1);
	isl_space *wrapped, *drifted, *flat, *changed;
	size_t i, j;
	unsigned n_div;

	base = isl_space_set_dim_name(base, isl_dim_param, 0, "p");
	base = isl_space_set_tuple_name(base, isl_dim_in, "D");
	base = isl_space_set_tuple_name(base, isl_dim_out, "R");
	base = isl_space_set_dim_name(base, isl_dim_in, 0, "x");
	base = isl_space_set_dim_name(base, isl_dim_out, 0, "y");
	require_ptr(base, "named map for space helpers");
	wrapped = isl_space_wrap(isl_space_copy(base));
	drifted = isl_space_wrap(isl_space_copy(base));
	require_ptr(wrapped, "wrap map for space helpers");
	require_ptr(drifted, "wrap map for nested parameter drift");
	/* Simulate a nested space before parameter synchronization. */
	drifted->nested[1] = isl_space_set_dim_name(drifted->nested[1],
		isl_dim_param, 0, "q");
	require_ptr(drifted->nested[1], "drifted nested space");
	flat = isl_space_set_alloc(ctx, 1, 2);
	flat = isl_space_set_dim_name(flat, isl_dim_param, 0, "p");
	flat = isl_space_set_dim_name(flat, isl_dim_set, 0, "x");
	flat = isl_space_set_dim_name(flat, isl_dim_set, 1, "y");
	changed = isl_space_wrap(isl_space_set_tuple_name(
		isl_space_copy(base), isl_dim_out, "S"));

	/* Same order as space_helpers_match_c_fixture in space.rs. */
	isl_space *spaces[] = {
		isl_space_params_alloc(ctx, 0),
		isl_space_set_alloc(ctx, 0, 0),
		isl_space_alloc(ctx, 0, 0, 0),
		isl_space_set_tuple_name(isl_space_alloc(ctx, 0, 0, 0),
			isl_dim_in, "Z"),
		base,
		isl_space_insert_dims(isl_space_copy(base), isl_dim_param, 1, 1),
		isl_space_set_dim_name(isl_space_copy(base), isl_dim_in, 0, "z"),
		wrapped,
		flat,
		drifted,
		isl_space_set_dim_name(isl_space_params_alloc(ctx, 2),
			isl_dim_param, 0, "p"),
		isl_space_set_dim_name(isl_space_params_alloc(ctx, 2),
			isl_dim_param, 1, "p"),
		changed,
		isl_space_set_tuple_name(isl_space_set_alloc(ctx, 0, 0),
			isl_dim_set, "Z"),
	};
	size_t count = sizeof(spaces) / sizeof(spaces[0]);

	for (i = 0; i < count; ++i)
		require_ptr(spaces[i], "space helper fixture");

	puts("CMP");
	for (i = 0; i < count; ++i) {
		for (j = 0; j < count; ++j) {
			int cmp = isl_space_cmp(spaces[i], spaces[j]);
			putchar(cmp < 0 ? '-' : cmp > 0 ? '+' : '=');
		}
		putchar('\n');
	}
	puts("IDS");
	for (i = 0; i < count; ++i) {
		for (j = 0; j < count; ++j)
			printf("%d", isl_space_has_equal_ids(spaces[i], spaces[j]));
		putchar('\n');
	}
	puts("UNDERLYING");
	for (n_div = 0; n_div <= 2; n_div += 2) {
		for (i = 0; i < count; ++i) {
			isl_space *underlying = isl_space_underlying(
				isl_space_copy(spaces[i]), n_div);
			require_ptr(underlying, "space underlying");
			isl_size dims = isl_space_dim(underlying, isl_dim_set);
			isl_space *anonymous = isl_space_set_alloc(ctx, 0,
				(unsigned)dims);
			printf("%s%ld:%d", i ? " " : "", (long)dims,
				isl_space_is_equal(underlying, anonymous) &&
				isl_space_has_equal_ids(underlying, anonymous));
			isl_space_free(anonymous);
			isl_space_free(underlying);
		}
		putchar('\n');
	}
	printf("HASH|%d%d\n", isl_space_is_equal(wrapped, drifted),
		isl_space_get_full_hash(wrapped) ==
		isl_space_get_full_hash(drifted));
	for (i = 0; i < count; ++i)
		isl_space_free(spaces[i]);
	isl_ctx_free(ctx);
	return 0;
}

static int run_ast_integer(int argc, char **argv) {
	isl_ctx *ctx;
	isl_val *value, *stored;
	isl_ast_expr *expr;
	int matches = 0;

	if (argc != 3)
		return 2;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "ctx");
	isl_options_set_on_error(ctx, ISL_ON_ERROR_CONTINUE);
	value = is_named_val(argv[2]) ? named_val(ctx, argv[2]) :
		isl_val_read_from_str(ctx, argv[2]);
	require_ptr(value, "AST integer input");
	expr = isl_ast_expr_from_val(isl_val_copy(value));
	if (expr) {
		stored = isl_ast_expr_get_val(expr);
		require_ptr(stored, "AST integer value");
		matches = isl_ast_expr_get_type(expr) == isl_ast_expr_int &&
			isl_val_eq(stored, value) == isl_bool_true;
		isl_val_free(stored);
	}
	printf("ASTINTEGER|%d,%d\n", expr != NULL, matches);
	isl_ast_expr_free(expr);
	isl_val_free(value);
	isl_ctx_free(ctx);
	return 0;
}

static int run_ast_options(int argc, char **argv) {
	isl_ctx *ctx;
	isl_ast_build *build, *configured;
	isl_union_map *options;

	if (argc != 3)
		return 2;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "ctx");
	build = isl_ast_build_from_context(isl_set_universe(isl_space_set_alloc(ctx, 0, 1)));
	require_ptr(build, "AST build");
	options = isl_union_map_read_from_str(ctx, argv[2]);
	require_ptr(options, "AST options");
	configured = isl_ast_build_set_options(isl_ast_build_copy(build),
		isl_union_map_copy(options));
	printf("ASTOPTIONS|%d\n", configured &&
		isl_union_map_is_equal(configured->options, options) == isl_bool_true &&
		isl_union_map_is_empty(build->options) == isl_bool_true);
	isl_ast_build_free(configured);
	isl_ast_build_free(build);
	isl_union_map_free(options);
	isl_ctx_free(ctx);
	return 0;
}

static void print_flow_result(isl_ctx *ctx, const char *name,
	isl_union_map *relation, const char *expected_text) {
	isl_union_map *expected = isl_union_map_read_from_str(ctx, expected_text);
	require_ptr(relation, name);
	require_ptr(expected, "expected flow result");
	printf("%s|%ld|%d\n", name, (long)isl_union_map_n_map(relation),
		isl_union_map_is_equal(relation, expected) == isl_bool_true);
	isl_union_map_free(expected);
	isl_union_map_free(relation);
}

static int run_flow(int argc) {
	isl_ctx *ctx;
	isl_union_map *sink;
	isl_union_access_info *access, *explicit_empty;
	isl_union_flow *flow;
	isl_space *parameters;
	char *defaults, *expected_defaults, *configured;

	if (argc != 2)
		return 2;
	ctx = isl_ctx_alloc();
	require_ptr(ctx, "ctx");
	sink = isl_union_map_read_from_str(ctx,
		"[p] -> { Rmust[] -> A[2]; Rmay[] -> B[3]; Rnone[] -> C[4] }");
	require_ptr(sink, "sink");
	parameters = isl_union_map_get_space(sink);
	access = isl_union_access_info_from_sink(sink);
	require_ptr(access, "access info");
	defaults = isl_union_access_info_to_str(access);
	require_ptr(defaults, "default access info");
	explicit_empty = isl_union_access_info_set_schedule(isl_union_access_info_copy(access),
		isl_schedule_empty(parameters));
	require_ptr(explicit_empty, "explicit empty schedule");
	expected_defaults = isl_union_access_info_to_str(explicit_empty);
	require_ptr(expected_defaults, "explicit empty schedule string");
	printf("DEFAULT|%d,%d,%d,%d\n",
		!strcmp(defaults, expected_defaults),
		strstr(defaults, "must_source:") == NULL,
		strstr(defaults, "may_source:") == NULL,
		strstr(defaults, "kill:") == NULL);
	free(expected_defaults);
	free(defaults);
	isl_union_access_info_free(explicit_empty);

	access = isl_union_access_info_set_must_source(access,
		isl_union_map_read_from_str(ctx, "[p] -> { W[] -> A[2] }"));
	access = isl_union_access_info_set_may_source(access,
		isl_union_map_read_from_str(ctx, "[p] -> { P[] -> B[3] }"));
	access = isl_union_access_info_set_schedule_map(access,
		isl_union_map_read_from_str(ctx,
			"[p] -> { W[] -> [0]; P[] -> [0]; "
			"Rmust[] -> [1]; Rmay[] -> [1]; Rnone[] -> [1] }"));
	require_ptr(access, "configured access info");
	configured = isl_union_access_info_to_str(access);
	require_ptr(configured, "configured access info string");
	printf("OVERRIDE|%d\n", strstr(configured, "schedule_map:") != NULL &&
		strstr(configured, "schedule:") == NULL);
	free(configured);

	flow = isl_union_access_info_compute_flow(access);
	require_ptr(flow, "flow");
	print_flow_result(ctx, "MUST", isl_union_flow_get_must_dependence(flow),
		"[p] -> { W[] -> Rmust[] }");
	print_flow_result(ctx, "MAY", isl_union_flow_get_may_dependence(flow),
		"[p] -> { W[] -> Rmust[]; P[] -> Rmay[] }");
	print_flow_result(ctx, "FULL_MUST", isl_union_flow_get_full_must_dependence(flow),
		"[p] -> { W[] -> [Rmust[] -> A[2]] }");
	print_flow_result(ctx, "FULL_MAY", isl_union_flow_get_full_may_dependence(flow),
		"[p] -> { W[] -> [Rmust[] -> A[2]]; P[] -> [Rmay[] -> B[3]] }");
	print_flow_result(ctx, "MUST_NO_SOURCE", isl_union_flow_get_must_no_source(flow),
		"[p] -> { Rnone[] -> C[4] }");
	print_flow_result(ctx, "MAY_NO_SOURCE", isl_union_flow_get_may_no_source(flow),
		"[p] -> { Rnone[] -> C[4]; Rmay[] -> B[3] }");
	isl_union_flow_free(flow);
	isl_ctx_free(ctx);
	return 0;
}

/* Stage 2A arithmetic and structural fixtures. */
static int run_compression(int argc, char **argv)
{
	isl_ctx *ctx = isl_ctx_alloc();
	isl_mat *b, *a, *t, *t2 = NULL;
	isl_vec *d;
	int rows, cols, i, index = 5;
	const char *op;
	if (argc < 5)
		return 2;
	op = argv[2];
	rows = (int)parse_long(argv[3]);
	cols = (int)parse_long(argv[4]);
	b = read_matrix_values(ctx, rows, cols, argv, &index);
	if (!strcmp(op, "variable")) {
		t = isl_mat_variable_compression(b, &t2);
	} else if (!strcmp(op, "final")) {
		t = isl_mat_final_variable_compression(b, (int)parse_long(argv[index++]), &t2);
	} else if (!strcmp(op, "parameter")) {
		d = isl_vec_alloc(ctx, rows);
		for (i = 0; i < rows; ++i)
			d = isl_vec_set_element_si(d, i, parse_long(argv[index++]));
		t = isl_mat_parameter_compression(b, d);
	} else if (!strcmp(op, "extended")) {
		int a_cols = (int)parse_long(argv[index++]);
		a = read_matrix_values(ctx, rows, a_cols, argv, &index);
		t = isl_mat_parameter_compression_ext(b, a);
	} else {
		exit(2);
	}
	if (argc != index)
		exit(2);
	require_ptr(t, op);
	print_matrix_payload(t);
	putchar('\n');
	if (t2) {
		print_matrix_payload(t2);
		putchar('\n');
	}
	isl_mat_free(t2);
	isl_mat_free(t);
	isl_ctx_free(ctx);
	return 0;
}

static isl_basic_map *read_stage2_basic(isl_ctx *ctx, char **argv, int *index,
	int is_set)
{
	int p = (int)parse_long(argv[(*index)++]);
	int in = (int)parse_long(argv[(*index)++]);
	int out = (int)parse_long(argv[(*index)++]);
	int nd = (int)parse_long(argv[(*index)++]);
	int ne = (int)parse_long(argv[(*index)++]);
	int ni = (int)parse_long(argv[(*index)++]);
	int rational = (int)parse_long(argv[(*index)++]);
	int width = 1 + p + in + out + nd;
	isl_space *space = is_set ? isl_space_set_alloc(ctx, p, out) :
		isl_space_alloc(ctx, p, in, out);
	isl_basic_map *basic = isl_basic_map_alloc_space(space, nd, ne, ni);
	int i, j, k;
	require_ptr(basic, "stage 2 basic allocation");
	if (rational)
		ISL_F_SET(basic, ISL_BASIC_MAP_RATIONAL);
	for (i = 0; i < nd; ++i) {
		k = isl_basic_map_alloc_div(basic);
		if (k < 0)
			exit(3);
		for (j = 0; j <= width; ++j)
			isl_int_set_si(basic->div[k][j], parse_long(argv[(*index)++]));
	}
	for (i = 0; i < ne; ++i) {
		k = isl_basic_map_alloc_equality(basic);
		if (k < 0)
			exit(3);
		for (j = 0; j < width; ++j)
			isl_int_set_si(basic->eq[k][j], parse_long(argv[(*index)++]));
	}
	for (i = 0; i < ni; ++i) {
		k = isl_basic_map_alloc_inequality(basic);
		if (k < 0)
			exit(3);
		for (j = 0; j < width; ++j)
			isl_int_set_si(basic->ineq[k][j], parse_long(argv[(*index)++]));
	}
	return basic;
}

static void print_stage2_basic(isl_basic_map *basic)
{
	isl_local_space *local;
	require_ptr(basic, "stage 2 basic result");
	print_bmap_constraints(basic);
	local = isl_basic_map_get_local_space(basic);
	print_ls_divs(local);
	isl_local_space_free(local);
	printf("EMPTY|%d\n", isl_basic_map_plain_is_empty(basic));
}

extern isl_basic_map *isl_basic_map_plain_gist(isl_basic_map *, isl_basic_map *);
extern isl_bool isl_basic_map_plain_is_disjoint(isl_basic_map *, isl_basic_map *);
extern isl_bool isl_basic_map_plain_is_singleton(isl_basic_map *);

static int run_stage2_basic(int argc, char **argv)
{
	isl_ctx *ctx = isl_ctx_alloc();
	isl_basic_map *basic, *other;
	isl_val *v;
	int index = 3;
	const char *op;
	if (argc < 10)
		return 2;
	op = argv[2];
	basic = read_stage2_basic(ctx, argv, &index, 0);
	if (!strcmp(op, "normalize"))
		basic = isl_basic_map_normalize_constraints(basic);
	else if (!strcmp(op, "gauss"))
		basic = isl_basic_map_gauss(basic, NULL);
	else if (!strcmp(op, "sort"))
		basic = isl_basic_map_sort_constraints(basic);
	else if (!strcmp(op, "unit"))
		basic = isl_basic_map_eliminate_pure_unit_divs(basic);
	else if (!strcmp(op, "reduce"))
		basic = isl_basic_map_reduce_coefficients(basic);
	else if (!strcmp(op, "finalize"))
		basic = isl_basic_map_finalize(basic);
	else if (!strcmp(op, "hull"))
		basic = isl_basic_map_plain_affine_hull(basic);
	else if (!strcmp(op, "sort-divs"))
		basic = isl_basic_map_sort_divs(basic);
	else if (!strcmp(op, "order-divs"))
		basic = isl_basic_map_order_divs(basic);
	else if (!strcmp(op, "duplicate"))
		basic = isl_basic_map_remove_duplicate_constraints(basic, NULL, 1);
	else if (!strcmp(op, "pairs"))
		basic = isl_basic_map_detect_inequality_pairs(basic, NULL);
	else if (!strcmp(op, "align")) {
		other = read_stage2_basic(ctx, argv, &index, 0);
		basic = isl_basic_map_align_divs(basic, other);
		isl_basic_map_free(other);
	} else if (!strcmp(op, "gist")) {
		other = read_stage2_basic(ctx, argv, &index, 0);
		basic = isl_basic_map_plain_gist(basic, other);
	} else if (!strcmp(op, "union-gist")) {
		isl_map *map = isl_map_from_basic_map(basic);
		other = read_stage2_basic(ctx, argv, &index, 0);
		map = isl_map_plain_gist_basic_map(map, other);
		require_ptr(map, "union plain gist");
		{
			isl_basic_map_list *parts = isl_map_get_basic_map_list(map);
			basic = isl_basic_map_list_get_at(parts, 0);
			isl_basic_map_list_free(parts);
		}
		isl_map_free(map);
	} else if (!strcmp(op, "drop-other")) {
		basic = isl_basic_map_drop_constraints_not_involving_dims(basic, isl_dim_out, 0, 1);
	} else if (!strcmp(op, "reverse")) {
		basic = isl_basic_map_reverse(basic);
	} else if (!strcmp(op, "neg")) {
		basic = isl_basic_map_neg(basic);
	} else if (!strcmp(op, "underlying")) {
		basic = isl_basic_map_underlying_set(basic);
	} else if (!strcmp(op, "disjoint")) {
		other = read_stage2_basic(ctx, argv, &index, 0);
		printf("%d\n", isl_basic_map_plain_is_disjoint(basic, other));
		isl_basic_map_free(other);
	} else if (!strcmp(op, "predicates")) {
		other = isl_basic_map_reverse(isl_basic_map_copy(basic));
		printf("%d,%d,%d,%d,%d,%d,", isl_basic_map_plain_is_empty(basic),
			isl_basic_map_plain_is_non_empty(basic),
			isl_basic_map_plain_is_universe(basic),
			isl_basic_map_plain_is_singleton(basic),
			isl_basic_map_plain_is_single_valued(basic),
			isl_basic_map_plain_is_single_valued(other));
		isl_basic_map_free(other);
		v = isl_basic_map_plain_get_val_if_fixed(basic, isl_dim_out, 0);
		print_val_token(v);
		isl_val_free(v);
		putchar('\n');
	} else {
		exit(2);
	}
	if (strcmp(op, "disjoint") && strcmp(op, "predicates"))
		print_stage2_basic(basic);
	if (argc != index)
		exit(2);
	isl_basic_map_free(basic);
	isl_ctx_free(ctx);
	return 0;
}

extern isl_map *isl_map_normalize(isl_map *);
extern isl_bool isl_map_plain_is_disjoint(isl_map *, isl_map *);
extern isl_basic_map *isl_basic_map_floordiv(isl_basic_map *, isl_int);

static void print_stage2_union(isl_map *map)
{
	int i;
	require_ptr(map, "stage 2 union result");
	printf("PARTS|%d\n", map->n);
	for (i = 0; i < map->n; ++i)
		print_stage2_basic(map->p[i]);
}

static int run_stage2_algebra(int argc, char **argv)
{
	isl_ctx *ctx = isl_ctx_alloc();
	const char *op = argv[2];
	int is_set = (int)parse_long(argv[3]);
	int index = 4;
	isl_basic_map *basic = read_stage2_basic(ctx, argv, &index, is_set);
	isl_basic_map *other;
	isl_mat *forward = NULL, *backward = NULL;
	isl_map *map;
	int render = 1;

	if (!strcmp(op, "redundant"))
		basic = isl_basic_map_remove_redundancies(basic);
	else if (!strcmp(op, "implicit"))
		basic = isl_basic_map_implicit_equalities(basic);
	else if (!strcmp(op, "cone"))
		basic = isl_basic_set_recession_cone(basic);
	else if (!strcmp(op, "simplify"))
		basic = isl_basic_map_simplify(basic);
	else if (!strcmp(op, "drop-divs"))
		basic = isl_basic_map_drop_redundant_divs(basic);
	else if (!strcmp(op, "remove-unknown"))
		basic = isl_basic_map_remove_unknown_divs(basic);
	else if (!strcmp(op, "drop-unknown"))
		basic = isl_basic_map_drop_constraints_involving_unknown_divs(basic);
	else if (!strcmp(op, "remove-equalities"))
		basic = isl_basic_set_remove_equalities(basic, &forward, &backward);
	else if (!strcmp(op, "domain"))
		basic = (isl_basic_map *)isl_basic_map_domain(basic);
	else if (!strcmp(op, "range"))
		basic = (isl_basic_map *)isl_basic_map_range(basic);
	else if (!strcmp(op, "params"))
		basic = isl_basic_set_params(basic);
	else if (!strcmp(op, "domain-map"))
		basic = isl_basic_map_domain_map(basic);
	else if (!strcmp(op, "range-map"))
		basic = isl_basic_map_range_map(basic);
	else if (!strcmp(op, "apply"))
		basic = isl_basic_set_apply(basic, read_stage2_basic(ctx, argv, &index, 0));
	else if (!strcmp(op, "intersect-domain"))
		basic = isl_basic_map_intersect_domain(basic, (public_isl_basic_set *)read_stage2_basic(ctx, argv, &index, 1));
	else if (!strcmp(op, "intersect-range"))
		basic = isl_basic_map_intersect_range(basic, (public_isl_basic_set *)read_stage2_basic(ctx, argv, &index, 1));
	else if (!strcmp(op, "intersect-params"))
		basic = isl_basic_map_intersect_params(basic, (public_isl_basic_set *)read_stage2_basic(ctx, argv, &index, 1));
	else if (!strcmp(op, "intersect"))
		basic = isl_basic_map_intersect(basic, read_stage2_basic(ctx, argv, &index, is_set));
	else if (!strcmp(op, "apply-range"))
		basic = isl_basic_map_apply_range(basic, read_stage2_basic(ctx, argv, &index, 0));
	else if (!strcmp(op, "apply-domain"))
		basic = isl_basic_map_apply_domain(basic, read_stage2_basic(ctx, argv, &index, 0));
	else if (!strcmp(op, "sum"))
		basic = isl_basic_map_sum(basic, read_stage2_basic(ctx, argv, &index, is_set));
	else if (!strcmp(op, "project") || !strcmp(op, "eliminate") || !strcmp(op, "remove-dims")
		|| !strcmp(op, "drop-constraints") || !strcmp(op, "remove-involving")) {
		enum isl_dim_type dim = dim_type(parse_long(argv[index++]));
		unsigned first = (unsigned)parse_long(argv[index++]);
		unsigned count = (unsigned)parse_long(argv[index++]);
		if (!strcmp(op, "project"))
			basic = isl_basic_map_project_out(basic, dim, first, count);
		else if (!strcmp(op, "eliminate"))
			basic = isl_basic_map_eliminate(basic, dim, first, count);
		else if (!strcmp(op, "remove-dims"))
			basic = isl_basic_map_remove_dims(basic, dim, first, count);
		else if (!strcmp(op, "drop-constraints"))
			basic = isl_basic_map_drop_constraints_involving_dims(basic, dim, first, count);
		else
			basic = isl_basic_map_remove_divs_involving_dims(basic, dim, first, count);
	} else if (!strcmp(op, "fix-si") || !strcmp(op, "fix-val") || !strcmp(op, "lower") || !strcmp(op, "upper")) {
		int value = (int)parse_long(argv[index++]);
		if (!strcmp(op, "fix-si"))
			basic = isl_basic_map_fix_si(basic, isl_dim_out, 0, value);
		else if (!strcmp(op, "fix-val"))
			basic = isl_basic_map_fix_val(basic, isl_dim_out, 0, isl_val_int_from_si(ctx, value));
		else if (!strcmp(op, "lower"))
			basic = isl_basic_set_lower_bound_val(basic, isl_dim_set, 0, isl_val_int_from_si(ctx, value));
		else
			basic = isl_basic_set_upper_bound_val(basic, isl_dim_set, 0, isl_val_int_from_si(ctx, value));
	} else if (!strcmp(op, "equate"))
		basic = isl_basic_map_equate(basic, isl_dim_in, 0, isl_dim_out, 0);
	else if (!strcmp(op, "order-ge"))
		basic = isl_basic_map_order_ge(basic, isl_dim_in, 0, isl_dim_out, 0);
	else if (!strcmp(op, "order-gt"))
		basic = isl_basic_map_order_gt(basic, isl_dim_in, 0, isl_dim_out, 0);
	else if (!strcmp(op, "floordiv")) {
		isl_int denominator;
		isl_int_init(denominator);
		isl_int_set_si(denominator, parse_long(argv[index++]));
		basic = isl_basic_map_floordiv(basic, denominator);
		isl_int_clear(denominator);
	} else if (!strcmp(op, "preimage") || !strcmp(op, "preimage-domain") || !strcmp(op, "preimage-range")) {
		isl_multi_aff *aff = isl_multi_aff_read_from_str(ctx, argv[index++]);
		if (!strcmp(op, "preimage"))
			basic = isl_basic_set_preimage_multi_aff(basic, aff);
		else if (!strcmp(op, "preimage-domain"))
			basic = isl_basic_map_preimage_domain_multi_aff(basic, aff);
		else
			basic = isl_basic_map_preimage_range_multi_aff(basic, aff);
	} else {
		other = read_stage2_basic(ctx, argv, &index, is_set);
		map = isl_map_from_basic_map(basic);
		basic = NULL;
		render = 0;
		if (!strcmp(op, "union-normalize")) {
			map = isl_map_add_basic_map(isl_map_grow(map, 1), other);
			map = isl_map_normalize(map);
			print_stage2_union(map);
		} else {
			isl_map *right = isl_map_from_basic_map(other);
			if (!strcmp(op, "union")) {
				map = isl_map_union(map, right);
				print_stage2_union(map);
			} else {
				printf("%d\n", !strcmp(op, "plain-equal")
					? isl_map_plain_is_equal(map, right)
					: isl_map_plain_is_disjoint(map, right));
				isl_map_free(right);
			}
		}
		isl_map_free(map);
	}
	if (render)
		print_stage2_basic(basic);
	if (forward) {
		print_matrix_payload(forward);
		putchar('\n');
		print_matrix_payload(backward);
		putchar('\n');
		isl_mat_free(forward);
		isl_mat_free(backward);
	}
	if (argc != index)
		exit(2);
	isl_basic_map_free(basic);
	isl_ctx_free(ctx);
	return 0;
}

static int run_stage2_union_algebra(int argc, char **argv)
{
	isl_ctx *ctx = isl_ctx_alloc();
	const char *op = argv[2];
	int is_set = (int)parse_long(argv[3]);
	int index = 4;
	isl_basic_map *a = read_stage2_basic(ctx, argv, &index, is_set);
	isl_basic_map *b = read_stage2_basic(ctx, argv, &index, is_set);
	isl_map *map = isl_map_from_basic_map(a);
	map = isl_map_add_basic_map(isl_map_grow(map, 1), b);

	if (!strcmp(op, "project"))
		map = isl_map_project_out(map, isl_dim_out, 0, 1);
	else if (!strcmp(op, "eliminate"))
		map = isl_map_eliminate(map, isl_dim_out, 0, 1);
	else if (!strcmp(op, "remove-dims"))
		map = isl_map_remove_dims(map, isl_dim_out, 0, 1);
	else if (!strcmp(op, "domain"))
		map = (isl_map *)isl_map_domain(map);
	else if (!strcmp(op, "range"))
		map = (isl_map *)isl_map_range(map);
	else if (!strcmp(op, "params"))
		map = (isl_map *)isl_map_params(map);
	else if (!strcmp(op, "domain-map"))
		map = isl_map_domain_map(map);
	else if (!strcmp(op, "range-map"))
		map = isl_map_range_map(map);
	else if (!strcmp(op, "fix-val"))
		map = isl_map_fix_val(map, isl_dim_out, 0, isl_val_int_from_si(ctx, 3));
	else if (!strcmp(op, "fix-si"))
		map = isl_map_fix_si(map, isl_dim_out, 0, 3);
	else if (!strcmp(op, "upper"))
		map = isl_map_upper_bound_val(map, isl_dim_out, 0, isl_val_int_from_si(ctx, 3));
	else if (!strcmp(op, "order-ge"))
		map = isl_map_order_ge(map, isl_dim_in, 0, isl_dim_out, 0);
	else if (!strcmp(op, "preimage"))
		map = (isl_map *)isl_set_preimage_multi_aff(map, isl_multi_aff_read_from_str(ctx, argv[index++]));
	else if (!strcmp(op, "preimage-domain"))
		map = isl_map_preimage_domain_multi_aff(map, isl_multi_aff_read_from_str(ctx, argv[index++]));
	else if (!strcmp(op, "preimage-range"))
		map = isl_map_preimage_range_multi_aff(map, isl_multi_aff_read_from_str(ctx, argv[index++]));
	else
		exit(2);
	if (argc != index)
		exit(2);
	print_stage2_union(map);
	isl_map_free(map);
	isl_ctx_free(ctx);
	return 0;
}

static int run_stage2_lp(int argc, char **argv)
{
	isl_ctx *ctx = isl_ctx_alloc();
	int max = (int)parse_long(argv[4]);
	int index = 5;
	if (!strcmp(argv[2], "val")) {
		isl_basic_set *set = isl_basic_set_read_from_str(ctx, argv[index++]);
		isl_aff *aff = isl_aff_read_from_str(ctx, argv[index++]);
		isl_val *value = max ? isl_basic_set_max_lp_val(set, aff) : isl_basic_set_min_lp_val(set, aff);
		require_ptr(value, "affine LP value");
		print_val_token(value);
		isl_val_free(value);
		isl_aff_free(aff);
		isl_basic_set_free(set);
	} else {
		int exact = (int)parse_long(argv[3]);
		isl_basic_map *basic = read_stage2_basic(ctx, argv, &index, !strcmp(argv[2], "basic"));
		isl_map *map = NULL;
		isl_size i, width = isl_basic_map_dim(basic, isl_dim_all) + 1;
		isl_int d, n, result_d;
		enum isl_lp_result result;
		isl_vec *objective, *witness = NULL;
		if (!strcmp(argv[2], "union")) {
			isl_basic_map *other = read_stage2_basic(ctx, argv, &index, 0);
			width = isl_space_dim(basic->dim, isl_dim_all) + 1;
			map = isl_map_from_basic_map(basic);
			map = isl_map_add_basic_map(isl_map_grow(map, 1), other);
			basic = NULL;
		}
		objective = isl_vec_alloc(ctx, (unsigned)width);
		require_ptr(objective, "LP objective");
		for (i = 0; i < width; ++i)
			isl_int_set_si(objective->el[i], parse_long(argv[index++]));
		isl_int_init(d);
		isl_int_init(n);
		isl_int_init(result_d);
		isl_int_set_si(d, parse_long(argv[index++]));
		isl_int_set_si(result_d, 1);
		if (map)
			result = isl_map_solve_lp(map, max, objective->el, d, &n,
				exact ? &result_d : NULL, NULL);
		else
			result = isl_basic_set_solve_lp(basic, max, objective->el, d, &n,
				exact ? &result_d : NULL, &witness);
		if (result == isl_lp_empty)
			fputs("empty", stdout);
		else if (result == isl_lp_unbounded)
			fputs("unbounded", stdout);
		else if (result == isl_lp_ok) {
			isl_val *value = isl_val_div(isl_val_int_from_si(ctx, isl_int_get_si(n)),
				isl_val_int_from_si(ctx, isl_int_get_si(result_d)));
			print_val_token(value);
			isl_val_free(value);
			if (witness)
				for (i = 0; i < (isl_size)witness->size; ++i)
					printf(",%ld", (long)isl_int_get_si(witness->el[i]));
		} else
			exit(3);
		isl_int_clear(result_d);
		isl_int_clear(n);
		isl_int_clear(d);
		isl_vec_free(witness);
		isl_vec_free(objective);
		isl_basic_map_free(basic);
		isl_map_free(map);
	}
	if (argc != index)
		exit(2);
	putchar('\n');
	isl_ctx_free(ctx);
	return 0;
}

extern isl_stat isl_basic_set_dim_residue_class(isl_basic_set *, int,
	isl_int *, isl_int *);

static int run_residue_class(int argc, char **argv)
{
	isl_ctx *ctx = isl_ctx_alloc();
	isl_basic_set *basic;
	isl_set *set;
	isl_val *m = NULL, *r = NULL;
	int pos, index = 4;
	const char *op;
	if (argc < 5)
		return 2;
	op = argv[2];
	pos = (int)parse_long(argv[3]);
	if (!strcmp(op, "basic")) {
		isl_int modulo, residue;
		isl_int_init(modulo);
		isl_int_init(residue);
		basic = read_stage2_basic(ctx, argv, &index, 1);
		if (isl_basic_set_dim_residue_class(basic, pos, &modulo, &residue) < 0)
			exit(3);
		printf("%ld,%ld\n", (long)isl_int_get_si(modulo), (long)isl_int_get_si(residue));
		isl_int_clear(residue);
		isl_int_clear(modulo);
		isl_basic_set_free(basic);
	} else {
		set = isl_set_read_from_str(ctx, argv[index++]);
		require_ptr(set, "residue class set");
		if (isl_set_dim_residue_class_val(set, pos, &m, &r) < 0)
			exit(3);
		print_val_token(m);
		putchar(',');
		print_val_token(r);
		putchar('\n');
		isl_val_free(r);
		isl_val_free(m);
		isl_set_free(set);
	}
	if (argc != index)
		exit(2);
	isl_ctx_free(ctx);
	return 0;
}

static int run_stage2_local(int argc)
{
	isl_ctx *ctx = isl_ctx_alloc();
	char *left_rows[] = { "2", "1", "1", "3", "-1", "0", "1" };
	char *right_rows[] = { "2", "1", "1", "0", "0", "0", "0" };
	isl_local_space *left, *right;
	isl_vec *v;
	int i = 0;
	if (argc != 2)
		return 2;
	left = read_set_local_space(ctx, 0, 1, 2, left_rows, &i);
	i = 0;
	right = read_set_local_space(ctx, 0, 1, 2, right_rows, &i);
	i = isl_local_cmp(left->div, right->div);
	printf("%d,%d,%d,%d\n", (i > 0) - (i < 0),
		isl_local_involves_vars(left->div, 0, 1),
		isl_local_involves_vars(left->div, 1, 1),
		isl_local_involves_vars(left->div, 2, 1));
	v = isl_vec_alloc(ctx, 2);
	v = isl_vec_set_element_si(v, 0, 1);
	v = isl_vec_set_element_si(v, 1, -8);
	v = isl_local_extend_point_vec(left->div, v);
	require_ptr(v, "extended local point");
	print_vector_payload(v);
	putchar('\n');
	isl_vec_free(v);
	isl_local_space_free(right);
	isl_local_space_free(left);
	isl_ctx_free(ctx);
	return 0;
}

static void print_stage2_space(isl_basic_map *basic)
{
	isl_space *space = isl_basic_map_get_space(basic);
	print_space_tree(space);
	putchar('\n');
	isl_space_free(space);
}

static int run_stage2_transforms(int argc, char **argv)
{
	isl_ctx *ctx = isl_ctx_alloc();
	isl_map *map = NULL;
	isl_set *set = NULL;
	isl_basic_map *basic;
	isl_basic_map_list *parts;
	isl_multi_val *fixed;
	const char *op;
	int i;
	if (argc != 3)
		return 2;
	op = argv[2];
	if (!strcmp(op, "domain-reverse")) {
		map = isl_map_read_from_str(ctx, "{ [A[i] -> B[j,k]] -> C[x] : i + 2j + 3k + 4x >= 5 }");
		map = isl_map_domain_reverse(map);
	} else if (!strcmp(op, "range-reverse")) {
		map = isl_map_read_from_str(ctx, "{ C[x] -> [A[i] -> B[j,k]] : i + 2j + 3k + 4x >= 5 }");
		map = isl_map_range_reverse(map);
	} else if (!strcmp(op, "wrapped-reverse")) {
		set = isl_set_read_from_str(ctx, "{ [A[i] -> B[j,k]] : i + 2j + 3k >= 5 }");
		map = isl_set_wrapped_reverse(set);
	} else if (!strcmp(op, "from-domain")) {
		set = isl_set_read_from_str(ctx, "{ S[i] : i >= 5 }");
		map = isl_map_from_domain((public_isl_set *)set);
	} else if (!strcmp(op, "from-range")) {
		set = isl_set_read_from_str(ctx, "{ S[i] : i >= 5 }");
		map = isl_map_from_range((public_isl_set *)set);
	} else if (!strcmp(op, "from-params")) {
		set = isl_set_read_from_str(ctx, "[p] -> { : p >= 5 }");
		map = isl_set_from_params(set);
	} else if (!strcmp(op, "union-disjoint")) {
		map = isl_map_read_from_str(ctx, "[p,q] -> { A[i] -> B[j] : j = p + i and i >= q }");
		map = isl_map_union_disjoint(map, isl_map_read_from_str(ctx,
			"[q,r] -> { A[i] -> B[j] : j = r + i and i < q }"));
	} else if (!strcmp(op, "fixed")) {
		set = isl_set_read_from_str(ctx, "[p] -> { S[i,j] : i = 5 and j >= p }");
		fixed = isl_set_get_plain_multi_val_if_fixed(set);
		for (i = 0; i < isl_multi_val_size(fixed); ++i) {
			isl_val *v = isl_multi_val_get_at(fixed, i);
			if (i)
				putchar(',');
			print_val_token(v);
			isl_val_free(v);
		}
		putchar('\n');
		isl_multi_val_free(fixed);
		isl_set_free(set);
		isl_ctx_free(ctx);
		return 0;
	} else {
		exit(2);
	}
	require_ptr(map, op);
	parts = isl_map_get_basic_map_list(map);
	for (i = 0; i < isl_basic_map_list_size(parts); ++i) {
		basic = isl_basic_map_list_get_at(parts, i);
		print_stage2_space(basic);
		print_stage2_basic(basic);
		isl_basic_map_free(basic);
	}
	isl_basic_map_list_free(parts);
	isl_map_free(map);
	isl_ctx_free(ctx);
	return 0;
}

/* Read a union with the exact basic constraints supplied by the Rust test. */
static isl_map *read_stage2c_union(isl_ctx *ctx, char **argv, int *index, int is_set)
{
	int i, n = (int)parse_long(argv[(*index)++]);
	isl_map *map = isl_map_from_basic_map(read_stage2_basic(ctx, argv, index, is_set));
	for (i = 1; i < n; ++i)
		map = isl_map_union(map, isl_map_from_basic_map(
			read_stage2_basic(ctx, argv, index, is_set)));
	return map;
}

static int run_stage2c_algebra(int argc, char **argv)
{
	isl_ctx *ctx = isl_ctx_alloc();
	const char *op = argv[2];
	int left_set = (int)parse_long(argv[3]);
	int right_set = (int)parse_long(argv[4]);
	int index = 5;
	isl_map *a = read_stage2c_union(ctx, argv, &index, left_set);
	isl_map *b = right_set < 0 ? NULL : read_stage2c_union(ctx, argv, &index, right_set);
	if (!strcmp(op, "intersect"))
		a = isl_map_intersect(a, b);
	else if (!strcmp(op, "params"))
		a = isl_map_intersect_params(a, (public_isl_set *)isl_set_params(b));
	else if (!strcmp(op, "domain"))
		a = isl_map_intersect_domain(a, (public_isl_set *)b);
	else if (!strcmp(op, "range"))
		a = isl_map_intersect_range(a, (public_isl_set *)b);
	else if (!strcmp(op, "domain-ids")) {
		a = isl_map_set_dim_name(a, isl_dim_in, 1, "retained");
		b = isl_set_set_dim_name(b, isl_dim_set, 0, "copied");
		b = isl_set_set_dim_name(b, isl_dim_set, 1, "ignored");
		a = isl_map_intersect_domain(a, (public_isl_set *)b);
		require_ptr(a, op);
		printf("%s,%s\n", isl_map_get_dim_name(a, isl_dim_in, 0),
			isl_map_get_dim_name(a, isl_dim_in, 1));
	}
	else if (!strcmp(op, "apply-range"))
		a = isl_map_apply_range(a, b);
	else if (!strcmp(op, "apply-domain"))
		a = isl_map_apply_domain(a, b);
	else if (!strcmp(op, "apply"))
		a = isl_set_apply(a, b);
	else if (!strcmp(op, "from"))
		a = isl_map_from_domain_and_range((public_isl_set *)a, (public_isl_set *)b);
	else if (!strcmp(op, "product"))
		a = left_set ? isl_set_product(a, b) : isl_map_product(a, b);
	else if (!strcmp(op, "flat-product"))
		a = left_set ? isl_set_flat_product(a, b) : isl_map_flat_product(a, b);
	else if (!strcmp(op, "domain-product"))
		a = isl_map_domain_product(a, b);
	else if (!strcmp(op, "range-product"))
		a = isl_map_range_product(a, b);
	else if (!strcmp(op, "flat-domain-product"))
		a = isl_map_flat_domain_product(a, b);
	else if (!strcmp(op, "flat-range-product"))
		a = isl_map_flat_range_product(a, b);
	else if (!strcmp(op, "factor-domain"))
		a = left_set ? (isl_map *)isl_map_domain(isl_set_unwrap((public_isl_set *)isl_set_product(a, b)))
			: isl_map_factor_domain(isl_map_product(a, b));
	else if (!strcmp(op, "factor-range"))
		a = left_set ? (isl_map *)isl_map_range(isl_set_unwrap((public_isl_set *)isl_set_product(a, b)))
			: isl_map_factor_range(isl_map_product(a, b));
	else if (!strcmp(op, "intersect-factor-domain")) {
		isl_set *product = isl_set_product(isl_set_copy(a), b);
		a = isl_set_intersect_factor_domain(product, a);
	} else if (!strcmp(op, "intersect-domain-factor-range")) {
		isl_map *product = isl_map_domain_product(a, isl_map_copy(b));
		a = isl_map_intersect_domain_factor_range(product, b);
	} else if (!strcmp(op, "flatten-map")) {
		a = isl_set_flatten_map((public_isl_set *)isl_set_product(a, b));
	} else if (!strcmp(op, "sum"))
		a = isl_map_sum(a, b);
	else if (!strcmp(op, "equate"))
		a = isl_map_equate(a, isl_dim_in, 0, isl_dim_out, 0);
	else if (!strcmp(op, "oppose"))
		a = isl_map_oppose(a, isl_dim_in, 0, isl_dim_out, 0);
	else if (!strcmp(op, "order-lt"))
		a = isl_map_order_lt(a, isl_dim_in, 0, isl_dim_out, 0);
	else if (!strcmp(op, "order-gt"))
		a = isl_map_order_gt(a, isl_dim_in, 0, isl_dim_out, 0);
	else if (!strcmp(op, "lex-lt"))
		a = left_set ? isl_set_lex_lt_set(a, b) : isl_map_lex_lt_map(a, b);
	else if (!strcmp(op, "lex-le"))
		a = left_set ? isl_set_lex_le_set(a, b) : isl_map_lex_le_map(a, b);
	else if (!strcmp(op, "lex-gt"))
		a = left_set ? isl_set_lex_gt_set(a, b) : isl_map_lex_gt_map(a, b);
	else if (!strcmp(op, "lex-ge"))
		a = left_set ? isl_set_lex_ge_set(a, b) : isl_map_lex_ge_map(a, b);
	else if (!strcmp(op, "lex-prefix")) {
		isl_space *space = isl_map_get_space(a);
		isl_map_free(a);
		a = isl_map_lex_le_first(space, (unsigned)parse_long(argv[index++]));
	} else if (!strcmp(op, "remove-empty") || !strcmp(op, "prove-and-remove-empty")) {
		int i;
		if (!strcmp(op, "prove-and-remove-empty"))
			for (i = 0; i < a->n; ++i)
				if (isl_basic_map_is_empty(a->p[i]) < 0)
					exit(3);
		a = isl_map_remove_empty_parts(a);
	}
	else if (!strcmp(op, "project-map"))
		a = isl_set_project_onto_map(a, isl_dim_set, 1, 1);
	else if (!strcmp(op, "preimage"))
		a = isl_set_preimage_pw_multi_aff(a, isl_pw_multi_aff_read_from_str(ctx, argv[index++]));
	else if (!strcmp(op, "preimage-domain"))
		a = isl_map_preimage_domain_pw_multi_aff(a, isl_pw_multi_aff_read_from_str(ctx, argv[index++]));
	else if (!strcmp(op, "preimage-range"))
		a = isl_map_preimage_range_pw_multi_aff(a, isl_pw_multi_aff_read_from_str(ctx, argv[index++]));
	else
		exit(2);
	print_stage2_union(a);
	isl_map_free(a);
	isl_ctx_free(ctx);
	return argc == index ? 0 : 2;
}

static int run_stage2c_expression_opt(int argc, char **argv)
{
	isl_ctx *ctx = isl_ctx_alloc();
	isl_pw_aff *pa = isl_pw_aff_read_from_str(ctx, argv[2]);
	isl_pw_multi_aff *pma = isl_pw_multi_aff_read_from_str(ctx, argv[3]);
	isl_multi_pw_aff *mpa = isl_multi_pw_aff_from_pw_multi_aff(isl_pw_multi_aff_copy(pma));
	isl_union_pw_aff *upa = isl_union_pw_aff_from_pw_aff(isl_pw_aff_copy(pa));
	isl_multi_union_pw_aff *mupa = isl_multi_union_pw_aff_from_multi_pw_aff(isl_multi_pw_aff_copy(mpa));
	isl_val *scalar[] = { isl_pw_aff_min_val(isl_pw_aff_copy(pa)), isl_pw_aff_max_val(pa),
		isl_union_pw_aff_min_val(isl_union_pw_aff_copy(upa)), isl_union_pw_aff_max_val(upa) };
	isl_multi_val *multi[] = { isl_pw_multi_aff_min_multi_val(isl_pw_multi_aff_copy(pma)),
		isl_pw_multi_aff_max_multi_val(pma), isl_multi_pw_aff_min_multi_val(isl_multi_pw_aff_copy(mpa)),
		isl_multi_pw_aff_max_multi_val(mpa), isl_multi_union_pw_aff_min_multi_val(isl_multi_union_pw_aff_copy(mupa)),
		isl_multi_union_pw_aff_max_multi_val(mupa) };
	unsigned i;
	int j;
	for (i = 0; i < sizeof(scalar) / sizeof(*scalar); ++i) {
		require_ptr(scalar[i], "scalar optimum");
		print_val_token(scalar[i]);
		putchar('\n');
		isl_val_free(scalar[i]);
	}
	for (i = 0; i < sizeof(multi) / sizeof(*multi); ++i) {
		require_ptr(multi[i], "multi optimum");
		printf("%d|", isl_multi_val_dim(multi[i], isl_dim_param));
		for (j = 0; j < isl_multi_val_size(multi[i]); ++j) {
			isl_val *v = isl_multi_val_get_val(multi[i], j);
			if (j)
				putchar(',');
			print_val_token(v);
			isl_val_free(v);
		}
		putchar('\n');
		isl_multi_val_free(multi[i]);
	}
	isl_ctx_free(ctx);
	return argc == 4 ? 0 : 2;
}

static int run_stage2c_integer(int argc, char **argv)
{
	isl_ctx *ctx = isl_ctx_alloc();
	const char *op = argv[2];
	int is_set = (int)parse_long(argv[3]);
	int index = 6;
	isl_basic_map *basic;
	isl_set *set;

	ctx->opt->gbr = (unsigned)parse_long(argv[4]);
	ctx->opt->gbr_only_first = (unsigned)parse_long(argv[5]);
	basic = read_stage2_basic(ctx, argv, &index, is_set);
	if (!strcmp(op, "basis")) {
		isl_mat *basis = isl_basic_set_reduced_basis(basic);
		require_ptr(basis, op);
		print_matrix_payload(basis);
		putchar('\n');
		isl_mat_free(basis);
	} else if (!strcmp(op, "empty")) {
		printf("%d\n", isl_basic_map_is_empty(basic));
	} else if (!strcmp(op, "point")) {
		isl_point *point = isl_basic_set_sample_point(isl_basic_set_copy(basic));
		int i, p, n;
		require_ptr(point, op);
		if (isl_point_is_void(point)) {
			puts("void");
		} else {
			p = isl_basic_set_dim(basic, isl_dim_param);
			n = isl_basic_set_dim(basic, isl_dim_set);
			for (i = 0; i < p + n; ++i) {
				isl_val *v = isl_point_get_coordinate_val(point,
					i < p ? isl_dim_param : isl_dim_set, i < p ? i : i - p);
				if (i)
					putchar(',');
				print_val_token(v);
				isl_val_free(v);
			}
			putchar('\n');
		}
		isl_point_free(point);
	} else if (!strcmp(op, "sample")) {
		basic = isl_basic_map_sample(basic);
		print_stage2_basic(basic);
	} else if (!strcmp(op, "detect")) {
		basic = isl_basic_map_detect_equalities(basic);
		print_stage2_basic(basic);
	} else if (!strcmp(op, "hull")) {
		basic = isl_basic_map_affine_hull(basic);
		print_stage2_basic(basic);
	} else if (!strcmp(op, "union-hull") || !strcmp(op, "union-detect")) {
		isl_map *map = isl_map_from_basic_map(basic);
		isl_basic_map *other = read_stage2_basic(ctx, argv, &index, is_set);
		basic = NULL;
		map = isl_map_union(map, isl_map_from_basic_map(other));
		if (!strcmp(op, "union-hull")) {
			basic = isl_map_affine_hull(map);
			print_stage2_basic(basic);
		} else {
			map = isl_map_detect_equalities(map);
			print_stage2_union(map);
			isl_map_free(map);
		}
	} else if (!strcmp(op, "union-opt")) {
		isl_basic_map *other = read_stage2_basic(ctx, argv, &index, is_set);
		isl_aff *obj = isl_aff_read_from_str(ctx, argv[index++]);
		isl_val *value;
		set = isl_set_union(isl_set_from_basic_set(basic), isl_set_from_basic_set(other));
		basic = NULL;
		value = isl_set_min_val(set, obj);
		require_ptr(value, op);
		print_val_token(value);
		putchar('\n');
		isl_val_free(value);
		isl_aff_free(obj);
		isl_set_free(set);
	} else if (!strcmp(op, "opt")) {
		isl_val *values[3];
		isl_aff *obj = isl_aff_read_from_str(ctx, argv[index++]);
		int pos = (int)parse_long(argv[index++]);
		set = isl_set_from_basic_set(isl_basic_set_copy(basic));
		values[0] = isl_set_min_val(set, obj);
		values[1] = isl_basic_set_max_val(basic, obj);
		values[2] = isl_set_dim_max_val(set, pos);
		isl_aff_free(obj);
		for (pos = 0; pos < 3; ++pos) {
			if (pos)
				putchar(',');
			require_ptr(values[pos], op);
			print_val_token(values[pos]);
			isl_val_free(values[pos]);
		}
		putchar('\n');
	} else {
		exit(2);
	}
	isl_basic_map_free(basic);
	isl_ctx_free(ctx);
	return argc == index ? 0 : 2;
}

/* Stage 2D compares the graphs using the same-source semantic predicates. */
static isl_map *read_stage2d_result(isl_ctx *ctx, char **argv, int *index,
	isl_space *space, int is_set)
{
	int i, n = (int)parse_long(argv[(*index)++]);
	isl_map *map = isl_map_alloc_space(isl_space_copy(space), n, 0);
	for (i = 0; i < n; ++i) {
		isl_basic_map *part = read_stage2_basic(ctx, argv, index, is_set);
		part = isl_basic_map_reset_space(part, isl_space_copy(space));
		map = isl_map_add_basic_map(map, part);
	}
	isl_space_free(space);
	return map;
}

static void compare_stage2d_result(isl_ctx *ctx, char **argv, int *index,
	isl_map *reference, int is_set)
{
	isl_map *actual;
	require_ptr(reference, "stage 2D reference result");
	actual = read_stage2d_result(ctx, argv, index, isl_map_get_space(reference), is_set);
	require_ptr(actual, "stage 2D Rust result");
	printf("%d\n", isl_map_is_equal(reference, actual));
	isl_map_free(reference);
	isl_map_free(actual);
}

static int run_stage2d_aff_equal(int argc, char **argv)
{
	isl_ctx *ctx = isl_ctx_alloc();
	isl_bool equal;
	if (argc != 5)
		return 2;
	if (!strcmp(argv[2], "scalar")) {
		isl_pw_aff *a = isl_pw_aff_read_from_str(ctx, argv[3]);
		isl_pw_aff *b = isl_pw_aff_read_from_str(ctx, argv[4]);
		equal = isl_pw_aff_is_equal(a, b);
		isl_pw_aff_free(a);
		isl_pw_aff_free(b);
	} else if (!strcmp(argv[2], "piecewise-multi")) {
		isl_pw_multi_aff *a = isl_pw_multi_aff_read_from_str(ctx, argv[3]);
		isl_pw_multi_aff *b = isl_pw_multi_aff_read_from_str(ctx, argv[4]);
		equal = isl_pw_multi_aff_is_equal(a, b);
		isl_pw_multi_aff_free(a);
		isl_pw_multi_aff_free(b);
	} else {
		isl_multi_pw_aff *a = isl_multi_pw_aff_read_from_str(ctx, argv[3]);
		isl_multi_pw_aff *b = isl_multi_pw_aff_read_from_str(ctx, argv[4]);
		equal = isl_multi_pw_aff_is_equal(a, b);
		isl_multi_pw_aff_free(a);
		isl_multi_pw_aff_free(b);
	}
	printf("%d\n", equal);
	isl_ctx_free(ctx);
	return equal < 0 ? 2 : 0;
}

static int run_stage2d(int argc, char **argv)
{
	isl_ctx *ctx = isl_ctx_alloc();
	const char *op = argv[2];
	int context = (int)parse_long(argv[3]);
	int symmetry = (int)parse_long(argv[4]);
	int is_set = (int)parse_long(argv[5]);
	int index = 6;
	int max = strstr(op, "max") != NULL;
	isl_map *a, *b = NULL, *res = NULL;
	isl_set *dom;
	public_isl_set *empty = NULL;
	isl_pw_multi_aff *pma;
	isl_pw_aff *pa;

	isl_options_set_pip_symmetry(ctx, symmetry);
	ctx->opt->context = context;
	a = read_stage2c_union(ctx, argv, &index, is_set);
	if (!strcmp(op, "predicates")) {
		b = read_stage2c_union(ctx, argv, &index, is_set);
		isl_map *complement = isl_map_complement(isl_map_copy(a));
		printf("%d|%d|%d|%d|%d", isl_map_is_subset(a, b),
			isl_map_is_strict_subset(a, b), isl_map_is_equal(a, b),
			isl_map_is_disjoint(a, b), isl_map_is_empty(complement));
		isl_map_free(complement);
		if (is_set)
			printf("|%d|%d\n", isl_set_is_singleton(a), isl_set_is_box(a));
		else
			printf("|%d|%d|%d|%d|%d\n", isl_map_is_single_valued(a),
				isl_map_is_injective(a), isl_map_is_bijective(a),
				isl_map_is_identity(a), isl_map_is_translation(a));
		isl_map_free(a);
		isl_map_free(b);
		isl_ctx_free(ctx);
		return index == argc ? 0 : 2;
	}
	if (!strcmp(op, "contains")) {
		isl_point *point;
		int x = (int)parse_long(argv[index++]);
		point = isl_point_zero(isl_map_get_space(a));
		point = isl_point_set_coordinate_val(point, isl_dim_set, 0,
			isl_val_int_from_si(ctx, x));
		printf("%d\n", isl_set_contains_point(a, point));
		isl_point_free(point);
		isl_map_free(a);
		isl_ctx_free(ctx);
		return index == argc ? 0 : 2;
	}
	if (!strncmp(op, "partial", 7)) {
		dom = (isl_set *)read_stage2c_union(ctx, argv, &index, 1);
		if (is_set)
			dom = isl_set_params(dom);
		if (strstr(op, "pw")) {
			isl_basic_map *part = isl_basic_map_copy(a->p[0]);
			public_isl_basic_set *cell = (public_isl_basic_set *)isl_basic_set_copy(dom->p[0]);
			pma = max ? isl_basic_map_partial_lexmax_pw_multi_aff(part, cell, &empty)
				  : isl_basic_map_partial_lexmin_pw_multi_aff(part, cell, &empty);
			res = is_set ? (isl_map *)isl_set_from_pw_multi_aff(pma) : isl_map_from_pw_multi_aff(pma);
			isl_set_free(dom);
			isl_map_free(a);
		} else {
			res = max ? isl_map_partial_lexmax(a, (public_isl_set *)dom, &empty)
				  : isl_map_partial_lexmin(a, (public_isl_set *)dom, &empty);
		}
	} else if (!strncmp(op, "lex", 3)) {
		if (strstr(op, "pw")) {
			pma = max ? isl_map_lexmax_pw_multi_aff(a) : isl_map_lexmin_pw_multi_aff(a);
			res = is_set ? (isl_map *)isl_set_from_pw_multi_aff(pma) : isl_map_from_pw_multi_aff(pma);
		} else {
			res = max ? isl_map_lexmax(a) : isl_map_lexmin(a);
		}
	} else if (!strncmp(op, "dim", 3)) {
		int dim = (int)parse_long(argv[index++]);
		pa = max ? isl_map_dim_max(a, dim) : isl_map_dim_min(a, dim);
		res = is_set ? (isl_map *)isl_set_from_pw_aff(pa) : isl_map_from_pw_aff(pa);
	} else if (!strcmp(op, "project-compute")) {
		int first = (int)parse_long(argv[index++]);
		int count = (int)parse_long(argv[index++]);
		res = isl_map_compute_divs(isl_map_project_out(a, isl_dim_out, first, count));
	} else if (!strcmp(op, "compute"))
		res = isl_map_compute_divs(a);
	else if (!strcmp(op, "align"))
		res = isl_map_align_divs_internal(a);
	else if (!strcmp(op, "lift"))
		res = (isl_map *)isl_set_lift(a);
	else if (!strcmp(op, "complement"))
		res = isl_map_complement(a);
	else if (!strcmp(op, "make-disjoint"))
		res = isl_map_make_disjoint(a);
	else if (!strcmp(op, "deltas")) {
		res = (isl_map *)isl_map_deltas(a);
		is_set = 1;
	} else if (!strcmp(op, "deltas-map"))
		res = isl_map_deltas_map(a);
	else if (!strncmp(op, "subtract", 8)) {
		b = read_stage2c_union(ctx, argv, &index, is_set || strcmp(op, "subtract"));
		if (!strcmp(op, "subtract-domain"))
			res = isl_map_subtract_domain(a, (public_isl_set *)b);
		else if (!strcmp(op, "subtract-range"))
			res = isl_map_subtract_range(a, (public_isl_set *)b);
		else
			res = isl_map_subtract(a, b);
	}
	if (index < argc && !strcmp(argv[index], "structure")) {
		int i;
		require_ptr(res, "stage 2D structural result");
		printf("PARTS|%d\n", res->n);
		for (i = 0; i < res->n; ++i)
			print_stage2_basic(res->p[i]);
		isl_map_free(res);
		isl_set_free((isl_set *)empty);
		isl_ctx_free(ctx);
		return index + 1 == argc ? 0 : 2;
	}
	if (index >= argc)
		return 2;
	compare_stage2d_result(ctx, argv, &index, res, is_set);
	if (!strncmp(op, "partial", 7))
		compare_stage2d_result(ctx, argv, &index, (isl_map *)empty, 1);
	isl_ctx_free(ctx);
	return index == argc ? 0 : 2;
}

/* Compare Rust results with the semantic relation obtained from C isl. */
static int run_stage2e(int argc, char **argv)
{
	isl_ctx *ctx = isl_ctx_alloc();
	const char *op = argv[2];
	int is_set = (int)parse_long(argv[3]);
	int index = 4;
	isl_map *result = NULL;

	if (!strncmp(op, "hull-", 5)) {
		isl_map *map = is_set ?
			(isl_map *)isl_set_read_from_str(ctx, argv[index++]) :
			isl_map_read_from_str(ctx, argv[index++]);
		isl_basic_map *hull;
		if (!strcmp(op, "hull-shifted"))
			hull = isl_map_simple_hull(map);
		else if (!strcmp(op, "hull-unshifted"))
			hull = isl_map_unshifted_simple_hull(map);
		else
			hull = isl_map_plain_unshifted_simple_hull(map);
		result = isl_map_from_basic_map(hull);
	} else if (!strncmp(op, "gist-", 5)) {
		const char *left = argv[index++];
		const char *right = argv[index++];
		isl_map *map = is_set ? (isl_map *)isl_set_read_from_str(ctx, left) :
			isl_map_read_from_str(ctx, left);
		if (!strcmp(op, "gist-basic-data") || !strcmp(op, "gist-plain-basic-data")) {
			isl_basic_map *subject, *context;
			isl_map_free(map);
			subject = read_stage2_basic(ctx, argv, &index, is_set);
			context = read_stage2_basic(ctx, argv, &index, is_set);
			result = isl_map_from_basic_map(!strcmp(op, "gist-basic-data") ?
				isl_basic_map_gist(subject, context) :
				isl_basic_map_plain_gist(subject, context));
		} else if (!strcmp(op, "gist-basic")) {
			isl_basic_map *context = is_set ?
				(isl_basic_map *)isl_basic_set_read_from_str(ctx, right) :
				isl_basic_map_read_from_str(ctx, right);
			isl_basic_map *subject = isl_map_simple_hull(map);
			result = isl_map_from_basic_map(isl_basic_map_gist(subject, context));
		} else if (!strcmp(op, "gist-domain") || !strcmp(op, "gist-range") ||
		    !strcmp(op, "gist-params")) {
			public_isl_set *context = (public_isl_set *)isl_set_read_from_str(ctx, right);
			if (!strcmp(op, "gist-domain"))
				result = isl_map_gist_domain(map, context);
			else if (!strcmp(op, "gist-range"))
				result = isl_map_gist_range(map, context);
			else
				result = isl_map_gist_params(map, context);
		} else {
			isl_map *context = is_set ? (isl_map *)isl_set_read_from_str(ctx, right) :
				isl_map_read_from_str(ctx, right);
			result = !strcmp(op, "gist-plain") ? isl_map_plain_gist(map, context) :
				isl_map_gist(map, context);
		}
	} else if (!strncmp(op, "pw-", 3)) {
		isl_pw_aff *left = isl_pw_aff_read_from_str(ctx, argv[index++]);
		isl_pw_aff *right = isl_pw_aff_read_from_str(ctx, argv[index++]);
		isl_pw_aff *piece = NULL;
		if (!strcmp(op, "pw-add"))
			piece = isl_pw_aff_add(left, right);
		else if (!strcmp(op, "pw-sub"))
			piece = isl_pw_aff_sub(left, right);
		else if (!strcmp(op, "pw-union-add"))
			piece = isl_pw_aff_union_add(left, right);
		else if (!strcmp(op, "pw-min"))
			piece = isl_pw_aff_min(left, right);
		else if (!strcmp(op, "pw-max"))
			piece = isl_pw_aff_max(left, right);
		else if (!strcmp(op, "pw-floor")) {
			isl_pw_aff_free(right);
			piece = isl_pw_aff_floor(left);
		} else if (!strcmp(op, "pw-ceil")) {
			isl_pw_aff_free(right);
			piece = isl_pw_aff_ceil(left);
		} else if (!strcmp(op, "pw-mod")) {
			isl_pw_aff_free(right);
			piece = isl_pw_aff_mod_val(left, isl_val_int_from_si(ctx, 3));
		} else if (!strcmp(op, "pw-cond")) {
			isl_pw_aff *alternative = isl_pw_aff_read_from_str(ctx, argv[index++]);
			piece = isl_pw_aff_cond(left, right, alternative);
		} else if (!strcmp(op, "pw-gist")) {
			isl_pw_aff_free(right);
			piece = isl_pw_aff_gist(left, (public_isl_set *)isl_set_read_from_str(ctx, argv[index++]));
		} else if (!strcmp(op, "pw-pullback")) {
			isl_pw_aff_free(right);
			piece = isl_pw_aff_pullback_pw_multi_aff(left,
				isl_pw_multi_aff_read_from_str(ctx, argv[index++]));
		} else if (!strcmp(op, "pw-compare")) {
			result = isl_pw_aff_lt_map(left, right);
		} else if (!strcmp(op, "pw-pos-set")) {
			isl_pw_aff_free(right);
			result = (isl_map *)isl_pw_aff_pos_set(left);
		} else {
			isl_pw_aff_free(left);
			isl_pw_aff_free(right);
			exit(2);
		}
		if (!result)
			result = isl_map_from_pw_aff(piece);
	} else if (!strcmp(op, "indicator")) {
		isl_set *set = isl_set_read_from_str(ctx, argv[index++]);
		result = isl_map_from_pw_aff(isl_set_indicator_function((public_isl_set *)set));
	} else if (!strncmp(op, "mpa-", 4)) {
		isl_multi_pw_aff *mpa = isl_multi_pw_aff_read_from_str(ctx, argv[index++]);
		if (!strcmp(op, "mpa-convert"))
			result = isl_map_from_pw_multi_aff(isl_pw_multi_aff_from_multi_pw_aff(mpa));
		else if (!strcmp(op, "mpa-preimage"))
			result = (isl_map *)isl_set_preimage_multi_pw_aff(
				isl_set_read_from_str(ctx, argv[index++]), mpa);
		else if (!strcmp(op, "mpa-upper") && is_set)
			result = (isl_map *)isl_set_upper_bound_multi_pw_aff(
				isl_set_read_from_str(ctx, argv[index++]), mpa);
		else if (!strcmp(op, "mpa-lower") && is_set)
			result = (isl_map *)isl_set_lower_bound_multi_pw_aff(
				isl_set_read_from_str(ctx, argv[index++]), mpa);
		else if (!strcmp(op, "mpa-upper"))
			result = isl_map_upper_bound_multi_pw_aff(
				isl_map_read_from_str(ctx, argv[index++]), mpa);
		else
			result = isl_map_lower_bound_multi_pw_aff(
				isl_map_read_from_str(ctx, argv[index++]), mpa);
	} else if (!strcmp(op, "mupa-opt")) {
		isl_union_set *set = isl_union_set_read_from_str(ctx, argv[index++]);
		isl_multi_union_pw_aff *value = isl_multi_union_pw_aff_read_from_str(ctx, argv[index++]);
		isl_multi_val *min = isl_union_set_min_multi_union_pw_aff(set, value);
		/* This version exposes the minimum over a domain. Negating the
		 * objective and its minimum computes the corresponding maximum. */
		isl_multi_union_pw_aff *negative = isl_multi_union_pw_aff_neg(
			isl_multi_union_pw_aff_copy(value));
		isl_multi_val *max = isl_multi_val_neg(
			isl_union_set_min_multi_union_pw_aff(set, negative));
		isl_multi_union_pw_aff_free(negative);
		int i, n = isl_multi_val_size(min);
		for (i = 0; i < n; ++i) {
			isl_val *lo = isl_multi_val_get_val(min, i);
			isl_val *hi = isl_multi_val_get_val(max, i);
			if (i)
				putchar('|');
			print_val_token(lo);
			putchar(',');
			print_val_token(hi);
			isl_val_free(lo);
			isl_val_free(hi);
		}
		putchar('\n');
		isl_multi_val_free(min);
		isl_multi_val_free(max);
		isl_multi_union_pw_aff_free(value);
		isl_union_set_free(set);
		isl_ctx_free(ctx);
		return n >= 0 && argc == index ? 0 : 2;
	} else if (!strcmp(op, "mupa-graph")) {
		isl_multi_union_pw_aff *value = isl_multi_union_pw_aff_read_from_str(ctx, argv[index++]);
		result = isl_union_map_as_map(isl_union_map_from_multi_union_pw_aff(value));
	} else if (!strcmp(op, "upa-add")) {
		isl_union_pw_aff *a = isl_union_pw_aff_read_from_str(ctx, argv[index++]);
		isl_union_pw_aff *b = isl_union_pw_aff_read_from_str(ctx, argv[index++]);
		result = isl_union_map_as_map(isl_union_map_from_union_pw_aff(isl_union_pw_aff_add(a, b)));
	} else if (!strcmp(op, "upma-add")) {
		isl_union_pw_multi_aff *a = isl_union_pw_multi_aff_read_from_str(ctx, argv[index++]);
		isl_union_pw_multi_aff *b = isl_union_pw_multi_aff_read_from_str(ctx, argv[index++]);
		result = isl_union_map_as_map(isl_union_map_from_union_pw_multi_aff(
			isl_union_pw_multi_aff_add(a, b)));
	} else if (!strncmp(op, "union-", 6)) {
		const char *left = argv[index++];
		const char *right = argv[index++];
		isl_union_map *a = is_set && strcmp(op, "union-deltas") ?
			(isl_union_map *)isl_union_set_read_from_str(ctx, left) :
			isl_union_map_read_from_str(ctx, left);
		isl_union_map *b = is_set && strcmp(op, "union-deltas") ?
			(isl_union_map *)isl_union_set_read_from_str(ctx, right) :
			isl_union_map_read_from_str(ctx, right);
		isl_union_map *u = NULL;
		if (!strcmp(op, "union-predicates")) {
			printf("%d|%d|%d\n", isl_union_map_is_subset(a, b),
				isl_union_map_is_equal(a, b), isl_union_map_is_single_valued(a));
			isl_union_map_free(a);
			isl_union_map_free(b);
			isl_ctx_free(ctx);
			return argc == index ? 0 : 2;
		}
		if (!strcmp(op, "union-compose"))
			u = isl_union_map_apply_range(a, b);
		else if (!strcmp(op, "union-add"))
			u = isl_union_map_union(a, b);
		else if (!strcmp(op, "union-intersect"))
			u = is_set ? (isl_union_map *)isl_union_set_intersect(
				(isl_union_set *)a, (isl_union_set *)b) : isl_union_map_intersect(a, b);
		else if (!strcmp(op, "union-subtract"))
			u = isl_union_map_subtract(a, b);
		else if (!strcmp(op, "union-gist"))
			u = is_set ? (isl_union_map *)isl_union_set_gist(
				(isl_union_set *)a, (isl_union_set *)b) : isl_union_map_gist(a, b);
		else if (!strcmp(op, "union-lexmin")) {
			u = isl_union_map_lexmin(a);
			isl_union_map_free(b);
		} else if (!strcmp(op, "union-lexmax")) {
			u = isl_union_map_lexmax(a);
			isl_union_map_free(b);
		} else if (!strcmp(op, "union-deltas")) {
			isl_union_map_free(b);
			u = (isl_union_map *)isl_union_map_deltas(a);
		} else if (!strcmp(op, "union-gist-domain") || !strcmp(op, "union-gist-range") ||
		    !strcmp(op, "union-gist-params")) {
			isl_union_map_free(b);
			if (!strcmp(op, "union-gist-domain"))
				u = isl_union_map_gist_domain(a, isl_union_set_read_from_str(ctx, right));
			else if (!strcmp(op, "union-gist-range"))
				u = isl_union_map_gist_range(a, isl_union_set_read_from_str(ctx, right));
			else
				u = isl_union_map_gist_params(a, isl_set_read_from_str(ctx, right));
		} else if (!strcmp(op, "union-eq-at") || !strcmp(op, "union-lex-at")) {
			isl_union_map_free(b);
			isl_multi_union_pw_aff *value =
				isl_multi_union_pw_aff_read_from_str(ctx, argv[index++]);
			u = !strcmp(op, "union-eq-at")
				? isl_union_map_eq_at_multi_union_pw_aff(a, value)
				: isl_union_map_lex_lt_at_multi_union_pw_aff(a, value);
		} else if (!strcmp(op, "union-preimage")) {
			isl_union_map_free(b);
			u = isl_union_map_preimage_domain_union_pw_multi_aff(a,
				isl_union_pw_multi_aff_read_from_str(ctx, argv[index++]));
		}
		result = isl_union_map_as_map(u);
	}
	if (index >= argc)
		return 2;
	compare_stage2d_result(ctx, argv, &index, result, is_set);
	isl_ctx_free(ctx);
	return argc == index ? 0 : 2;
}

/* Export parser-normalized rows so the Rust test and the C operation can
 * start with the same constraints, including known and unknown locals. */
static void print_stage3a_input(isl_map *map)
{
	unsigned i, j, k;
	require_ptr(map, "Stage 3A input");
	printf("%d %d %d %d\n", (int)isl_map_dim(map, isl_dim_param),
	       (int)isl_map_dim(map, isl_dim_in), (int)isl_map_dim(map, isl_dim_out),
	       (int)isl_map_n_basic_map(map));
	for (i = 0; i < (unsigned)map->n; ++i) {
		isl_basic_map *part = map->p[i];
		unsigned width = 1 + isl_basic_map_dim(part, isl_dim_all);

		printf("%u %u %u %d\n", part->n_div, part->n_eq, part->n_ineq,
		       (int)!!ISL_F_ISSET(part, ISL_BASIC_MAP_RATIONAL));
		for (j = 0; j < part->n_div; ++j)
			for (k = 0; k <= width; ++k)
				printf("%ld ", (long)isl_int_get_si(part->div[j][k]));
		for (j = 0; j < part->n_eq; ++j)
			for (k = 0; k < width; ++k)
				printf("%ld ", (long)isl_int_get_si(part->eq[j][k]));
		for (j = 0; j < part->n_ineq; ++j)
			for (k = 0; k < width; ++k)
				printf("%ld ", (long)isl_int_get_si(part->ineq[j][k]));
		putchar('\n');
	}
}

static int run_stage3a(int argc, char **argv)
{
	isl_ctx *ctx = isl_ctx_alloc();
	int index = 2;
	const char *op;
	int is_set;
	isl_map *input, *reference;

	if (argc < 5)
		return 2;
	op = argv[index++];
	is_set = (int)parse_long(argv[index++]);
	if (!strcmp(op, "basic-union")) {
		isl_basic_set *left = isl_basic_set_read_from_str(ctx, argv[index++]);
		isl_basic_set *right = isl_basic_set_read_from_str(ctx, argv[index++]);
		input = isl_basic_set_union(left, right);
	} else {
		input = is_set ? isl_set_read_from_str(ctx, argv[index++])
		               : isl_map_read_from_str(ctx, argv[index++]);
	}
	require_ptr(input, op);
	if (!strcmp(op, "intersection")) {
		isl_map *other = is_set ? isl_set_read_from_str(ctx, argv[index++])
		                       : isl_map_read_from_str(ctx, argv[index++]);
		input = isl_map_intersect(input, other);
	}
	if (index == argc) {
		print_stage3a_input(input);
		isl_map_free(input);
	} else if (!strcmp(op, "extract")) {
		isl_pw_multi_aff *value;
		isl_options_set_on_error(ctx, ISL_ON_ERROR_CONTINUE);
		if (is_set)
			value = isl_pw_multi_aff_from_set((public_isl_set *)input);
		else
			value = isl_pw_multi_aff_from_map(input);
		if (!value) {
			puts("invalid");
			++index;
		} else {
			reference = is_set ? (isl_map *)isl_set_from_pw_multi_aff(value)
			                   : isl_map_from_pw_multi_aff(value);
			compare_stage2d_result(ctx, argv, &index, reference, is_set);
		}
	} else if (!strcmp(op, "basic-equalities")) {
		isl_basic_set *part = isl_basic_set_copy(input->p[0]);
		isl_multi_aff *value = isl_multi_aff_from_basic_set_equalities(part);
		isl_map_free(input);
		reference = isl_set_from_multi_aff(value);
		compare_stage2d_result(ctx, argv, &index, reference, is_set);
	} else {
		isl_options_set_coalesce_bounded_wrapping(ctx, (int)parse_long(argv[index++]));
		isl_options_set_coalesce_preserve_locals(ctx, (int)parse_long(argv[index++]));
		reference = isl_map_coalesce(input);
		require_ptr(reference, op);
		printf("%d ", (int)isl_map_n_basic_map(reference));
		compare_stage2d_result(ctx, argv, &index, reference, is_set);
	}
	isl_ctx_free(ctx);
	return index == argc ? 0 : 2;
}

static isl_stat count_aff_pieces(isl_pw_aff *part, void *user)
{
	int *count = user;
	*count += isl_pw_aff_n_piece(part);
	isl_pw_aff_free(part);
	return isl_stat_ok;
}

static isl_stat count_multi_aff_pieces(isl_pw_multi_aff *part, void *user)
{
	int *count = user;
	*count += isl_pw_multi_aff_n_piece(part);
	isl_pw_multi_aff_free(part);
	return isl_stat_ok;
}

static int run_stage3a_container(int argc, char **argv)
{
	isl_ctx *ctx;
	isl_map *reference = NULL;
	isl_union_map *graph = NULL;
	isl_union_pw_multi_aff *upma = NULL;
	isl_multi_union_pw_aff *mupa = NULL;
	const char *op, *text;
	int index = 2;
	int is_set = 0;
	int count = 0;

	if (argc < 5)
		return 2;
	ctx = isl_ctx_alloc();
	isl_options_set_on_error(ctx, ISL_ON_ERROR_CONTINUE);
	op = argv[index++];
	text = argv[index++];
	if (!strcmp(op, "union-map")) {
		graph = isl_union_map_coalesce(isl_union_map_read_from_str(ctx, text));
	} else if (!strcmp(op, "union-set")) {
		is_set = 1;
		reference = (isl_map *)isl_union_set_as_set(isl_union_set_coalesce(
			isl_union_set_read_from_str(ctx, text)));
	} else if (!strcmp(op, "pw-aff")) {
		isl_pw_aff *value = isl_pw_aff_coalesce(isl_pw_aff_read_from_str(ctx, text));
		count = isl_pw_aff_n_piece(value);
		reference = isl_map_from_pw_aff(value);
	} else if (!strcmp(op, "pw-multi-aff")) {
		isl_pw_multi_aff *value = isl_pw_multi_aff_coalesce(
			isl_pw_multi_aff_read_from_str(ctx, text));
		count = isl_pw_multi_aff_n_piece(value);
		reference = isl_map_from_pw_multi_aff(value);
	} else if (!strcmp(op, "multi-pw-aff")) {
		isl_multi_pw_aff *value = isl_multi_pw_aff_coalesce(
			isl_multi_pw_aff_from_pw_multi_aff(isl_pw_multi_aff_read_from_str(ctx, text)));
		isl_pw_aff *coord = isl_multi_pw_aff_get_pw_aff(value, 0);
		count = isl_pw_aff_n_piece(coord);
		isl_pw_aff_free(coord);
		reference = isl_map_from_multi_pw_aff(value);
	} else if (!strcmp(op, "union-pw-aff") || !strcmp(op, "pw-aff-on-domain")) {
		isl_union_pw_aff *value;
		if (!strcmp(op, "union-pw-aff"))
			value = isl_union_pw_aff_coalesce(isl_union_pw_aff_read_from_str(ctx, text));
		else
			value = isl_union_pw_aff_pw_aff_on_domain(
				isl_union_set_read_from_str(ctx, text),
				isl_pw_aff_read_from_str(ctx, argv[index++]));
		isl_union_pw_aff_foreach_pw_aff(value, count_aff_pieces, &count);
		graph = isl_union_map_from_union_pw_aff(value);
	} else if (!strcmp(op, "union-pw-multi-aff")) {
		upma = isl_union_pw_multi_aff_coalesce(isl_union_pw_multi_aff_read_from_str(ctx, text));
	} else if (!strcmp(op, "multi-union-pw-aff")) {
		mupa = isl_multi_union_pw_aff_coalesce(
			isl_multi_union_pw_aff_from_union_pw_multi_aff(
				isl_union_pw_multi_aff_read_from_str(ctx, text)));
	} else if (!strcmp(op, "from-union-map")) {
		upma = isl_union_pw_multi_aff_from_union_map(isl_union_map_read_from_str(ctx, text));
	} else if (!strcmp(op, "from-union-set")) {
		is_set = 1;
		upma = isl_union_pw_multi_aff_from_union_set(isl_union_set_read_from_str(ctx, text));
		if (upma) {
			isl_pw_multi_aff *value = isl_union_pw_multi_aff_as_pw_multi_aff(upma);
			count = isl_pw_multi_aff_n_piece(value);
			reference = (isl_map *)isl_set_from_pw_multi_aff(value);
			upma = NULL;
		}
	} else if (!strcmp(op, "union-set-identity")) {
		upma = isl_union_set_identity_union_pw_multi_aff(isl_union_set_read_from_str(ctx, text));
	} else if (!strcmp(op, "coordinates-from-union-map")) {
		mupa = isl_multi_union_pw_aff_from_union_map(isl_union_map_read_from_str(ctx, text));
	} else if (!strcmp(op, "multi-val-on-domain")) {
		mupa = isl_multi_union_pw_aff_multi_val_on_domain(
			isl_union_set_read_from_str(ctx, text),
			isl_multi_val_read_from_str(ctx, argv[index++]));
	} else if (!strcmp(op, "multi-aff-on-domain")) {
		mupa = isl_multi_union_pw_aff_multi_aff_on_domain(
			isl_union_set_read_from_str(ctx, text),
			isl_multi_aff_read_from_str(ctx, argv[index++]));
	} else if (!strcmp(op, "pw-multi-aff-on-domain")) {
		mupa = isl_multi_union_pw_aff_pw_multi_aff_on_domain(
			isl_union_set_read_from_str(ctx, text),
			isl_pw_multi_aff_read_from_str(ctx, argv[index++]));
	} else if (!strcmp(op, "pw-qpolynomial")) {
		isl_pw_qpolynomial *value = isl_pw_qpolynomial_coalesce(
			isl_pw_qpolynomial_read_from_str(ctx, text));
		isl_pw_qpolynomial *expected = isl_pw_qpolynomial_read_from_str(ctx, argv[index]);
		isl_set *domain = isl_pw_qpolynomial_domain(isl_pw_qpolynomial_copy(value));
		printf("%d %d %d\n", (int)isl_pw_qpolynomial_n_piece(value),
			(int)isl_set_n_basic_set(domain), isl_pw_qpolynomial_plain_is_equal(value, expected));
		isl_set_free(domain);
		isl_pw_qpolynomial_free(expected);
		isl_pw_qpolynomial_free(value);
		isl_ctx_free(ctx);
		return argc == index + 1 ? 0 : 2;
	} else if (!strcmp(op, "pw-qpolynomial-fold")) {
		isl_pw_qpolynomial_fold *value = isl_pw_qpolynomial_fold_coalesce(
			isl_pw_qpolynomial_fold_read_from_str(ctx, text));
		isl_pw_qpolynomial_fold *expected = isl_pw_qpolynomial_fold_read_from_str(ctx, argv[index]);
		isl_set *domain = isl_pw_qpolynomial_fold_domain(isl_pw_qpolynomial_fold_copy(value));
		printf("%d %d %d\n", (int)isl_pw_qpolynomial_fold_n_piece(value),
			(int)isl_set_n_basic_set(domain), isl_pw_qpolynomial_fold_plain_is_equal(value, expected));
		isl_set_free(domain);
		isl_pw_qpolynomial_fold_free(expected);
		isl_pw_qpolynomial_fold_free(value);
		isl_ctx_free(ctx);
		return argc == index + 1 ? 0 : 2;
	}
	if (upma) {
		isl_union_pw_multi_aff_foreach_pw_multi_aff(upma, count_multi_aff_pieces, &count);
		graph = isl_union_map_from_union_pw_multi_aff(upma);
	}
	if (mupa) {
		if (!strcmp(op, "multi-union-pw-aff")) {
			isl_union_pw_aff *coord = isl_multi_union_pw_aff_get_union_pw_aff(mupa, 0);
			isl_union_pw_aff_foreach_pw_aff(coord, count_aff_pieces, &count);
			isl_union_pw_aff_free(coord);
		}
		graph = isl_union_map_from_multi_union_pw_aff(mupa);
	}
	if (graph)
		reference = isl_union_map_as_map(graph);
	if (!reference) {
		puts("invalid");
		++index;
	} else {
		printf("%d %d ", count, (int)isl_map_n_basic_map(reference));
		compare_stage2d_result(ctx, argv, &index, reference, is_set);
	}
	isl_ctx_free(ctx);
	return argc == index ? 0 : 2;
}

/* These predicates are internal counterparts of the public set predicates. */
isl_bool isl_basic_map_dim_is_bounded(isl_basic_map *map,
	enum isl_dim_type type, unsigned pos);
isl_bool isl_basic_map_dim_has_lower_bound(isl_basic_map *map,
	enum isl_dim_type type, unsigned pos);
isl_bool isl_basic_map_dim_has_upper_bound(isl_basic_map *map,
	enum isl_dim_type type, unsigned pos);
isl_bool isl_map_dim_is_bounded(isl_map *map,
	enum isl_dim_type type, unsigned pos);

static void stage3b_bounds(isl_map *input, int is_set,
	enum isl_dim_type dim, unsigned pos)
{
	int i, bounded = 1;
	if (is_set) {
		bounded = isl_set_is_bounded(input);
	} else {
		for (i = 0; i < input->n && bounded == 1; ++i)
			bounded = isl_basic_map_image_is_bounded(input->p[i]);
	}
	printf("%d %d", bounded, (int)isl_map_dim_is_bounded(input, dim, pos));
	for (i = 0; i < input->n; ++i) {
		isl_basic_map *part = input->p[i];
		printf(" %d %d %d %d",
			(int)(is_set ? isl_basic_set_is_bounded(part) :
				isl_basic_map_image_is_bounded(part)),
			(int)isl_basic_map_dim_is_bounded(part, dim, pos),
			(int)isl_basic_map_dim_has_lower_bound(part, dim, pos),
			(int)isl_basic_map_dim_has_upper_bound(part, dim, pos));
	}
	putchar('\n');
}

static int run_stage3b_union(isl_ctx *ctx, int argc, char **argv, int index,
	const char *op, int is_set, const char *text)
{
	isl_union_map *input = is_set ? (isl_union_map *)isl_union_set_read_from_str(ctx, text)
		: isl_union_map_read_from_str(ctx, text);
	isl_union_map *result = NULL;
	if (!strcmp(op, "union-polyhedral"))
		result = is_set ? (isl_union_map *)isl_union_set_polyhedral_hull((isl_union_set *)input)
			: isl_union_map_polyhedral_hull(input);
	else if (!strcmp(op, "union-lineality"))
		result = (isl_union_map *)isl_union_set_combined_lineality_space((isl_union_set *)input);
	else if (!strcmp(op, "union-coefficients"))
		result = (isl_union_map *)isl_union_set_coefficients((isl_union_set *)input);
	else if (!strcmp(op, "union-solutions"))
		result = (isl_union_map *)isl_union_set_solutions((isl_union_set *)input);
	else
		exit(2);
	require_ptr(result, op);
	printf("%d\n", (int)isl_union_map_n_map(result));
	while (index < argc) {
		const char *model = argv[index++];
		isl_map *universe = is_set ? isl_set_read_from_str(ctx, model)
			: isl_map_read_from_str(ctx, model);
		isl_map *member = isl_union_map_extract_map(result, isl_map_get_space(universe));
		isl_map_free(universe);
		compare_stage2d_result(ctx, argv, &index, member, is_set);
	}
	isl_union_map_free(result);
	return index;
}

static int run_stage3b(int argc, char **argv)
{
	isl_ctx *ctx;
	isl_map *input, *reference;
	const char *op, *text;
	int index = 2, is_set;
	if (argc < 6)
		return 2;
	ctx = isl_ctx_alloc();
	op = argv[index++];
	is_set = (int)parse_long(argv[index++]);
	ctx->opt->convex = (int)parse_long(argv[index++]);
	text = argv[index++];
	if (!strncmp(op, "union-", 6)) {
		index = run_stage3b_union(ctx, argc, argv, index, op, is_set, text);
		isl_ctx_free(ctx);
		return index == argc ? 0 : 2;
	}
	if (!strcmp(op, "polylib")) {
		FILE *file = fopen(text, "r");
		isl_basic_set *first, *second;
		require_ptr(file, "open polylib hull fixture");
		first = isl_basic_set_read_from_file(ctx, file);
		second = isl_basic_set_read_from_file(ctx, file);
		input = isl_basic_set_union(first, second);
		if (index < argc) {
			isl_basic_set *expected = isl_basic_set_read_from_file(ctx, file);
			isl_basic_set *hull = isl_set_convex_hull(isl_set_copy(input));
			if (isl_basic_set_is_equal(hull, expected) != isl_bool_true)
				exit(3);
			isl_basic_set_free(expected);
			isl_basic_set_free(hull);
		}
		fclose(file);
	} else {
		input = is_set ? isl_set_read_from_str(ctx, text)
			: isl_map_read_from_str(ctx, text);
	}
	require_ptr(input, op);
	if (!strcmp(op, "bounds") && index + 2 == argc) {
		enum isl_dim_type dim = dim_type(parse_long(argv[index++]));
		unsigned pos = (unsigned)parse_long(argv[index++]);
		stage3b_bounds(input, is_set, dim, pos);
		isl_map_free(input);
	} else if (index == argc) {
		print_stage3a_input(input);
		isl_map_free(input);
	} else {
		if (!strcmp(op, "convex") || !strcmp(op, "polylib"))
			reference = isl_map_from_basic_map(isl_map_convex_hull(input));
		else if (!strcmp(op, "polyhedral"))
			reference = isl_map_from_basic_map(isl_map_polyhedral_hull(input));
		else if (!strcmp(op, "bounded-simple"))
			reference = isl_set_from_basic_set(isl_set_bounded_simple_hull(input));
		else if (!strcmp(op, "combined-lineality")) {
			isl_basic_set *lin = isl_set_combined_lineality_space(
				is_set ? input : (isl_set *)isl_map_wrap(input));
			reference = isl_map_from_basic_map(is_set ? lin : isl_basic_set_unwrap((public_isl_basic_set *)lin));
		}
		else if (!strcmp(op, "lineality")) {
			isl_basic_set *basic = is_set ? isl_basic_set_read_from_str(ctx, text)
				: isl_basic_map_read_from_str(ctx, text);
			isl_basic_set *lin = isl_basic_set_lineality_space(
				is_set ? basic : (isl_basic_set *)isl_basic_map_wrap(basic));
			reference = isl_map_from_basic_map(is_set ? lin : isl_basic_set_unwrap((public_isl_basic_set *)lin));
			isl_map_free(input);
		} else if (!strcmp(op, "basic-coefficients")) {
			reference = isl_set_from_basic_set(isl_basic_set_coefficients(
				isl_basic_set_read_from_str(ctx, text)));
			isl_map_free(input);
		} else if (!strcmp(op, "basic-solutions")) {
			reference = isl_set_from_basic_set(isl_basic_set_solutions(
				isl_basic_set_read_from_str(ctx, text)));
			isl_map_free(input);
		} else if (!strcmp(op, "coefficients"))
			reference = isl_set_from_basic_set(isl_set_coefficients(input));
		else if (!strcmp(op, "solutions"))
			reference = isl_set_from_basic_set(isl_set_solutions(input));
		else
			exit(2);
		compare_stage2d_result(ctx, argv, &index, reference, is_set);
	}
	isl_ctx_free(ctx);
	return index == argc ? 0 : 2;
}

/* Stage 3C exports the oracle's exact coefficients and callback results. */
static void stage3c_space(isl_space *space)
{
	if (isl_space_is_params(space))
		putchar('P');
	else
		putchar(isl_space_is_set(space) ? 'S' : 'M');
	putchar('|');
	print_space(space);
	putchar('\n');
	isl_space_free(space);
}

static void stage3c_aff(isl_aff *aff)
{
	unsigned i, j;
	isl_mat *div = aff->ls->div;
	printf("%u", div->n_row);
	for (i = 0; i < aff->v->size; ++i)
		printf(" %ld", (long)isl_int_get_si(aff->v->el[i]));
	for (i = 0; i < div->n_row; ++i)
		for (j = 0; j < div->n_col; ++j)
			printf(" %ld", (long)isl_int_get_si(div->row[i][j]));
	putchar('\n');
	isl_aff_free(aff);
}

static void stage3c_value(isl_val *value)
{
	print_val_token(value);
	putchar('\n');
	isl_val_free(value);
}

static void stage3c_box(isl_fixed_box *box)
{
	int i;
	isl_multi_aff *offset;
	isl_multi_val *size;
	require_ptr(box, "Stage 3C fixed box");
	offset = isl_fixed_box_get_offset(box);
	size = isl_fixed_box_get_size(box);
	printf("%d\n", isl_fixed_box_is_valid(box));
	stage3c_space(isl_fixed_box_get_space(box));
	stage3c_space(isl_multi_val_get_space(size));
	for (i = 0; i < isl_multi_val_size(size); ++i) {
		stage3c_value(isl_multi_val_get_at(size, i));
		stage3c_aff(isl_multi_aff_get_at(offset, i));
	}
	isl_multi_aff_free(offset);
	isl_multi_val_free(size);
	isl_fixed_box_free(box);
}

static isl_stat stage3c_point(isl_point *point, void *user)
{
	isl_space *space = isl_point_get_space(point);
	enum isl_dim_type types[] = { isl_dim_param, isl_dim_set };
	int i, j;
	(void)user;
	if (isl_space_is_params(space))
		putchar('P');
	else
		putchar('S');
	putchar('|');
	print_name(isl_space_is_params(space) ? NULL :
		isl_space_get_tuple_name(space, isl_dim_set));
	for (i = 0; i < 2; ++i)
		for (j = 0; j < isl_space_dim(space, types[i]); ++j) {
			isl_val *value = isl_point_get_coordinate_val(point, types[i], j);
			putchar('|');
			print_val_token(value);
			isl_val_free(value);
		}
	putchar('\n');
	isl_space_free(space);
	isl_point_free(point);
	return isl_stat_ok;
}

static void stage3c_basic_set(isl_basic_set *set)
{
	isl_set *as_set = isl_set_from_basic_set(set);
	print_stage3a_input(as_set);
	isl_set_free(as_set);
}

static isl_stat stage3c_vertex(isl_vertex *vertex, void *user)
{
	int i;
	isl_multi_aff *expr = isl_vertex_get_expr(vertex);
	(void)user;
	require_ptr(expr, "Stage 3C vertex expression");
	printf("@vertex %d %d\n", (int)isl_vertex_get_id(vertex), (int)isl_multi_aff_size(expr));
	for (i = 0; i < isl_multi_aff_size(expr); ++i)
		stage3c_aff(isl_multi_aff_get_at(expr, i));
	stage3c_basic_set(isl_vertex_get_domain(vertex));
	isl_multi_aff_free(expr);
	isl_vertex_free(vertex);
	return isl_stat_ok;
}

static void stage3c_cell_ids(const char *label, const isl_cell *cell)
{
	int i;
	printf("@%s", label);
	for (i = 0; i < cell->n_vertices; ++i)
		printf(" %d", cell->ids[i]);
	putchar('\n');
}

static isl_stat stage3c_simplex(isl_cell *cell, void *user)
{
	(void)user;
	stage3c_cell_ids("simplex", cell);
	isl_cell_free(cell);
	return isl_stat_ok;
}

static isl_stat stage3c_chamber(isl_cell *cell, void *user)
{
	(void)user;
	stage3c_cell_ids("cell", cell);
	stage3c_basic_set(isl_cell_get_domain(cell));
	return isl_cell_foreach_simplex(cell, &stage3c_simplex, NULL);
}

static isl_stat stage3c_disjoint(isl_cell *cell, void *user)
{
	(void)user;
	stage3c_cell_ids("disjoint", cell);
	stage3c_basic_set(isl_cell_get_domain(cell));
	isl_cell_free(cell);
	return isl_stat_ok;
}

static int stage3c_vertices(isl_basic_set *set)
{
	isl_vertices *vertices = isl_basic_set_compute_vertices(set);
	isl_stat status;
	require_ptr(vertices, "Stage 3C parametric vertices");
	printf("%d %d %d\n", vertices->n_vertices, vertices->n_chambers,
		(int)isl_basic_set_dim(vertices->bset, isl_dim_set));
	status = isl_vertices_foreach_vertex(vertices, &stage3c_vertex, NULL);
	if (status >= 0)
		status = isl_vertices_foreach_cell(vertices, &stage3c_chamber, NULL);
	if (status >= 0)
		status = isl_vertices_foreach_disjoint_cell(vertices, &stage3c_disjoint, NULL);
	isl_vertices_free(vertices);
	isl_basic_set_free(set);
	return status < 0 ? 3 : 0;
}

static int run_stage3c(int argc, char **argv)
{
	isl_ctx *ctx;
	const char *op, *text;
	int status = 0;

	if (argc < 4 || argc > 5)
		return 2;
	op = argv[2];
	text = argv[3];
	ctx = isl_ctx_alloc();
	if (!strcmp(op, "vertices"))
		status = stage3c_vertices(isl_basic_set_read_from_str(ctx, text));
	else if (!strcmp(op, "scan-union")) {
		isl_union_set *u = isl_union_set_read_from_str(ctx, text);
		status = isl_union_set_foreach_point(u, &stage3c_point, NULL) < 0 ? 3 : 0;
		isl_union_set_free(u);
	} else {
		int is_set = strstr(op, "-map") == NULL;
		isl_map *input = is_set ? isl_set_read_from_str(ctx, text) :
			isl_map_read_from_str(ctx, text);
		require_ptr(input, op);
		if (!strncmp(op, "input-", 6)) {
			stage3c_space(isl_map_get_space(input));
			print_stage3a_input(input);
		} else if (!strncmp(op, "stride-", 7) && argc == 5) {
			int pos = (int)parse_long(argv[4]);
			isl_stride_info *si = is_set ? isl_set_get_stride_info(input, pos) :
				isl_map_get_range_stride_info(input, pos);
			require_ptr(si, op);
			stage3c_value(isl_stride_info_get_stride(si));
			if (is_set)
				stage3c_value(isl_set_get_stride(input, pos));
			stage3c_aff(isl_stride_info_get_offset(si));
			isl_stride_info_free(si);
		} else if (!strncmp(op, "box-", 4))
			stage3c_box(is_set ? isl_set_get_simple_fixed_box_hull(input) :
				isl_map_get_range_simple_fixed_box_hull(input));
		else if (!strncmp(op, "tile-", 5))
			stage3c_box(is_set ? isl_set_get_lattice_tile(input) :
				isl_map_get_range_lattice_tile(input));
		else if (!strcmp(op, "scan-set")) {
			stage3c_value(isl_set_count_val(input));
			status = isl_set_foreach_point(input, &stage3c_point, NULL) < 0 ? 3 : 0;
		} else {
			status = 2;
		}
		isl_map_free(input);
	}
	isl_ctx_free(ctx);
	return status;
}

/* These predicates are exported by isl_transitive_closure.c. */
isl_bool isl_map_is_transitively_closed(isl_map *map);
isl_bool isl_union_map_is_transitively_closed(isl_union_map *map);

static void stage3d_space(isl_space *space)
{
	int domain = isl_space_domain_is_wrapping(space) > 0;
	int range = isl_space_range_is_wrapping(space) > 0;

	stage3c_space(isl_space_copy(space));
	printf("%d %d\n", domain, range);
	if (domain)
		stage3d_space(isl_space_unwrap(isl_space_domain(isl_space_copy(space))));
	if (range)
		stage3d_space(isl_space_unwrap(isl_space_range(isl_space_copy(space))));
	isl_space_free(space);
}

static isl_stat stage3d_print_map(isl_map *map, void *user)
{
	(void)user;
	require_ptr(map, "Stage 3D map");
	stage3d_space(isl_map_get_space(map));
	print_stage3a_input(map);
	puts("end");
	isl_map_free(map);
	return isl_stat_ok;
}

static int run_stage3d(int argc, char **argv)
{
	isl_ctx *ctx;
	const char *op;
	isl_bool exact = isl_bool_true;
	int status = 0;

	if (argc < 5 || argc > 6)
		return 2;
	op = argv[2];
	ctx = isl_ctx_alloc();
	ctx->opt->closure = (unsigned)parse_long(argv[3]);
	if (!strncmp(op, "union-", 6)) {
		isl_union_map *map = isl_union_map_read_from_str(ctx, argv[4]);
		require_ptr(map, op);
		if (!strcmp(op, "union-closed")) {
			printf("%d\n", isl_union_map_is_transitively_closed(map));
			goto free_union;
		}
		if (!strcmp(op, "union-closure"))
			map = isl_union_map_transitive_closure(map, &exact);
		else if (!strcmp(op, "union-power"))
			map = isl_union_map_power(map, &exact);
		else if (!strcmp(op, "union-fixed") && argc == 6)
			map = isl_union_map_fixed_power_val(map,
				isl_val_read_from_str(ctx, argv[5]));
		else if (strcmp(op, "union-input")) {
			status = 2;
			goto free_union;
		}
		require_ptr(map, op);
		printf("%d\n", exact);
		stage3d_space(isl_union_map_get_space(map));
		printf("%d\n", (int)isl_union_map_n_map(map));
		if (isl_union_map_foreach_map(map, &stage3d_print_map, NULL) < 0)
			status = 3;
free_union:
		isl_union_map_free(map);
	} else {
		isl_map *map = isl_map_read_from_str(ctx, argv[4]);
		require_ptr(map, op);
		if (!strcmp(op, "closed")) {
			printf("%d\n", isl_map_is_transitively_closed(map));
			isl_map_free(map);
			goto done;
		}
		if (!strcmp(op, "closure"))
			map = isl_map_transitive_closure(map, &exact);
		else if (!strcmp(op, "power"))
			map = isl_map_power(map, &exact);
		else if (!strcmp(op, "lengths"))
			map = isl_map_reaching_path_lengths(map, &exact);
		else if (!strcmp(op, "fixed") && argc == 6)
			map = isl_map_fixed_power_val(map, isl_val_read_from_str(ctx, argv[5]));
		else if (strcmp(op, "input")) {
			isl_map_free(map);
			status = 2;
			goto done;
		}
		printf("%d\n", exact);
		stage3d_print_map(map, NULL);
	}
done:
	isl_ctx_free(ctx);
	return status;
}

static void stage4a_domain_space(isl_space *space)
{
	int wrapped = isl_space_is_wrapping(space) > 0;
	printf("%d\n", wrapped);
	if (wrapped)
		stage3d_space(isl_space_unwrap(space));
	else
		stage3c_space(space);
}

static void stage4a_set(isl_set *set)
{
	stage4a_domain_space(isl_set_get_space(set));
	print_stage3a_input(set);
	puts("end");
	isl_set_free(set);
}

static isl_stat stage4a_term(isl_term *term, void *user)
{
	unsigned i;
	unsigned n = term->div->n_col - 2;
	(void)user;
	isl_int_print(stdout, term->n, 0);
	putchar(' ');
	isl_int_print(stdout, term->d, 0);
	for (i = 0; i < n; ++i)
		printf(" %d", term->pow[i]);
	putchar('\n');
	isl_term_free(term);
	return isl_stat_ok;
}

static isl_stat stage4a_qp(isl_qpolynomial *qp, void *user)
{
	unsigned i, j;
	(void)user;
	if (isl_qpolynomial_is_nan(qp) || isl_qpolynomial_is_infty(qp) ||
	    isl_qpolynomial_is_neginfty(qp)) {
		puts(isl_qpolynomial_is_nan(qp) ? "nan" :
			isl_qpolynomial_is_infty(qp) ? "inf" : "-inf");
	} else {
		printf("%u\n", qp->div->n_row);
		for (i = 0; i < qp->div->n_row; ++i) {
			for (j = 0; j < qp->div->n_col; ++j) {
				if (j)
					putchar(' ');
				isl_int_print(stdout, qp->div->row[i][j], 0);
			}
			putchar('\n');
		}
		if (isl_qpolynomial_foreach_term(qp, &stage4a_term, NULL) < 0)
			exit(3);
		puts("end");
	}
	isl_qpolynomial_free(qp);
	return isl_stat_ok;
}

static isl_stat stage4a_piece(isl_set *set, isl_qpolynomial *qp, void *user)
{
	stage4a_set(set);
	return stage4a_qp(qp, user);
}

static isl_stat stage4a_pwqp(isl_pw_qpolynomial *pwqp, void *user)
{
	(void)user;
	require_ptr(pwqp, "piecewise polynomial oracle");
	stage4a_domain_space(isl_pw_qpolynomial_get_domain_space(pwqp));
	printf("%d\n", (int)isl_pw_qpolynomial_n_piece(pwqp));
	if (isl_pw_qpolynomial_foreach_piece(pwqp, &stage4a_piece, NULL) < 0)
		exit(3);
	isl_pw_qpolynomial_free(pwqp);
	return isl_stat_ok;
}

static isl_stat stage4a_fold_piece(isl_set *set, isl_qpolynomial_fold *fold, void *user)
{
	stage4a_set(set);
	printf("%d\n", (int)isl_qpolynomial_list_size(fold->list));
	if (isl_qpolynomial_fold_foreach_qpolynomial(fold, &stage4a_qp, user) < 0)
		exit(3);
	isl_qpolynomial_fold_free(fold);
	return isl_stat_ok;
}

static isl_stat stage4a_pwf(isl_pw_qpolynomial_fold *fold, void *user)
{
	(void)user;
	require_ptr(fold, "piecewise polynomial fold oracle");
	stage4a_domain_space(isl_pw_qpolynomial_fold_get_domain_space(fold));
	printf("%d %d\n", (int)isl_pw_qpolynomial_fold_get_type(fold),
		(int)isl_pw_qpolynomial_fold_n_piece(fold));
	if (isl_pw_qpolynomial_fold_foreach_piece(fold, &stage4a_fold_piece, NULL) < 0)
		exit(3);
	isl_pw_qpolynomial_fold_free(fold);
	return isl_stat_ok;
}

static void stage4a_upwqp(isl_union_pw_qpolynomial *value)
{
	require_ptr(value, "union polynomial oracle");
	stage3c_space(isl_union_pw_qpolynomial_get_space(value));
	printf("%d\n", (int)isl_union_pw_qpolynomial_n_pw_qpolynomial(value));
	if (isl_union_pw_qpolynomial_foreach_pw_qpolynomial(value, &stage4a_pwqp, NULL) < 0)
		exit(3);
	isl_union_pw_qpolynomial_free(value);
}

static void stage4a_upwf(isl_union_pw_qpolynomial_fold *value)
{
	require_ptr(value, "union polynomial fold oracle");
	stage3c_space(isl_union_pw_qpolynomial_fold_get_space(value));
	printf("%d %d\n", (int)isl_union_pw_qpolynomial_fold_get_type(value),
		(int)isl_union_pw_qpolynomial_fold_n_pw_qpolynomial_fold(value));
	if (isl_union_pw_qpolynomial_fold_foreach_pw_qpolynomial_fold(value, &stage4a_pwf, NULL) < 0)
		exit(3);
	isl_union_pw_qpolynomial_fold_free(value);
}

static void stage4a_value(isl_val *value)
{
	char *text;
	require_ptr(value, "polynomial oracle value");
	text = isl_val_to_str(value);
	puts(text);
	free(text);
	isl_val_free(value);
}

static void stage4a_fold_sample(isl_pw_qpolynomial_fold *fold, isl_set *domain)
{
	isl_point *point = isl_set_sample_point(domain);
	isl_space *space;
	isl_size n_param, n_set;
	int i;
	require_ptr(point, "bound sample point");
	if (isl_point_is_void(point)) {
		isl_point_free(point);
		return;
	}
	space = isl_point_get_space(point);
	n_param = isl_space_dim(space, isl_dim_param);
	n_set = isl_space_dim(space, isl_dim_set);
	isl_space_free(space);
	for (i = 0; i < n_param + n_set; ++i) {
		isl_val *coordinate = isl_point_get_coordinate_val(point,
			i < n_param ? isl_dim_param : isl_dim_set,
			i < n_param ? i : i - n_param);
		char *str = isl_val_to_str(coordinate);
		printf("%s ", str);
		free(str);
		isl_val_free(coordinate);
	}
	stage4a_value(isl_pw_qpolynomial_fold_eval(
		isl_pw_qpolynomial_fold_copy(fold), point));
}

static isl_stat stage4a_fold_samples(isl_set *domain,
	isl_qpolynomial_fold *piece, void *user)
{
	static const int offsets[] = { -2, -1, 0, 1, 2, 5, 10, 20 };
	isl_pw_qpolynomial_fold *fold = user;
	isl_size count = isl_set_dim(domain, isl_dim_param);
	unsigned i;
	int j;
	stage4a_fold_sample(fold, isl_set_copy(domain));
	for (i = 0; count > 0 && i < sizeof(offsets) / sizeof(*offsets); ++i) {
		isl_set *fixed = isl_set_copy(domain);
		for (j = 0; j < count; ++j)
			fixed = isl_set_fix_si(fixed, isl_dim_param, j, offsets[i]);
		stage4a_fold_sample(fold, fixed);
	}
	isl_set_free(domain);
	isl_qpolynomial_fold_free(piece);
	return isl_stat_ok;
}

static isl_union_pw_qpolynomial_fold *stage4a_read_union_fold(isl_ctx *ctx,
	const char *text)
{
	isl_stream *stream = isl_stream_new_str(ctx, text);
	struct isl_obj obj = isl_stream_read_obj(stream);
	isl_stream_free(stream);
	if (obj.type == isl_obj_union_pw_qpolynomial_fold)
		return obj.v;
	if (obj.type == isl_obj_pw_qpolynomial_fold)
		return isl_union_pw_qpolynomial_fold_from_pw_qpolynomial_fold(obj.v);
	obj.type->free(obj.v);
	return NULL;
}

static int run_stage4a(int argc, char **argv)
{
	isl_ctx *ctx;
	isl_bool tight = isl_bool_true;
	const char *op, *in, *arg;
	if (argc < 4)
		return 2;
	ctx = isl_ctx_alloc();
	op = argv[2];
	in = argv[3];
	arg = argc > 4 ? argv[4] : NULL;
	if (!strcmp(op, "set")) {
		stage4a_set(isl_set_read_from_str(ctx, in));
	} else if (!strcmp(op, "fold")) {
		stage4a_pwf(isl_pw_qpolynomial_fold_read_from_str(ctx, in), NULL);
	} else if (!strcmp(op, "apply-set") || !strcmp(op, "apply-map")) {
		isl_pw_qpolynomial_fold *fold = isl_pw_qpolynomial_fold_read_from_str(ctx, arg);
		if (!strcmp(op, "apply-set"))
			fold = isl_set_apply_pw_qpolynomial_fold(isl_set_read_from_str(ctx, in), fold, &tight);
		else
			fold = isl_map_apply_pw_qpolynomial_fold(isl_map_read_from_str(ctx, in), fold, &tight);
		printf("%d\n", tight);
		stage4a_pwf(fold, NULL);
	} else if (!strcmp(op, "union-apply-set") || !strcmp(op, "union-apply-map")) {
		isl_union_pw_qpolynomial_fold *fold = stage4a_read_union_fold(ctx, arg);
		if (!strcmp(op, "union-apply-set"))
			fold = isl_union_set_apply_union_pw_qpolynomial_fold(isl_union_set_read_from_str(ctx, in), fold, &tight);
		else
			fold = isl_union_map_apply_union_pw_qpolynomial_fold(isl_union_map_read_from_str(ctx, in), fold, &tight);
		printf("%d\n", tight);
		stage4a_upwf(fold);
	} else if (!strcmp(op, "union-fold")) {
		stage4a_upwf(stage4a_read_union_fold(ctx, in));
	} else if (!strncmp(op, "union-", 6)) {
		isl_union_pw_qpolynomial *value = isl_union_pw_qpolynomial_read_from_str(ctx, in);
		require_ptr(value, op);
		if (!strcmp(op, "union-bound")) {
			isl_union_pw_qpolynomial_fold *bound =
				isl_union_pw_qpolynomial_bound(value, parse_long(arg), &tight);
			printf("%d\n", tight);
			stage4a_upwf(bound);
		} else if (!strcmp(op, "union-eval")) {
			stage4a_value(isl_union_pw_qpolynomial_eval(value,
				isl_set_sample_point(isl_set_read_from_str(ctx, arg))));
		} else {
			if (!strcmp(op, "union-add"))
				value = isl_union_pw_qpolynomial_add(value,
					isl_union_pw_qpolynomial_read_from_str(ctx, arg));
			else if (!strcmp(op, "union-sub"))
				value = isl_union_pw_qpolynomial_sub(value,
					isl_union_pw_qpolynomial_read_from_str(ctx, arg));
			else if (!strcmp(op, "union-intersect"))
				value = isl_union_pw_qpolynomial_intersect_domain(value,
					isl_union_pw_qpolynomial_domain(isl_union_pw_qpolynomial_copy(value)));
			else if (!strcmp(op, "union-reverse"))
				value = isl_union_pw_qpolynomial_domain_reverse(value);
			stage4a_upwqp(value);
		}
	} else {
		isl_pw_qpolynomial *pwqp = isl_pw_qpolynomial_read_from_str(ctx, in);
		require_ptr(pwqp, op);
		if (!strcmp(op, "bound")) {
			isl_pw_qpolynomial_fold *bound;
			if (argc != 8 && argc != 9)
				return 2;
			if (argc == 9)
				pwqp = isl_pw_qpolynomial_intersect_domain(pwqp,
					isl_set_read_from_str(ctx, argv[8]));
			ctx->opt->bound = parse_long(argv[5]);
			ctx->opt->bernstein_recurse = parse_long(argv[6]);
			ctx->opt->bernstein_triangulate = parse_long(argv[7]);
			bound = isl_pw_qpolynomial_bound(pwqp, parse_long(arg), &tight);
			printf("%d\n", tight);
			stage4a_pwf(isl_pw_qpolynomial_fold_copy(bound), NULL);
			puts("samples");
			if (isl_pw_qpolynomial_fold_foreach_piece(bound, &stage4a_fold_samples, bound) < 0)
				return 3;
			isl_pw_qpolynomial_fold_free(bound);
		} else if (!strcmp(op, "max")) {
			stage4a_value(isl_pw_qpolynomial_max(pwqp));
		} else if (!strcmp(op, "eval") || !strcmp(op, "eval-half")) {
			isl_point *point;
			if (!strcmp(op, "eval-half")) {
				point = isl_point_zero(isl_pw_qpolynomial_get_domain_space(pwqp));
				point = isl_point_set_coordinate_val(point, isl_dim_set, 0,
					isl_val_read_from_str(ctx, "1/2"));
			} else {
				point = isl_set_sample_point(isl_set_read_from_str(ctx, arg));
			}
			stage4a_value(isl_pw_qpolynomial_eval(pwqp, point));
		} else {
			if (!strcmp(op, "gist"))
				pwqp = isl_pw_qpolynomial_gist(pwqp, isl_set_read_from_str(ctx, arg));
			else if (!strcmp(op, "intersect"))
				pwqp = isl_pw_qpolynomial_intersect_domain(pwqp, isl_set_read_from_str(ctx, arg));
			else if (!strcmp(op, "fix"))
				pwqp = isl_pw_qpolynomial_fix_val(pwqp, isl_dim_set, 1, isl_val_one(ctx));
			else if (!strcmp(op, "move"))
				pwqp = isl_pw_qpolynomial_move_dims(pwqp, isl_dim_param, 0, isl_dim_in, 1, 1);
			else if (!strcmp(op, "coalesce"))
				pwqp = isl_pw_qpolynomial_coalesce(pwqp);
			else if (!strcmp(op, "split"))
				pwqp = isl_pw_qpolynomial_split_periods(pwqp, parse_long(arg));
			else if (!strcmp(op, "approx"))
				pwqp = isl_pw_qpolynomial_to_polynomial(pwqp, parse_long(arg));
			stage4a_pwqp(pwqp, NULL);
		}
	}
	isl_ctx_free(ctx);
	return 0;
}

/* Stage 4B exports tuple trees and coefficient rows without an isl parser
 * on the Rust side. Sets and affine graphs use the same relation protocol. */
static void stage4b_union(isl_union_map *map)
{
	require_ptr(map, "Stage 4B union map");
	stage3c_space(isl_union_map_get_space(map));
	printf("%d\n", (int)isl_union_map_n_map(map));
	if (isl_union_map_foreach_map(map, stage3d_print_map, NULL) < 0)
		exit(3);
	isl_union_map_free(map);
}

static void stage4b_domain_space(isl_space *space)
{
	int wrapped = isl_space_is_wrapping(space) > 0;
	printf("%d\n", wrapped);
	if (wrapped) {
		print_name(isl_space_get_tuple_name(space, isl_dim_set));
		putchar('\n');
		stage3d_space(isl_space_unwrap(space));
	} else {
		stage3c_space(space);
	}
}

static void stage4b_set(isl_set *set)
{
	stage4b_domain_space(isl_set_get_space(set));
	print_stage3a_input(set);
	puts("end");
	isl_set_free(set);
}

static isl_stat stage4b_set_member(isl_set *set, void *user)
{
	(void)user;
	stage4b_set(set);
	return isl_stat_ok;
}

static void stage4b_uset(isl_union_set *set)
{
	require_ptr(set, "Stage 4B union set");
	stage3c_space(isl_union_set_get_space(set));
	printf("%d\n", (int)isl_union_set_n_set(set));
	if (isl_union_set_foreach_set(set, stage4b_set_member, NULL) < 0)
		exit(3);
	isl_union_set_free(set);
}

static void stage4b_mupa(isl_multi_union_pw_aff *mupa)
{
	int i, n;
	require_ptr(mupa, "Stage 4B multi union affine");
	stage4b_domain_space(isl_multi_union_pw_aff_get_space(mupa));
	n = isl_multi_union_pw_aff_dim(mupa, isl_dim_set);
	printf("%d\n", n);
	if (n == 0)
		stage4b_uset(isl_multi_union_pw_aff_domain(
			isl_multi_union_pw_aff_copy(mupa)));
	for (i = 0; i < n; ++i)
		stage4b_union(isl_union_map_from_union_pw_aff(
			isl_multi_union_pw_aff_get_at(mupa, i)));
	isl_multi_union_pw_aff_free(mupa);
}

static isl_bool stage4b_node(isl_schedule_node *node, void *user)
{
	isl_id *mark;
	(void)user;
	printf("%d %d\n", (int)isl_schedule_node_get_type(node),
		(int)isl_schedule_node_n_children(node));
	switch (isl_schedule_node_get_type(node)) {
	case isl_schedule_node_domain:
		stage4b_uset(isl_schedule_node_domain_get_domain(node));
		break;
	case isl_schedule_node_filter:
		stage4b_uset(isl_schedule_node_filter_get_filter(node));
		break;
	case isl_schedule_node_band:
		stage4b_mupa(isl_schedule_node_band_get_partial_schedule(node));
		printf("%d\n", (int)isl_schedule_node_band_get_permutable(node));
		for (int i = 0; i < isl_schedule_node_band_n_member(node); ++i)
			printf("%d\n", (int)isl_schedule_node_band_member_get_coincident(node, i));
		stage4b_uset(isl_schedule_node_band_get_ast_build_options(node));
		break;
	case isl_schedule_node_context:
		stage4b_set(isl_schedule_node_context_get_context(node));
		break;
	case isl_schedule_node_guard:
		stage4b_set(isl_schedule_node_guard_get_guard(node));
		break;
	case isl_schedule_node_mark:
		mark = isl_schedule_node_mark_get_id(node);
		puts(isl_id_get_name(mark));
		isl_id_free(mark);
		break;
	case isl_schedule_node_expansion:
		stage4b_union(isl_union_map_from_union_pw_multi_aff(
			isl_schedule_node_expansion_get_contraction(node)));
		stage4b_union(isl_schedule_node_expansion_get_expansion(node));
		break;
	case isl_schedule_node_extension:
		stage4b_union(isl_schedule_node_extension_get_extension(node));
		break;
	default:
		break;
	}
	return isl_bool_true;
}

static int stage4b_present(void *value, isl_ctx *ctx)
{
	if (value) {
		puts("ok");
	} else {
		printf("error %s\n", isl_ctx_last_error_msg(ctx));
		isl_ctx_reset_error(ctx);
	}
	return value != NULL;
}

static isl_bool stage4b_query_node(isl_schedule_node *node, void *user)
{
	isl_ctx *ctx = isl_schedule_node_get_ctx(node);
	isl_multi_union_pw_aff *mupa;
	isl_union_pw_multi_aff *upma;
	isl_union_map *map;
	isl_union_set *set;
	(void)user;
	printf("%d %d\n", (int)isl_schedule_node_get_type(node),
		(int)isl_schedule_node_get_tree_depth(node));
	mupa = isl_schedule_node_get_prefix_schedule_multi_union_pw_aff(node);
	if (stage4b_present(mupa, ctx))
		stage4b_mupa(mupa);
	upma = isl_schedule_node_get_prefix_schedule_union_pw_multi_aff(node);
	if (stage4b_present(upma, ctx))
		stage4b_union(isl_union_map_from_union_pw_multi_aff(upma));
	map = isl_schedule_node_get_prefix_schedule_union_map(node);
	if (stage4b_present(map, ctx))
		stage4b_union(map);
	map = isl_schedule_node_get_prefix_schedule_relation(node);
	if (stage4b_present(map, ctx))
		stage4b_union(map);
	set = isl_schedule_node_get_domain(node);
	if (stage4b_present(set, ctx))
		stage4b_uset(set);
	set = isl_schedule_node_get_universe_domain(node);
	if (stage4b_present(set, ctx))
		stage4b_uset(set);
	return isl_bool_true;
}

static isl_bool stage4b_skip_node(isl_schedule_node *node, void *user)
{
	(void)user;
	printf("%d %d\n", (int)isl_schedule_node_get_type(node),
		(int)isl_schedule_node_get_tree_depth(node));
	return isl_schedule_node_get_type(node) != isl_schedule_node_set;
}

static char *stage4b_token(isl_stream *stream)
{
	struct isl_token *token = isl_stream_next_token(stream);
	require_ptr(token, "Stage 4B YAML token");
	char *text = isl_token_get_str(isl_stream_get_ctx(stream), token);
	isl_token_free(token);
	return text;
}

isl_union_map *isl_union_access_info_get_must_source(isl_union_access_info *info);
isl_union_map *isl_union_access_info_get_may_source(isl_union_access_info *info);
isl_union_map *isl_union_access_info_get_kill(isl_union_access_info *info);

/* The access object has no public sink or schedule getter in isl 0.27.
 * Read those two fields from its canonical YAML representation. */
static void stage4b_flow_input(isl_ctx *ctx, isl_union_access_info *ai)
{
	char *text = isl_union_access_info_to_str(ai);
	isl_stream *stream = isl_stream_new_str(ctx, text);
	isl_bool more;
	if (isl_stream_yaml_read_start_mapping(stream) < 0)
		exit(3);
	while ((more = isl_stream_yaml_next(stream)) == isl_bool_true) {
		char *key = stage4b_token(stream);
		if (isl_stream_yaml_next(stream) < 0)
			exit(3);
		if (!strcmp(key, "schedule")) {
			isl_schedule *schedule = isl_stream_read_schedule(stream);
			puts(key);
			if (isl_schedule_foreach_schedule_node_top_down(schedule, stage4b_node, NULL) < 0)
				exit(3);
			isl_schedule_free(schedule);
		} else {
			char *value = stage4b_token(stream);
			if (!strcmp(key, "sink") || !strcmp(key, "schedule_map")) {
				puts(key);
				stage4b_union(isl_union_map_read_from_str(ctx, value));
			}
			free(value);
		}
		free(key);
	}
	if (more < 0 || isl_stream_yaml_read_end_mapping(stream) < 0)
		exit(3);
	isl_stream_free(stream);
	free(text);
	puts("sources");
	stage4b_union(isl_union_access_info_get_must_source(ai));
	stage4b_union(isl_union_access_info_get_may_source(ai));
	stage4b_union(isl_union_access_info_get_kill(ai));
}

static void stage4b_check_reference(isl_ctx *ctx, const char *path, isl_union_map **maps)
{
	FILE *file = fopen(path, "r");
	require_ptr(file, path);
	isl_stream *stream = isl_stream_new_file(ctx, file);
	const char *keys[] = { "must_dependence", "may_dependence", "must_no_source", "may_no_source" };
	unsigned seen = 0;
	isl_bool more;
	if (isl_stream_yaml_read_start_mapping(stream) < 0)
		exit(3);
	while ((more = isl_stream_yaml_next(stream)) == isl_bool_true) {
		char *key = stage4b_token(stream);
		if (isl_stream_yaml_next(stream) < 0)
			exit(3);
		char *text = stage4b_token(stream);
		isl_union_map *reference = isl_union_map_read_from_str(ctx, text);
		unsigned i;
		for (i = 0; i < 4; ++i)
			if (!strcmp(key, keys[i]))
				break;
		if (i == 4 || isl_union_map_is_equal(reference, maps[i]) != isl_bool_true) {
			fprintf(stderr, "reference mismatch in %s at %s\n", path, key);
			exit(3);
		}
		seen |= 1u << i;
		isl_union_map_free(reference);
		free(text);
		free(key);
	}
	if (more < 0 || isl_stream_yaml_read_end_mapping(stream) < 0 || seen != 15)
		exit(3);
	isl_stream_free(stream);
	fclose(file);
}

static void stage4b_flow_output(isl_ctx *ctx, isl_union_flow *flow, const char *reference)
{
	require_ptr(flow, "Stage 4B union flow");
	isl_union_map *maps[] = {
		isl_union_flow_get_full_must_dependence(flow),
		isl_union_flow_get_full_may_dependence(flow),
		isl_union_flow_get_must_no_source(flow),
		isl_union_flow_get_may_no_source(flow),
		isl_union_flow_get_must_dependence(flow),
		isl_union_flow_get_may_dependence(flow),
	};
	if (reference)
		stage4b_check_reference(ctx, reference, maps);
	for (unsigned i = 0; i < sizeof(maps) / sizeof(*maps); ++i)
		stage4b_union(maps[i]);
	isl_union_flow_free(flow);
}

struct stage4b_access_order {
	int depth;
	int position;
	int label;
};

static int stage4b_before(void *a, void *b)
{
	struct stage4b_access_order *first = a, *second = b;
	return 2 * first->depth + (first->position < second->position);
}

static isl_stat stage4b_dependence(isl_map *map, int must, void *payload, void *user)
{
	struct stage4b_access_order *order = payload;
	(void)user;
	printf("%d %d\n", order->label, must);
	return stage3d_print_map(map, NULL);
}

static isl_restriction *stage4b_restrict(isl_map *map, isl_set *sink,
	void *source_user, void *user)
{
	const char *mode = user;
	isl_ctx *ctx = isl_map_get_ctx(map);
	(void)sink;
	(void)source_user;
	if (!strcmp(mode, "empty"))
		return isl_restriction_empty(isl_map_copy(map));
	if (!strcmp(mode, "input"))
		return isl_restriction_input(isl_set_read_from_str(ctx, "{ W[i] : i <= 2 }"),
			isl_set_read_from_str(ctx, "{ R[i] : i >= 2 }"));
	if (!strcmp(mode, "output"))
		return isl_restriction_output(isl_set_read_from_str(ctx, "{ W[i] : i <= 2 }"));
	return isl_restriction_none(isl_map_copy(map));
}

static void stage4b_dep(isl_ctx *ctx, int argc, char **argv)
{
	int n = (argc - 7) / 3;
	struct stage4b_access_order *order = calloc(n + 1, sizeof(*order));
	require_ptr(order, "Stage 4B source order");
	order[0].depth = parse_long(argv[4]);
	order[0].position = parse_long(argv[5]);
	isl_map *sink = isl_map_read_from_str(ctx, argv[6]);
	stage3d_print_map(isl_map_copy(sink), NULL);
	isl_access_info *info = isl_access_info_alloc(sink, &order[0], stage4b_before, n);
	if (strcmp(argv[3], "unrestricted"))
		info = isl_access_info_set_restrict(info, stage4b_restrict, argv[3]);
	for (int i = 1; i <= n; ++i) {
		int k = 7 + (i - 1) * 3;
		order[i].depth = order[0].depth;
		order[i].position = parse_long(argv[k]);
		order[i].label = i;
		isl_map *map = isl_map_read_from_str(ctx, argv[k + 2]);
		stage3d_print_map(isl_map_copy(map), NULL);
		info = isl_access_info_add_source(info, map, parse_long(argv[k + 1]), &order[i]);
	}
	isl_flow *flow = isl_access_info_compute_flow(info);
	require_ptr(flow, "Stage 4B access flow");
	if (isl_flow_foreach(flow, stage4b_dependence, NULL) < 0)
		exit(3);
	puts("missing");
	stage3d_print_map(isl_flow_get_no_source(flow, 1), NULL);
	stage3d_print_map(isl_flow_get_no_source(flow, 0), NULL);
	isl_flow_free(flow);
	free(order);
}

static int run_stage4b(int argc, char **argv)
{
	if (argc < 4)
		return 2;
	isl_ctx *ctx = isl_ctx_alloc();
	const char *mode = argv[2];
	if (!strcmp(mode, "file") && argc == 5) {
		FILE *file = fopen(argv[3], "r");
		require_ptr(file, argv[3]);
		isl_union_access_info *info = isl_union_access_info_read_from_file(ctx, file);
		fclose(file);
		require_ptr(info, "Stage 4B access file");
		stage4b_flow_input(ctx, info);
		stage4b_flow_output(ctx, isl_union_access_info_compute_flow(info), argv[4]);
	} else if (!strcmp(mode, "query") && argc == 4) {
		isl_schedule *tree = isl_schedule_read_from_str(ctx, argv[3]);
		require_ptr(tree, "Stage 4B schedule");
		isl_options_set_on_error(ctx, ISL_ON_ERROR_CONTINUE);
		if (isl_schedule_foreach_schedule_node_top_down(tree, stage4b_node, NULL) < 0)
			exit(3);
		puts("queries");
		if (isl_schedule_foreach_schedule_node_top_down(tree, stage4b_query_node, NULL) < 0)
			exit(3);
		puts("skip");
		if (isl_schedule_foreach_schedule_node_top_down(tree, stage4b_skip_node, NULL) < 0)
			exit(3);
		isl_schedule_free(tree);
	} else if (!strcmp(mode, "dep") && argc >= 7 && (argc - 7) % 3 == 0) {
		stage4b_dep(ctx, argc, argv);
	} else if ((!strcmp(mode, "flow") || !strcmp(mode, "legacy")) && argc == 8) {
		isl_union_map *sink = isl_union_map_read_from_str(ctx, argv[3]);
		isl_union_map *must = isl_union_map_read_from_str(ctx, argv[4]);
		isl_union_map *may = isl_union_map_read_from_str(ctx, argv[5]);
		if (!strcmp(mode, "legacy")) {
			isl_union_map *maps[4];
			stage4b_union(isl_union_map_copy(sink));
			stage4b_union(isl_union_map_copy(must));
			stage4b_union(isl_union_map_copy(may));
			isl_union_map *schedule = isl_union_map_read_from_str(ctx, argv[7]);
			stage4b_union(isl_union_map_copy(schedule));
			if (isl_union_map_compute_flow(sink, must, may, schedule,
					&maps[0], &maps[1], &maps[2], &maps[3]) < 0)
				exit(3);
			for (unsigned i = 0; i < 4; ++i)
				stage4b_union(maps[i]);
		} else {
			isl_union_access_info *info = isl_union_access_info_from_sink(sink);
			info = isl_union_access_info_set_must_source(info, must);
			info = isl_union_access_info_set_may_source(info, may);
			if (!strcmp(argv[6], "map"))
				info = isl_union_access_info_set_schedule_map(info,
					isl_union_map_read_from_str(ctx, argv[7]));
			else
				info = isl_union_access_info_set_schedule(info,
					isl_schedule_read_from_str(ctx, argv[7]));
			stage4b_flow_input(ctx, info);
			stage4b_flow_output(ctx, isl_union_access_info_compute_flow(info), NULL);
		}
	} else if (!strcmp(mode, "map") && argc == 4) {
		stage4b_union(isl_union_map_read_from_str(ctx, argv[3]));
	} else {
		isl_ctx_free(ctx);
		return 2;
	}
	isl_ctx_free(ctx);
	return 0;
}

static void stage4c_constraints(isl_schedule_constraints *sc)
{
	stage4b_uset(isl_schedule_constraints_get_domain(sc));
	stage4b_set(isl_schedule_constraints_get_context(sc));
	stage4b_union(isl_schedule_constraints_get_validity(sc));
	stage4b_union(isl_schedule_constraints_get_proximity(sc));
	stage4b_union(isl_schedule_constraints_get_coincidence(sc));
	stage4b_union(isl_schedule_constraints_get_conditional_validity_condition(sc));
	stage4b_union(isl_schedule_constraints_get_conditional_validity(sc));
}

static void stage4c_tree(isl_schedule *schedule)
{
	require_ptr(schedule, "Stage 4C schedule");
	if (isl_schedule_foreach_schedule_node_top_down(schedule, stage4b_node, NULL) < 0)
		exit(3);
}

static isl_schedule *stage4c_capture(isl_schedule_constraints *sc)
{
	isl_ctx *ctx = isl_schedule_constraints_get_ctx(sc);
	isl_schedule *schedule;
	puts("case");
	printf("%d %d %d %d %d %d %d\n",
		isl_options_get_schedule_whole_component(ctx),
		isl_options_get_schedule_algorithm(ctx),
		ctx->opt->schedule_parametric,
		isl_options_get_schedule_maximize_coincidence(ctx),
		isl_options_get_schedule_outer_coincidence(ctx),
		isl_options_get_schedule_treat_coalescing(ctx),
		isl_options_get_schedule_separate_components(ctx));
	stage4c_constraints(sc);
	schedule = isl_schedule_constraints_compute_schedule(sc);
	stage4c_tree(schedule);
	stage4b_union(isl_schedule_get_map(schedule));
	return schedule;
}

static isl_schedule_node *stage4c_capture_group(isl_schedule_node *node, isl_id *id)
{
	isl_schedule *schedule = isl_schedule_node_get_schedule(node);
	isl_size depth = isl_schedule_node_get_tree_depth(node);
	isl_schedule_node *position = isl_schedule_node_copy(node);
	int *path = calloc(depth, sizeof(*path));
	isl_size i;
	puts("group");
	puts(isl_id_get_name(id));
	printf("%d\n", (int)depth);
	for (i = depth; i > 0; --i) {
		path[i - 1] = isl_schedule_node_get_child_position(position);
		position = isl_schedule_node_parent(position);
	}
	isl_schedule_node_free(position);
	for (i = 0; i < depth; ++i)
		printf("%d\n", path[i]);
	free(path);
	stage4c_tree(schedule);
	isl_schedule_free(schedule);
	node = isl_schedule_node_group(node, id);
	require_ptr(node, "group upstream schedule");
	schedule = isl_schedule_node_get_schedule(node);
	stage4c_tree(schedule);
	stage4b_union(isl_schedule_get_map(schedule));
	isl_schedule_free(schedule);
	position = isl_schedule_node_child(isl_schedule_node_root(isl_schedule_node_copy(node)), 0);
	stage4b_union(isl_schedule_node_get_subtree_expansion(position));
	stage4b_union(isl_union_map_from_union_pw_multi_aff(
		isl_schedule_node_get_subtree_contraction(position)));
	isl_schedule_node_free(position);
	return node;
}

static isl_schedule_node *stage4c_capture_tile(isl_schedule_node *node,
	isl_multi_val *sizes)
{
	isl_schedule *schedule = isl_schedule_node_get_schedule(node);
	isl_ctx *ctx = isl_schedule_node_get_ctx(node);
	printf("%d %d\n", isl_options_get_tile_scale_tile_loops(ctx),
		isl_options_get_tile_shift_point_loops(ctx));
	stage4c_tree(schedule);
	isl_schedule_free(schedule);
	node = isl_schedule_node_band_tile(node, sizes);
	require_ptr(node, "tile upstream schedule");
	schedule = isl_schedule_node_get_schedule(node);
	stage4c_tree(schedule);
	stage4b_union(isl_schedule_get_map(schedule));
	isl_schedule_free(schedule);
	return node;
}

#ifndef ARRAY_SIZE
#define ARRAY_SIZE(a) ((int)(sizeof(a) / sizeof((a)[0])))
#endif
#define isl_schedule_constraints_compute_schedule stage4c_capture
#define isl_schedule_node_group stage4c_capture_group
#define isl_schedule_node_band_tile stage4c_capture_tile
#include "stage4c_upstream.inc"
#undef isl_schedule_node_band_tile
#undef isl_schedule_node_group
#undef isl_schedule_constraints_compute_schedule

static int stage4c_option(isl_ctx *ctx, const char *option)
{
	static const char max_coefficient[] = "--schedule-max-coefficient=";
	static const char max_constant[] = "--schedule-max-constant-term=";

	if (!strcmp(option, "--schedule-whole-component"))
		return isl_options_set_schedule_whole_component(ctx, 1);
	if (!strcmp(option, "--no-schedule-whole-component"))
		return isl_options_set_schedule_whole_component(ctx, 0);
	if (!strcmp(option, "--schedule-maximize-coincidence"))
		return isl_options_set_schedule_maximize_coincidence(ctx, 1);
	if (!strcmp(option, "--no-schedule-maximize-coincidence"))
		return isl_options_set_schedule_maximize_coincidence(ctx, 0);
	if (!strcmp(option, "--schedule-outer-coincidence"))
		return isl_options_set_schedule_outer_coincidence(ctx, 1);
	if (!strcmp(option, "--schedule-algorithm=feautrier"))
		return isl_options_set_schedule_algorithm(ctx, ISL_SCHEDULE_ALGORITHM_FEAUTRIER);
	if (!strncmp(option, max_coefficient, sizeof(max_coefficient) - 1))
		return isl_options_set_schedule_max_coefficient(ctx,
			parse_long(option + sizeof(max_coefficient) - 1));
	if (!strncmp(option, max_constant, sizeof(max_constant) - 1))
		return isl_options_set_schedule_max_constant_term(ctx,
			parse_long(option + sizeof(max_constant) - 1));
	fprintf(stderr, "unknown Stage 4C option %s\n", option);
	return -1;
}

static isl_schedule_node *stage4c_position(isl_schedule *schedule, const char *path)
{
	isl_schedule_node *node = isl_schedule_get_root(schedule);
	for (; *path; ++path) {
		if (*path < '0' || *path > '9')
			exit(2);
		node = isl_schedule_node_child(node, *path - '0');
		require_ptr(node, "select schedule cursor");
	}
	return node;
}

/* Internal schedule-node transform used by the scheduler itself. */
extern isl_schedule_node *isl_schedule_node_band_gist(isl_schedule_node *, isl_union_set *);

static int stage4c_transform(isl_ctx *ctx, char **argv)
{
	const char *op = argv[3];
	const char *argument = argv[6];
	isl_schedule *schedule = isl_schedule_read_from_str(ctx, argv[4]);
	isl_schedule_node *node;
	int get_map = 1;

	stage4c_tree(schedule);
	node = stage4c_position(schedule, argv[5]);
	if (!strcmp(op, "scale"))
		node = isl_schedule_node_band_scale(node, isl_multi_val_read_from_str(ctx, argument));
	else if (!strcmp(op, "scale-down"))
		node = isl_schedule_node_band_scale_down(node, isl_multi_val_read_from_str(ctx, argument));
	else if (!strcmp(op, "mod"))
		node = isl_schedule_node_band_mod(node, isl_multi_val_read_from_str(ctx, argument));
	else if (!strcmp(op, "tile-isolate")) {
		isl_options_set_on_error(ctx, ISL_ON_ERROR_CONTINUE);
		node = isl_schedule_node_band_tile(node, isl_multi_val_read_from_str(ctx, argument));
		if (!node) {
			puts("rejected");
			isl_schedule_free(schedule);
			return 0;
		}
	} else if (!strcmp(op, "split"))
		node = isl_schedule_node_band_split(node, parse_long(argument));
	else if (!strcmp(op, "shift")) {
		isl_multi_union_pw_aff *shift = isl_multi_union_pw_aff_read_from_str(ctx, argument);
		stage4b_mupa(isl_multi_union_pw_aff_copy(shift));
		node = isl_schedule_node_band_shift(node, shift);
	} else if (!strcmp(op, "sink"))
		node = isl_schedule_node_band_sink(node);
	else if (!strcmp(op, "cut"))
		node = isl_schedule_node_cut(node);
	else if (!strcmp(op, "delete"))
		node = isl_schedule_node_delete(node);
	else if (!strcmp(op, "splice"))
		node = isl_schedule_node_sequence_splice_child(node, parse_long(argument));
	else if (!strcmp(op, "splice-all"))
		node = isl_schedule_node_sequence_splice_children(node);
	else if (!strcmp(op, "gist") || !strcmp(op, "order-before") ||
		!strcmp(op, "order-after") || !strcmp(op, "intersect") ||
		!strcmp(op, "insert-filter")) {
		isl_union_set *domain = isl_union_set_read_from_str(ctx, argument);
		stage4b_uset(isl_union_set_copy(domain));
		if (!strcmp(op, "gist"))
			node = isl_schedule_node_band_gist(node, domain);
		else if (!strcmp(op, "order-before"))
			node = isl_schedule_node_order_before(node, domain);
		else if (!strcmp(op, "order-after"))
			node = isl_schedule_node_order_after(node, domain);
		else if (!strcmp(op, "insert-filter"))
			node = isl_schedule_node_insert_filter(node, domain);
		else {
			schedule = isl_schedule_intersect_domain(schedule, domain);
			isl_schedule_node_free(node);
			node = isl_schedule_get_root(schedule);
		}
	} else if (!strcmp(op, "insert-sequence") || !strcmp(op, "insert-set")) {
		isl_union_set *first = isl_union_set_read_from_str(ctx, argument);
		isl_union_set *second = isl_union_set_read_from_str(ctx, argv[7]);
		isl_union_set_list *filters = isl_union_set_list_alloc(ctx, 2);
		stage4b_uset(isl_union_set_copy(first));
		stage4b_uset(isl_union_set_copy(second));
		filters = isl_union_set_list_add(filters, first);
		filters = isl_union_set_list_add(filters, second);
		node = !strcmp(op, "insert-sequence") ?
			isl_schedule_node_insert_sequence(node, filters) :
			isl_schedule_node_insert_set(node, filters);
	} else if (!strcmp(op, "sequence") || !strcmp(op, "set") ||
		!strcmp(op, "graft-before") || !strcmp(op, "graft-after")) {
		isl_schedule *other = isl_schedule_read_from_str(ctx, argument);
		stage4c_tree(other);
		if (!strcmp(op, "graft-before") || !strcmp(op, "graft-after")) {
			isl_schedule_node *graft = isl_schedule_get_root(other);
			node = !strcmp(op, "graft-before") ?
				isl_schedule_node_graft_before(node, graft) :
				isl_schedule_node_graft_after(node, graft);
			isl_schedule_free(other);
			get_map = 0;
		} else {
			schedule = !strcmp(op, "sequence") ?
				isl_schedule_sequence(schedule, other) :
				isl_schedule_set(schedule, other);
			isl_schedule_node_free(node);
			node = isl_schedule_get_root(schedule);
		}
	} else if (!strcmp(op, "gist-params")) {
		isl_set *context = isl_set_read_from_str(ctx, argument);
		stage4b_set(isl_set_copy(context));
		schedule = isl_schedule_gist_domain_params(schedule, context);
		isl_schedule_node_free(node);
		node = isl_schedule_get_root(schedule);
	} else if (!strcmp(op, "pullback") || !strcmp(op, "expand")) {
		isl_union_pw_multi_aff *mapping = isl_union_pw_multi_aff_read_from_str(ctx, argument);
		stage4b_union(isl_union_map_from_union_pw_multi_aff(isl_union_pw_multi_aff_copy(mapping)));
		if (!strcmp(op, "pullback"))
			schedule = isl_schedule_pullback_union_pw_multi_aff(schedule, mapping);
		else {
			isl_schedule *other = isl_schedule_read_from_str(ctx, argv[7]);
			stage4c_tree(other);
			schedule = isl_schedule_expand(schedule, mapping, other);
		}
		isl_schedule_node_free(node);
		node = isl_schedule_get_root(schedule);
	} else
		exit(2);

	isl_schedule_free(schedule);
	require_ptr(node, op);
	schedule = isl_schedule_node_get_schedule(node);
	stage4c_tree(schedule);
	if (get_map)
		stage4b_union(isl_schedule_get_map(schedule));
	isl_schedule_free(schedule);
	isl_schedule_node_free(node);
	return 0;
}

static int run_stage4c(int argc, char **argv)
{
	isl_ctx *ctx;
	isl_schedule_constraints *sc;
	isl_schedule *schedule, *reference;
	FILE *file;
	int i;

	if (argc == 5 && !strcmp(argv[2], "constraints-apply")) {
		isl_union_map *mapping;
		ctx = isl_ctx_alloc();
		sc = isl_schedule_constraints_read_from_str(ctx, argv[3]);
		require_ptr(sc, "read transformed constraints");
		mapping = isl_union_map_read_from_str(ctx, argv[4]);
		stage4c_constraints(sc);
		stage4b_union(isl_union_map_copy(mapping));
		sc = isl_schedule_constraints_apply(sc, mapping);
		require_ptr(sc, "apply constraints");
		stage4c_constraints(sc);
		isl_schedule_constraints_free(sc);
		isl_ctx_free(ctx);
		return 0;
	}
	if (argc == 3 && !strcmp(argv[2], "tile")) {
		int result;
		ctx = isl_ctx_alloc();
		result = test_tile(ctx);
		isl_ctx_free(ctx);
		return result < 0 ? 3 : 0;
	}
	if ((argc == 7 || argc == 8) && !strcmp(argv[2], "transform")) {
		int result;
		ctx = isl_ctx_alloc();
		result = stage4c_transform(ctx, argv);
		isl_ctx_free(ctx);
		return result;
	}
	if (argc == 4 && !strcmp(argv[2], "upstream")) {
		int result;
		ctx = isl_ctx_alloc();
		result = parse_long(argv[3]) ? test_schedule_whole(ctx) :
			test_schedule_incremental(ctx);
		isl_ctx_free(ctx);
		return result < 0 ? 3 : 0;
	}
	if (argc == 3 && !strcmp(argv[2], "group")) {
		int result;
		ctx = isl_ctx_alloc();
		result = test_schedule_tree(ctx) || test_schedule_tree_prefix(ctx) ||
			test_schedule_tree_group(ctx);
		isl_ctx_free(ctx);
		return result ? 3 : 0;
	}
	if (argc < 6 || strcmp(argv[2], "benchmark"))
		return 2;
	ctx = isl_ctx_alloc();
	for (i = 5; i < argc; ++i)
		if (stage4c_option(ctx, argv[i]) < 0)
			exit(2);
	file = fopen(argv[3], "r");
	require_ptr(file, "open schedule constraints");
	sc = isl_schedule_constraints_read_from_file(ctx, file);
	fclose(file);
	require_ptr(sc, "read schedule constraints");
	stage4c_constraints(sc);
	schedule = isl_schedule_constraints_compute_schedule(sc);
	require_ptr(schedule, "compute C schedule");
	file = fopen(argv[4], "r");
	require_ptr(file, "open reference schedule");
	reference = isl_schedule_read_from_file(ctx, file);
	fclose(file);
	require_ptr(reference, "read reference schedule");
	if (isl_schedule_plain_is_equal(schedule, reference) != isl_bool_true) {
		fprintf(stderr, "%s differs from its upstream reference\n", argv[3]);
		exit(3);
	}
	isl_schedule_free(reference);
	if (isl_schedule_foreach_schedule_node_top_down(schedule, stage4b_node, NULL) < 0)
		exit(3);
	stage4b_union(isl_schedule_get_map(schedule));
	isl_schedule_free(schedule);
	isl_ctx_free(ctx);
	return 0;
}


static void stage4d_id(isl_id *id)
{
	const unsigned char *name;

	if (!id) {
		fputs("-", stdout);
		return;
	}
	fputs("+", stdout);
	name = (const unsigned char *) isl_id_get_name(id);
	if (name)
		for (; *name; ++name)
			printf("%02x", (unsigned) *name);
	isl_id_free(id);
}

static void stage4d_expr(isl_ast_expr *expr)
{
	int i, n;
	isl_val *val;
	char *value;

	require_ptr(expr, "Stage 4D expression");
	switch (isl_ast_expr_get_type(expr)) {
	case isl_ast_expr_int:
		val = isl_ast_expr_get_val(expr);
		value = isl_val_to_str(val);
		printf(" V%s", value);
		free(value);
		isl_val_free(val);
		break;
	case isl_ast_expr_id:
		fputs(" I", stdout);
		stage4d_id(isl_ast_expr_get_id(expr));
		break;
	case isl_ast_expr_op:
		n = isl_ast_expr_op_get_n_arg(expr);
		printf(" O%d/%d", isl_ast_expr_op_get_type(expr), n);
		for (i = 0; i < n; ++i)
			stage4d_expr(isl_ast_expr_op_get_arg(expr, i));
		break;
	default:
		exit(3);
	}
	isl_ast_expr_free(expr);
}

static void stage4d_node(isl_ast_node *node)
{
	int i, n, flag;
	isl_ast_node_list *children;
	enum isl_ast_node_type type;

	require_ptr(node, "Stage 4D AST");
	type = isl_ast_node_get_type(node);
	printf(" N%d", type);
	stage4d_id(isl_ast_node_get_annotation(node));

	switch (type) {
	case isl_ast_node_for:
		flag = isl_ast_node_for_is_degenerate(node);
		printf(" %d", flag);
		stage4d_expr(isl_ast_node_for_get_iterator(node));
		stage4d_expr(isl_ast_node_for_get_init(node));
		if (!flag) {
			stage4d_expr(isl_ast_node_for_get_cond(node));
			stage4d_expr(isl_ast_node_for_get_inc(node));
		}
		stage4d_node(isl_ast_node_for_get_body(node));
		break;
	case isl_ast_node_if:
		flag = isl_ast_node_if_has_else_node(node);
		printf(" %d", flag);
		stage4d_expr(isl_ast_node_if_get_cond(node));
		stage4d_node(isl_ast_node_if_get_then_node(node));
		if (flag)
			stage4d_node(isl_ast_node_if_get_else_node(node));
		break;
	case isl_ast_node_block:
		children = isl_ast_node_block_get_children(node);
		n = isl_ast_node_list_n_ast_node(children);
		printf(" %d", n);
		for (i = 0; i < n; ++i)
			stage4d_node(isl_ast_node_list_get_ast_node(children, i));
		isl_ast_node_list_free(children);
		break;
	case isl_ast_node_mark:
		fputs(" I", stdout);
		stage4d_id(isl_ast_node_mark_get_id(node));
		stage4d_node(isl_ast_node_mark_get_node(node));
		break;
	case isl_ast_node_user:
		stage4d_expr(isl_ast_node_user_get_expr(node));
		break;
	default:
		exit(3);
	}
	isl_ast_node_free(node);
}

/* Encode the complete printer buffer, including trailing whitespace and newlines. */
static void stage5a_text(isl_printer *p)
{
	char *text = p ? isl_printer_get_str(p) : NULL;
	const unsigned char *at = (const unsigned char *) text;
	if (!at)
		puts("-");
	else {
		putchar('+');
		for (; *at; ++at)
			printf("%02x", (unsigned) *at);
		putchar('\n');
	}
	free(text);
	isl_printer_free(p);
}

static void stage5a_ast(isl_ctx *ctx, isl_ast_node *node)
{
	isl_printer *p = isl_printer_to_str(ctx);
	p = isl_printer_set_output_format(p, ISL_FORMAT_C);
	stage5a_text(isl_printer_print_ast_node(p, node));
	stage5a_text(isl_ast_node_print_macros(node, isl_printer_to_str(ctx)));
	stage5a_text(isl_printer_print_ast_node(isl_printer_to_str(ctx), node));
	p = isl_printer_set_yaml_style(isl_printer_to_str(ctx), ISL_YAML_STYLE_BLOCK);
	stage5a_text(isl_printer_print_ast_node(p, node));
}

static void stage4d_benchmark(const char *path, int print_ast)
{
	isl_ctx *ctx = isl_ctx_alloc();
	isl_ast_build *build;
	isl_ast_node *node;
	isl_stream *stream;
	struct isl_obj obj;
	FILE *file = fopen(path, "r");

	require_ptr(file, path);
	isl_options_set_ast_build_detect_min_max(ctx, 1);
	if (print_ast)
		isl_options_set_ast_print_outermost_block(ctx, 0);
	stream = isl_stream_new_file(ctx, file);
	obj = isl_stream_read_obj(stream);
	require_ptr(obj.v, path);
	if (obj.type == isl_obj_schedule) {
		if (print_ast != 2) {
			puts("tree");
			stage4c_tree(obj.v);
		}
		build = isl_ast_build_alloc(ctx);
		node = isl_ast_build_node_from_schedule(build, obj.v);
	} else if (obj.type == isl_obj_map || obj.type == isl_obj_union_map) {
		isl_union_map *schedule = obj.type == isl_obj_map ?
			isl_union_map_from_map(obj.v) : obj.v;
		isl_set *context = (isl_set *) isl_stream_read_set(stream);
		isl_union_map *options = isl_stream_read_union_map(stream);
		if (print_ast != 2) {
			puts("map");
			stage4b_union(isl_union_map_copy(schedule));
			stage4b_set(isl_set_copy(context));
			stage4b_union(isl_union_map_copy(options));
		}
		build = isl_ast_build_from_context(context);
		build = isl_ast_build_set_options(build, options);
		node = isl_ast_build_node_from_schedule_map(build, schedule);
	} else {
		fprintf(stderr, "Unexpected object in %s\n", path);
		exit(2);
	}
	require_ptr(node, path);
	if (print_ast == 2) {
		isl_printer *p = isl_printer_to_str(ctx);
		p = isl_printer_set_output_format(p, ISL_FORMAT_C);
		stage5a_text(isl_printer_print_ast_node(p, node));
		isl_ast_node_free(node);
	} else if (print_ast) {
		stage5a_ast(ctx, node);
		isl_ast_node_free(node);
	} else {
		stage4d_node(node);
		putchar('\n');
	}
	isl_ast_build_free(build);
	isl_stream_free(stream);
	fclose(file);
	isl_ctx_free(ctx);
}


static void stage4d_configure(isl_ctx *ctx, unsigned flags)
{
	isl_options_set_ast_build_allow_else(ctx, !(flags & 1));
	isl_options_set_ast_build_allow_or(ctx, !(flags & 2));
	isl_options_set_ast_build_atomic_upper_bound(ctx, !(flags & 4));
	isl_options_set_ast_build_detect_min_max(ctx, !(flags & 8));
	isl_options_set_ast_build_exploit_nested_bounds(ctx, !(flags & 16));
	isl_options_set_ast_build_group_coscheduled(ctx, !!(flags & 32));
	isl_options_set_ast_build_prefer_pdiv(ctx, !(flags & 64));
	isl_options_set_ast_build_scale_strides(ctx, !(flags & 128));
	isl_options_set_ast_build_separation_bounds(ctx, flags & 256 ?
		ISL_AST_BUILD_SEPARATION_BOUNDS_IMPLICIT :
		ISL_AST_BUILD_SEPARATION_BOUNDS_EXPLICIT);
}

static isl_stat stage4d_pw_aff_piece(public_isl_set *domain, isl_aff *aff, void *user)
{
	(void)user;
	stage4b_set((isl_set *) domain);
	stage3c_aff(aff);
	return isl_stat_ok;
}

static void stage4d_pw_aff(isl_pw_aff *value)
{
	require_ptr(value, "Stage 4D piecewise affine expression");
	printf("%d\n", (int)isl_pw_aff_n_piece(value));
	if (isl_pw_aff_foreach_piece(value, stage4d_pw_aff_piece, NULL) < 0)
		exit(3);
}

static isl_union_map *stage4d_global_option(isl_union_map *schedule,
	isl_union_map *options, unsigned flags)
{
	isl_ctx *ctx = isl_union_map_get_ctx(schedule);
	isl_union_set *domain, *atomic, *separate;
	isl_space *space;

	if (!(flags & (512 | 1024)))
		return options;
	space = isl_space_set_alloc(ctx, 0, 1);
	atomic = isl_union_set_from_set(isl_set_universe(
		isl_space_set_tuple_name(isl_space_copy(space), isl_dim_set, "atomic")));
	separate = isl_union_set_from_set(isl_set_universe(
		isl_space_set_tuple_name(space, isl_dim_set, "separate")));
	options = isl_union_map_subtract_range(options, isl_union_set_copy(atomic));
	options = isl_union_map_subtract_range(options, isl_union_set_copy(separate));
	domain = isl_union_set_universe(isl_union_map_range(isl_union_map_copy(schedule)));
	if (flags & 512)
		options = isl_union_map_union(options, isl_union_map_from_domain_and_range(
			isl_union_set_copy(domain), isl_union_set_copy(atomic)));
	if (flags & 1024)
		options = isl_union_map_union(options, isl_union_map_from_domain_and_range(
			isl_union_set_copy(domain), isl_union_set_copy(separate)));
	isl_union_set_free(domain);
	isl_union_set_free(atomic);
	isl_union_set_free(separate);
	return options;
}

static int stage4d_case(int argc, char **argv)
{
	isl_ctx *ctx = isl_ctx_alloc();
	const char *op = argv[2];
	unsigned flags = parse_long(argv[3]);
	isl_set *context = isl_set_read_from_str(ctx, argv[4]);
	isl_ast_build *build;
	isl_ast_expr *expr;

	stage4d_configure(ctx, flags);
	stage4b_set(isl_set_copy(context));
	build = isl_ast_build_from_context(context);
	require_ptr(build, "Stage 4D build");
	if (!strcmp(op, "map") && argc == 7) {
		isl_union_map *schedule = isl_union_map_read_from_str(ctx, argv[5]);
		isl_union_map *options = isl_union_map_read_from_str(ctx, argv[6]);
		options = stage4d_global_option(schedule, options, flags);
		stage4b_union(isl_union_map_copy(schedule));
		stage4b_union(isl_union_map_copy(options));
		build = isl_ast_build_set_options(build, options);
		stage4d_node(isl_ast_build_node_from_schedule_map(build, schedule));
	} else if ((!strcmp(op, "set") && argc == 6) ||
		   (!strcmp(op, "restrict") && argc == 7)) {
		isl_set *set = isl_set_read_from_str(ctx, argv[5]);
		stage4b_set(isl_set_copy(set));
		if (!strcmp(op, "restrict")) {
			build = isl_ast_build_restrict(build, set);
			set = isl_set_read_from_str(ctx, argv[6]);
			stage4b_set(isl_set_copy(set));
		}
		stage4d_expr(isl_ast_build_expr_from_set(build, set));
	} else if (!strcmp(op, "pw-aff") && argc == 6) {
		isl_pw_aff *value = isl_pw_aff_read_from_str(ctx, argv[5]);
		stage4d_pw_aff(value);
		stage4d_expr(isl_ast_build_expr_from_pw_aff(build, value));
	} else if ((!strcmp(op, "access-pma") || !strcmp(op, "call-pma")) && argc == 6) {
		isl_pw_multi_aff *value = isl_pw_multi_aff_read_from_str(ctx, argv[5]);
		stage4b_union(isl_union_map_from_map(isl_map_from_pw_multi_aff(isl_pw_multi_aff_copy(value))));
		expr = op[0] == 'a' ? isl_ast_build_access_from_pw_multi_aff(build, value) :
			isl_ast_build_call_from_pw_multi_aff(build, value);
		stage4d_expr(expr);
	} else if ((!strcmp(op, "access-mpa") || !strcmp(op, "call-mpa")) && argc == 6) {
		isl_multi_pw_aff *value = isl_multi_pw_aff_read_from_str(ctx, argv[5]);
		stage4b_union(isl_union_map_from_map(isl_map_from_multi_pw_aff(
			isl_multi_pw_aff_copy(value))));
		expr = op[0] == 'a' ? isl_ast_build_access_from_multi_pw_aff(build, value) :
			isl_ast_build_call_from_multi_pw_aff(build, value);
		stage4d_expr(expr);
	} else {
		isl_ast_build_free(build);
		isl_ctx_free(ctx);
		return 2;
	}
	putchar('\n');
	isl_ast_build_free(build);
	isl_ctx_free(ctx);
	return 0;
}

#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wunused-parameter"
#include "stage4d_upstream.inc"
#pragma GCC diagnostic pop

static int run_stage4d(int argc, char **argv)
{
	int i;

	if (argc == 3 && !strcmp(argv[2], "upstream")) {
		isl_ctx *ctx = isl_ctx_alloc();
		int status = test_ast_build(ctx) || test_ast_gen(ctx);
		isl_ctx_free(ctx);
		return status ? 3 : 0;
	}
	if (argc < 4)
		return 2;
	if (strcmp(argv[2], "benchmarks"))
		return argc >= 6 ? stage4d_case(argc, argv) : 2;
	for (i = 3; i < argc; ++i)
		stage4d_benchmark(argv[i], 0);

	return 0;
}

#include "stage5a_upstream.inc"

static isl_printer *stage5a_configure(isl_ctx *ctx, int format, int style, int decorated)
{
	isl_printer *p = isl_printer_to_str(ctx);
	p = isl_printer_set_output_format(p, format);
	p = isl_printer_set_yaml_style(p, style);
	if (decorated) {
		p = isl_printer_set_indent(p, 3);
		p = isl_printer_set_indent_prefix(p, "|");
		p = isl_printer_set_prefix(p, ">");
		p = isl_printer_set_suffix(p, "<");
		p = isl_printer_set_isl_int_width(p, 4);
	}
	return p;
}

#define STAGE5A_MATRIX(TYPE, INIT, PRINT) do { \
	isl_##TYPE *value = (INIT); \
	int format, style, decorated; \
	require_ptr(value, #TYPE); \
	for (format = 0; format <= ISL_FORMAT_EXT_POLYLIB; ++format) \
		for (style = 0; style < 2; ++style) \
			for (decorated = 0; decorated < 2; ++decorated) { \
				isl_printer *p = stage5a_configure(ctx, format, style, decorated); \
				stage5a_text(PRINT(p, value)); \
			} \
	isl_##TYPE##_free(value); \
	return 0; \
} while (0)

#define MATRIX(TYPE) \
	if (!strcmp(type, #TYPE)) \
		STAGE5A_MATRIX(TYPE, isl_##TYPE##_read_from_str(ctx, text), isl_printer_print_##TYPE)

/* The public file reader delegates to this isl YAML stream reader. */
isl_union_access_info *isl_stream_read_union_access_info(isl_stream *stream);

static isl_union_access_info *stage5a_read_access(isl_ctx *ctx, const char *text)
{
	isl_stream *stream = isl_stream_new_str(ctx, text);
	isl_union_access_info *value = isl_stream_read_union_access_info(stream);
	isl_stream_free(stream);
	return value;
}

static isl_printer *stage5a_print_schedule_node(isl_printer *p, isl_schedule_node *node)
{
	/* A failed payload printer in isl 0.27 leaves a null printer before
	 * printing the marked implicit leaf in block style. Probe the format
	 * in flow style to handle unsupported formats without dereferencing it. */
	int format = isl_printer_get_output_format(p);
	if (format != ISL_FORMAT_ISL && isl_printer_get_yaml_style(p) == ISL_YAML_STYLE_BLOCK) {
		isl_printer *probe = isl_printer_to_str(isl_printer_get_ctx(p));
		probe = isl_printer_set_output_format(probe, format);
		probe = isl_printer_print_schedule_node(probe, node);
		if (!probe)
			return isl_printer_free(p);
		isl_printer_free(probe);
	}
	return isl_printer_print_schedule_node(p, node);
}

static int stage5a_matrix(isl_ctx *ctx, const char *type, const char *text, const char *arg)
{
	MATRIX(val);
	MATRIX(multi_id);
	MATRIX(multi_val);
	MATRIX(space);
	MATRIX(basic_set);
	MATRIX(basic_map);
	MATRIX(set);
	MATRIX(map);
	MATRIX(aff);
	MATRIX(pw_aff);
	MATRIX(multi_aff);
	MATRIX(pw_multi_aff);
	MATRIX(multi_pw_aff);
	MATRIX(union_set);
	MATRIX(union_map);
	MATRIX(union_pw_aff);
	MATRIX(union_pw_multi_aff);
	MATRIX(multi_union_pw_aff);
	MATRIX(fixed_box);
	MATRIX(schedule);
	MATRIX(schedule_constraints);
	if (!strcmp(type, "union_flow"))
		STAGE5A_MATRIX(union_flow, isl_union_access_info_compute_flow(stage5a_read_access(ctx, text)), isl_printer_print_union_flow);
	if (!strcmp(type, "union_access_info"))
		STAGE5A_MATRIX(union_access_info, stage5a_read_access(ctx, text), isl_printer_print_union_access_info);
	MATRIX(pw_qpolynomial);
	MATRIX(pw_qpolynomial_fold);
	MATRIX(union_pw_qpolynomial);
	if (!strcmp(type, "id"))
		STAGE5A_MATRIX(id, isl_id_alloc(ctx, text, NULL), isl_printer_print_id);
	if (!strcmp(type, "vec")) {
		isl_vec *vec = isl_vec_alloc(ctx, 3);
		vec = isl_vec_set_element_si(vec, 0, 9);
		vec = isl_vec_set_element_si(vec, 1, -2);
		vec = isl_vec_set_element_si(vec, 2, 1337);
		STAGE5A_MATRIX(vec, vec, isl_printer_print_vec);
	}
	if (!strcmp(type, "local_space")) {
		isl_basic_set *set = isl_basic_set_read_from_str(ctx, text);
		isl_local_space *local = isl_basic_set_get_local_space(set);
		isl_basic_set_free(set);
		STAGE5A_MATRIX(local_space, local, isl_printer_print_local_space);
	}
	if (!strcmp(type, "constraint")) {
		isl_basic_set *set = isl_basic_set_read_from_str(ctx, text);
		isl_constraint_list *list = isl_basic_set_get_constraint_list((public_isl_basic_set *) set);
		isl_constraint *constraint = isl_constraint_list_get_at(list, 0);
		isl_constraint_list_free(list);
		isl_basic_set_free(set);
		STAGE5A_MATRIX(constraint, constraint, isl_printer_print_constraint);
	}
	if (!strcmp(type, "point"))
		STAGE5A_MATRIX(point, isl_set_sample_point(isl_set_read_from_str(ctx, text)), isl_printer_print_point);
	if (!strcmp(type, "qpolynomial")) {
		isl_pw_qpolynomial *pw = isl_pw_qpolynomial_read_from_str(ctx, text);
		isl_qpolynomial *poly = isl_qpolynomial_copy(pw->p[0].qp);
		isl_pw_qpolynomial_free(pw);
		STAGE5A_MATRIX(qpolynomial, poly, isl_printer_print_qpolynomial);
	}
	if (!strcmp(type, "qpolynomial_fold")) {
		isl_pw_qpolynomial_fold *pw = isl_pw_qpolynomial_fold_read_from_str(ctx, text);
		isl_qpolynomial_fold *fold = isl_qpolynomial_fold_copy(pw->p[0].fold);
		isl_pw_qpolynomial_fold_free(pw);
		STAGE5A_MATRIX(qpolynomial_fold, fold, isl_printer_print_qpolynomial_fold);
	}
	if (!strcmp(type, "schedule_node") && arg) {
		isl_schedule *schedule = isl_schedule_read_from_str(ctx, text);
		isl_schedule_node *node = isl_schedule_get_root(schedule);
		for (; *arg; ++arg)
			node = isl_schedule_node_child(node, *arg - '0');
		isl_schedule_free(schedule);
		STAGE5A_MATRIX(schedule_node, node, stage5a_print_schedule_node);
	}
	if (!strcmp(type, "ast_expr") || !strcmp(type, "ast_node")) {
		isl_stream *stream = isl_stream_new_str(ctx, text);
		if (!strcmp(type, "ast_expr")) {
			isl_ast_expr *expr = isl_stream_read_ast_expr(stream);
			isl_stream_free(stream);
			STAGE5A_MATRIX(ast_expr, expr, isl_printer_print_ast_expr);
		} else {
			isl_ast_node *node = isl_stream_read_ast_node(stream);
			isl_stream_free(stream);
			STAGE5A_MATRIX(ast_node, node, isl_printer_print_ast_node);
		}
	}
	return 2;
}

#undef MATRIX
#undef STAGE5A_MATRIX

#define STAGE5A_EQUAL(TYPE, EQUAL) do { \
	isl_##TYPE *a = isl_##TYPE##_read_from_str(ctx, original); \
	isl_##TYPE *b = isl_##TYPE##_read_from_str(ctx, printed); \
	isl_bool eq = EQUAL(a, b); \
	isl_##TYPE##_free(a); \
	isl_##TYPE##_free(b); \
	return eq == isl_bool_true; \
} while (0)

static isl_stat stage5a_zero_polynomial(isl_pw_qpolynomial *piece, void *user)
{
	int *zero = user;
	*zero = *zero && isl_pw_qpolynomial_is_zero(piece) == isl_bool_true;
	isl_pw_qpolynomial_free(piece);
	return isl_stat_ok;
}

static int stage5a_equal_polynomial(isl_union_pw_qpolynomial *a, isl_union_pw_qpolynomial *b)
{
	isl_union_set *domain_a = isl_union_pw_qpolynomial_domain(isl_union_pw_qpolynomial_copy(a));
	isl_union_set *domain_b = isl_union_pw_qpolynomial_domain(isl_union_pw_qpolynomial_copy(b));
	isl_union_pw_qpolynomial *diff;
	int zero = 1;
	int equal = isl_union_set_is_equal(domain_a, domain_b) == isl_bool_true;
	diff = isl_union_pw_qpolynomial_sub(isl_union_pw_qpolynomial_copy(a), isl_union_pw_qpolynomial_copy(b));
	diff = isl_union_pw_qpolynomial_gist(diff, domain_a);
	equal = equal && isl_union_pw_qpolynomial_foreach_pw_qpolynomial(diff, &stage5a_zero_polynomial, &zero) >= 0 && zero;
	isl_union_pw_qpolynomial_free(diff);
	isl_union_set_free(domain_b);
	return equal;
}

static int stage5a_roundtrip(isl_ctx *ctx, const char *type, const char *original, const char *printed)
{
	if (!strcmp(type, "union_set"))
		STAGE5A_EQUAL(union_set, isl_union_set_is_equal);
	if (!strcmp(type, "union_map"))
		STAGE5A_EQUAL(union_map, isl_union_map_is_equal);
	if (!strcmp(type, "union_pw_aff"))
		STAGE5A_EQUAL(union_pw_aff, isl_union_pw_aff_plain_is_equal);
	if (!strcmp(type, "union_pw_multi_aff"))
		STAGE5A_EQUAL(union_pw_multi_aff, isl_union_pw_multi_aff_plain_is_equal);
	if (!strcmp(type, "multi_union_pw_aff"))
		STAGE5A_EQUAL(multi_union_pw_aff, isl_multi_union_pw_aff_plain_is_equal);
	if (!strcmp(type, "schedule"))
		STAGE5A_EQUAL(schedule, isl_schedule_plain_is_equal);
	if (!strcmp(type, "union_pw_qpolynomial"))
		STAGE5A_EQUAL(union_pw_qpolynomial, stage5a_equal_polynomial);
	if (!strcmp(type, "union_pw_qpolynomial_fold")) {
		isl_union_pw_qpolynomial_fold *a = stage4a_read_union_fold(ctx, original);
		isl_union_pw_qpolynomial_fold *b = stage4a_read_union_fold(ctx, printed);
		isl_bool equal = isl_union_pw_qpolynomial_fold_plain_is_equal(a, b);
		isl_union_pw_qpolynomial_fold_free(a);
		isl_union_pw_qpolynomial_fold_free(b);
		return equal == isl_bool_true;
	}
	return 0;
}

#undef STAGE5A_EQUAL

/* isl 0.27 exposes the union flow fields through YAML, but has no flow reader. */
static int stage5a_flow_fields(isl_ctx *ctx, const char *text, isl_union_flow *flow)
{
	const char *keys[] = { "must_dependence", "may_dependence", "must_no_source", "may_no_source" };
	isl_union_map *maps[] = {
		isl_union_flow_get_full_must_dependence(flow),
		isl_union_flow_get_full_may_dependence(flow),
		isl_union_flow_get_must_no_source(flow),
		isl_union_flow_get_may_no_source(flow),
	};
	isl_stream *stream = isl_stream_new_str(ctx, text);
	unsigned seen = 0;
	isl_bool more;
	int valid = 1;
	unsigned i;

	if (isl_stream_yaml_read_start_mapping(stream) < 0)
		exit(3);
	while ((more = isl_stream_yaml_next(stream)) == isl_bool_true) {
		char *key = stage4b_token(stream);
		if (isl_stream_yaml_next(stream) < 0)
			exit(3);
		char *value = stage4b_token(stream);
		isl_union_map *map = isl_union_map_read_from_str(ctx, value);
		for (i = 0; i < 4 && strcmp(key, keys[i]); ++i)
			;
		if (i == 4 || isl_union_map_is_equal(map, maps[i]) != isl_bool_true)
			valid = 0;
		else
			seen |= 1u << i;
		isl_union_map_free(map);
		free(key);
		free(value);
	}
	for (i = 0; i < 4; ++i)
		isl_union_map_free(maps[i]);
	valid = valid && more >= 0 && seen == 15 && isl_stream_yaml_read_end_mapping(stream) >= 0;
	isl_stream_free(stream);
	return valid;
}

static int stage5a_flow_roundtrip(isl_ctx *ctx, const char *original, const char *access, const char *flow)
{
	isl_union_flow *a = isl_union_access_info_compute_flow(stage5a_read_access(ctx, original));
	isl_union_flow *b = isl_union_access_info_compute_flow(stage5a_read_access(ctx, access));
	int equal = a && b && stage5a_flow_fields(ctx, flow, a) && stage5a_flow_fields(ctx, flow, b);
	isl_union_flow_free(a);
	isl_union_flow_free(b);
	return equal;
}

static int stage5a_constraints_roundtrip(isl_ctx *ctx, const char *original, const char *printed)
{
	isl_schedule_constraints *a = isl_schedule_constraints_read_from_str(ctx, original);
	isl_schedule_constraints *b = isl_schedule_constraints_read_from_str(ctx, printed);
	isl_union_set *a_domain = isl_schedule_constraints_get_domain(a);
	isl_union_set *b_domain = isl_schedule_constraints_get_domain(b);
	isl_set *a_context = isl_schedule_constraints_get_context(a);
	isl_set *b_context = isl_schedule_constraints_get_context(b);
	int equal = isl_union_set_is_equal(a_domain, b_domain) == isl_bool_true &&
		isl_set_is_equal(a_context, b_context) == isl_bool_true;
	isl_union_set_free(a_domain);
	isl_union_set_free(b_domain);
	isl_set_free(a_context);
	isl_set_free(b_context);
#define CHECK_CONSTRAINT(NAME) do { \
	isl_union_map *left = isl_schedule_constraints_get_##NAME(a); \
	isl_union_map *right = isl_schedule_constraints_get_##NAME(b); \
	equal = equal && isl_union_map_is_equal(left, right) == isl_bool_true; \
	isl_union_map_free(left); \
	isl_union_map_free(right); \
} while (0)
	CHECK_CONSTRAINT(validity);
	CHECK_CONSTRAINT(proximity);
	CHECK_CONSTRAINT(coincidence);
	CHECK_CONSTRAINT(conditional_validity);
	CHECK_CONSTRAINT(conditional_validity_condition);
#undef CHECK_CONSTRAINT
	isl_schedule_constraints_free(a);
	isl_schedule_constraints_free(b);
	return equal;
}

static isl_printer *stage5a_print_user(isl_printer *p, isl_ast_print_options *options,
	isl_ast_node *node, void *user)
{
	isl_ast_expr *expr = isl_ast_node_user_get_expr(node);
	(void) user;
	p = isl_printer_start_line(p);
	p = isl_printer_print_str(p, "emit(");
	p = isl_printer_print_ast_expr(p, expr);
	p = isl_printer_print_str(p, ");");
	p = isl_printer_end_line(p);
	isl_ast_expr_free(expr);
	isl_ast_print_options_free(options);
	return p;
}

static isl_printer *stage5a_print_for(isl_printer *p, isl_ast_print_options *options,
	isl_ast_node *node, void *user)
{
	(void) user;
	p = isl_printer_start_line(p);
	p = isl_printer_print_str(p, "// loop");
	p = isl_printer_end_line(p);
	return isl_ast_node_for_print(node, p, options);
}

static void stage5a_ast_options(isl_ctx *ctx, const char *text)
{
	isl_stream *stream = isl_stream_new_str(ctx, text);
	isl_ast_node *node = isl_stream_read_ast_node(stream);
	isl_ast_print_options *options = isl_ast_print_options_alloc(ctx);
	isl_printer *p = stage5a_configure(ctx, ISL_FORMAT_C, ISL_YAML_STYLE_FLOW, 1);
	isl_stream_free(stream);
	require_ptr(node, "configured AST");
	isl_options_set_ast_iterator_type(ctx, "long");
	isl_options_set_ast_print_outermost_block(ctx, 0);
	isl_options_set_ast_always_print_block(ctx, 1);
	isl_options_set_ast_print_macro_once(ctx, 1);
	p = isl_ast_op_type_set_print_name(p, isl_ast_expr_op_min, "imin");
	p = isl_ast_op_type_set_print_name(p, isl_ast_expr_op_fdiv_q, "divide_floor");
	p = isl_ast_node_print_macros(node, p);
	p = isl_ast_node_print_macros(node, p);
	options = isl_ast_print_options_set_print_user(options, &stage5a_print_user, NULL);
	options = isl_ast_print_options_set_print_for(options, &stage5a_print_for, NULL);
	stage5a_text(isl_ast_node_print(node, p, options));
	isl_ast_node_free(node);
}

static void stage5a_primitives(isl_ctx *ctx)
{
	isl_printer *p = stage5a_configure(ctx, ISL_FORMAT_ISL, ISL_YAML_STYLE_BLOCK, 1);
	double values[] = { -0.0, 123456.7, 0.00009999995, 0.0000123456, 1.0e75, -1.2345, 999999.9 };
	unsigned i;
	p = isl_printer_start_line(p);
	p = isl_printer_yaml_start_mapping(p);
	p = isl_printer_print_str(p, "empty");
	p = isl_printer_yaml_next(p);
	p = isl_printer_yaml_start_sequence(p);
	p = isl_printer_yaml_end_sequence(p);
	p = isl_printer_yaml_next(p);
	p = isl_printer_print_str(p, "numbers");
	p = isl_printer_yaml_next(p);
	p = isl_printer_yaml_start_sequence(p);
	for (i = 0; i < ARRAY_SIZE(values); ++i) {
		p = isl_printer_print_double(p, values[i]);
		p = isl_printer_yaml_next(p);
	}
	p = isl_printer_print_int(p, -42);
	p = isl_printer_yaml_end_sequence(p);
	p = isl_printer_yaml_end_mapping(p);
	stage5a_text(p);
}

static int run_stage5a(int argc, char **argv)
{
	isl_ctx *ctx;
	int i, status = 0;
	if (argc < 3)
		return 2;
	if (!strcmp(argv[2], "codegen")) {
		for (i = 3; i < argc; ++i)
			stage4d_benchmark(argv[i], 1);
		return 0;
	}
	ctx = isl_ctx_alloc();
	isl_options_set_on_error(ctx, ISL_ON_ERROR_CONTINUE);
	if (!strcmp(argv[2], "matrix") && argc >= 5)
		status = stage5a_matrix(ctx, argv[3], argv[4], argc > 5 ? argv[5] : NULL);
	else if (!strcmp(argv[2], "ast-options") && argc == 4)
		stage5a_ast_options(ctx, argv[3]);
	else if (!strcmp(argv[2], "primitives") && argc == 3)
		stage5a_primitives(ctx);
	else if (!strcmp(argv[2], "roundtrip") && argc == 6)
		printf("%d\n", stage5a_roundtrip(ctx, argv[3], argv[4], argv[5]));
	else if (!strcmp(argv[2], "flow-roundtrip") && argc == 6)
		printf("%d\n", stage5a_flow_roundtrip(ctx, argv[3], argv[4], argv[5]));
	else if (!strcmp(argv[2], "constraints-roundtrip") && argc == 5)
		printf("%d\n", stage5a_constraints_roundtrip(ctx, argv[3], argv[4]));
	else if (!strcmp(argv[2], "set-input") && argc == 4)
		stage4b_set(isl_set_read_from_str(ctx, argv[3]));
	else if (!strcmp(argv[2], "pw-aff-input") && argc == 4)
		stage4d_pw_aff(isl_pw_aff_read_from_str(ctx, argv[3]));
	else if (!strcmp(argv[2], "tree-input") && argc == 4) {
		isl_schedule *schedule = isl_schedule_read_from_str(ctx, argv[3]);
		stage4c_tree(schedule);
		isl_schedule_free(schedule);
	} else if (!strcmp(argv[2], "constraints-input") && argc == 4) {
		isl_schedule_constraints *constraints = isl_schedule_constraints_read_from_str(ctx, argv[3]);
		stage4c_constraints(constraints);
		isl_schedule_constraints_free(constraints);
	} else if (!strcmp(argv[2], "upstream")) {
		status = test_output(ctx) || test_ast(ctx);
		for (i = 0; i < (int) ARRAY_SIZE(output_tests); ++i)
			puts(output_tests[i]);
	} else
		status = 2;
	isl_ctx_free(ctx);
	return status;
}

static int run_stage5b(int argc, char **argv)
{
	int i;
	if (argc >= 4 && !strcmp(argv[2], "codegen")) {
		for (i = 3; i < argc; ++i)
			stage4d_benchmark(argv[i], 2);
		return 0;
	}
	if (argc == 5 && !strcmp(argv[2], "polynomial")) {
		isl_ctx *ctx = isl_ctx_alloc();
		int equal = stage5a_roundtrip(ctx, "union_pw_qpolynomial", argv[3], argv[4]);
		isl_ctx_free(ctx);
		printf("%d\n", equal);
		return equal < 0;
	}
	return 2;
}

int main(int argc, char **argv) {
	if (argc < 2) {
		fprintf(stderr, "missing oracle mode\n");
		return 2;
	}
	if (!strcmp(argv[1], "STAGE3C"))
		return run_stage3c(argc, argv);
	if (!strcmp(argv[1], "STAGE5B"))
		return run_stage5b(argc, argv);
	if (!strcmp(argv[1], "STAGE5A"))
		return run_stage5a(argc, argv);
	if (!strcmp(argv[1], "STAGE4D"))
		return run_stage4d(argc, argv);
	if (!strcmp(argv[1], "STAGE4C"))
		return run_stage4c(argc, argv);
	if (!strcmp(argv[1], "STAGE4B"))
		return run_stage4b(argc, argv);
	if (!strcmp(argv[1], "STAGE4A"))
		return run_stage4a(argc, argv);
	if (!strcmp(argv[1], "STAGE3D"))
		return run_stage3d(argc, argv);
	if (!strcmp(argv[1], "STAGE3B"))
		return run_stage3b(argc, argv);
	if (!strcmp(argv[1], "STAGE3A-CONTAINER"))
		return run_stage3a_container(argc, argv);
	if (!strcmp(argv[1], "STAGE3A"))
		return run_stage3a(argc, argv);
	if (!strcmp(argv[1], "STAGE2D-AFF-EQUAL"))
		return run_stage2d_aff_equal(argc, argv);
	if (!strcmp(argv[1], "STAGE2E"))
		return run_stage2e(argc, argv);
	if (!strcmp(argv[1], "STAGE2D"))
		return run_stage2d(argc, argv);
	if (!strcmp(argv[1], "INTEGER-EXPRESSIONS"))
		return run_stage2c_expression_opt(argc, argv);
	if (!strcmp(argv[1], "INTEGER-ALGEBRA"))
		return run_stage2c_algebra(argc, argv);
	if (!strcmp(argv[1], "INTEGER"))
		return run_stage2c_integer(argc, argv);
	if (!strcmp(argv[1], "ALGEBRA"))
		return run_stage2_algebra(argc, argv);
	if (!strcmp(argv[1], "UNIONALGEBRA"))
		return run_stage2_union_algebra(argc, argv);
	if (!strcmp(argv[1], "LP"))
		return run_stage2_lp(argc, argv);
	if (!strcmp(argv[1], "RELATIONTRANSFORMS"))
		return run_stage2_transforms(argc, argv);
	if (!strcmp(argv[1], "COMPRESSION"))
		return run_compression(argc, argv);
	if (!strcmp(argv[1], "BASICSTRUCTURE"))
		return run_stage2_basic(argc, argv);
	if (!strcmp(argv[1], "RESIDUECLASS"))
		return run_residue_class(argc, argv);
	if (!strcmp(argv[1], "LOCALSTRUCTURE"))
		return run_stage2_local(argc);
	if (!strcmp(argv[1], "SCC"))
		return run_scc(argc, argv);
	if (!strcmp(argv[1], "SPACEHELPERS"))
		return run_space_helpers();
	if (!strcmp(argv[1], "OPTIONS"))
		return run_option_defaults(argc, argv);
	if (!strcmp(argv[1], "ASTINTEGER"))
		return run_ast_integer(argc, argv);
	if (!strcmp(argv[1], "ASTOPTIONS"))
		return run_ast_options(argc, argv);
	if (!strcmp(argv[1], "FLOW"))
		return run_flow(argc);
	if (!strcmp(argv[1], "MIDGEN"))
		return run_multi_id_generated(argc, argv);
	if (!strcmp(argv[1], "MVALGEN"))
		return run_multi_val_generated(argc, argv);
	if (!strcmp(argv[1], "MIDQUERY"))
		return run_multi_id_query(argc, argv);
	if (!strcmp(argv[1], "MVALQUERY"))
		return run_multi_val_query(argc, argv);
	if (!strcmp(argv[1], "MIDOP"))
		return run_multi_id_operation(argc, argv);
	if (!strcmp(argv[1], "MVALOP"))
		return run_multi_val_operation(argc, argv);
	if (!strcmp(argv[1], "SPACETUPLE"))
		return run_space_tuple_builder(argc, argv);
	if (!strcmp(argv[1], "PARAMSPACE"))
		return run_params_space();
	if (!strcmp(argv[1], "PARAMDOMAINS"))
		return run_parameter_domains();
	if (!strcmp(argv[1], "PARAMPOLY"))
		return run_parameter_polynomial();
	if (!strcmp(argv[1], "QPFOLD"))
		return run_qpolynomial_folds();
	if (!strcmp(argv[1], "PARAMVERTEX"))
		return run_parameter_vertex_domains();
	if (!strcmp(argv[1], "DERIVED"))
		return run_derived_geometry();
	if (!strcmp(argv[1], "SPACEXFORM"))
		return run_space_transform(argc, argv);
	if (!strcmp(argv[1], "SPACEFLAT"))
		return run_space_flatten(argc, argv);
	if (!strcmp(argv[1], "SPACE"))
		return run_space_or_row(argc, argv, 0);
	if (!strcmp(argv[1], "ROW"))
		return run_space_or_row(argc, argv, 1);
	if (!strcmp(argv[1], "ALIGN"))
		return run_align(argc, argv);
	if (!strcmp(argv[1], "ALIGNDUP"))
		return run_align_duplicate(argc, argv);
	if (!strcmp(argv[1], "SPACEADDPARAM"))
		return run_space_add_param(argc, argv);
	if (!strcmp(argv[1], "POINT"))
		return run_point(argc, argv);
	if (!strcmp(argv[1], "ID"))
		return run_id(argc, argv);
	if (!strcmp(argv[1], "IDCMP"))
		return run_id_cmp(argc);
	if (!strcmp(argv[1], "SCHEDULE"))
		return run_schedule(argc, argv);
	if (!strcmp(argv[1], "SCHEDULE_INVARIANTS"))
		return run_schedule_invariants(argc);
	if (!strcmp(argv[1], "ITERATE"))
		return run_iterate(argc, argv);
	if (!strcmp(argv[1], "UNIONS"))
		return run_unions(argc, argv);
	if (!strcmp(argv[1], "PWSPACE"))
		return run_piecewise_spaces();
	if (!strcmp(argv[1], "PWSEM"))
		return run_piecewise_semantics();
	if (!strcmp(argv[1], "UNIONSEM"))
		return run_union_semantics(argc, argv);
	if (!strcmp(argv[1], "EQUALITY"))
		return run_equality(argc, argv);
	if (!strcmp(argv[1], "VALCHUNKS"))
		return run_val_chunks(argc, argv);
	if (!strcmp(argv[1], "VAL"))
		return run_val(argc, argv);
	if (!strcmp(argv[1], "SPROD"))
		return run_space_product(argc, argv);
	if (!strcmp(argv[1], "VECPROD"))
		return run_vec_mat_product(argc, argv);
	if (!strcmp(argv[1], "VECMOVE"))
		return run_vec_move(argc, argv);
	if (!strcmp(argv[1], "MATMOVE"))
		return run_mat_move(argc, argv);
	if (!strcmp(argv[1], "SEQCORE"))
		return run_seq_core(argc);
	if (!strcmp(argv[1], "MATSUBTRANSFORM"))
		return run_mat_sub_transform(argc);
	if (!strcmp(argv[1], "MATPROD"))
		return run_mat_product(argc, argv);
	if (!strcmp(argv[1], "MATINV"))
		return run_mat_inverse_product(argc, argv);
	if (!strcmp(argv[1], "MATVECINV"))
		return run_mat_vec_inverse_product(argc, argv);
	if (!strcmp(argv[1], "MATRINV"))
		return run_mat_right_inverse(argc, argv);
	if (!strcmp(argv[1], "MATDECOMP"))
		return run_mat_decomposition(argc, argv);
	if (!strcmp(argv[1], "MATCOMPLETE"))
		return run_mat_unimodular_complete(argc, argv);
	if (!strcmp(argv[1], "VECCEIL"))
		return run_vec_ceil(argc, argv);
	if (!strcmp(argv[1], "MATBASIS"))
		return run_mat_basis(argc, argv);
	if (!strcmp(argv[1], "MATCONCAT"))
		return run_mat_concat(argc, argv);
	if (!strcmp(argv[1], "MATTRANS"))
		return run_mat_transform(argc, argv);
	if (!strcmp(argv[1], "MATNORM"))
		return run_mat_normalize(argc, argv);
	if (!strcmp(argv[1], "VECEXACT"))
		return run_vec_exact_ops(argc, argv);
	if (!strcmp(argv[1], "MATEXACT"))
		return run_mat_exact_ops(argc, argv);
	if (!strcmp(argv[1], "LIFT"))
		return run_lift(argc, argv);
	if (!strcmp(argv[1], "HERMITE"))
		return run_hermite(argc, argv);
	if (!strcmp(argv[1], "KERNEL"))
		return run_kernel(argc, argv);
	if (!strcmp(argv[1], "LSEXTRACT"))
		return run_local_space_extract(argc, argv);
	if (!strcmp(argv[1], "AFFNAN"))
		return run_aff_nan_on_domain(argc);
	if (!strcmp(argv[1], "LSEQUAL"))
		return run_local_space_equal(argc);
	if (!strcmp(argv[1], "LSINTERSECT") || !strcmp(argv[1], "LSMERGE"))
		return run_local_space_intersect(argc, argv);
	if (!strcmp(argv[1], "LSFLAT"))
		return run_local_space_flatten_range(argc, argv);
	if (!strcmp(argv[1], "LSALIGN"))
		return run_local_space_align(argc, argv);
	if (!strcmp(argv[1], "LSMOVE"))
		return run_local_space_move(argc, argv);
	if (!strcmp(argv[1], "BSETDIV"))
		return run_basic_set_div(argc, argv);
	if (!strcmp(argv[1], "DIVINSERT"))
		return run_div_insert(argc, argv);
	if (!strcmp(argv[1], "RELDATA"))
		return run_relation_data(argc);
	if (!strcmp(argv[1], "RELEMPTY"))
		return run_empty_relation(argc, argv);
	if (!strcmp(argv[1], "RELFLAGS"))
		return run_relation_flags(argc);
	if (!strcmp(argv[1], "LIFTDUMP"))
		return run_lift_dump(argc, argv);
	if (!strcmp(argv[1], "MULTIFROM"))
		return run_multi_from_range(argc, argv);
	fprintf(stderr, "unknown oracle mode: %s\n", argv[1]);
	return 2;
}
