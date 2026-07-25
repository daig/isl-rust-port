#include <isl/constraint.h>
#include <isl/ctx.h>
#include <isl/aff.h>
#include <isl/id.h>
#include <isl/local_space.h>
#include <isl/map.h>
#include <isl/point.h>
#include <isl/schedule.h>
#include <isl/schedule_node.h>
#include <isl/polynomial.h>
#include <isl/set.h>
#include <isl/union_set.h>
#include <isl/union_map.h>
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
	if (!strcmp(argv[1], "ID"))
		return run_id(argc, argv);
	if (!strcmp(argv[1], "SCHEDULE"))
		return run_schedule(argc, argv);
	if (!strcmp(argv[1], "ITERATE"))
		return run_iterate(argc, argv);
	if (!strcmp(argv[1], "UNIONS"))
		return run_unions(argc, argv);
	if (!strcmp(argv[1], "EQUALITY"))
		return run_equality(argc, argv);
	fprintf(stderr, "unknown oracle mode: %s\n", argv[1]);
	return 2;
}
