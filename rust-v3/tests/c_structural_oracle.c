#include <isl/constraint.h>
#include <isl/ctx.h>
#include <isl/aff.h>
#include <isl/id.h>
#include <isl/local_space.h>
#include <isl/map.h>
#include <isl_map_private.h>
#include <isl_local_space_private.h>
#include <isl_aff_private.h>
#include <isl_vec_private.h>
#include <isl/point.h>
#include <isl/schedule.h>
#include <isl/schedule_node.h>
#include <isl/polynomial.h>
#include <isl/set.h>
#include <isl/union_set.h>
#include <isl/union_map.h>
#include <isl/space.h>
#include <isl/val.h>
#include <isl_seq.h>
#include <isl_mat_private.h>
#include <isl/mat.h>
#include <isl/vec.h>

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
	if (isl_val_is_int(v)) {
		printf("%ld", (long)isl_val_get_num_si(v));
		return;
	}
	printf("%ld/%ld", (long)isl_val_get_num_si(v),
		(long)isl_val_get_den_si(v));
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
	if (!strcmp(argv[1], "VAL"))
		return run_val(argc, argv);
	if (!strcmp(argv[1], "SPROD"))
		return run_space_product(argc, argv);
	if (!strcmp(argv[1], "MATPROD"))
		return run_mat_product(argc, argv);
	if (!strcmp(argv[1], "LIFT"))
		return run_lift(argc, argv);
	if (!strcmp(argv[1], "HERMITE"))
		return run_hermite(argc, argv);
	if (!strcmp(argv[1], "KERNEL"))
		return run_kernel(argc, argv);
	if (!strcmp(argv[1], "DIVINSERT"))
		return run_div_insert(argc, argv);
	if (!strcmp(argv[1], "LIFTDUMP"))
		return run_lift_dump(argc, argv);
	fprintf(stderr, "unknown oracle mode: %s\n", argv[1]);
	return 2;
}
