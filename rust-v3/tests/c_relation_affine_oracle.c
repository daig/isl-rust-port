#include <isl/aff.h>
#include <isl/constraint.h>
#include <isl/ctx.h>
#include <isl/id.h>
#include <isl/local_space.h>
#include <isl/mat.h>
#include <isl/space.h>
#include <isl/val.h>
#include <isl/vec.h>
#include <isl_aff_private.h>
#include <isl_constraint_private.h>
#include <isl_local_space_private.h>

#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define WIRE_MAGIC "ISL_RELATION_AFFINE_ORACLE"
#define WIRE_VERSION "1"
#define MAX_WIRE_COUNT ((size_t)1000000)
#define NO_ID_REF SIZE_MAX

struct token {
	const unsigned char *data;
	size_t len;
};

struct reader {
	const unsigned char *data;
	size_t len;
	size_t pos;
};

struct id_input {
	isl_id **values;
	size_t count;
};

struct refs {
	size_t *values;
	size_t count;
};

struct output_ids {
	isl_id **values;
	size_t count;
	size_t capacity;
};

_Noreturn static void parse_fail(const char *message)
{
	fprintf(stderr, "wire protocol error: %s\n", message);
	exit(2);
}

_Noreturn static void oracle_fail(const char *message)
{
	fprintf(stderr, "C oracle error: %s\n", message);
	exit(3);
}

static void *checked_malloc(size_t bytes)
{
	void *result;

	if (bytes == 0)
		return NULL;
	result = malloc(bytes);
	if (!result)
		oracle_fail("allocation failed");
	return result;
}

static size_t checked_add(size_t left, size_t right, const char *message)
{
	if (left > SIZE_MAX - right)
		parse_fail(message);
	return left + right;
}

static size_t checked_mul(size_t left, size_t right, const char *message)
{
	if (left != 0 && right > SIZE_MAX / left)
		parse_fail(message);
	return left * right;
}

static unsigned checked_unsigned(size_t value, const char *message)
{
	if (value > UINT_MAX)
		parse_fail(message);
	return (unsigned)value;
}

static int checked_int(size_t value, const char *message)
{
	if (value > INT_MAX)
		parse_fail(message);
	return (int)value;
}

static unsigned char *read_stdin(size_t *length)
{
	unsigned char *data = NULL;
	size_t capacity = 0;
	size_t used = 0;

	for (;;) {
		size_t available;
		size_t got;

		if (used == capacity) {
			size_t next = capacity ? checked_mul(capacity, 2,
				"input size overflow") : 4096;
			unsigned char *grown = realloc(data, next);
			if (!grown) {
				free(data);
				oracle_fail("input allocation failed");
			}
			data = grown;
			capacity = next;
		}
		available = capacity - used;
		got = fread(data + used, 1, available, stdin);
		used += got;
		if (got != available) {
			if (ferror(stdin)) {
				free(data);
				oracle_fail("failed to read stdin");
			}
			break;
		}
	}
	*length = used;
	return data;
}

static int token_is(struct token token, const char *expected)
{
	size_t length = strlen(expected);
	return token.len == length && !memcmp(token.data, expected, length);
}

static struct token next_token(struct reader *reader)
{
	size_t start;
	size_t payload_length = 0;
	struct token token;

	if (reader->pos >= reader->len)
		parse_fail("truncated token length");
	start = reader->pos;
	if (reader->data[reader->pos] < '0' ||
	    reader->data[reader->pos] > '9')
		parse_fail("token length is not decimal");
	while (reader->pos < reader->len &&
	       reader->data[reader->pos] >= '0' &&
	       reader->data[reader->pos] <= '9') {
		unsigned digit = (unsigned)(reader->data[reader->pos] - '0');
		if (payload_length > (SIZE_MAX - digit) / 10)
			parse_fail("token length overflow");
		payload_length = payload_length * 10 + digit;
		reader->pos++;
	}
	if (reader->pos - start > 1 && reader->data[start] == '0')
		parse_fail("token length has a leading zero");
	if (reader->pos >= reader->len || reader->data[reader->pos] != ':')
		parse_fail("token length is missing a colon");
	reader->pos++;
	if (payload_length > reader->len - reader->pos)
		parse_fail("truncated token payload");
	token.data = reader->data + reader->pos;
	token.len = payload_length;
	reader->pos += payload_length;
	if (reader->pos >= reader->len || reader->data[reader->pos] != '\n')
		parse_fail("token is missing its newline");
	reader->pos++;
	return token;
}

static void expect_token(struct reader *reader, const char *expected)
{
	if (!token_is(next_token(reader), expected))
		parse_fail("unexpected record tag or discriminator");
}

static size_t parse_size_token(struct token token)
{
	size_t value = 0;
	size_t i;

	if (token.len == 0)
		parse_fail("empty count");
	if (token.len > 1 && token.data[0] == '0')
		parse_fail("count has a leading zero");
	for (i = 0; i < token.len; ++i) {
		unsigned digit;
		if (token.data[i] < '0' || token.data[i] > '9')
			parse_fail("count is not canonical decimal");
		digit = (unsigned)(token.data[i] - '0');
		if (value > (SIZE_MAX - digit) / 10)
			parse_fail("count overflow");
		value = value * 10 + digit;
	}
	if (value > MAX_WIRE_COUNT)
		parse_fail("count exceeds protocol limit");
	return value;
}

static size_t read_size(struct reader *reader)
{
	return parse_size_token(next_token(reader));
}

static void reader_finish(struct reader *reader)
{
	if (reader->pos != reader->len)
		parse_fail("trailing data after END record");
}

static void write_token_bytes(const unsigned char *data, size_t length)
{
	if (printf("%zu:", length) < 0)
		oracle_fail("failed to write token length");
	if (length && fwrite(data, 1, length, stdout) != length)
		oracle_fail("failed to write token payload");
	if (putchar('\n') == EOF)
		oracle_fail("failed to write token newline");
}

static void write_token(const char *text)
{
	write_token_bytes((const unsigned char *)text, strlen(text));
}

static void write_size(size_t value)
{
	char buffer[3 * sizeof(size_t) + 1];
	int length = snprintf(buffer, sizeof(buffer), "%zu", value);
	if (length < 0 || (size_t)length >= sizeof(buffer))
		oracle_fail("failed to format count");
	write_token_bytes((const unsigned char *)buffer, (size_t)length);
}

static char *copy_name(struct token token)
{
	char *name;

	if (memchr(token.data, '\0', token.len))
		parse_fail("ID name contains NUL");
	name = checked_malloc(checked_add(token.len, 1, "name length overflow"));
	if (token.len)
		memcpy(name, token.data, token.len);
	name[token.len] = '\0';
	return name;
}

static struct id_input read_ids(struct reader *reader, isl_ctx *ctx)
{
	struct id_input ids;
	size_t i;

	expect_token(reader, "IDS");
	ids.count = read_size(reader);
	ids.values = checked_malloc(checked_mul(ids.count, sizeof(*ids.values),
		"ID table size overflow"));
	for (i = 0; i < ids.count; ++i) {
		struct token presence;
		char *name = NULL;

		expect_token(reader, "ID");
		expect_token(reader, "NAME");
		presence = next_token(reader);
		if (token_is(presence, "SOME"))
			name = copy_name(next_token(reader));
		else if (!token_is(presence, "NONE"))
			parse_fail("invalid ID name presence marker");
		ids.values[i] = isl_id_alloc(ctx, name, NULL);
		free(name);
		if (!ids.values[i])
			oracle_fail("isl_id_alloc failed");
	}
	return ids;
}

static void free_ids(struct id_input *ids)
{
	size_t i;

	for (i = 0; i < ids->count; ++i)
		isl_id_free(ids->values[i]);
	free(ids->values);
	ids->values = NULL;
	ids->count = 0;
}

static size_t read_ref(struct reader *reader, size_t id_count)
{
	struct token presence;
	size_t index;

	expect_token(reader, "REF");
	presence = next_token(reader);
	if (token_is(presence, "NONE"))
		return NO_ID_REF;
	if (!token_is(presence, "SOME"))
		parse_fail("invalid ID reference presence marker");
	index = read_size(reader);
	if (index >= id_count)
		parse_fail("ID reference is out of bounds");
	return index;
}

static struct refs read_refs(struct reader *reader, const char *tag,
	size_t id_count)
{
	struct refs refs;
	size_t i;

	expect_token(reader, tag);
	refs.count = read_size(reader);
	refs.values = checked_malloc(checked_mul(refs.count,
		sizeof(*refs.values), "reference list size overflow"));
	for (i = 0; i < refs.count; ++i)
		refs.values[i] = read_ref(reader, id_count);
	return refs;
}

static void free_refs(struct refs *refs)
{
	free(refs->values);
	refs->values = NULL;
	refs->count = 0;
}

static isl_space *set_dim_ids(isl_space *space, enum isl_dim_type type,
	const struct refs *refs, const struct id_input *ids)
{
	size_t i;

	for (i = 0; i < refs->count; ++i) {
		if (refs->values[i] == NO_ID_REF)
			continue;
		space = isl_space_set_dim_id(space, type, checked_unsigned(i,
			"dimension index exceeds C API"),
			isl_id_copy(ids->values[refs->values[i]]));
		if (!space)
			oracle_fail("isl_space_set_dim_id failed");
	}
	return space;
}

static isl_space *set_tuple_id(isl_space *space, enum isl_dim_type type,
	size_t reference, const struct id_input *ids)
{
	if (reference == NO_ID_REF)
		return space;
	space = isl_space_set_tuple_id(space, type,
		isl_id_copy(ids->values[reference]));
	if (!space)
		oracle_fail("isl_space_set_tuple_id failed");
	return space;
}

static isl_space *read_space(struct reader *reader, isl_ctx *ctx,
	const struct id_input *ids)
{
	struct token shape;
	struct refs params;
	struct refs domain;
	struct refs range;
	size_t domain_tuple;
	size_t range_tuple;
	isl_space *space;

	expect_token(reader, "SPACE");
	shape = next_token(reader);
	params = read_refs(reader, "PARAMS", ids->count);
	expect_token(reader, "TUPLES");
	domain_tuple = read_ref(reader, ids->count);
	range_tuple = read_ref(reader, ids->count);
	domain = read_refs(reader, "DOMAIN", ids->count);
	range = read_refs(reader, "RANGE", ids->count);

	if (token_is(shape, "PARAMS")) {
		if (domain_tuple != NO_ID_REF || range_tuple != NO_ID_REF ||
		    domain.count != 0 || range.count != 0)
			parse_fail("parameter space contains tuple metadata");
		space = isl_space_params_alloc(ctx, checked_unsigned(params.count,
			"parameter count exceeds C API"));
	} else if (token_is(shape, "SET")) {
		if (range_tuple != NO_ID_REF || range.count != 0)
			parse_fail("set space contains range metadata");
		space = isl_space_set_alloc(ctx, checked_unsigned(params.count,
			"parameter count exceeds C API"),
			checked_unsigned(domain.count,
			"set dimension count exceeds C API"));
	} else if (token_is(shape, "MAP")) {
		space = isl_space_alloc(ctx, checked_unsigned(params.count,
			"parameter count exceeds C API"),
			checked_unsigned(domain.count,
			"input dimension count exceeds C API"),
			checked_unsigned(range.count,
			"output dimension count exceeds C API"));
	} else {
		parse_fail("invalid space shape");
	}
	if (!space)
		oracle_fail("space allocation failed");
	space = set_dim_ids(space, isl_dim_param, &params, ids);
	if (token_is(shape, "SET")) {
		space = set_tuple_id(space, isl_dim_set, domain_tuple, ids);
		space = set_dim_ids(space, isl_dim_set, &domain, ids);
	} else if (token_is(shape, "MAP")) {
		space = set_tuple_id(space, isl_dim_in, domain_tuple, ids);
		space = set_tuple_id(space, isl_dim_out, range_tuple, ids);
		space = set_dim_ids(space, isl_dim_in, &domain, ids);
		space = set_dim_ids(space, isl_dim_out, &range, ids);
	}
	free_refs(&params);
	free_refs(&domain);
	free_refs(&range);
	return space;
}

static unsigned hex_value(unsigned char byte)
{
	if (byte >= '0' && byte <= '9')
		return (unsigned)(byte - '0');
	if (byte >= 'a' && byte <= 'f')
		return 10U + (unsigned)(byte - 'a');
	parse_fail("integer chunk payload is not lowercase hexadecimal");
}

static isl_val *read_integer(struct reader *reader, isl_ctx *ctx)
{
	struct token sign;
	struct token chunks;
	unsigned char *bytes;
	size_t count;
	size_t i;
	isl_val *value;

	expect_token(reader, "INT");
	expect_token(reader, "SIGN");
	sign = next_token(reader);
	expect_token(reader, "CHUNKS");
	chunks = next_token(reader);
	if (chunks.len < 2 || chunks.len % 2 != 0)
		parse_fail("integer chunk payload has invalid length");
	count = chunks.len / 2;
	bytes = checked_malloc(count);
	for (i = 0; i < count; ++i)
		bytes[i] = (unsigned char)((hex_value(chunks.data[2 * i]) << 4) |
			hex_value(chunks.data[2 * i + 1]));
	if (token_is(sign, "ZERO")) {
		if (count != 1 || bytes[0] != 0)
			parse_fail("zero integer has noncanonical chunks");
	} else if (token_is(sign, "POSITIVE") || token_is(sign, "NEGATIVE")) {
		if (bytes[count - 1] == 0)
			parse_fail("nonzero integer has a zero high chunk");
	} else {
		parse_fail("invalid integer sign");
	}
	value = isl_val_int_from_chunks(ctx, count, 1, bytes);
	free(bytes);
	if (!value)
		oracle_fail("isl_val_int_from_chunks failed");
	if (token_is(sign, "NEGATIVE"))
		value = isl_val_neg(value);
	if (!value)
		oracle_fail("isl_val_neg failed");
	return value;
}

static void write_hex_chunks(const unsigned char *bytes, size_t count)
{
	static const char hex[] = "0123456789abcdef";
	size_t length = checked_mul(count, 2, "integer output size overflow");
	size_t i;

	if (printf("%zu:", length) < 0)
		oracle_fail("failed to write chunk length");
	for (i = 0; i < count; ++i) {
		if (putchar(hex[bytes[i] >> 4]) == EOF ||
		    putchar(hex[bytes[i] & 15]) == EOF)
			oracle_fail("failed to write integer chunks");
	}
	if (putchar('\n') == EOF)
		oracle_fail("failed to write chunk newline");
}

static void write_integer(isl_val *value)
{
	isl_size count_value;
	size_t count;
	unsigned char *bytes;
	int sign;

	if (!value || isl_val_is_int(value) != isl_bool_true)
		oracle_fail("attempted to serialize a non-integer");
	sign = isl_val_sgn(value);
	if (sign < -1 || sign > 1)
		oracle_fail("isl_val_sgn failed");
	count_value = isl_val_n_abs_num_chunks(value, 1);
	if (count_value <= 0)
		oracle_fail("isl_val_n_abs_num_chunks failed");
	count = (size_t)count_value;
	bytes = checked_malloc(count);
	if (isl_val_get_abs_num_chunks(value, 1, bytes) < 0) {
		free(bytes);
		oracle_fail("isl_val_get_abs_num_chunks failed");
	}
	write_token("INT");
	write_token("SIGN");
	write_token(sign < 0 ? "NEGATIVE" : sign > 0 ? "POSITIVE" : "ZERO");
	write_token("CHUNKS");
	write_hex_chunks(bytes, count);
	free(bytes);
}

static int val_is_zero(isl_val *value)
{
	isl_bool zero = isl_val_is_zero(value);
	if (zero < 0)
		oracle_fail("isl_val_is_zero failed");
	return zero == isl_bool_true;
}

static int val_is_positive(isl_val *value)
{
	isl_bool positive = isl_val_is_pos(value);
	if (positive < 0)
		oracle_fail("isl_val_is_pos failed");
	return positive == isl_bool_true;
}

static isl_local_space *read_local_space(struct reader *reader, isl_ctx *ctx,
	const struct id_input *ids)
{
	isl_space *space;
	isl_local_space *local;
	isl_size total_value;
	size_t total;
	size_t division_count;
	size_t division;

	expect_token(reader, "LOCAL");
	space = read_space(reader, ctx, ids);
	total_value = isl_space_dim(space, isl_dim_all);
	if (total_value < 0)
		oracle_fail("isl_space_dim failed");
	total = (size_t)total_value;
	local = isl_local_space_from_space(space);
	if (!local)
		oracle_fail("isl_local_space_from_space failed");
	expect_token(reader, "DIVS");
	division_count = read_size(reader);
	for (division = 0; division < division_count; ++division) {
		struct token state;
		isl_val *denominator;
		isl_val **coefficients;
		size_t coefficient_count;
		size_t expected;
		size_t prefix;
		size_t i;
		isl_vec *row;

		expect_token(reader, "DIV");
		expect_token(reader, "STATE");
		state = next_token(reader);
		if (!token_is(state, "KNOWN") && !token_is(state, "UNKNOWN"))
			parse_fail("invalid local division state");
		denominator = read_integer(reader, ctx);
		expect_token(reader, "COEFFS");
		coefficient_count = read_size(reader);
		expected = checked_add(checked_add(1, total,
			"division width overflow"), division_count - 1,
			"division width overflow");
		if (coefficient_count != expected)
			parse_fail("local division coefficient count mismatch");
		coefficients = checked_malloc(checked_mul(coefficient_count,
			sizeof(*coefficients), "division coefficient allocation overflow"));
		for (i = 0; i < coefficient_count; ++i)
			coefficients[i] = read_integer(reader, ctx);
		prefix = checked_add(checked_add(1, total,
			"division prefix overflow"), division,
			"division prefix overflow");
		if (token_is(state, "KNOWN")) {
			if (!val_is_positive(denominator))
				parse_fail("known division denominator is not positive");
			for (i = prefix; i < coefficient_count; ++i)
				if (!val_is_zero(coefficients[i]))
					parse_fail("division references a later local");
		} else {
			if (!val_is_zero(denominator))
				parse_fail("unknown division has a denominator");
			for (i = 0; i < coefficient_count; ++i)
				if (!val_is_zero(coefficients[i]))
					parse_fail("unknown division has coefficients");
		}
		row = isl_vec_zero(ctx, checked_unsigned(checked_add(1, prefix,
			"division row width overflow"), "division row exceeds C API"));
		if (!row)
			oracle_fail("isl_vec_zero failed");
		row = isl_vec_set_element_val(row, 0, denominator);
		if (!row)
			oracle_fail("setting division denominator failed");
		for (i = 0; i < prefix; ++i) {
			row = isl_vec_set_element_val(row, checked_int(i + 1,
				"division coefficient index exceeds C API"), coefficients[i]);
			coefficients[i] = NULL;
			if (!row)
				oracle_fail("setting division coefficient failed");
		}
		for (i = prefix; i < coefficient_count; ++i)
			isl_val_free(coefficients[i]);
		free(coefficients);
		local = isl_local_space_add_div(local, row);
		if (!local)
			oracle_fail("isl_local_space_add_div failed");
	}
	return local;
}

static isl_constraint *read_constraint(struct reader *reader, isl_ctx *ctx,
	const struct id_input *ids)
{
	struct token kind;
	isl_local_space *local;
	isl_constraint *constraint;
	isl_size total_value;
	size_t total;
	size_t count;
	size_t i;

	expect_token(reader, "CONSTRAINT");
	expect_token(reader, "KIND");
	kind = next_token(reader);
	local = read_local_space(reader, ctx, ids);
	total_value = isl_local_space_dim(local, isl_dim_all);
	if (total_value < 0)
		oracle_fail("isl_local_space_dim failed");
	total = (size_t)total_value;
	if (token_is(kind, "EQUALITY"))
		constraint = isl_constraint_alloc_equality(local);
	else if (token_is(kind, "INEQUALITY"))
		constraint = isl_constraint_alloc_inequality(local);
	else
		parse_fail("invalid constraint kind");
	if (!constraint)
		oracle_fail("constraint allocation failed");
	expect_token(reader, "COEFFS");
	count = read_size(reader);
	if (count != checked_add(1, total, "constraint width overflow"))
		parse_fail("constraint coefficient count mismatch");
	for (i = 0; i < count; ++i) {
		constraint->v = isl_vec_set_element_val(constraint->v,
			checked_int(i, "constraint coefficient index exceeds C API"),
			read_integer(reader, ctx));
		if (!constraint->v)
			oracle_fail("setting constraint coefficient failed");
	}
	return constraint;
}

static isl_aff *read_affine(struct reader *reader, isl_ctx *ctx,
	const struct id_input *ids)
{
	isl_local_space *local;
	struct token state;
	isl_size total_value;
	size_t total;
	isl_val *denominator;
	size_t count;
	size_t i;
	isl_vec *vector;
	isl_aff *affine;

	expect_token(reader, "AFF_INPUT");
	local = read_local_space(reader, ctx, ids);
	expect_token(reader, "STATE");
	state = next_token(reader);
	if (token_is(state, "NAN")) {
		affine = isl_aff_nan_on_domain(local);
		if (!affine)
			oracle_fail("isl_aff_nan_on_domain failed");
		return affine;
	}
	if (!token_is(state, "FINITE"))
		parse_fail("invalid affine state");
	denominator = read_integer(reader, ctx);
	if (!val_is_positive(denominator))
		parse_fail("affine denominator is not positive");
	total_value = isl_local_space_dim(local, isl_dim_all);
	if (total_value < 0)
		oracle_fail("isl_local_space_dim failed");
	total = (size_t)total_value;
	expect_token(reader, "COEFFS");
	count = read_size(reader);
	if (count != checked_add(1, total, "affine width overflow"))
		parse_fail("affine coefficient count mismatch");
	vector = isl_vec_alloc(ctx, checked_unsigned(checked_add(1, count,
		"affine vector width overflow"), "affine vector exceeds C API"));
	if (!vector)
		oracle_fail("isl_vec_alloc failed");
	vector = isl_vec_set_element_val(vector, 0, denominator);
	if (!vector)
		oracle_fail("setting affine denominator failed");
	for (i = 0; i < count; ++i) {
		vector = isl_vec_set_element_val(vector, checked_int(i + 1,
			"affine coefficient index exceeds C API"),
			read_integer(reader, ctx));
		if (!vector)
			oracle_fail("setting affine coefficient failed");
	}
	affine = isl_aff_alloc_vec(local, vector);
	if (!affine)
		oracle_fail("isl_aff_alloc_vec failed");
	return affine;
}

static void output_ids_init(struct output_ids *ids)
{
	ids->values = NULL;
	ids->count = 0;
	ids->capacity = 0;
}

static size_t output_ids_add(struct output_ids *ids, isl_id *id)
{
	size_t i;

	for (i = 0; i < ids->count; ++i) {
		if (ids->values[i] == id) {
			isl_id_free(id);
			return i;
		}
	}
	if (ids->count == ids->capacity) {
		size_t next = ids->capacity ? checked_mul(ids->capacity, 2,
			"output ID capacity overflow") : 8;
		isl_id **grown = realloc(ids->values,
			checked_mul(next, sizeof(*ids->values),
			"output ID allocation overflow"));
		if (!grown) {
			isl_id_free(id);
			oracle_fail("output ID allocation failed");
		}
		ids->values = grown;
		ids->capacity = next;
	}
	ids->values[ids->count] = id;
	return ids->count++;
}

static void output_ids_free(struct output_ids *ids)
{
	size_t i;

	for (i = 0; i < ids->count; ++i)
		isl_id_free(ids->values[i]);
	free(ids->values);
	output_ids_init(ids);
}

static isl_id *get_dim_id(isl_space *space, enum isl_dim_type type,
	unsigned position)
{
	isl_bool has = isl_space_has_dim_id(space, type, position);
	if (has < 0)
		oracle_fail("isl_space_has_dim_id failed");
	return has == isl_bool_true ? isl_space_get_dim_id(space, type, position) : NULL;
}

static isl_id *get_tuple_id(isl_space *space, enum isl_dim_type type)
{
	isl_bool has = isl_space_has_tuple_id(space, type);
	if (has < 0)
		oracle_fail("isl_space_has_tuple_id failed");
	return has == isl_bool_true ? isl_space_get_tuple_id(space, type) : NULL;
}

static size_t space_dim_count(isl_space *space, enum isl_dim_type type)
{
	isl_size count = isl_space_dim(space, type);
	if (count < 0)
		oracle_fail("isl_space_dim failed");
	return (size_t)count;
}

static int space_shape(isl_space *space)
{
	isl_bool result = isl_space_is_params(space);
	if (result < 0)
		oracle_fail("isl_space_is_params failed");
	if (result == isl_bool_true)
		return 0;
	result = isl_space_is_set(space);
	if (result < 0)
		oracle_fail("isl_space_is_set failed");
	if (result == isl_bool_true)
		return 1;
	result = isl_space_is_map(space);
	if (result < 0)
		oracle_fail("isl_space_is_map failed");
	if (result == isl_bool_true)
		return 2;
	oracle_fail("unrecognized space shape");
}

static void collect_id(struct output_ids *ids, isl_id *id)
{
	if (id)
		(void)output_ids_add(ids, id);
}

static void collect_space_ids(struct output_ids *ids, isl_space *space)
{
	int shape = space_shape(space);
	size_t count;
	size_t i;

	count = space_dim_count(space, isl_dim_param);
	for (i = 0; i < count; ++i)
		collect_id(ids, get_dim_id(space, isl_dim_param,
			checked_unsigned(i, "parameter index exceeds C API")));
	if (shape == 1) {
		collect_id(ids, get_tuple_id(space, isl_dim_set));
	} else if (shape == 2) {
		collect_id(ids, get_tuple_id(space, isl_dim_in));
		collect_id(ids, get_tuple_id(space, isl_dim_out));
	}
	if (shape == 1) {
		count = space_dim_count(space, isl_dim_set);
		for (i = 0; i < count; ++i)
			collect_id(ids, get_dim_id(space, isl_dim_set,
				checked_unsigned(i, "set index exceeds C API")));
	} else if (shape == 2) {
		count = space_dim_count(space, isl_dim_in);
		for (i = 0; i < count; ++i)
			collect_id(ids, get_dim_id(space, isl_dim_in,
				checked_unsigned(i, "input index exceeds C API")));
		count = space_dim_count(space, isl_dim_out);
		for (i = 0; i < count; ++i)
			collect_id(ids, get_dim_id(space, isl_dim_out,
				checked_unsigned(i, "output index exceeds C API")));
	}
}

static size_t output_id_index(const struct output_ids *ids, isl_id *id)
{
	size_t i;

	for (i = 0; i < ids->count; ++i)
		if (ids->values[i] == id)
			return i;
	oracle_fail("space ID missing from output table");
}

static void write_ref(const struct output_ids *ids, isl_id *id)
{
	write_token("REF");
	if (!id) {
		write_token("NONE");
		return;
	}
	write_token("SOME");
	write_size(output_id_index(ids, id));
	isl_id_free(id);
}

static void write_ids(const struct output_ids *ids)
{
	size_t i;

	write_token("IDS");
	write_size(ids->count);
	for (i = 0; i < ids->count; ++i) {
		const char *name = isl_id_get_name(ids->values[i]);
		write_token("ID");
		write_token("NAME");
		if (name) {
			write_token("SOME");
			write_token(name);
		} else {
			write_token("NONE");
		}
	}
}

static void write_dim_refs(const struct output_ids *ids, isl_space *space,
	const char *tag, enum isl_dim_type type, size_t count)
{
	size_t i;

	write_token(tag);
	write_size(count);
	for (i = 0; i < count; ++i)
		write_ref(ids, get_dim_id(space, type,
			checked_unsigned(i, "dimension index exceeds C API")));
}

static void write_space(const struct output_ids *ids, isl_space *space)
{
	int shape = space_shape(space);
	size_t params = space_dim_count(space, isl_dim_param);
	size_t domain = 0;
	size_t range = 0;

	if (shape == 1)
		domain = space_dim_count(space, isl_dim_set);
	else if (shape == 2) {
		domain = space_dim_count(space, isl_dim_in);
		range = space_dim_count(space, isl_dim_out);
	}
	write_token("SPACE");
	write_token(shape == 0 ? "PARAMS" : shape == 1 ? "SET" : "MAP");
	write_dim_refs(ids, space, "PARAMS", isl_dim_param, params);
	write_token("TUPLES");
	write_ref(ids, shape == 1 ? get_tuple_id(space, isl_dim_set) :
		shape == 2 ? get_tuple_id(space, isl_dim_in) : NULL);
	write_ref(ids, shape == 2 ? get_tuple_id(space, isl_dim_out) : NULL);
	write_dim_refs(ids, space, "DOMAIN",
		shape == 1 ? isl_dim_set : isl_dim_in, domain);
	write_dim_refs(ids, space, "RANGE", isl_dim_out, range);
}

static void write_local_space(const struct output_ids *ids,
	isl_local_space *local)
{
	isl_size rows_value = isl_mat_rows(local->div);
	isl_size columns_value = isl_mat_cols(local->div);
	size_t rows;
	size_t columns;
	size_t base;
	size_t row;

	if (rows_value < 0 || columns_value < 0)
		oracle_fail("local division matrix dimensions failed");
	rows = (size_t)rows_value;
	columns = (size_t)columns_value;
	if (columns < checked_add(2, rows, "division matrix width overflow"))
		oracle_fail("invalid local division matrix width");
	base = columns - rows;
	write_token("LOCAL");
	write_space(ids, local->dim);
	write_token("DIVS");
	write_size(rows);
	for (row = 0; row < rows; ++row) {
		size_t own = checked_add(base, row, "division column overflow");
		size_t column;
		isl_val *denominator = isl_mat_get_element_val(local->div,
			checked_int(row, "division row exceeds C API"), 0);
		if (!denominator)
			oracle_fail("reading division denominator failed");
		write_token("DIV");
		write_token("STATE");
		write_token(val_is_zero(denominator) ? "UNKNOWN" : "KNOWN");
		write_integer(denominator);
		isl_val_free(denominator);
		write_token("COEFFS");
		write_size(columns - 2);
		for (column = 1; column < columns; ++column) {
			isl_val *coefficient;
			if (column == own)
				continue;
			coefficient = isl_mat_get_element_val(local->div,
				checked_int(row, "division row exceeds C API"),
				checked_int(column, "division column exceeds C API"));
			if (!coefficient)
				oracle_fail("reading division coefficient failed");
			write_integer(coefficient);
			isl_val_free(coefficient);
		}
	}
}

static void write_constraint(const struct output_ids *ids,
	isl_constraint *constraint)
{
	isl_size count_value = isl_vec_size(constraint->v);
	size_t count;
	size_t i;

	if (count_value < 0)
		oracle_fail("isl_vec_size failed");
	count = (size_t)count_value;
	write_token("CONSTRAINT");
	write_token("KIND");
	write_token(constraint->eq ? "EQUALITY" : "INEQUALITY");
	write_local_space(ids, constraint->ls);
	write_token("COEFFS");
	write_size(count);
	for (i = 0; i < count; ++i) {
		isl_val *coefficient = isl_vec_get_element_val(constraint->v,
			checked_int(i, "constraint coefficient index exceeds C API"));
		if (!coefficient)
			oracle_fail("reading constraint coefficient failed");
		write_integer(coefficient);
		isl_val_free(coefficient);
	}
}

static void write_affine(const struct output_ids *ids, isl_aff *affine,
	isl_space *function_space)
{
	isl_size count_value = isl_vec_size(affine->v);
	size_t count;
	size_t i;
	isl_bool nan;

	if (count_value < 0)
		oracle_fail("isl_vec_size failed");
	count = (size_t)count_value;
	nan = isl_aff_is_nan(affine);
	if (nan < 0)
		oracle_fail("isl_aff_is_nan failed");
	write_token("AFF_RESULT");
	write_local_space(ids, affine->ls);
	write_token("FUNCTION");
	write_space(ids, function_space);
	write_token("STATE");
	write_token(nan == isl_bool_true ? "NAN" : "FINITE");
	if (nan == isl_bool_true)
		return;
	if (count < 2)
		oracle_fail("finite affine vector is too short");
	{
		isl_val *denominator = isl_vec_get_element_val(affine->v, 0);
		if (!denominator)
			oracle_fail("reading affine denominator failed");
		write_integer(denominator);
		isl_val_free(denominator);
	}
	write_token("COEFFS");
	write_size(count - 1);
	for (i = 1; i < count; ++i) {
		isl_val *coefficient = isl_vec_get_element_val(affine->v,
			checked_int(i, "affine coefficient index exceeds C API"));
		if (!coefficient)
			oracle_fail("reading affine coefficient failed");
		write_integer(coefficient);
		isl_val_free(coefficient);
	}
}

static void write_response_header(const char *operation)
{
	write_token(WIRE_MAGIC);
	write_token(WIRE_VERSION);
	write_token("RESPONSE");
	write_token(operation);
	write_token("OUTCOME");
}

static void write_failure(const char *operation, const char *classification)
{
	write_response_header(operation);
	write_token(classification);
	write_token("END");
}

static void write_constraint_success(isl_constraint *constraint)
{
	struct output_ids ids;

	output_ids_init(&ids);
	collect_space_ids(&ids, constraint->ls->dim);
	write_response_header("CONSTRAINT_NEGATE");
	write_token("OK");
	write_ids(&ids);
	write_constraint(&ids, constraint);
	write_token("END");
	output_ids_free(&ids);
}

static void write_affine_success(isl_aff *affine)
{
	struct output_ids ids;
	isl_space *function_space = isl_aff_get_space(affine);

	if (!function_space)
		oracle_fail("isl_aff_get_space failed");
	output_ids_init(&ids);
	collect_space_ids(&ids, affine->ls->dim);
	collect_space_ids(&ids, function_space);
	write_response_header("AFF_ADD");
	write_token("OK");
	write_ids(&ids);
	write_affine(&ids, affine, function_space);
	write_token("END");
	output_ids_free(&ids);
	isl_space_free(function_space);
}

int main(void)
{
	unsigned char *input;
	size_t input_length;
	struct reader reader;
	struct token operation;
	isl_ctx *ctx;
	struct id_input ids;

	input = read_stdin(&input_length);
	reader.data = input;
	reader.len = input_length;
	reader.pos = 0;
	expect_token(&reader, WIRE_MAGIC);
	expect_token(&reader, WIRE_VERSION);
	expect_token(&reader, "REQUEST");
	operation = next_token(&reader);
	if (!token_is(operation, "CONSTRAINT_NEGATE") &&
	    !token_is(operation, "AFF_ADD"))
		parse_fail("unknown operation discriminator");
	ctx = isl_ctx_alloc();
	if (!ctx)
		oracle_fail("isl_ctx_alloc failed");
	ids = read_ids(&reader, ctx);

	if (token_is(operation, "CONSTRAINT_NEGATE")) {
		isl_constraint *constraint = read_constraint(&reader, ctx, &ids);
		expect_token(&reader, "END");
		reader_finish(&reader);
		free(input);
		if (isl_constraint_is_equality(constraint) == isl_bool_true) {
			write_failure("CONSTRAINT_NEGATE", "INVALID_OPERATION");
		} else {
			constraint = isl_constraint_negate(constraint);
			if (!constraint)
				oracle_fail("isl_constraint_negate failed");
			write_constraint_success(constraint);
		}
		isl_constraint_free(constraint);
	} else {
		isl_aff *left = read_affine(&reader, ctx, &ids);
		isl_aff *right = read_affine(&reader, ctx, &ids);
		isl_bool equal;

		expect_token(&reader, "END");
		reader_finish(&reader);
		free(input);
		equal = isl_space_is_equal(left->ls->dim, right->ls->dim);
		if (equal < 0)
			oracle_fail("isl_space_is_equal failed");
		if (equal != isl_bool_true) {
			write_failure("AFF_ADD", "INCOMPATIBLE_SPACE");
			isl_aff_free(left);
			isl_aff_free(right);
		} else {
			left = isl_aff_add(left, right);
			if (!left)
				oracle_fail("isl_aff_add failed");
			write_affine_success(left);
			isl_aff_free(left);
		}
	}
	free_ids(&ids);
	isl_ctx_free(ctx);
	if (fflush(stdout) == EOF)
		oracle_fail("failed to flush stdout");
	return 0;
}
