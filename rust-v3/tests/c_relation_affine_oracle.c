#include <isl/aff.h>
#include <isl/constraint.h>
#include <isl/ctx.h>
#include <isl/id.h>
#include <isl/local_space.h>
#include <isl/mat.h>
#include <isl/options.h>
#include <isl/space.h>
#include <isl/val.h>
#include <isl/map.h>
#include <isl/set.h>
#include <isl/vec.h>
#include <isl_aff_private.h>
#include <isl_constraint_private.h>
#include <isl_local_space_private.h>
#include <isl_space_private.h>
#include <isl_val_private.h>
#include <isl_vec_private.h>

isl_basic_map *isl_basic_map_from_local_space(isl_local_space *local_space);
isl_basic_set *isl_basic_set_from_local_space(isl_local_space *local_space);
isl_basic_map *isl_basic_map_set_rational(isl_basic_map *basic);
isl_basic_set *isl_basic_set_set_rational(isl_basic_set *basic);
isl_basic_set *isl_basic_set_extend_constraints(isl_basic_set *basic,
	unsigned n_eq, unsigned n_ineq);
int isl_basic_set_alloc_inequality(isl_basic_set *basic);

#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static isl_bool oracle_map_is_universe(isl_map *map)
{
	isl_map *complement = isl_map_complement(isl_map_copy(map));
	isl_bool empty = isl_map_is_empty(complement);
	isl_map_free(complement);
	return empty;
}

static isl_bool oracle_set_is_universe(isl_set *set)
{
	isl_set *complement = isl_set_complement(isl_set_copy(set));
	isl_bool empty = isl_set_is_empty(complement);
	isl_set_free(complement);
	return empty;
}

#define WIRE_MAGIC "ISL_RELATION_AFFINE_ORACLE"
#define WIRE_VERSION "3"
#define MAX_WIRE_COUNT ((size_t)1000000)
#define NO_ID_REF SIZE_MAX
struct oracle_basic_map_view {
	int ref;
	unsigned flags;
	isl_ctx *ctx;
	isl_space *dim;
	unsigned extra;
	unsigned n_eq;
	unsigned n_ineq;
	size_t c_size;
	isl_int **eq;
	isl_int **ineq;
	unsigned n_div;
	isl_int **div;
	isl_vec *sample;
};

struct oracle_map_view {
	int ref;
	unsigned flags;
	void *cached_simple_hull[2];
	isl_ctx *ctx;
	isl_space *dim;
	int n;
	size_t size;
	isl_basic_map *p[1];
};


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
static void write_token(const char *text);
static void write_size(size_t value);

static char *copy_token_string(struct token token, const char *field)
{
	char *value;

	if (token.len == 0)
		parse_fail(field);
	value = checked_malloc(checked_add(token.len, 1,
		"checklist discriminator length overflow"));
	memcpy(value, token.data, token.len);
	value[token.len] = '\0';
	return value;
}

enum packet2_relation {
	PACKET2_MAP,
	PACKET2_SET
};

enum packet2_fixture_kind {
	PACKET2_ZERO,
	PACKET2_PARAMETER_ONLY,
	PACKET2_METADATA,
	PACKET2_ROWS,
	PACKET2_CONTRADICTION,
	PACKET2_TAUTOLOGY,
	PACKET2_EQUALITIES,
	PACKET2_REDUNDANCIES,
	PACKET2_KNOWN_DIVS,
	PACKET2_MIXED_DIVS,
	PACKET2_MODULO_DIVS,
	PACKET2_COMPUTABLE_DIVS,
	PACKET2_NAMED_PARAMS,
	PACKET2_UNUSED_PARAMS,
	PACKET2_RATIONAL,
	PACKET2_UNION,
	PACKET2_CONFLICT,
	PACKET2_ASYMMETRIC,
	PACKET2_PLAIN_PAIR
};

struct checklist_case {
	size_t packet;
	char *symbol;
	char *item;
	size_t scenario;
	int has_relation_fixture;
	enum packet2_relation relation;
	enum packet2_fixture_kind fixture;
};

static enum packet2_relation read_packet2_relation(struct reader *reader)
{
	struct token token = next_token(reader);

	if (token_is(token, "MAP"))
		return PACKET2_MAP;
	if (token_is(token, "SET"))
		return PACKET2_SET;
	parse_fail("invalid Packet 2 fixture relation kind");
}

static enum packet2_fixture_kind read_packet2_fixture_kind(
	struct reader *reader)
{
	struct token token = next_token(reader);

	if (token_is(token, "ZERO"))
		return PACKET2_ZERO;
	if (token_is(token, "PARAMETER_ONLY"))
		return PACKET2_PARAMETER_ONLY;
	if (token_is(token, "METADATA"))
		return PACKET2_METADATA;
	if (token_is(token, "ROWS"))
		return PACKET2_ROWS;
	if (token_is(token, "CONTRADICTION"))
		return PACKET2_CONTRADICTION;
	if (token_is(token, "TAUTOLOGY"))
		return PACKET2_TAUTOLOGY;
	if (token_is(token, "EQUALITIES"))
		return PACKET2_EQUALITIES;
	if (token_is(token, "REDUNDANCIES"))
		return PACKET2_REDUNDANCIES;
	if (token_is(token, "KNOWN_DIVS"))
		return PACKET2_KNOWN_DIVS;
	if (token_is(token, "MIXED_DIVS"))
		return PACKET2_MIXED_DIVS;
	if (token_is(token, "MODULO_DIVS"))
		return PACKET2_MODULO_DIVS;
	if (token_is(token, "COMPUTABLE_DIVS"))
		return PACKET2_COMPUTABLE_DIVS;
	if (token_is(token, "NAMED_PARAMS"))
		return PACKET2_NAMED_PARAMS;
	if (token_is(token, "UNUSED_PARAMS"))
		return PACKET2_UNUSED_PARAMS;
	if (token_is(token, "RATIONAL"))
		return PACKET2_RATIONAL;
	if (token_is(token, "UNION"))
		return PACKET2_UNION;
	if (token_is(token, "CONFLICT"))
		return PACKET2_CONFLICT;
	if (token_is(token, "ASYMMETRIC"))
		return PACKET2_ASYMMETRIC;
	if (token_is(token, "PLAIN_PAIR"))
		return PACKET2_PLAIN_PAIR;
	parse_fail("invalid Packet 2 fixture kind");
}

static struct checklist_case read_checklist_case(struct reader *reader)
{
	struct checklist_case result = { 0 };
	struct token fixture;

	expect_token(reader, "CASE");
	expect_token(reader, "PACKET");
	result.packet = read_size(reader);
	expect_token(reader, "SYMBOL");
	result.symbol = copy_token_string(next_token(reader),
		"empty checklist C symbol");
	expect_token(reader, "ITEM");
	result.item = copy_token_string(next_token(reader),
		"empty checklist Rust item");
	expect_token(reader, "SCENARIO");
	result.scenario = read_size(reader);
	expect_token(reader, "FIXTURE");
	fixture = next_token(reader);
	if (result.packet == 1) {
		if (!token_is(fixture, "NONE"))
			parse_fail("Packet 1 case has a typed fixture");
	} else if (result.packet == 2) {
		if (!token_is(fixture, "RELATION"))
			parse_fail("Packet 2 case lacks a relation fixture");
		result.has_relation_fixture = 1;
		result.relation = read_packet2_relation(reader);
		result.fixture = read_packet2_fixture_kind(reader);
	} else {
		parse_fail("unsupported checklist packet");
	}
	return result;
}

static void free_checklist_case(struct checklist_case *packet_case)
{
	free(packet_case->symbol);
	free(packet_case->item);
	packet_case->symbol = NULL;
	packet_case->item = NULL;
}

static void write_checklist_case(const struct checklist_case *packet_case)
{
	static const char *fixture_tokens[] = {
		"ZERO",
		"PARAMETER_ONLY",
		"METADATA",
		"ROWS",
		"CONTRADICTION",
		"TAUTOLOGY",
		"EQUALITIES",
		"REDUNDANCIES",
		"KNOWN_DIVS",
		"MIXED_DIVS",
		"MODULO_DIVS",
		"COMPUTABLE_DIVS",
		"NAMED_PARAMS",
		"UNUSED_PARAMS",
		"RATIONAL",
		"UNION",
		"CONFLICT",
		"ASYMMETRIC",
		"PLAIN_PAIR"
	};

	write_token("CASE");
	write_token("PACKET");
	write_size(packet_case->packet);
	write_token("SYMBOL");
	write_token(packet_case->symbol);
	write_token("ITEM");
	write_token(packet_case->item);
	write_token("SCENARIO");
	write_size(packet_case->scenario);
	write_token("FIXTURE");
	if (packet_case->packet == 1) {
		if (packet_case->has_relation_fixture)
			oracle_fail("Packet 1 case has a typed fixture");
		write_token("NONE");
		return;
	}
	if (packet_case->packet != 2 || !packet_case->has_relation_fixture)
		oracle_fail("Packet 2 case lacks a relation fixture");
	write_token("RELATION");
	write_token(packet_case->relation == PACKET2_MAP ? "MAP" : "SET");
	if ((size_t)packet_case->fixture >=
	    sizeof(fixture_tokens) / sizeof(fixture_tokens[0]))
		oracle_fail("invalid Packet 2 fixture enum");
	write_token(fixture_tokens[packet_case->fixture]);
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

static isl_space *read_space_at_depth(struct reader *reader, isl_ctx *ctx,
	const struct id_input *ids, size_t depth)
{
	struct token shape;
	struct token nested_state;
	struct refs params;
	struct refs domain;
	struct refs range;
	size_t domain_tuple;
	size_t range_tuple;
	isl_space *domain_nested = NULL;
	isl_space *range_nested = NULL;
	isl_space *space;
	isl_bool equal;
	isl_size nested_dimensions;

	if (depth > 64)
		parse_fail("space nesting depth exceeds wire limit");
	expect_token(reader, "SPACE");
	shape = next_token(reader);
	params = read_refs(reader, "PARAMS", ids->count);
	expect_token(reader, "TUPLES");
	domain_tuple = read_ref(reader, ids->count);
	range_tuple = read_ref(reader, ids->count);
	domain = read_refs(reader, "DOMAIN", ids->count);
	range = read_refs(reader, "RANGE", ids->count);
	expect_token(reader, "DOMAIN_NESTED");
	nested_state = next_token(reader);
	if (token_is(nested_state, "SOME"))
		domain_nested = read_space_at_depth(reader, ctx, ids, depth + 1);
	else if (!token_is(nested_state, "NONE"))
		parse_fail("invalid nested-space state");
	expect_token(reader, "RANGE_NESTED");
	nested_state = next_token(reader);
	if (token_is(nested_state, "SOME"))
		range_nested = read_space_at_depth(reader, ctx, ids, depth + 1);
	else if (!token_is(nested_state, "NONE"))
		parse_fail("invalid nested-space state");

	if (token_is(shape, "PARAMS")) {
		if (domain_tuple != NO_ID_REF || range_tuple != NO_ID_REF ||
		    domain.count != 0 || range.count != 0 || domain_nested ||
		    range_nested)
			parse_fail("parameter space contains tuple metadata");
		space = isl_space_params_alloc(ctx, checked_unsigned(params.count,
			"parameter count exceeds C API"));
	} else if (token_is(shape, "SET")) {
		if (range_tuple != NO_ID_REF || range.count != 0 || range_nested)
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
	if (domain_nested) {
		equal = isl_space_has_equal_params(space, domain_nested);
		if (equal != isl_bool_true || isl_space_is_map(domain_nested) != isl_bool_true)
			parse_fail("invalid nested domain space");
		nested_dimensions = isl_space_dim(domain_nested, isl_dim_all);
		if (nested_dimensions < 0 ||
		    (size_t)nested_dimensions - params.count != domain.count)
			parse_fail("nested domain dimension count mismatch");
		space->nested[token_is(shape, "SET") ? 1 : 0] = domain_nested;
	}
	if (range_nested) {
		equal = isl_space_has_equal_params(space, range_nested);
		if (equal != isl_bool_true || isl_space_is_map(range_nested) != isl_bool_true)
			parse_fail("invalid nested range space");
		nested_dimensions = isl_space_dim(range_nested, isl_dim_all);
		if (nested_dimensions < 0 ||
		    (size_t)nested_dimensions - params.count != range.count)
			parse_fail("nested range dimension count mismatch");
		space->nested[1] = range_nested;
	}
	free_refs(&params);
	free_refs(&domain);
	free_refs(&range);
	return space;
}

static isl_space *read_space(struct reader *reader, isl_ctx *ctx,
	const struct id_input *ids)
{
	return read_space_at_depth(reader, ctx, ids, 0);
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
	if (shape == 1 && space->nested[1])
		collect_space_ids(ids, space->nested[1]);
	else if (shape == 2) {
		if (space->nested[0])
			collect_space_ids(ids, space->nested[0]);
		if (space->nested[1])
			collect_space_ids(ids, space->nested[1]);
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
	write_token("DOMAIN_NESTED");
	if ((shape == 1 && space->nested[1]) ||
	    (shape == 2 && space->nested[0])) {
		write_token("SOME");
		write_space(ids, shape == 1 ? space->nested[1] : space->nested[0]);
	} else {
		write_token("NONE");
	}
	write_token("RANGE_NESTED");
	if (shape == 2 && space->nested[1]) {
		write_token("SOME");
		write_space(ids, space->nested[1]);
	} else {
		write_token("NONE");
	}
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
static void write_response_header(const char *operation);

static void write_value(isl_val *value)
{
	isl_bool is_nan;
	isl_bool is_infty;
	isl_bool is_negative;
	isl_val *numerator;
	isl_val *denominator;

	if (!value)
		oracle_fail("attempted to serialize a null value");
	is_nan = isl_val_is_nan(value);
	is_infty = isl_val_is_infty(value);
	if (is_nan < 0 || is_infty < 0)
		oracle_fail("classifying value failed");
	write_token("VALUE");
	if (is_nan == isl_bool_true) {
		write_token("NAN");
		return;
	}
	if (is_infty == isl_bool_true) {
		is_negative = isl_val_is_neg(value);
		if (is_negative < 0)
			oracle_fail("classifying infinity failed");
		write_token(is_negative == isl_bool_true ?
			"NEGATIVE_INFINITY" : "POSITIVE_INFINITY");
		return;
	}
	if (isl_val_is_rat(value) != isl_bool_true)
		oracle_fail("attempted to serialize a non-rational finite value");
	numerator = isl_val_int_from_isl_int(isl_val_get_ctx(value), value->n);
	denominator = isl_val_int_from_isl_int(isl_val_get_ctx(value), value->d);
	if (!numerator || !denominator)
		oracle_fail("extracting rational parts failed");
	write_token("RATIONAL");
	write_integer(numerator);
	write_integer(denominator);
	isl_val_free(numerator);
	isl_val_free(denominator);
}

static void collect_basic_relation_ids(struct output_ids *ids,
	isl_basic_map *basic)
{
	isl_local_space *local = isl_basic_map_get_local_space(basic);

	if (!local)
		oracle_fail("isl_basic_map_get_local_space failed");
	collect_space_ids(ids, local->dim);
	isl_local_space_free(local);
}

static void write_relation_row(isl_basic_map *basic, int equality,
	size_t row, size_t width)
{
	struct oracle_basic_map_view *view =
		(struct oracle_basic_map_view *)basic;
	isl_int *values = equality ? view->eq[row] : view->ineq[row];
	size_t column;

	write_token("ROW");
	write_token(equality ? "EQUALITY" : "INEQUALITY");
	write_token("COEFFS");
	write_size(width);
	for (column = 0; column < width; ++column) {
		isl_val *value = isl_val_int_from_isl_int(view->ctx,
			values[column]);
		if (!value)
			oracle_fail("serializing relation coefficient failed");
		write_integer(value);
		isl_val_free(value);
	}
}

static void write_relation(const struct output_ids *ids, isl_map *map)
{
	struct oracle_map_view *map_view =
		(struct oracle_map_view *)map;
	isl_space *space;
	int i;

	if (!map)
		oracle_fail("attempted to serialize a null relation");
	space = isl_map_get_space(map);
	if (!space)
		oracle_fail("isl_map_get_space failed");
	write_token("RELATION");
	write_space(ids, space);
	write_token("BASICS");
	write_size((size_t)map_view->n);
	for (i = 0; i < map_view->n; ++i) {
		isl_basic_map *basic = map_view->p[i];
		struct oracle_basic_map_view *basic_view =
			(struct oracle_basic_map_view *)basic;
		isl_local_space *local = isl_basic_map_get_local_space(basic);
		isl_bool rational = isl_basic_map_is_rational(basic);
		isl_size total = isl_space_dim(basic_view->dim, isl_dim_all);
		size_t width;
		size_t row;

		if (!local || rational < 0 || total < 0)
			oracle_fail("reading basic relation metadata failed");
		width = checked_add(checked_add(1, (size_t)total,
			"relation row width overflow"), basic_view->n_div,
			"relation row width overflow");
		write_token("BASIC");
		write_token("RATIONAL");
		write_token(rational == isl_bool_true ? "TRUE" : "FALSE");
		write_local_space(ids, local);
		write_token("ROWS");
		write_size(checked_add(basic_view->n_eq, basic_view->n_ineq,
			"relation row count overflow"));
		for (row = 0; row < basic_view->n_eq; ++row)
			write_relation_row(basic, 1, row, width);
		for (row = 0; row < basic_view->n_ineq; ++row)
			write_relation_row(basic, 0, row, width);
		isl_local_space_free(local);
	}
	isl_space_free(space);
}

static void checklist_begin(const struct checklist_case *packet_case,
	const struct output_ids *ids)
{
	write_response_header("CHECKLIST");
	write_token("OK");
	write_checklist_case(packet_case);
	write_ids(ids);
}

static void checklist_end(void)
{
	write_token("END");
}

static void write_packet1_affine(const struct checklist_case *packet_case,
	isl_aff *affine)
{
	struct output_ids ids;
	isl_space *function_space = isl_aff_get_space(affine);

	if (!affine || !function_space)
		oracle_fail("reading Packet 1 affine result failed");
	output_ids_init(&ids);
	collect_space_ids(&ids, affine->ls->dim);
	collect_space_ids(&ids, function_space);
	checklist_begin(packet_case, &ids);
	write_token("RESULT");
	write_token("AFFINE");
	write_affine(&ids, affine, function_space);
	checklist_end();
	output_ids_free(&ids);
	isl_space_free(function_space);
}

static void write_packet1_constraint(const struct checklist_case *packet_case,
	isl_constraint *constraint)
{
	struct output_ids ids;

	if (!constraint)
		oracle_fail("reading Packet 1 constraint result failed");
	output_ids_init(&ids);
	collect_space_ids(&ids, constraint->ls->dim);
	checklist_begin(packet_case, &ids);
	write_token("RESULT");
	write_token("CONSTRAINT");
	write_constraint(&ids, constraint);
	checklist_end();
	output_ids_free(&ids);
}

static void write_packet1_space(const struct checklist_case *packet_case,
	isl_space *space)
{
	struct output_ids ids;

	if (!space)
		oracle_fail("reading Packet 1 space result failed");
	output_ids_init(&ids);
	collect_space_ids(&ids, space);
	checklist_begin(packet_case, &ids);
	write_token("RESULT");
	write_token("SPACE");
	write_space(&ids, space);
	checklist_end();
	output_ids_free(&ids);
}

static void write_packet1_local_space(
	const struct checklist_case *packet_case, isl_local_space *local)
{
	struct output_ids ids;

	if (!local)
		oracle_fail("reading Packet 1 local-space result failed");
	output_ids_init(&ids);
	collect_space_ids(&ids, local->dim);
	checklist_begin(packet_case, &ids);
	write_token("RESULT");
	write_token("LOCAL_SPACE");
	write_local_space(&ids, local);
	checklist_end();
	output_ids_free(&ids);
}

static void write_packet1_value(const struct checklist_case *packet_case,
	isl_val *value)
{
	struct output_ids ids;

	output_ids_init(&ids);
	checklist_begin(packet_case, &ids);
	write_token("RESULT");
	write_token("VALUE");
	write_value(value);
	checklist_end();
	output_ids_free(&ids);
}

static void write_packet1_fact_prefix(
	const struct checklist_case *packet_case, const char *kind)
{
	struct output_ids ids;

	output_ids_init(&ids);
	checklist_begin(packet_case, &ids);
	write_token("RESULT");
	write_token("FACTS");
	write_token("FACTS");
	write_size(1);
	write_token("FACT");
	write_token(kind);
	output_ids_free(&ids);
}

static void write_packet1_bool(const struct checklist_case *packet_case,
	int value)
{
	write_packet1_fact_prefix(packet_case, "BOOL");
	write_token(value ? "TRUE" : "FALSE");
	checklist_end();
}

static void write_packet1_ordering(const struct checklist_case *packet_case,
	int value)
{
	write_packet1_fact_prefix(packet_case, "ORDERING");
	write_token(value < 0 ? "LESS" : value > 0 ? "GREATER" : "EQUAL");
	checklist_end();
}

static void write_packet1_count(const struct checklist_case *packet_case,
	size_t value)
{
	write_packet1_fact_prefix(packet_case, "COUNT");
	write_size(value);
	checklist_end();
}

static void write_packet1_index(const struct checklist_case *packet_case,
	int value)
{
	write_packet1_fact_prefix(packet_case, "INDEX");
	if (value < 0) {
		write_token("NONE");
	} else {
		write_token("SOME");
		write_size((size_t)value);
	}
	checklist_end();
}

static void write_packet1_text(const struct checklist_case *packet_case,
	const char *value)
{
	write_packet1_fact_prefix(packet_case, "TEXT");
	if (value) {
		write_token("SOME");
		write_token(value);
	} else {
		write_token("NONE");
	}
	checklist_end();
}

static void write_packet1_relation(const struct checklist_case *packet_case,
	isl_map *map)
{
	struct output_ids ids;
	struct oracle_map_view *map_view =
		(struct oracle_map_view *)map;
	isl_space *space;
	int i;

	if (!map)
		oracle_fail("reading Packet 1 relation result failed");
	space = isl_map_get_space(map);
	if (!space)
		oracle_fail("isl_map_get_space failed");
	output_ids_init(&ids);
	collect_space_ids(&ids, space);
	for (i = 0; i < map_view->n; ++i)
		collect_basic_relation_ids(&ids, map_view->p[i]);
	checklist_begin(packet_case, &ids);
	write_token("RESULT");
	write_token("RELATION");
	write_relation(&ids, map);
	checklist_end();
	output_ids_free(&ids);
	isl_space_free(space);
}


static void write_fact_bool(int value)
{
	write_token("FACT");
	write_token("BOOL");
	write_token(value ? "TRUE" : "FALSE");
}

static void write_fact_count(size_t value)
{
	write_token("FACT");
	write_token("COUNT");
	write_size(value);
}

static void collect_relation_ids(struct output_ids *ids, isl_map *map)
{
	struct oracle_map_view *view = (struct oracle_map_view *)map;
	isl_space *space;
	int i;

	if (!map)
		oracle_fail("attempted to collect IDs from a null relation");
	space = isl_map_get_space(map);
	if (!space)
		oracle_fail("reading Packet 2 relation space failed");
	collect_space_ids(ids, space);
	for (i = 0; i < view->n; ++i)
		collect_basic_relation_ids(ids, view->p[i]);
	isl_space_free(space);
}

static void write_packet2_affine(const struct checklist_case *packet_case,
	isl_aff *affine)
{
	struct output_ids ids;
	isl_space *function_space;

	if (!affine)
		oracle_fail("reading Packet 2 affine result failed");
	function_space = isl_aff_get_space(affine);
	if (!function_space)
		oracle_fail("reading Packet 2 affine result failed");
	output_ids_init(&ids);
	collect_space_ids(&ids, affine->ls->dim);
	collect_space_ids(&ids, function_space);
	checklist_begin(packet_case, &ids);
	write_token("RESULT");
	write_token("AFFINE");
	write_affine(&ids, affine, function_space);
	checklist_end();
	output_ids_free(&ids);
	isl_space_free(function_space);
}

static void write_packet2_space(const struct checklist_case *packet_case,
	isl_space *space)
{
	struct output_ids ids;

	if (!space)
		oracle_fail("reading Packet 2 space result failed");
	output_ids_init(&ids);
	collect_space_ids(&ids, space);
	checklist_begin(packet_case, &ids);
	write_token("RESULT");
	write_token("SPACE");
	write_space(&ids, space);
	checklist_end();
	output_ids_free(&ids);
}

static void write_packet2_local_space(
	const struct checklist_case *packet_case, isl_local_space *local)
{
	struct output_ids ids;

	if (!local)
		oracle_fail("reading Packet 2 local-space result failed");
	output_ids_init(&ids);
	collect_space_ids(&ids, local->dim);
	checklist_begin(packet_case, &ids);
	write_token("RESULT");
	write_token("LOCAL_SPACE");
	write_local_space(&ids, local);
	checklist_end();
	output_ids_free(&ids);
}

static void write_packet2_bool(const struct checklist_case *packet_case,
	int value)
{
	struct output_ids ids;

	if (value < 0)
		oracle_fail("Packet 2 predicate failed");
	output_ids_init(&ids);
	checklist_begin(packet_case, &ids);
	write_token("RESULT");
	write_token("FACTS");
	write_token("FACTS");
	write_size(1);
	write_fact_bool(value != 0);
	checklist_end();
	output_ids_free(&ids);
}

static void write_packet2_basic_map(
	const struct checklist_case *packet_case, isl_basic_map *basic)
{
	struct oracle_basic_map_view *view =
		(struct oracle_basic_map_view *)basic;
	struct output_ids ids;
	isl_bool empty;
	isl_bool universe;
	isl_bool semantic_empty;
	isl_bool semantic_universe;
	isl_bool rational;
	isl_map *map;

	if (!basic)
		oracle_fail("Packet 2 basic-map operation failed");
	empty = isl_basic_map_plain_is_empty(basic);
	universe = isl_basic_map_plain_is_universe(basic);
	semantic_empty = isl_basic_map_is_empty(basic);
	semantic_universe = isl_basic_map_is_universe(basic);
	rational = isl_basic_map_is_rational(basic);
	if (empty < 0 || universe < 0 || semantic_empty < 0 ||
	    semantic_universe < 0 || rational < 0)
		oracle_fail("reading Packet 2 basic-map facts failed");
	map = isl_map_from_basic_map(isl_basic_map_copy(basic));
	if (!map)
		oracle_fail("wrapping Packet 2 basic map failed");
	output_ids_init(&ids);
	collect_relation_ids(&ids, map);
	checklist_begin(packet_case, &ids);
	write_token("RESULT");
	write_token("RELATION_FACTS");
	write_relation(&ids, map);
	write_token("FACTS");
	write_size(7);
	write_fact_bool(empty == isl_bool_true);
	write_fact_bool(universe == isl_bool_true);
	write_fact_bool(semantic_empty == isl_bool_true);
	write_fact_bool(semantic_universe == isl_bool_true);
	write_fact_bool(rational == isl_bool_true);
	write_fact_count(view->n_eq);
	write_fact_count(view->n_ineq);
	checklist_end();
	output_ids_free(&ids);
	isl_map_free(map);
}

static void write_packet2_basic_set(
	const struct checklist_case *packet_case, isl_basic_set *basic)
{
	struct oracle_basic_map_view *view =
		(struct oracle_basic_map_view *)basic;
	struct output_ids ids;
	int rational;
	isl_bool empty;
	isl_bool universe;
	isl_bool semantic_empty;
	isl_bool semantic_universe;
	isl_set *set;

	if (!basic)
		oracle_fail("Packet 2 basic-set operation failed");
	empty = isl_basic_set_plain_is_empty(basic);
	universe = isl_basic_set_plain_is_universe(basic);
	semantic_empty = isl_basic_set_is_empty(basic);
	semantic_universe = isl_basic_set_is_universe(basic);
	rational = isl_basic_set_is_rational(basic);
	if (empty < 0 || universe < 0 || semantic_empty < 0 ||
	    semantic_universe < 0 || rational < 0)
		oracle_fail("reading Packet 2 basic-set facts failed");
	set = isl_set_from_basic_set(isl_basic_set_copy(basic));
	if (!set)
		oracle_fail("wrapping Packet 2 basic set failed");
	output_ids_init(&ids);
	collect_relation_ids(&ids, (isl_map *)set);
	checklist_begin(packet_case, &ids);
	write_token("RESULT");
	write_token("RELATION_FACTS");
	write_relation(&ids, (isl_map *)set);
	write_token("FACTS");
	write_size(7);
	write_fact_bool(empty == isl_bool_true);
	write_fact_bool(universe == isl_bool_true);
	write_fact_bool(semantic_empty == isl_bool_true);
	write_fact_bool(semantic_universe == isl_bool_true);
	write_fact_bool(rational != 0);
	write_fact_count(view->n_eq);
	write_fact_count(view->n_ineq);
	checklist_end();
	output_ids_free(&ids);
	isl_set_free(set);
}
static void write_packet2_basic_set_structure(
	const struct checklist_case *packet_case, isl_basic_set *basic)
{
	struct output_ids ids;
	isl_set *set;

	if (!basic)
		oracle_fail("Packet 2 basic-set operation failed");
	set = isl_set_from_basic_set(isl_basic_set_copy(basic));
	if (!set)
		oracle_fail("wrapping Packet 2 basic set failed");
	output_ids_init(&ids);
	collect_relation_ids(&ids, (isl_map *)set);
	checklist_begin(packet_case, &ids);
	write_token("RESULT");
	write_token("RELATION");
	write_relation(&ids, (isl_map *)set);
	checklist_end();
	output_ids_free(&ids);
	isl_set_free(set);
}



static void write_packet2_map(const struct checklist_case *packet_case,
	isl_map *map)
{
	struct output_ids ids;
	isl_bool empty;
	isl_bool universe;
	isl_bool semantic_empty;
	isl_bool semantic_universe;
	isl_size count;

	if (!map)
		oracle_fail("Packet 2 map operation failed");
	empty = isl_map_plain_is_empty(map);
	universe = isl_map_plain_is_universe(map);
	semantic_empty = isl_map_is_empty(map);
	semantic_universe = oracle_map_is_universe(map);
	count = isl_map_n_basic_map(map);
	if (empty < 0 || universe < 0 || semantic_empty < 0 ||
	    semantic_universe < 0 || count < 0)
		oracle_fail("reading Packet 2 map facts failed");
	output_ids_init(&ids);
	collect_relation_ids(&ids, map);
	checklist_begin(packet_case, &ids);
	write_token("RESULT");
	write_token("RELATION_FACTS");
	write_relation(&ids, map);
	write_token("FACTS");
	write_size(5);
	write_fact_bool(empty == isl_bool_true);
	write_fact_bool(universe == isl_bool_true);
	write_fact_bool(semantic_empty == isl_bool_true);
	write_fact_bool(semantic_universe == isl_bool_true);
	write_fact_count((size_t)count);
	checklist_end();
	output_ids_free(&ids);
}

static void write_packet2_set(const struct checklist_case *packet_case,
	isl_set *set)
{
	struct output_ids ids;
	isl_bool empty;
	isl_bool universe;
	isl_bool semantic_empty;
	isl_bool semantic_universe;
	isl_size count;

	if (!set)
		oracle_fail("Packet 2 set operation failed");
	empty = isl_set_plain_is_empty(set);
	universe = isl_set_plain_is_universe(set);
	semantic_empty = isl_set_is_empty(set);
	semantic_universe = oracle_set_is_universe(set);
	count = isl_set_n_basic_set(set);
	if (empty < 0 || universe < 0 || semantic_empty < 0 ||
	    semantic_universe < 0 || count < 0)
		oracle_fail("reading Packet 2 set facts failed");
	output_ids_init(&ids);
	collect_relation_ids(&ids, (isl_map *)set);
	checklist_begin(packet_case, &ids);
	write_token("RESULT");
	write_token("RELATION_FACTS");
	write_relation(&ids, (isl_map *)set);
	write_token("FACTS");
	write_size(5);
	write_fact_bool(empty == isl_bool_true);
	write_fact_bool(universe == isl_bool_true);
	write_fact_bool(semantic_empty == isl_bool_true);
	write_fact_bool(semantic_universe == isl_bool_true);
	write_fact_count((size_t)count);
	checklist_end();
	output_ids_free(&ids);
}

struct packet2_constraints {
	isl_constraint **values;
	size_t count;
	size_t capacity;
};

static isl_stat collect_packet2_constraint(isl_constraint *constraint,
	void *user)
{
	struct packet2_constraints *constraints = user;

	if (constraints->count == constraints->capacity) {
		size_t capacity = constraints->capacity ?
			checked_mul(constraints->capacity, 2,
				"Packet 2 constraint capacity overflow") : 4;
		isl_constraint **values = checked_malloc(checked_mul(capacity,
			sizeof(*values),
			"Packet 2 constraint allocation overflow"));

		if (constraints->count)
			memcpy(values, constraints->values,
				constraints->count * sizeof(*values));
		free(constraints->values);
		constraints->values = values;
		constraints->capacity = capacity;
	}
	constraints->values[constraints->count++] = constraint;
	return isl_stat_ok;
}

static void write_packet2_constraints(
	const struct checklist_case *packet_case,
	struct packet2_constraints *constraints)
{
	struct output_ids ids;
	size_t i;

	output_ids_init(&ids);
	for (i = 0; i < constraints->count; ++i)
		collect_space_ids(&ids, constraints->values[i]->ls->dim);
	checklist_begin(packet_case, &ids);
	write_token("RESULT");
	write_token("CONSTRAINTS");
	write_token("COUNT");
	write_size(constraints->count);
	for (i = 0; i < constraints->count; ++i)
		write_constraint(&ids, constraints->values[i]);
	checklist_end();
	output_ids_free(&ids);
}

static void free_packet2_constraints(
	struct packet2_constraints *constraints)
{
	size_t i;

	for (i = 0; i < constraints->count; ++i)
		isl_constraint_free(constraints->values[i]);
	free(constraints->values);
	constraints->values = NULL;
	constraints->count = 0;
	constraints->capacity = 0;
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
static isl_vec *vec_from_i64(isl_ctx *ctx, const long *values, size_t count)
{
	isl_vec *vector = isl_vec_alloc(ctx,
		checked_int(count, "vector length exceeds C API"));
	size_t i;

	if (!vector)
		oracle_fail("isl_vec_alloc failed");
	for (i = 0; i < count; ++i)
		isl_int_set_si(vector->el[i], values[i]);
	return vector;
}

static isl_aff *aff_from_i64(isl_local_space *local, long denominator,
	const long *coefficients, size_t count)
{
	isl_vec *vector;
	long *values;
	size_t i;

	values = checked_malloc(checked_add(count, 1,
		"affine vector length overflow") * sizeof(*values));
	values[0] = denominator;
	for (i = 0; i < count; ++i)
		values[i + 1] = coefficients[i];
	vector = vec_from_i64(isl_local_space_get_ctx(local), values, count + 1);
	free(values);
	return isl_aff_alloc_vec(local, vector);
}

static isl_constraint *constraint_from_i64(isl_local_space *local,
	int equality, const long *coefficients, size_t count)
{
	isl_constraint *constraint = equality ?
		isl_constraint_alloc_equality(local) :
		isl_constraint_alloc_inequality(local);
	isl_size width;
	size_t i;

	if (!constraint)
		oracle_fail("allocating fixture constraint failed");
	width = isl_vec_size(constraint->v);
	if (width < 0 || (size_t)width != count)
		oracle_fail("fixture constraint width mismatch");
	for (i = 0; i < count; ++i)
		isl_int_set_si(constraint->v->el[i], coefficients[i]);
	return constraint;
}

static isl_val *val_fraction(isl_ctx *ctx, long numerator, long denominator)
{
	isl_val *left = isl_val_int_from_si(ctx, numerator);
	isl_val *right = isl_val_int_from_si(ctx, denominator);

	if (!left || !right)
		oracle_fail("allocating fixture rational failed");
	left = isl_val_div(left, right);
	if (!left)
		oracle_fail("constructing fixture rational failed");
	return left;
}

struct packet1_fixture {
	isl_id *parameter;
	isl_id *other_parameter;
	isl_id *replacement;
	isl_space *space;
	isl_local_space *local;
	isl_aff *left;
	isl_aff *right;
	isl_aff *plain_left;
	isl_aff *plain_right;
	isl_constraint *constraint;
	isl_constraint *other_constraint;
};

static struct packet1_fixture packet1_fixture_alloc(isl_ctx *ctx)
{
	struct packet1_fixture fixture;
	isl_id *x;
	isl_id *y;
	isl_id *tuple;
	isl_vec *division;
	isl_local_space *plain_local;
	const long first_division[] = { 5, 3, 2, -1, 4, -2 };
	const long second_division[] = { 7, -1, 1, 0, 0, 2, 3 };
	const long left_coefficients[] = { 7, 3, -2, 5, -4, 2, -3 };
	const long right_coefficients[] = { -11, -1, 4, 2, 3, -5, 1 };
	const long plain_left_coefficients[] = { 7, 3, -2, 5, -4 };
	const long plain_right_coefficients[] = { -11, -1, 4, 2, 3 };
	const long constraint_coefficients[] = { 9, -2, 3, 4, -5, 6, -7 };
	const long other_constraint_coefficients[] = {
		9, -2, 3, 4, -5, 6, 8
	};

	fixture.parameter = isl_id_alloc(ctx, "p", NULL);
	fixture.other_parameter = isl_id_alloc(ctx, "q", NULL);
	fixture.replacement = isl_id_alloc(ctx, "replacement", NULL);
	x = isl_id_alloc(ctx, "x", NULL);
	y = isl_id_alloc(ctx, "y", NULL);
	tuple = isl_id_alloc(ctx, "S", NULL);
	if (!fixture.parameter || !fixture.other_parameter ||
	    !fixture.replacement || !x || !y || !tuple)
		oracle_fail("allocating Packet 1 fixture IDs failed");
	fixture.space = isl_space_set_alloc(ctx, 2, 2);
	fixture.space = isl_space_set_dim_id(fixture.space, isl_dim_param, 0,
		isl_id_copy(fixture.parameter));
	fixture.space = isl_space_set_dim_id(fixture.space, isl_dim_param, 1,
		isl_id_copy(fixture.other_parameter));
	fixture.space = isl_space_set_dim_id(fixture.space, isl_dim_set, 0, x);
	fixture.space = isl_space_set_dim_id(fixture.space, isl_dim_set, 1, y);
	fixture.space = isl_space_set_tuple_id(fixture.space, isl_dim_set, tuple);
	if (!fixture.space)
		oracle_fail("constructing Packet 1 fixture space failed");
	plain_local = isl_local_space_from_space(
		isl_space_copy(fixture.space));
	fixture.plain_left = aff_from_i64(
		isl_local_space_copy(plain_local), 6,
		plain_left_coefficients,
		sizeof(plain_left_coefficients) /
			sizeof(plain_left_coefficients[0]));
	fixture.plain_right = aff_from_i64(plain_local, 10,
		plain_right_coefficients,
		sizeof(plain_right_coefficients) /
			sizeof(plain_right_coefficients[0]));
	fixture.local = isl_local_space_from_space(
		isl_space_copy(fixture.space));
	division = vec_from_i64(ctx, first_division,
		sizeof(first_division) / sizeof(first_division[0]));
	fixture.local = isl_local_space_add_div(fixture.local, division);
	division = vec_from_i64(ctx, second_division,
		sizeof(second_division) / sizeof(second_division[0]));
	fixture.local = isl_local_space_add_div(fixture.local, division);
	if (!fixture.local)
		oracle_fail("constructing Packet 1 fixture local space failed");
	fixture.left = aff_from_i64(isl_local_space_copy(fixture.local), 6,
		left_coefficients,
		sizeof(left_coefficients) / sizeof(left_coefficients[0]));
	fixture.right = aff_from_i64(isl_local_space_copy(fixture.local), 10,
		right_coefficients,
		sizeof(right_coefficients) / sizeof(right_coefficients[0]));
	fixture.constraint = constraint_from_i64(
		isl_local_space_copy(fixture.local), 0, constraint_coefficients,
		sizeof(constraint_coefficients) /
			sizeof(constraint_coefficients[0]));
	fixture.other_constraint = constraint_from_i64(
		isl_local_space_copy(fixture.local), 0,
		other_constraint_coefficients,
		sizeof(other_constraint_coefficients) /
			sizeof(other_constraint_coefficients[0]));
	if (!fixture.left || !fixture.right || !fixture.plain_left ||
	    !fixture.plain_right || !fixture.constraint ||
	    !fixture.other_constraint)
		oracle_fail("constructing Packet 1 affine fixture failed");
	return fixture;
}

static void packet1_fixture_free(struct packet1_fixture *fixture)
{
	isl_constraint_free(fixture->other_constraint);
	isl_constraint_free(fixture->constraint);
	isl_aff_free(fixture->plain_right);
	isl_aff_free(fixture->plain_left);
	isl_aff_free(fixture->right);
	isl_aff_free(fixture->left);
	isl_local_space_free(fixture->local);
	isl_space_free(fixture->space);
	isl_id_free(fixture->replacement);
	isl_id_free(fixture->other_parameter);
	isl_id_free(fixture->parameter);
}

static isl_space *packet1_alignment_model(
	const struct packet1_fixture *fixture)
{
	isl_ctx *ctx = isl_space_get_ctx(fixture->space);
	isl_space *space = isl_space_params_alloc(ctx, 3);
	isl_id *r = isl_id_alloc(ctx, "r", NULL);

	space = isl_space_set_dim_id(space, isl_dim_param, 0,
		isl_id_copy(fixture->other_parameter));
	space = isl_space_set_dim_id(space, isl_dim_param, 1,
		isl_id_copy(fixture->parameter));
	space = isl_space_set_dim_id(space, isl_dim_param, 2, r);
	if (!space)
		oracle_fail("constructing Packet 1 alignment model failed");
	return space;
}

static isl_aff *packet1_nested_aff(isl_ctx *ctx,
	const struct packet1_fixture *fixture)
{
	isl_space *space = isl_space_alloc(ctx, 2, 1, 1);
	isl_id *domain = isl_id_alloc(ctx, "A", NULL);
	isl_id *range = isl_id_alloc(ctx, "B", NULL);
	isl_id *a = isl_id_alloc(ctx, "a", NULL);
	isl_id *b = isl_id_alloc(ctx, "b", NULL);
	isl_local_space *local;
	const long coefficients[] = { 5, 2, -1, 7, -4 };
	isl_aff *affine;

	if (!space || !domain || !range || !a || !b)
		oracle_fail("allocating nested affine fixture failed");
	space = isl_space_set_dim_id(space, isl_dim_param, 0,
		isl_id_copy(fixture->parameter));
	space = isl_space_set_dim_id(space, isl_dim_param, 1,
		isl_id_copy(fixture->other_parameter));
	space = isl_space_set_tuple_id(space, isl_dim_in, domain);
	space = isl_space_set_tuple_id(space, isl_dim_out, range);
	space = isl_space_set_dim_id(space, isl_dim_in, 0, a);
	space = isl_space_set_dim_id(space, isl_dim_out, 0, b);
	space = isl_space_wrap(space);
	local = isl_local_space_from_space(space);
	affine = aff_from_i64(local, 3, coefficients,
		sizeof(coefficients) / sizeof(coefficients[0]));
	if (!affine)
		oracle_fail("constructing nested affine fixture failed");
	return affine;
}

static isl_point *packet1_point(const struct packet1_fixture *fixture)
{
	isl_ctx *ctx = isl_space_get_ctx(fixture->space);
	isl_point *point = isl_point_zero(isl_space_copy(fixture->space));

	point = isl_point_set_coordinate_val(point, isl_dim_param, 0,
		isl_val_int_from_si(ctx, 2));
	point = isl_point_set_coordinate_val(point, isl_dim_param, 1,
		isl_val_int_from_si(ctx, -1));
	point = isl_point_set_coordinate_val(point, isl_dim_set, 0,
		isl_val_int_from_si(ctx, 3));
	point = isl_point_set_coordinate_val(point, isl_dim_set, 1,
		isl_val_int_from_si(ctx, 5));
	if (!point)
		oracle_fail("constructing Packet 1 point failed");
	return point;
}

static void run_packet1(isl_ctx *ctx,
	const struct checklist_case *packet_case)
{
	if (packet_case->packet != 1 || packet_case->has_relation_fixture)
		parse_fail("Packet 1 checklist dispatch mismatch");

	struct packet1_fixture fixture = packet1_fixture_alloc(ctx);

#define REQUIRE_PACKET1_CASE(symbol_value, item_value) do { \
	if (strcmp(packet_case->symbol, (symbol_value)) != 0 || \
	    strcmp(packet_case->item, (item_value)) != 0) \
		parse_fail("Packet 1 case discriminator mismatch"); \
} while (0)
#define EMIT_AFF(expression) do { \
	isl_aff *result_ = (expression); \
	if (!result_) oracle_fail("Packet 1 affine operation failed"); \
	write_packet1_affine(packet_case, result_); \
	isl_aff_free(result_); \
} while (0)
#define EMIT_CONSTRAINT(expression) do { \
	isl_constraint *result_ = (expression); \
	if (!result_) oracle_fail("Packet 1 constraint operation failed"); \
	write_packet1_constraint(packet_case, result_); \
	isl_constraint_free(result_); \
} while (0)
#define EMIT_SPACE(expression) do { \
	isl_space *result_ = (expression); \
	if (!result_) oracle_fail("Packet 1 space operation failed"); \
	write_packet1_space(packet_case, result_); \
	isl_space_free(result_); \
} while (0)
#define EMIT_LOCAL_SPACE(expression) do { \
	isl_local_space *result_ = (expression); \
	if (!result_) oracle_fail("Packet 1 local-space operation failed"); \
	write_packet1_local_space(packet_case, result_); \
	isl_local_space_free(result_); \
} while (0)
#define EMIT_VALUE(expression) do { \
	isl_val *result_ = (expression); \
	if (!result_) oracle_fail("Packet 1 value operation failed"); \
	write_packet1_value(packet_case, result_); \
	isl_val_free(result_); \
} while (0)
#define EMIT_BOOL(expression) do { \
	int result_ = (int)(expression); \
	if (result_ < 0) oracle_fail("Packet 1 predicate failed"); \
	write_packet1_bool(packet_case, result_ == 1); \
} while (0)
#define EMIT_COUNT(expression) do { \
	isl_size result_ = (expression); \
	if (result_ < 0) oracle_fail("Packet 1 dimension query failed"); \
	write_packet1_count(packet_case, (size_t)result_); \
} while (0)
#define EMIT_ORDERING(expression) do { \
	int result_ = (expression); \
	write_packet1_ordering(packet_case, result_); \
} while (0)
#define EMIT_SET(expression) do { \
	isl_set *result_ = (expression); \
	if (!result_) oracle_fail("Packet 1 set operation failed"); \
	write_packet1_relation(packet_case, (isl_map *)result_); \
	isl_set_free(result_); \
} while (0)
#define EMIT_BASIC_SET(expression) do { \
	isl_basic_set *basic_ = (expression); \
	isl_set *result_; \
	if (!basic_) oracle_fail("Packet 1 basic-set operation failed"); \
	result_ = isl_set_from_basic_set(basic_); \
	if (!result_) oracle_fail("wrapping Packet 1 basic set failed"); \
	write_packet1_relation(packet_case, (isl_map *)result_); \
	isl_set_free(result_); \
} while (0)
#define EMIT_BASIC_MAP(expression) do { \
	isl_basic_map *basic_ = (expression); \
	isl_map *result_; \
	if (!basic_) oracle_fail("Packet 1 basic-map operation failed"); \
	result_ = isl_map_from_basic_map(basic_); \
	if (!result_) oracle_fail("wrapping Packet 1 basic map failed"); \
	write_packet1_relation(packet_case, result_); \
	isl_map_free(result_); \
} while (0)

	switch (packet_case->scenario) {
	case 0:
		REQUIRE_PACKET1_CASE("isl_aff_add", "add");
		EMIT_AFF(isl_aff_add(isl_aff_copy(fixture.left),
			isl_aff_copy(fixture.right)));
		break;
	case 1:
		REQUIRE_PACKET1_CASE("isl_aff_add_coefficient_val",
			"add_coefficient");
		EMIT_AFF(isl_aff_add_coefficient_val(
			isl_aff_copy(fixture.left), isl_dim_in, 1,
			val_fraction(ctx, -9, 13)));
		break;
	case 2:
		REQUIRE_PACKET1_CASE("isl_aff_add_constant_val", "add_constant");
		EMIT_AFF(isl_aff_add_constant_val(
			isl_aff_copy(fixture.left), val_fraction(ctx, 5, 7)));
		break;
	case 3:
		REQUIRE_PACKET1_CASE("isl_aff_add_dims", "add_params");
		EMIT_AFF(isl_aff_add_dims(isl_aff_copy(fixture.left),
			isl_dim_param, 2));
		break;
	case 4:
		REQUIRE_PACKET1_CASE("isl_aff_add_dims", "add_domain_dims");
		EMIT_AFF(isl_aff_add_dims(isl_aff_copy(fixture.left),
			isl_dim_in, 2));
		break;
	case 5:
		REQUIRE_PACKET1_CASE("isl_aff_add_dims", "add_local_divs");
		EMIT_AFF(isl_aff_add_dims(isl_aff_copy(fixture.left),
			isl_dim_div, 2));
		break;
	case 6:
		REQUIRE_PACKET1_CASE("isl_aff_align_params", "align_params");
		EMIT_AFF(isl_aff_align_params(isl_aff_copy(fixture.left),
			packet1_alignment_model(&fixture)));
		break;
	case 7:
		REQUIRE_PACKET1_CASE("isl_aff_ceil", "ceil");
		EMIT_AFF(isl_aff_ceil(isl_aff_copy(fixture.left)));
		break;
	case 8:
		REQUIRE_PACKET1_CASE("isl_aff_coefficient_sgn",
			"coefficient_sign");
		EMIT_ORDERING(isl_aff_coefficient_sgn(fixture.left,
			isl_dim_param, 1));
		break;
	case 9:
		REQUIRE_PACKET1_CASE("isl_aff_dim", "dim");
		EMIT_COUNT(isl_aff_dim(fixture.left, isl_dim_div));
		break;
	case 10:
		REQUIRE_PACKET1_CASE("isl_aff_dim", "total_dim");
		EMIT_COUNT(isl_aff_dim(fixture.left, isl_dim_all));
		break;
	case 11:
		REQUIRE_PACKET1_CASE("isl_aff_div", "div");
		EMIT_AFF(isl_aff_div(isl_aff_copy(fixture.left),
			isl_aff_val_on_domain(isl_local_space_copy(fixture.local),
				val_fraction(ctx, -3, 4))));
		break;
	case 12:
		REQUIRE_PACKET1_CASE("isl_aff_domain_reverse",
			"domain_reverse");
		EMIT_AFF(isl_aff_domain_reverse(
			packet1_nested_aff(ctx, &fixture)));
		break;
	case 13:
		REQUIRE_PACKET1_CASE("isl_aff_drop_dims", "drop_params");
		EMIT_AFF(isl_aff_drop_dims(isl_aff_copy(fixture.left),
			isl_dim_param, 0, 1));
		break;
	case 14:
		REQUIRE_PACKET1_CASE("isl_aff_drop_dims", "drop_domain_dims");
		EMIT_AFF(isl_aff_drop_dims(isl_aff_copy(fixture.left),
			isl_dim_in, 0, 1));
		break;
	case 15:
		REQUIRE_PACKET1_CASE("isl_aff_drop_dims", "drop_local_divs");
		EMIT_AFF(isl_aff_drop_dims(isl_aff_copy(fixture.left),
			isl_dim_div, 0, 1));
		break;
	case 16:
		REQUIRE_PACKET1_CASE("isl_aff_eq_set", "eq_set");
		EMIT_SET(isl_aff_eq_set(isl_aff_copy(fixture.plain_left),
			isl_aff_copy(fixture.plain_right)));
		break;
	case 17:
		REQUIRE_PACKET1_CASE("isl_aff_eval", "eval");
		EMIT_VALUE(isl_aff_eval(isl_aff_copy(fixture.left),
			packet1_point(&fixture)));
		break;
	case 18: {
		int result;
		REQUIRE_PACKET1_CASE("isl_aff_find_dim_by_name",
			"find_dim_by_name");
		result = isl_aff_find_dim_by_name(fixture.left, isl_dim_in,
			"y");
		if (result < 0)
			oracle_fail("isl_aff_find_dim_by_name failed");
		write_packet1_index(packet_case, result);
		break;
	}
	case 19:
		REQUIRE_PACKET1_CASE("isl_aff_floor", "floor");
		EMIT_AFF(isl_aff_floor(isl_aff_copy(fixture.left)));
		break;
	case 20:
		REQUIRE_PACKET1_CASE("isl_aff_ge_set", "ge_set");
		EMIT_SET(isl_aff_ge_set(isl_aff_copy(fixture.plain_left),
			isl_aff_copy(fixture.plain_right)));
		break;
	case 21:
		REQUIRE_PACKET1_CASE("isl_aff_get_coefficient_val",
			"coefficient");
		EMIT_VALUE(isl_aff_get_coefficient_val(fixture.left,
			isl_dim_div, 1));
		break;
	case 22:
		REQUIRE_PACKET1_CASE("isl_aff_get_constant_val", "constant");
		EMIT_VALUE(isl_aff_get_constant_val(fixture.left));
		break;
	case 23:
		REQUIRE_PACKET1_CASE("isl_aff_get_ctx", "ctx");
		write_packet1_bool(packet_case,
			isl_aff_get_ctx(fixture.left) == ctx);
		break;
	case 24:
		REQUIRE_PACKET1_CASE("isl_aff_get_denominator_val",
			"denominator");
		EMIT_VALUE(isl_aff_get_denominator_val(fixture.left));
		break;
	case 25:
		REQUIRE_PACKET1_CASE("isl_aff_get_dim_name", "dim_name");
		write_packet1_text(packet_case,
			isl_aff_get_dim_name(fixture.left, isl_dim_in, 0));
		break;
	case 26:
		REQUIRE_PACKET1_CASE("isl_aff_get_div", "local_div");
		EMIT_AFF(isl_aff_get_div(fixture.left, 1));
		break;
	case 27:
		REQUIRE_PACKET1_CASE("isl_aff_get_domain_local_space",
			"local_space");
		EMIT_LOCAL_SPACE(
			isl_aff_get_domain_local_space(fixture.left));
		break;
	case 28:
		REQUIRE_PACKET1_CASE("isl_aff_get_domain_space",
			"domain_space");
		EMIT_SPACE(isl_aff_get_domain_space(fixture.left));
		break;
	case 29:
		REQUIRE_PACKET1_CASE("isl_aff_get_local_space",
			"function_local_space");
		EMIT_LOCAL_SPACE(isl_aff_get_local_space(fixture.left));
		break;
	case 30:
		REQUIRE_PACKET1_CASE("isl_aff_get_space", "function_space");
		EMIT_SPACE(isl_aff_get_space(fixture.left));
		break;
	case 31:
		REQUIRE_PACKET1_CASE("isl_aff_gt_set", "gt_set");
		EMIT_SET(isl_aff_gt_set(isl_aff_copy(fixture.plain_left),
			isl_aff_copy(fixture.plain_right)));
		break;
	case 32:
		REQUIRE_PACKET1_CASE("isl_aff_insert_dims", "insert_params");
		EMIT_AFF(isl_aff_insert_dims(isl_aff_copy(fixture.left),
			isl_dim_param, 1, 2));
		break;
	case 33:
		REQUIRE_PACKET1_CASE("isl_aff_insert_dims",
			"insert_domain_dims");
		EMIT_AFF(isl_aff_insert_dims(isl_aff_copy(fixture.left),
			isl_dim_in, 1, 2));
		break;
	case 34:
		REQUIRE_PACKET1_CASE("isl_aff_insert_dims",
			"insert_local_divs");
		EMIT_AFF(isl_aff_insert_dims(isl_aff_copy(fixture.left),
			isl_dim_div, 1, 2));
		break;
	case 35:
		REQUIRE_PACKET1_CASE("isl_aff_involves_dims", "involves_dims");
		EMIT_BOOL(isl_aff_involves_dims(fixture.left, isl_dim_in,
			0, 2));
		break;
	case 36:
		REQUIRE_PACKET1_CASE("isl_aff_involves_locals",
			"involves_locals");
		EMIT_BOOL(isl_aff_involves_locals(fixture.left));
		break;
	case 37: {
		isl_aff *constant;
		REQUIRE_PACKET1_CASE("isl_aff_is_cst", "is_constant");
		constant = isl_aff_val_on_domain(
			isl_local_space_copy(fixture.local),
			isl_val_int_from_si(ctx, 7));
		if (!constant)
			oracle_fail("constructing constant affine failed");
		EMIT_BOOL(isl_aff_is_cst(constant));
		isl_aff_free(constant);
		break;
	}
	case 38: {
		isl_aff *nan;
		REQUIRE_PACKET1_CASE("isl_aff_is_nan", "is_nan");
		nan = isl_aff_nan_on_domain(
			isl_local_space_copy(fixture.local));
		if (!nan)
			oracle_fail("constructing NaN affine failed");
		EMIT_BOOL(isl_aff_is_nan(nan));
		isl_aff_free(nan);
		break;
	}
	case 39:
		REQUIRE_PACKET1_CASE("isl_aff_le_set", "le_set");
		EMIT_SET(isl_aff_le_set(isl_aff_copy(fixture.plain_left),
			isl_aff_copy(fixture.plain_right)));
		break;
	case 40:
		REQUIRE_PACKET1_CASE("isl_aff_lt_set", "lt_set");
		EMIT_SET(isl_aff_lt_set(isl_aff_copy(fixture.plain_left),
			isl_aff_copy(fixture.plain_right)));
		break;
	case 41:
		REQUIRE_PACKET1_CASE("isl_aff_mod_val", "mod_floor");
		EMIT_AFF(isl_aff_mod_val(isl_aff_copy(fixture.left),
			isl_val_int_from_si(ctx, 5)));
		break;
	case 42:
		REQUIRE_PACKET1_CASE("isl_aff_move_dims",
			"move_params_to_domain");
		EMIT_AFF(isl_aff_move_dims(isl_aff_copy(fixture.left),
			isl_dim_in, 1, isl_dim_param, 0, 1));
		break;
	case 43:
		REQUIRE_PACKET1_CASE("isl_aff_move_dims",
			"move_domain_to_params");
		EMIT_AFF(isl_aff_move_dims(isl_aff_copy(fixture.left),
			isl_dim_param, 1, isl_dim_in, 0, 1));
		break;
	case 44:
		REQUIRE_PACKET1_CASE("isl_aff_mul", "mul");
		EMIT_AFF(isl_aff_mul(isl_aff_copy(fixture.left),
			isl_aff_val_on_domain(isl_local_space_copy(fixture.local),
				val_fraction(ctx, 2, 3))));
		break;
	case 45:
		REQUIRE_PACKET1_CASE("isl_aff_nan_on_domain", "nan_on_domain");
		EMIT_AFF(isl_aff_nan_on_domain(
			isl_local_space_copy(fixture.local)));
		break;
	case 46:
		REQUIRE_PACKET1_CASE("isl_aff_ne_set", "ne_set");
		EMIT_SET(isl_aff_ne_set(isl_aff_copy(fixture.plain_left),
			isl_aff_copy(fixture.plain_right)));
		break;
	case 47:
		REQUIRE_PACKET1_CASE("isl_aff_neg", "neg");
		EMIT_AFF(isl_aff_neg(isl_aff_copy(fixture.left)));
		break;
	case 48:
		REQUIRE_PACKET1_CASE("isl_aff_neg", "Neg::neg");
		EMIT_AFF(isl_aff_neg(isl_aff_copy(fixture.left)));
		break;
	case 49:
		REQUIRE_PACKET1_CASE("isl_aff_param_on_domain_space_id",
			"param_on_domain");
		EMIT_AFF(isl_aff_param_on_domain_space_id(
			isl_space_copy(fixture.space),
			isl_id_copy(fixture.parameter)));
		break;
	case 50:
		REQUIRE_PACKET1_CASE("isl_aff_plain_is_equal",
			"plain_is_equal");
		EMIT_BOOL(isl_aff_plain_is_equal(fixture.left, fixture.left));
		break;
	case 51: {
		isl_aff *zero;
		REQUIRE_PACKET1_CASE("isl_aff_plain_is_zero",
			"plain_is_zero");
		zero = isl_aff_zero_on_domain(
			isl_local_space_copy(fixture.local));
		if (!zero)
			oracle_fail("constructing zero affine failed");
		EMIT_BOOL(isl_aff_plain_is_zero(zero));
		isl_aff_free(zero);
		break;
	}
	case 52:
		REQUIRE_PACKET1_CASE("isl_aff_scale_down_val", "scale_down");
		EMIT_AFF(isl_aff_scale_down_val(isl_aff_copy(fixture.left),
			val_fraction(ctx, 7, 11)));
		break;
	case 53:
		REQUIRE_PACKET1_CASE("isl_aff_scale_val", "scale");
		EMIT_AFF(isl_aff_scale_val(isl_aff_copy(fixture.left),
			val_fraction(ctx, -7, 11)));
		break;
	case 54:
		REQUIRE_PACKET1_CASE("isl_aff_set_coefficient_val",
			"set_coefficient");
		EMIT_AFF(isl_aff_set_coefficient_val(
			isl_aff_copy(fixture.left), isl_dim_in, 1,
			val_fraction(ctx, -9, 13)));
		break;
	case 55:
		REQUIRE_PACKET1_CASE("isl_aff_set_constant_val",
			"set_constant");
		EMIT_AFF(isl_aff_set_constant_val(isl_aff_copy(fixture.left),
			val_fraction(ctx, 5, 7)));
		break;
	case 56:
		REQUIRE_PACKET1_CASE("isl_aff_set_dim_id", "set_dim_id");
		EMIT_AFF(isl_aff_set_dim_id(isl_aff_copy(fixture.left),
			isl_dim_in, 0, isl_id_copy(fixture.replacement)));
		break;
	case 57:
		REQUIRE_PACKET1_CASE("isl_aff_set_dim_name", "set_dim_name");
		EMIT_AFF(isl_aff_set_dim_name(isl_aff_copy(fixture.left),
			isl_dim_in, 0, "renamed"));
		break;
	case 58:
		REQUIRE_PACKET1_CASE("isl_aff_set_tuple_id",
			"set_domain_tuple_id");
		EMIT_AFF(isl_aff_set_tuple_id(isl_aff_copy(fixture.left),
			isl_dim_in, isl_id_copy(fixture.replacement)));
		break;
	case 59:
		REQUIRE_PACKET1_CASE("isl_aff_sub", "sub");
		EMIT_AFF(isl_aff_sub(isl_aff_copy(fixture.left),
			isl_aff_copy(fixture.right)));
		break;
	case 60:
		REQUIRE_PACKET1_CASE("isl_aff_val_on_domain",
			"constant_on_domain");
		EMIT_AFF(isl_aff_val_on_domain(
			isl_local_space_copy(fixture.local),
			val_fraction(ctx, -7, 11)));
		break;
	case 61:
		REQUIRE_PACKET1_CASE("isl_aff_var_on_domain",
			"variable_on_domain");
		EMIT_AFF(isl_aff_var_on_domain(
			isl_local_space_copy(fixture.local), isl_dim_div, 1));
		break;
	case 62:
		REQUIRE_PACKET1_CASE("isl_aff_zero_on_domain",
			"zero_on_domain");
		EMIT_AFF(isl_aff_zero_on_domain(
			isl_local_space_copy(fixture.local)));
		break;
	case 63:
		REQUIRE_PACKET1_CASE("isl_basic_map_from_aff",
			"try_into_basic_map");
		EMIT_BASIC_MAP(isl_basic_map_from_aff(
			isl_aff_copy(fixture.plain_left)));
		break;
	case 64:
		REQUIRE_PACKET1_CASE("isl_constraint_alloc_equality",
			"equality");
		EMIT_CONSTRAINT(isl_constraint_alloc_equality(
			isl_local_space_copy(fixture.local)));
		break;
	case 65:
		REQUIRE_PACKET1_CASE("isl_constraint_alloc_inequality",
			"inequality");
		EMIT_CONSTRAINT(isl_constraint_alloc_inequality(
			isl_local_space_copy(fixture.local)));
		break;
	case 66:
		REQUIRE_PACKET1_CASE("isl_constraint_cmp_last_non_zero",
			"cmp_last_non_zero");
		EMIT_ORDERING(isl_constraint_cmp_last_non_zero(
			fixture.constraint, fixture.other_constraint));
		break;
	case 67:
		REQUIRE_PACKET1_CASE("isl_constraint_dim", "dim");
		EMIT_COUNT(isl_constraint_dim(fixture.constraint,
			isl_dim_div));
		break;
	case 68:
		REQUIRE_PACKET1_CASE("isl_constraint_dim", "total_dim");
		EMIT_COUNT(isl_constraint_dim(fixture.constraint,
			isl_dim_all));
		break;
	case 69:
		REQUIRE_PACKET1_CASE("isl_constraint_get_aff", "aff");
		EMIT_AFF(isl_constraint_get_aff(fixture.constraint));
		break;
	case 70:
		REQUIRE_PACKET1_CASE("isl_constraint_get_bound", "bound");
		EMIT_AFF(isl_constraint_get_bound(fixture.constraint,
			isl_dim_set, 0));
		break;
	case 71:
		REQUIRE_PACKET1_CASE("isl_constraint_get_coefficient_val",
			"coefficient");
		EMIT_VALUE(isl_constraint_get_coefficient_val(
			fixture.constraint, isl_dim_div, 1));
		break;
	case 72:
		REQUIRE_PACKET1_CASE("isl_constraint_get_constant_val",
			"constant");
		EMIT_VALUE(isl_constraint_get_constant_val(
			fixture.constraint));
		break;
	case 73:
		REQUIRE_PACKET1_CASE("isl_constraint_get_ctx", "ctx");
		write_packet1_bool(packet_case,
			isl_constraint_get_ctx(fixture.constraint) == ctx);
		break;
	case 74:
		REQUIRE_PACKET1_CASE("isl_constraint_get_dim_name",
			"dim_name");
		write_packet1_text(packet_case,
			isl_constraint_get_dim_name(fixture.constraint,
				isl_dim_set, 0));
		break;
	case 75:
		REQUIRE_PACKET1_CASE("isl_constraint_get_div", "local_div");
		EMIT_AFF(isl_constraint_get_div(fixture.constraint, 1));
		break;
	case 76:
		REQUIRE_PACKET1_CASE("isl_constraint_get_local_space",
			"local_space");
		EMIT_LOCAL_SPACE(
			isl_constraint_get_local_space(fixture.constraint));
		break;
	case 77:
		REQUIRE_PACKET1_CASE("isl_constraint_get_space", "space");
		EMIT_SPACE(isl_constraint_get_space(fixture.constraint));
		break;
	case 78:
		REQUIRE_PACKET1_CASE("isl_constraint_involves_dims",
			"involves_dims");
		EMIT_BOOL(isl_constraint_involves_dims(fixture.constraint,
			isl_dim_set, 0, 2));
		break;
	case 79: {
		const long coefficients[] = { 3, 2, -1, 4, -2, -5, 0 };
		isl_constraint *div_constraint;
		REQUIRE_PACKET1_CASE("isl_constraint_is_div_constraint",
			"is_div_constraint");
		div_constraint = constraint_from_i64(
			isl_local_space_copy(fixture.local), 0, coefficients,
			sizeof(coefficients) / sizeof(coefficients[0]));
		EMIT_BOOL(isl_constraint_is_div_constraint(div_constraint));
		isl_constraint_free(div_constraint);
		break;
	}
	case 80:
		REQUIRE_PACKET1_CASE("isl_constraint_is_equal", "is_equal");
		EMIT_BOOL(isl_constraint_is_equal(fixture.constraint,
			fixture.constraint));
		break;
	case 81: {
		const long coefficients[] = { 9, -2, 3, 4, -5, 6, -7 };
		isl_constraint *equality;
		REQUIRE_PACKET1_CASE("isl_constraint_is_equality",
			"is_equality");
		equality = constraint_from_i64(
			isl_local_space_copy(fixture.local), 1, coefficients,
			sizeof(coefficients) / sizeof(coefficients[0]));
		EMIT_BOOL(isl_constraint_is_equality(equality));
		isl_constraint_free(equality);
		break;
	}
	case 82:
		REQUIRE_PACKET1_CASE("isl_constraint_is_lower_bound",
			"is_lower_bound");
		EMIT_BOOL(isl_constraint_is_lower_bound(fixture.constraint,
			isl_dim_set, 0));
		break;
	case 83:
		REQUIRE_PACKET1_CASE("isl_constraint_is_upper_bound",
			"is_upper_bound");
		EMIT_BOOL(isl_constraint_is_upper_bound(fixture.constraint,
			isl_dim_set, 1));
		break;
	case 84:
		REQUIRE_PACKET1_CASE("isl_constraint_negate", "negate");
		EMIT_CONSTRAINT(isl_constraint_negate(
			isl_constraint_copy(fixture.constraint)));
		break;
	case 85:
		REQUIRE_PACKET1_CASE("isl_constraint_plain_cmp", "plain_cmp");
		EMIT_ORDERING(isl_constraint_plain_cmp(fixture.constraint,
			fixture.other_constraint));
		break;
	case 86:
		REQUIRE_PACKET1_CASE("isl_constraint_set_coefficient_val",
			"set_coefficient");
		EMIT_CONSTRAINT(isl_constraint_set_coefficient_val(
			isl_constraint_copy(fixture.constraint), isl_dim_set, 1,
			isl_val_int_from_si(ctx, -13)));
		break;
	case 87:
		REQUIRE_PACKET1_CASE("isl_constraint_set_constant_val",
			"set_constant");
		EMIT_CONSTRAINT(isl_constraint_set_constant_val(
			isl_constraint_copy(fixture.constraint),
			isl_val_int_from_si(ctx, 17)));
		break;
	case 88:
		REQUIRE_PACKET1_CASE("isl_equality_from_aff",
			"equality_from_aff");
		EMIT_CONSTRAINT(isl_equality_from_aff(
			isl_aff_copy(fixture.left)));
		break;
	case 89:
		REQUIRE_PACKET1_CASE("isl_inequality_from_aff",
			"inequality_from_aff");
		EMIT_CONSTRAINT(isl_inequality_from_aff(
			isl_aff_copy(fixture.left)));
		break;
	default:
		parse_fail("unknown Packet 1 scenario");
	}

#undef EMIT_BASIC_MAP
#undef EMIT_BASIC_SET
#undef EMIT_SET
#undef EMIT_ORDERING
#undef EMIT_COUNT
#undef EMIT_BOOL
#undef EMIT_VALUE
#undef EMIT_LOCAL_SPACE
#undef EMIT_SPACE
#undef EMIT_CONSTRAINT
#undef EMIT_AFF
#undef REQUIRE_PACKET1_CASE

	packet1_fixture_free(&fixture);
}

static isl_space *packet2_map_space(isl_ctx *ctx,
	enum packet2_fixture_kind kind)
{
	isl_space *space;

	switch (kind) {
	case PACKET2_ZERO:
		space = isl_space_alloc(ctx, 0, 0, 0);
		break;
	case PACKET2_METADATA:
		space = isl_space_alloc(ctx, 1, 2, 3);
		space = isl_space_set_dim_id(space, isl_dim_param, 0,
			isl_id_alloc(ctx, "meta-p", NULL));
		space = isl_space_set_tuple_name(space, isl_dim_in, "Input");
		space = isl_space_set_tuple_id(space, isl_dim_out,
			isl_id_alloc(ctx, "OutputId", NULL));
		space = isl_space_set_dim_name(space, isl_dim_in, 0, "i");
		space = isl_space_set_dim_id(space, isl_dim_in, 1,
			isl_id_alloc(ctx, "j-id", NULL));
		space = isl_space_set_dim_name(space, isl_dim_out, 0, "o0");
		space = isl_space_set_dim_id(space, isl_dim_out, 1,
			isl_id_alloc(ctx, "o1-id", NULL));
		break;
	case PACKET2_NAMED_PARAMS:
		space = isl_space_alloc(ctx, 2, 1, 2);
		space = isl_space_set_dim_id(space, isl_dim_param, 0,
			isl_id_alloc(ctx, "align-b", NULL));
		space = isl_space_set_dim_id(space, isl_dim_param, 1,
			isl_id_alloc(ctx, "align-a", NULL));
		space = isl_space_set_tuple_name(space, isl_dim_in,
			"NamedInput");
		space = isl_space_set_tuple_name(space, isl_dim_out,
			"NamedOutput");
		break;
	case PACKET2_UNUSED_PARAMS:
		space = isl_space_alloc(ctx, 2, 1, 1);
		space = isl_space_set_dim_id(space, isl_dim_param, 0,
			isl_id_alloc(ctx, "unused", NULL));
		space = isl_space_set_dim_id(space, isl_dim_param, 1,
			isl_id_alloc(ctx, "used", NULL));
		break;
	case PACKET2_KNOWN_DIVS:
	case PACKET2_MIXED_DIVS:
	case PACKET2_COMPUTABLE_DIVS:
		space = isl_space_alloc(ctx, 1, 2, 1);
		space = isl_space_set_dim_id(space, isl_dim_param, 0,
			isl_id_alloc(ctx, "div-p", NULL));
		space = isl_space_set_dim_name(space, isl_dim_in, 0,
			"div-i0");
		space = isl_space_set_dim_name(space, isl_dim_in, 1,
			"div-i1");
		space = isl_space_set_dim_name(space, isl_dim_out, 0,
			"div-o");
		break;
	case PACKET2_ASYMMETRIC:
		space = isl_space_alloc(ctx, 1, 1, 2);
		space = isl_space_set_dim_id(space, isl_dim_param, 0,
			isl_id_alloc(ctx, "asym-p", NULL));
		space = isl_space_set_tuple_id(space, isl_dim_in,
			isl_id_alloc(ctx, "AsymDomain", NULL));
		space = isl_space_set_tuple_name(space, isl_dim_out,
			"AsymRange");
		space = isl_space_set_dim_name(space, isl_dim_in, 0,
			"source");
		space = isl_space_set_dim_name(space, isl_dim_out, 0,
			"first");
		space = isl_space_set_dim_id(space, isl_dim_out, 1,
			isl_id_alloc(ctx, "second-id", NULL));
		break;
	case PACKET2_ROWS:
	case PACKET2_EQUALITIES:
	case PACKET2_REDUNDANCIES:
	case PACKET2_RATIONAL:
	case PACKET2_UNION:
		space = isl_space_alloc(ctx, 0, 1, 1);
		break;
	default:
		parse_fail("Packet 2 fixture is not map-shaped");
	}
	if (!space)
		oracle_fail("constructing Packet 2 map space failed");
	return space;
}

static isl_space *packet2_set_space(isl_ctx *ctx,
	enum packet2_fixture_kind kind)
{
	isl_space *space;

	switch (kind) {
	case PACKET2_ZERO:
		space = isl_space_set_alloc(ctx, 0, 0);
		break;
	case PACKET2_PARAMETER_ONLY:
		space = isl_space_set_alloc(ctx, 2, 0);
		space = isl_space_set_dim_id(space, isl_dim_param, 0,
			isl_id_alloc(ctx, "only-p", NULL));
		space = isl_space_set_dim_id(space, isl_dim_param, 1,
			isl_id_alloc(ctx, "only-q", NULL));
		space = isl_space_set_tuple_name(space, isl_dim_set,
			"ParameterOnly");
		break;
	case PACKET2_METADATA:
		space = isl_space_set_alloc(ctx, 1, 2);
		space = isl_space_set_dim_id(space, isl_dim_param, 0,
			isl_id_alloc(ctx, "set-meta-p", NULL));
		space = isl_space_set_tuple_id(space, isl_dim_set,
			isl_id_alloc(ctx, "SetMetadata", NULL));
		space = isl_space_set_dim_name(space, isl_dim_set, 0, "sx");
		space = isl_space_set_dim_id(space, isl_dim_set, 1,
			isl_id_alloc(ctx, "sy-id", NULL));
		break;
	case PACKET2_NAMED_PARAMS:
		space = isl_space_set_alloc(ctx, 2, 1);
		space = isl_space_set_dim_id(space, isl_dim_param, 0,
			isl_id_alloc(ctx, "align-b", NULL));
		space = isl_space_set_dim_id(space, isl_dim_param, 1,
			isl_id_alloc(ctx, "align-a", NULL));
		space = isl_space_set_tuple_name(space, isl_dim_set,
			"NamedSet");
		break;
	case PACKET2_UNUSED_PARAMS:
		space = isl_space_set_alloc(ctx, 2, 1);
		space = isl_space_set_dim_id(space, isl_dim_param, 0,
			isl_id_alloc(ctx, "unused", NULL));
		space = isl_space_set_dim_id(space, isl_dim_param, 1,
			isl_id_alloc(ctx, "used", NULL));
		break;
	case PACKET2_MODULO_DIVS:
		space = isl_space_set_alloc(ctx, 0, 3);
		break;
	case PACKET2_KNOWN_DIVS:
	case PACKET2_MIXED_DIVS:
	case PACKET2_COMPUTABLE_DIVS:
		space = isl_space_set_alloc(ctx, 1, 2);
		space = isl_space_set_dim_id(space, isl_dim_param, 0,
			isl_id_alloc(ctx, "div-p", NULL));
		space = isl_space_set_dim_name(space, isl_dim_set, 0,
			"div-s0");
		space = isl_space_set_dim_name(space, isl_dim_set, 1,
			"div-s1");
		break;
	case PACKET2_ROWS:
	case PACKET2_CONTRADICTION:
	case PACKET2_TAUTOLOGY:
	case PACKET2_EQUALITIES:
	case PACKET2_REDUNDANCIES:
	case PACKET2_RATIONAL:
	case PACKET2_PLAIN_PAIR:
		space = isl_space_set_alloc(ctx, 0, 1);
		break;
	default:
		parse_fail("Packet 2 fixture is not set-shaped");
	}
	if (!space)
		oracle_fail("constructing Packet 2 set space failed");
	return space;
}

static isl_basic_map *packet2_add_map_row(isl_basic_map *basic,
	int equality, const long *coefficients, size_t count)
{
	isl_local_space *local = isl_basic_map_get_local_space(basic);
	isl_constraint *constraint;

	if (!local)
		oracle_fail("reading Packet 2 map local space failed");
	constraint = constraint_from_i64(local, equality, coefficients, count);
	basic = isl_basic_map_add_constraint(basic, constraint);
	if (!basic)
		oracle_fail("adding Packet 2 map constraint failed");
	return basic;
}

static isl_basic_set *packet2_add_set_row(isl_basic_set *basic,
	int equality, const long *coefficients, size_t count)
{
	isl_local_space *local = isl_basic_set_get_local_space(basic);
	isl_constraint *constraint;

	if (!local)
		oracle_fail("reading Packet 2 set local space failed");
	constraint = constraint_from_i64(local, equality, coefficients, count);
	basic = isl_basic_set_add_constraint(basic, constraint);
	if (!basic)
		oracle_fail("adding Packet 2 set constraint failed");
	return basic;
}
static isl_basic_set *packet2_add_set_row_raw(isl_basic_set *basic,
	const long *coefficients, size_t count)
{
	struct oracle_basic_map_view *view;
	int row;
	size_t column;

	basic = isl_basic_set_extend_constraints(basic, 0, 1);
	if (!basic)
		oracle_fail("extending raw Packet 2 set fixture failed");
	row = isl_basic_set_alloc_inequality(basic);
	if (row < 0)
		oracle_fail("allocating raw Packet 2 set row failed");
	view = (struct oracle_basic_map_view *)basic;
	for (column = 0; column < count; ++column)
		isl_int_set_si(view->ineq[row][column], coefficients[column]);
	return basic;
}



static isl_basic_map *packet2_map_fixture(isl_ctx *ctx,
	enum packet2_fixture_kind kind)
{
	isl_space *space = packet2_map_space(ctx, kind);
	isl_basic_map *basic;
	isl_local_space *local;
	isl_vec *division;
	const long rows_eq[] = { -1, -1, 1 };
	const long rows_ineq[] = { 0, 1, 0 };
	const long zero3[] = { 0, 0, 0 };
	const long equal_left[] = { 0, -1, 1 };
	const long equal_right[] = { 0, 1, -1 };
	const long redundant_eq[] = { 0, -1, 1 };
	const long redundant_weak[] = { 0, 1, 0 };
	const long redundant_strong[] = { -1, 1, 0 };
	const long div0[] = { 2, 0, 1, 1, 0, 1 };
	const long div1[] = { 3, 1, 0, 0, 1, 0, 1 };
	const long unknown[] = { 0, 0, 0, 0, 0, 0, 0, 0 };
	const long known_row[] = { 0, 0, 0, 0, 0, 1, -1 };
	const long mixed_row[] = { 0, 0, 0, 0, 0, 1, -1, 0 };
	const long computable_row[] = { 0, 0, 0, 0, 0, 0, -1, 1 };
	const long named_row[] = { 0, 2, -3, 4, -5, 6 };
	const long unused_row[] = { 0, 0, 3, 1, -1 };
	const long rational_row[] = { -1, -2, 2 };
	const long union_row[] = { 0, -1, 1 };
	const long asymmetric_eq[] = { -1, 0, -1, 1, 0 };
	const long asymmetric_ineq[] = { 0, 0, 0, 0, 1 };

	switch (kind) {
	case PACKET2_ZERO:
	case PACKET2_METADATA:
		return isl_basic_map_universe(space);
	case PACKET2_ROWS:
		basic = isl_basic_map_universe(space);
		basic = packet2_add_map_row(basic, 1, rows_eq, 3);
		basic = packet2_add_map_row(basic, 0, rows_ineq, 3);
		basic = packet2_add_map_row(basic, 0, rows_ineq, 3);
		return packet2_add_map_row(basic, 0, zero3, 3);
	case PACKET2_EQUALITIES:
		basic = isl_basic_map_universe(space);
		basic = packet2_add_map_row(basic, 0, equal_left, 3);
		basic = packet2_add_map_row(basic, 0, equal_right, 3);
		basic = packet2_add_map_row(basic, 0, equal_left, 3);
		return packet2_add_map_row(basic, 0, zero3, 3);
	case PACKET2_REDUNDANCIES:
		basic = isl_basic_map_universe(space);
		basic = packet2_add_map_row(basic, 1, redundant_eq, 3);
		basic = packet2_add_map_row(basic, 1, redundant_eq, 3);
		basic = packet2_add_map_row(basic, 0, redundant_weak, 3);
		basic = packet2_add_map_row(basic, 0, redundant_strong, 3);
		basic = packet2_add_map_row(basic, 0, redundant_strong, 3);
		return packet2_add_map_row(basic, 0, zero3, 3);
	case PACKET2_KNOWN_DIVS:
	case PACKET2_MIXED_DIVS:
	case PACKET2_COMPUTABLE_DIVS:
		local = isl_local_space_from_space(space);
		division = vec_from_i64(ctx, div0, 6);
		local = isl_local_space_add_div(local, division);
		division = vec_from_i64(ctx, div1, 7);
		local = isl_local_space_add_div(local, division);
		if (kind != PACKET2_KNOWN_DIVS) {
			division = vec_from_i64(ctx, unknown, 8);
			local = isl_local_space_add_div(local, division);
		}
		if (!local)
			oracle_fail("constructing Packet 2 map divisions failed");
		basic = isl_basic_map_from_local_space(local);
		if (kind == PACKET2_KNOWN_DIVS)
			return packet2_add_map_row(basic, 0, known_row, 7);
		if (kind == PACKET2_MIXED_DIVS)
			return packet2_add_map_row(basic, 0, mixed_row, 8);
		return packet2_add_map_row(basic, 1, computable_row, 8);
	case PACKET2_NAMED_PARAMS:
		basic = isl_basic_map_universe(space);
		return packet2_add_map_row(basic, 0, named_row, 6);
	case PACKET2_UNUSED_PARAMS:
		basic = isl_basic_map_universe(space);
		return packet2_add_map_row(basic, 0, unused_row, 5);
	case PACKET2_RATIONAL:
		basic = isl_basic_map_universe(space);
		basic = isl_basic_map_set_rational(basic);
		return packet2_add_map_row(basic, 1, rational_row, 3);
	case PACKET2_UNION:
		basic = isl_basic_map_universe(space);
		return packet2_add_map_row(basic, 1, union_row, 3);
	case PACKET2_ASYMMETRIC:
		basic = isl_basic_map_universe(space);
		basic = packet2_add_map_row(basic, 1, asymmetric_eq, 5);
		return packet2_add_map_row(basic, 0, asymmetric_ineq, 5);
	default:
		isl_space_free(space);
		parse_fail("Packet 2 fixture has no map value");
	}
}

static isl_basic_set *packet2_set_fixture(isl_ctx *ctx,
	enum packet2_fixture_kind kind)
{
	isl_space *space = packet2_set_space(ctx, kind);
	isl_basic_set *basic;
	isl_local_space *local;
	isl_vec *division;
	const long rows_eq[] = { 0, 1 };
	const long rows_ineq[] = { 0, 1 };
	const long zero2[] = { 0, 0 };
	const long contradiction[] = { -1, 0 };
	const long equal_right[] = { 0, -1 };
	const long redundant_strong[] = { -1, 1 };
	const long div0[] = { 2, 0, 1, 1, 0 };
	const long div1[] = { 3, 1, 0, 0, 1, 1 };
	const long unknown[] = { 0, 0, 0, 0, 0, 0, 0 };
	const long known_row[] = { 0, 0, 0, 0, 1, -1 };
	const long mixed_row[] = { 0, 0, 0, 0, 1, -1, 0 };
	const long computable_row[] = { 0, 0, 0, 0, 0, -1, 1 };
	const long named_row[] = { 0, 2, -3, 4 };
	const long unused_row[] = { 0, 0, 3, 1 };
	const long rational_row[] = { -1, 2 };
	const long modulo_div[] = { 2, 0, 0, 1, 1 };
	const long modulo_lower[] = { 0, -1, 2, 0, -4 };
	const long modulo_upper[] = { 1, 1, -2, 0, 4 };
	const long modulo_y_lower[] = { 0, 0, 1, 0, 0 };
	const long modulo_y_upper[] = { 1, 0, -1, 0, 0 };

	switch (kind) {
	case PACKET2_ZERO:
	case PACKET2_PARAMETER_ONLY:
	case PACKET2_METADATA:
		return isl_basic_set_universe(space);
	case PACKET2_ROWS:
		basic = isl_basic_set_universe(space);
		basic = packet2_add_set_row(basic, 1, rows_eq, 2);
		basic = packet2_add_set_row(basic, 0, rows_ineq, 2);
		basic = packet2_add_set_row(basic, 0, rows_ineq, 2);
		return packet2_add_set_row(basic, 0, zero2, 2);
	case PACKET2_CONTRADICTION:
		basic = isl_basic_set_universe(space);
		return packet2_add_set_row(basic, 0, contradiction, 2);
	case PACKET2_TAUTOLOGY:
		basic = isl_basic_set_universe(space);
		return packet2_add_set_row(basic, 0, zero2, 2);
	case PACKET2_EQUALITIES:
		basic = isl_basic_set_universe(space);
		basic = isl_basic_set_set_rational(basic);
		basic = packet2_add_set_row(basic, 1, rational_row, 2);
		return isl_basic_set_set_integral(basic);
	case PACKET2_REDUNDANCIES:
		basic = isl_basic_set_universe(space);
		basic = packet2_add_set_row(basic, 1, rows_eq, 2);
		basic = packet2_add_set_row(basic, 1, rows_eq, 2);
		basic = packet2_add_set_row(basic, 0, rows_ineq, 2);
		basic = packet2_add_set_row(basic, 0, redundant_strong, 2);
		basic = packet2_add_set_row(basic, 0, redundant_strong, 2);
		return packet2_add_set_row(basic, 0, zero2, 2);
	case PACKET2_MODULO_DIVS:
		local = isl_local_space_from_space(space);
		division = vec_from_i64(ctx, modulo_div, 5);
		local = isl_local_space_add_div(local, division);
		if (!local)
			oracle_fail("constructing Packet 2 modulo division failed");
		basic = isl_basic_set_from_local_space(local);
		basic = packet2_add_set_row_raw(basic, modulo_lower, 5);
		basic = packet2_add_set_row_raw(basic, modulo_upper, 5);
		basic = packet2_add_set_row_raw(basic, modulo_y_lower, 5);
		return packet2_add_set_row_raw(basic, modulo_y_upper, 5);
	case PACKET2_KNOWN_DIVS:
	case PACKET2_MIXED_DIVS:
	case PACKET2_COMPUTABLE_DIVS:
		local = isl_local_space_from_space(space);
		division = vec_from_i64(ctx, div0, 5);
		local = isl_local_space_add_div(local, division);
		division = vec_from_i64(ctx, div1, 6);
		local = isl_local_space_add_div(local, division);
		if (kind != PACKET2_KNOWN_DIVS) {
			division = vec_from_i64(ctx, unknown, 7);
			local = isl_local_space_add_div(local, division);
		}
		if (!local)
			oracle_fail("constructing Packet 2 set divisions failed");
		basic = isl_basic_set_from_local_space(local);
		if (kind == PACKET2_KNOWN_DIVS) {
			basic = packet2_add_set_row(basic, 0, known_row, 6);
			return isl_basic_set_set_rational(basic);
		}
		if (kind == PACKET2_MIXED_DIVS)
			return packet2_add_set_row(basic, 0, mixed_row, 7);
		return packet2_add_set_row(basic, 1, computable_row, 7);
	case PACKET2_NAMED_PARAMS:
		basic = isl_basic_set_universe(space);
		return packet2_add_set_row(basic, 0, named_row, 4);
	case PACKET2_UNUSED_PARAMS:
		basic = isl_basic_set_universe(space);
		return packet2_add_set_row(basic, 0, unused_row, 4);
	case PACKET2_RATIONAL:
		basic = isl_basic_set_universe(space);
		basic = isl_basic_set_set_rational(basic);
		return packet2_add_set_row(basic, 1, rational_row, 2);
	case PACKET2_PLAIN_PAIR:
		basic = isl_basic_set_universe(space);
		basic = packet2_add_set_row(basic, 0, rows_ineq, 2);
		return packet2_add_set_row(basic, 0, rows_ineq, 2);
	default:
		isl_space_free(space);
		parse_fail("Packet 2 fixture has no set value");
	}
}

static isl_space *packet2_alignment_model(isl_ctx *ctx, isl_space *space)
{
	isl_space *model;
	isl_id *a;
	isl_id *b;

	b = isl_space_get_dim_id(space, isl_dim_param, 0);
	a = isl_space_get_dim_id(space, isl_dim_param, 1);
	isl_space_free(space);
	if (!a || !b)
		oracle_fail("reading Packet 2 named parameters failed");
	model = isl_space_params_alloc(ctx, 3);
	model = isl_space_set_dim_id(model, isl_dim_param, 0, a);
	model = isl_space_set_dim_id(model, isl_dim_param, 1,
		isl_id_alloc(ctx, "align-c", NULL));
	model = isl_space_set_dim_id(model, isl_dim_param, 2, b);
	if (!model)
		oracle_fail("constructing Packet 2 alignment model failed");
	return model;
}

static void packet2_map_union_pair(isl_ctx *ctx, isl_basic_map **left,
	isl_basic_map **right)
{
	isl_space *space = packet2_map_space(ctx, PACKET2_UNION);
	const long left_row[] = { 0, -1, 1 };
	const long right_row[] = { -1, -1, 1 };

	*left = isl_basic_map_universe(isl_space_copy(space));
	*right = isl_basic_map_universe(space);
	*left = packet2_add_map_row(*left, 1, left_row, 3);
	*right = packet2_add_map_row(*right, 1, right_row, 3);
}

static void packet2_set_plain_pair(isl_ctx *ctx, isl_basic_set **left,
	isl_basic_set **right)
{
	isl_space *space = packet2_set_space(ctx, PACKET2_PLAIN_PAIR);
	const long row[] = { 0, 1 };

	*left = isl_basic_set_universe(isl_space_copy(space));
	*right = isl_basic_set_universe(space);
	*left = packet2_add_set_row(*left, 0, row, 2);
	*left = packet2_add_set_row(*left, 0, row, 2);
	*right = packet2_add_set_row(*right, 0, row, 2);
}

static void packet2_set_conflict_pair(isl_ctx *ctx, isl_basic_set **left,
	isl_basic_set **right)
{
	isl_id *tuple = isl_id_alloc(ctx, "ConflictSet", NULL);
	isl_id *dimension = isl_id_alloc(ctx, "conflict-x", NULL);
	isl_id *repeated = isl_id_alloc(ctx, "conflict-p", NULL);
	isl_space *left_space = isl_space_set_alloc(ctx, 2, 1);
	isl_space *right_space = isl_space_set_alloc(ctx, 2, 1);
	const long row[] = { 0, 0, 0, 1 };

	left_space = isl_space_set_dim_id(left_space, isl_dim_param, 0,
		isl_id_copy(repeated));
	left_space = isl_space_set_dim_id(left_space, isl_dim_param, 1,
		isl_id_copy(repeated));
	left_space = isl_space_set_tuple_id(left_space, isl_dim_set,
		isl_id_copy(tuple));
	left_space = isl_space_set_dim_id(left_space, isl_dim_set, 0,
		isl_id_copy(dimension));
	right_space = isl_space_set_dim_id(right_space, isl_dim_param, 0,
		repeated);
	right_space = isl_space_set_dim_id(right_space, isl_dim_param, 1,
		isl_id_alloc(ctx, "conflict-q", NULL));
	right_space = isl_space_set_tuple_id(right_space, isl_dim_set, tuple);
	right_space = isl_space_set_dim_id(right_space, isl_dim_set, 0,
		dimension);
	if (!left_space || !right_space)
		oracle_fail("constructing Packet 2 conflict spaces failed");
	*left = packet2_add_set_row(isl_basic_set_universe(left_space), 0,
		row, 4);
	*right = packet2_add_set_row(isl_basic_set_universe(right_space), 0,
		row, 4);
}

static void run_packet2(isl_ctx *ctx,
	const struct checklist_case *packet_case)
{
	if (packet_case->packet != 2 || !packet_case->has_relation_fixture)
		parse_fail("Packet 2 checklist dispatch mismatch");

#define REQUIRE_PACKET2_CASE(symbol_value, item_value, relation_value, \
	fixture_value) do { \
	if (strcmp(packet_case->symbol, (symbol_value)) != 0 || \
	    strcmp(packet_case->item, (item_value)) != 0 || \
	    packet_case->relation != (relation_value) || \
	    packet_case->fixture != (fixture_value)) \
		parse_fail("Packet 2 case discriminator mismatch"); \
} while (0)
#define EMIT_PACKET2_BASIC_MAP(expression) do { \
	isl_basic_map *result_ = (expression); \
	if (!result_) oracle_fail("Packet 2 basic-map operation failed"); \
	write_packet2_basic_map(packet_case, result_); \
	isl_basic_map_free(result_); \
} while (0)
#define EMIT_PACKET2_BASIC_SET(expression) do { \
	isl_basic_set *result_ = (expression); \
	if (!result_) oracle_fail("Packet 2 basic-set operation failed"); \
	write_packet2_basic_set(packet_case, result_); \
	isl_basic_set_free(result_); \
} while (0)
#define EMIT_PACKET2_MAP(expression) do { \
	isl_map *result_ = (expression); \
	if (!result_) oracle_fail("Packet 2 map operation failed"); \
	write_packet2_map(packet_case, result_); \
	isl_map_free(result_); \
} while (0)
#define EMIT_PACKET2_SET(expression) do { \
	isl_set *result_ = (expression); \
	if (!result_) oracle_fail("Packet 2 set operation failed"); \
	write_packet2_set(packet_case, result_); \
	isl_set_free(result_); \
} while (0)

	switch (packet_case->scenario) {
	case 0: {
		isl_basic_map *basic;
		isl_local_space *local;
		isl_constraint *constraint;
		const long row[] = { -1, 0, 0 };

		REQUIRE_PACKET2_CASE("isl_basic_map_add_constraint",
			"add_constraint", PACKET2_MAP, PACKET2_ROWS);
		basic = packet2_map_fixture(ctx, PACKET2_ROWS);
		local = isl_basic_map_get_local_space(basic);
		constraint = constraint_from_i64(local, 0, row, 3);
		EMIT_PACKET2_BASIC_MAP(isl_basic_map_add_constraint(
			basic, constraint));
		break;
	}
	case 1: {
		isl_basic_map *basic;
		isl_space *model;

		REQUIRE_PACKET2_CASE("isl_basic_map_align_params",
			"align_params", PACKET2_MAP, PACKET2_NAMED_PARAMS);
		basic = packet2_map_fixture(ctx, PACKET2_NAMED_PARAMS);
		model = packet2_alignment_model(ctx,
			isl_basic_map_get_space(basic));
		EMIT_PACKET2_BASIC_MAP(
			isl_basic_map_align_params(basic, model));
		break;
	}
	case 2:
		REQUIRE_PACKET2_CASE("isl_basic_map_compute_divs",
			"compute_divs", PACKET2_MAP, PACKET2_COMPUTABLE_DIVS);
		EMIT_PACKET2_MAP(isl_basic_map_compute_divs(
			packet2_map_fixture(ctx, PACKET2_COMPUTABLE_DIVS)));
		break;
	case 3:
		REQUIRE_PACKET2_CASE("isl_basic_map_detect_equalities",
			"detect_equalities", PACKET2_MAP, PACKET2_EQUALITIES);
		EMIT_PACKET2_BASIC_MAP(isl_basic_map_detect_equalities(
			packet2_map_fixture(ctx, PACKET2_EQUALITIES)));
		break;
	case 4:
		REQUIRE_PACKET2_CASE("isl_basic_map_domain", "domain",
			PACKET2_MAP, PACKET2_KNOWN_DIVS);
		EMIT_PACKET2_BASIC_SET(isl_basic_map_domain(
			packet2_map_fixture(ctx, PACKET2_KNOWN_DIVS)));
		break;
	case 5:
		REQUIRE_PACKET2_CASE("isl_basic_map_drop_unused_params",
			"drop_unused_params", PACKET2_MAP,
			PACKET2_UNUSED_PARAMS);
		EMIT_PACKET2_BASIC_MAP(isl_basic_map_drop_unused_params(
			packet2_map_fixture(ctx, PACKET2_UNUSED_PARAMS)));
		break;
	case 6:
		REQUIRE_PACKET2_CASE("isl_basic_map_empty", "empty",
			PACKET2_MAP, PACKET2_METADATA);
		EMIT_PACKET2_BASIC_MAP(isl_basic_map_empty(
			packet2_map_space(ctx, PACKET2_METADATA)));
		break;
	case 7: {
		isl_basic_map *basic;
		struct packet2_constraints constraints = { NULL, 0, 0 };

		REQUIRE_PACKET2_CASE("isl_basic_map_foreach_constraint",
			"constraints", PACKET2_MAP, PACKET2_ROWS);
		basic = packet2_map_fixture(ctx, PACKET2_ROWS);
		if (isl_basic_map_foreach_constraint(basic,
		    &collect_packet2_constraint, &constraints) < 0)
			oracle_fail("Packet 2 map constraint iteration failed");
		write_packet2_constraints(packet_case, &constraints);
		free_packet2_constraints(&constraints);
		isl_basic_map_free(basic);
		break;
	}
	case 8: {
		isl_basic_map *basic;
		isl_local_space *local;

		REQUIRE_PACKET2_CASE("isl_basic_map_get_local_space",
			"local_space", PACKET2_MAP, PACKET2_MIXED_DIVS);
		basic = packet2_map_fixture(ctx, PACKET2_MIXED_DIVS);
		local = isl_basic_map_get_local_space(basic);
		write_packet2_local_space(packet_case, local);
		isl_local_space_free(local);
		isl_basic_map_free(basic);
		break;
	}
	case 9: {
		isl_basic_map *basic;
		isl_space *space;

		REQUIRE_PACKET2_CASE("isl_basic_map_get_space", "space",
			PACKET2_MAP, PACKET2_METADATA);
		basic = packet2_map_fixture(ctx, PACKET2_METADATA);
		space = isl_basic_map_get_space(basic);
		write_packet2_space(packet_case, space);
		isl_space_free(space);
		isl_basic_map_free(basic);
		break;
	}
	case 10: {
		isl_basic_map *basic;
		isl_bool result;

		REQUIRE_PACKET2_CASE("isl_basic_map_is_rational",
			"is_rational", PACKET2_MAP, PACKET2_RATIONAL);
		basic = packet2_map_fixture(ctx, PACKET2_RATIONAL);
		result = isl_basic_map_is_rational(basic);
		write_packet2_bool(packet_case, result);
		isl_basic_map_free(basic);
		break;
	}
	case 11: {
		isl_basic_map *basic;
		isl_bool result;

		REQUIRE_PACKET2_CASE("isl_basic_map_plain_is_empty",
			"plain_is_empty", PACKET2_MAP, PACKET2_METADATA);
		basic = isl_basic_map_empty(
			packet2_map_space(ctx, PACKET2_METADATA));
		result = isl_basic_map_plain_is_empty(basic);
		write_packet2_bool(packet_case, result);
		isl_basic_map_free(basic);
		break;
	}
	case 12: {
		isl_basic_map *basic;
		isl_bool result;

		REQUIRE_PACKET2_CASE("isl_basic_map_plain_is_universe",
			"plain_is_universe", PACKET2_MAP, PACKET2_ZERO);
		basic = packet2_map_fixture(ctx, PACKET2_ZERO);
		result = isl_basic_map_plain_is_universe(basic);
		write_packet2_bool(packet_case, result);
		isl_basic_map_free(basic);
		break;
	}
	case 13:
		REQUIRE_PACKET2_CASE("isl_basic_map_range", "range",
			PACKET2_MAP, PACKET2_KNOWN_DIVS);
		EMIT_PACKET2_BASIC_SET(isl_basic_map_range(
			packet2_map_fixture(ctx, PACKET2_KNOWN_DIVS)));
		break;
	case 14:
		REQUIRE_PACKET2_CASE("isl_basic_map_remove_divs",
			"remove_divs", PACKET2_MAP, PACKET2_KNOWN_DIVS);
		EMIT_PACKET2_BASIC_MAP(isl_basic_map_remove_divs(
			packet2_map_fixture(ctx, PACKET2_KNOWN_DIVS)));
		break;
	case 15:
		REQUIRE_PACKET2_CASE(
			"isl_basic_map_remove_divs_involving_dims",
			"remove_local_divs_involving_params", PACKET2_MAP,
			PACKET2_MIXED_DIVS);
		EMIT_PACKET2_BASIC_MAP(
			isl_basic_map_remove_divs_involving_dims(
				packet2_map_fixture(ctx, PACKET2_MIXED_DIVS),
				isl_dim_param, 0, 1));
		break;
	case 16:
		REQUIRE_PACKET2_CASE(
			"isl_basic_map_remove_divs_involving_dims",
			"remove_local_divs_involving_domain", PACKET2_MAP,
			PACKET2_MIXED_DIVS);
		EMIT_PACKET2_BASIC_MAP(
			isl_basic_map_remove_divs_involving_dims(
				packet2_map_fixture(ctx, PACKET2_MIXED_DIVS),
				isl_dim_in, 0, 1));
		break;
	case 17:
		REQUIRE_PACKET2_CASE(
			"isl_basic_map_remove_divs_involving_dims",
			"remove_local_divs_involving_range", PACKET2_MAP,
			PACKET2_MIXED_DIVS);
		EMIT_PACKET2_BASIC_MAP(
			isl_basic_map_remove_divs_involving_dims(
				packet2_map_fixture(ctx, PACKET2_MIXED_DIVS),
				isl_dim_out, 0, 1));
		break;
	case 18:
		REQUIRE_PACKET2_CASE(
			"isl_basic_map_remove_divs_involving_dims",
			"remove_local_divs_involving_local_divs", PACKET2_MAP,
			PACKET2_MIXED_DIVS);
		EMIT_PACKET2_BASIC_MAP(
			isl_basic_map_remove_divs_involving_dims(
				packet2_map_fixture(ctx, PACKET2_MIXED_DIVS),
				isl_dim_div, 0, 1));
		break;
	case 19:
		REQUIRE_PACKET2_CASE("isl_basic_map_remove_redundancies",
			"remove_redundancies", PACKET2_MAP,
			PACKET2_REDUNDANCIES);
		EMIT_PACKET2_BASIC_MAP(isl_basic_map_remove_redundancies(
			packet2_map_fixture(ctx, PACKET2_REDUNDANCIES)));
		break;
	case 20:
		REQUIRE_PACKET2_CASE("isl_basic_map_reverse", "reverse",
			PACKET2_MAP, PACKET2_ASYMMETRIC);
		EMIT_PACKET2_BASIC_MAP(isl_basic_map_reverse(
			packet2_map_fixture(ctx, PACKET2_ASYMMETRIC)));
		break;
	case 21: {
		isl_basic_map *left;
		isl_basic_map *right;

		REQUIRE_PACKET2_CASE("isl_basic_map_union", "union",
			PACKET2_MAP, PACKET2_UNION);
		packet2_map_union_pair(ctx, &left, &right);
		EMIT_PACKET2_MAP(isl_basic_map_union(left, right));
		break;
	}
	case 22:
		REQUIRE_PACKET2_CASE("isl_basic_map_universe", "universe",
			PACKET2_MAP, PACKET2_ZERO);
		EMIT_PACKET2_BASIC_MAP(isl_basic_map_universe(
			packet2_map_space(ctx, PACKET2_ZERO)));
		break;
	case 23: {
		isl_basic_set *basic;
		isl_local_space *local;
		isl_constraint *constraint;
		const long row[] = { 0, 0 };

		REQUIRE_PACKET2_CASE("isl_basic_set_add_constraint",
			"add_constraint", PACKET2_SET, PACKET2_ROWS);
		basic = packet2_set_fixture(ctx, PACKET2_ROWS);
		local = isl_basic_set_get_local_space(basic);
		constraint = constraint_from_i64(local, 1, row, 2);
		EMIT_PACKET2_BASIC_SET(isl_basic_set_add_constraint(
			basic, constraint));
		break;
	}
	case 24: {
		isl_basic_set *basic;
		isl_space *model;

		REQUIRE_PACKET2_CASE("isl_basic_set_align_params",
			"align_params", PACKET2_SET, PACKET2_NAMED_PARAMS);
		basic = packet2_set_fixture(ctx, PACKET2_NAMED_PARAMS);
		model = packet2_alignment_model(ctx,
			isl_basic_set_get_space(basic));
		EMIT_PACKET2_BASIC_SET(
			isl_basic_set_align_params(basic, model));
		break;
	}
	case 25:
		REQUIRE_PACKET2_CASE("isl_basic_set_compute_divs",
			"compute_divs", PACKET2_SET, PACKET2_COMPUTABLE_DIVS);
		EMIT_PACKET2_SET(isl_basic_set_compute_divs(
			packet2_set_fixture(ctx, PACKET2_COMPUTABLE_DIVS)));
		break;
	case 26:
		REQUIRE_PACKET2_CASE("isl_basic_set_detect_equalities",
			"detect_equalities", PACKET2_SET, PACKET2_EQUALITIES);
		EMIT_PACKET2_BASIC_SET(isl_basic_set_detect_equalities(
			packet2_set_fixture(ctx, PACKET2_EQUALITIES)));
		break;
	case 27:
		REQUIRE_PACKET2_CASE("isl_basic_set_drop_unused_params",
			"drop_unused_params", PACKET2_SET,
			PACKET2_UNUSED_PARAMS);
		EMIT_PACKET2_BASIC_SET(isl_basic_set_drop_unused_params(
			packet2_set_fixture(ctx, PACKET2_UNUSED_PARAMS)));
		break;
	case 28:
		REQUIRE_PACKET2_CASE("isl_basic_set_empty", "empty",
			PACKET2_SET, PACKET2_PARAMETER_ONLY);
		EMIT_PACKET2_BASIC_SET(isl_basic_set_empty(
			packet2_set_space(ctx, PACKET2_PARAMETER_ONLY)));
		break;
	case 29: {
		isl_basic_set *basic;
		struct packet2_constraints constraints = { NULL, 0, 0 };

		REQUIRE_PACKET2_CASE("isl_basic_set_foreach_constraint",
			"constraints", PACKET2_SET, PACKET2_ROWS);
		basic = packet2_set_fixture(ctx, PACKET2_ROWS);
		if (isl_basic_set_foreach_constraint(basic,
		    &collect_packet2_constraint, &constraints) < 0)
			oracle_fail("Packet 2 set constraint iteration failed");
		write_packet2_constraints(packet_case, &constraints);
		free_packet2_constraints(&constraints);
		isl_basic_set_free(basic);
		break;
	}
	case 30: {
		isl_basic_set *basic;
		isl_aff *affine;

		REQUIRE_PACKET2_CASE("isl_basic_set_get_div", "local_div",
			PACKET2_SET, PACKET2_KNOWN_DIVS);
		basic = packet2_set_fixture(ctx, PACKET2_KNOWN_DIVS);
		affine = isl_basic_set_get_div(basic, 0);
		write_packet2_affine(packet_case, affine);
		isl_aff_free(affine);
		isl_basic_set_free(basic);
		break;
	}
	case 31: {
		isl_basic_set *basic;
		isl_local_space *local;

		REQUIRE_PACKET2_CASE("isl_basic_set_get_local_space",
			"local_space", PACKET2_SET, PACKET2_MIXED_DIVS);
		basic = packet2_set_fixture(ctx, PACKET2_MIXED_DIVS);
		local = isl_basic_set_get_local_space(basic);
		write_packet2_local_space(packet_case, local);
		isl_local_space_free(local);
		isl_basic_set_free(basic);
		break;
	}
	case 32: {
		isl_basic_set *basic;
		isl_space *space;

		REQUIRE_PACKET2_CASE("isl_basic_set_get_space", "space",
			PACKET2_SET, PACKET2_METADATA);
		basic = packet2_set_fixture(ctx, PACKET2_METADATA);
		space = isl_basic_set_get_space(basic);
		write_packet2_space(packet_case, space);
		isl_space_free(space);
		isl_basic_set_free(basic);
		break;
	}
	case 33: {
		isl_basic_set *basic;
		int result;

		REQUIRE_PACKET2_CASE("isl_basic_set_is_rational",
			"is_rational", PACKET2_SET, PACKET2_RATIONAL);
		basic = packet2_set_fixture(ctx, PACKET2_RATIONAL);
		result = isl_basic_set_is_rational(basic);
		write_packet2_bool(packet_case, result);
		isl_basic_set_free(basic);
		break;
	}
	case 34: {
		isl_basic_set *basic;
		isl_bool result;

		REQUIRE_PACKET2_CASE("isl_basic_set_plain_is_empty",
			"plain_is_empty", PACKET2_SET, PACKET2_CONTRADICTION);
		basic = packet2_set_fixture(ctx, PACKET2_CONTRADICTION);
		result = isl_basic_set_plain_is_empty(basic);
		write_packet2_bool(packet_case, result);
		isl_basic_set_free(basic);
		break;
	}
	case 35: {
		isl_basic_set *left;
		isl_basic_set *right;
		isl_bool result;

		REQUIRE_PACKET2_CASE("isl_basic_set_plain_is_equal",
			"plain_is_equal", PACKET2_SET, PACKET2_PLAIN_PAIR);
		packet2_set_plain_pair(ctx, &left, &right);
		result = isl_basic_set_plain_is_equal(left, right);
		write_packet2_bool(packet_case, result);
		isl_basic_set_free(right);
		isl_basic_set_free(left);
		break;
	}
	case 36: {
		isl_basic_set *basic;
		isl_bool result;

		REQUIRE_PACKET2_CASE("isl_basic_set_plain_is_universe",
			"plain_is_universe", PACKET2_SET, PACKET2_TAUTOLOGY);
		basic = packet2_set_fixture(ctx, PACKET2_TAUTOLOGY);
		result = isl_basic_set_plain_is_universe(basic);
		write_packet2_bool(packet_case, result);
		isl_basic_set_free(basic);
		break;
	}
	case 37:
		REQUIRE_PACKET2_CASE("isl_basic_set_remove_divs",
			"remove_divs", PACKET2_SET, PACKET2_KNOWN_DIVS);
		EMIT_PACKET2_BASIC_SET(isl_basic_set_remove_divs(
			packet2_set_fixture(ctx, PACKET2_KNOWN_DIVS)));
		break;
	case 38:
		REQUIRE_PACKET2_CASE(
			"isl_basic_set_remove_divs_involving_dims",
			"remove_local_divs_involving_params", PACKET2_SET,
			PACKET2_MIXED_DIVS);
		EMIT_PACKET2_BASIC_SET(
			isl_basic_set_remove_divs_involving_dims(
				packet2_set_fixture(ctx, PACKET2_MIXED_DIVS),
				isl_dim_param, 0, 1));
		break;
	case 39:
		REQUIRE_PACKET2_CASE(
			"isl_basic_set_remove_divs_involving_dims",
			"remove_local_divs_involving_set", PACKET2_SET,
			PACKET2_MIXED_DIVS);
		EMIT_PACKET2_BASIC_SET(
			isl_basic_set_remove_divs_involving_dims(
				packet2_set_fixture(ctx, PACKET2_MIXED_DIVS),
				isl_dim_set, 0, 1));
		break;
	case 40:
		REQUIRE_PACKET2_CASE(
			"isl_basic_set_remove_divs_involving_dims",
			"remove_local_divs_involving_local_divs", PACKET2_SET,
			PACKET2_MIXED_DIVS);
		EMIT_PACKET2_BASIC_SET(
			isl_basic_set_remove_divs_involving_dims(
				packet2_set_fixture(ctx, PACKET2_MIXED_DIVS),
				isl_dim_div, 0, 1));
		break;
	case 41:
		REQUIRE_PACKET2_CASE("isl_basic_set_remove_redundancies",
			"remove_redundancies", PACKET2_SET,
			PACKET2_REDUNDANCIES);
		EMIT_PACKET2_BASIC_SET(isl_basic_set_remove_redundancies(
			packet2_set_fixture(ctx, PACKET2_REDUNDANCIES)));
		break;
	case 42:
		REQUIRE_PACKET2_CASE("isl_basic_set_remove_unknown_divs",
			"remove_unknown_divs", PACKET2_SET,
			PACKET2_MIXED_DIVS);
		EMIT_PACKET2_BASIC_SET(isl_basic_set_remove_unknown_divs(
			packet2_set_fixture(ctx, PACKET2_MIXED_DIVS)));
		break;
	case 43: {
		isl_basic_set *left;
		isl_basic_set *right;
		isl_set *result;

		REQUIRE_PACKET2_CASE("isl_basic_set_union", "union",
			PACKET2_SET, PACKET2_CONFLICT);
		packet2_set_conflict_pair(ctx, &left, &right);
		result = isl_basic_set_union(left, right);
		if (!result)
			write_failure("CHECKLIST", "INCOMPATIBLE_SPACE");
		else {
			write_packet2_set(packet_case, result);
			isl_set_free(result);
		}
		break;
	}
	case 44:
		REQUIRE_PACKET2_CASE("isl_basic_set_universe", "universe",
			PACKET2_SET, PACKET2_PARAMETER_ONLY);
		EMIT_PACKET2_BASIC_SET(isl_basic_set_universe(
			packet2_set_space(ctx, PACKET2_PARAMETER_ONLY)));
		break;
	case 45: {
		isl_basic_set *basic;

		REQUIRE_PACKET2_CASE(
			"isl_basic_set_remove_divs_involving_dims",
			"remove_local_divs_involving_set", PACKET2_SET,
			PACKET2_MODULO_DIVS);
		basic = isl_basic_set_remove_divs_involving_dims(
			packet2_set_fixture(ctx, PACKET2_MODULO_DIVS),
			isl_dim_set, 1, 1);
		write_packet2_basic_set_structure(packet_case, basic);
		isl_basic_set_free(basic);
		break;
	}
	default:
		parse_fail("unknown Packet 2 scenario");
	}

#undef EMIT_PACKET2_SET
#undef EMIT_PACKET2_MAP
#undef EMIT_PACKET2_BASIC_SET
#undef EMIT_PACKET2_BASIC_MAP
#undef REQUIRE_PACKET2_CASE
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
	    !token_is(operation, "AFF_ADD") &&
	    !token_is(operation, "CHECKLIST"))
		parse_fail("unknown operation discriminator");
	ctx = isl_ctx_alloc();
	if (!ctx)
		oracle_fail("isl_ctx_alloc failed");
	if (isl_options_set_on_error(ctx, ISL_ON_ERROR_CONTINUE) < 0)
		oracle_fail("configuring isl error handling failed");
	ids = read_ids(&reader, ctx);

	if (token_is(operation, "CHECKLIST")) {
		struct checklist_case packet_case;

		if (ids.count != 0)
			parse_fail("checklist requests use internal fixture IDs");
		packet_case = read_checklist_case(&reader);
		expect_token(&reader, "END");
		reader_finish(&reader);
		free(input);
		if (packet_case.packet == 1)
			run_packet1(ctx, &packet_case);
		else
			run_packet2(ctx, &packet_case);
		free_checklist_case(&packet_case);
	} else if (token_is(operation, "CONSTRAINT_NEGATE")) {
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
