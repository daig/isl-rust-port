use isl::{
    Aff, CompatibilityKind, Constraint, ConstraintKind, Context, Id, IdToken, IntVec, LocalSpace,
    Space, SpaceDim, SpaceTuple, Val,
};
use std::env;
use std::ffi::OsString;
use std::fmt::Write as _;
use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::LazyLock;

const WIRE_MAGIC: &str = "ISL_RELATION_AFFINE_ORACLE";
const WIRE_VERSION: &str = "1";
const MAX_WIRE_COUNT: usize = 1_000_000;
const PATH_HELPER_ENV: &str = "ISL_RELATION_AFFINE_ORACLE_PATH_HELPER";
const PATH_MARKER: &str = "RELATION_AFFINE_ORACLE_PATH=";

static ORACLE: LazyLock<PathBuf> = LazyLock::new(build_oracle);

fn checked_output(command: &mut Command, label: &str) -> Output {
    let output = command
        .output()
        .unwrap_or_else(|error| panic!("failed to launch {label}: {error}"));
    assert!(
        output.status.success(),
        "{label} failed with {}\nstdout:\n{}\nstderr:\n{}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
    output
}

fn oracle_binary() -> &'static Path {
    ORACLE.as_path()
}

fn build_oracle() -> PathBuf {
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let source_root = env::var_os("ISL_SOURCE_ROOT").map_or_else(
        || {
            manifest
                .parent()
                .expect("rust-v3 must be inside the original isl checkout")
                .to_path_buf()
        },
        PathBuf::from,
    );
    assert!(
        source_root.join("configure.ac").is_file() && source_root.join("isl_aff.c").is_file(),
        "same-source relation/affine C oracle could not find the original isl checkout"
    );

    let target = manifest.join("target/c-relation-affine-oracle");
    let build = target.join("isl-build");
    fs::create_dir_all(&build).expect("create relation/affine C oracle build directory");

    let configure = source_root.join("configure");
    if !configure.is_file() {
        checked_output(
            Command::new("autoreconf")
                .arg("-i")
                .current_dir(&source_root),
            "autoreconf for same-source relation/affine isl",
        );
    }

    let pkg_config = checked_output(
        Command::new("pkg-config").args(["--cflags", "--libs", "gmp"]),
        "query GMP compiler flags for relation/affine oracle",
    );
    let pkg_flags = String::from_utf8(pkg_config.stdout)
        .expect("pkg-config emitted UTF-8")
        .split_whitespace()
        .map(str::to_owned)
        .collect::<Vec<_>>();
    let cppflags = pkg_flags
        .iter()
        .filter(|flag| flag.starts_with("-I") || flag.starts_with("-D"))
        .cloned()
        .collect::<Vec<_>>()
        .join(" ");
    let ldflags = pkg_flags
        .iter()
        .filter(|flag| flag.starts_with("-L"))
        .cloned()
        .collect::<Vec<_>>()
        .join(" ");

    if !build.join("Makefile").is_file() {
        checked_output(
            Command::new(&configure)
                .args(["--disable-shared", "--enable-static", "--with-int=gmp"])
                .env("CPPFLAGS", &cppflags)
                .env("LDFLAGS", &ldflags)
                .current_dir(&build),
            "configure same-source relation/affine isl",
        );
    }

    checked_output(
        Command::new("make").arg("gitversion.h").current_dir(&build),
        "generate same-source relation/affine isl version header",
    );

    let jobs = std::thread::available_parallelism().map_or(2, usize::from);
    checked_output(
        Command::new("make")
            .arg(format!("-j{jobs}"))
            .arg("libisl.la")
            .current_dir(&build),
        "build same-source relation/affine libisl",
    );

    // Cargo can launch this integration test concurrently for several feature sets.
    // A process-specific executable prevents one linker from replacing a binary
    // while another process is launching it.
    let oracle = target.join(format!("c_relation_affine_oracle-{}", std::process::id()));
    let mut compiler = Command::new(env::var_os("CC").unwrap_or_else(|| OsString::from("cc")));
    compiler
        .args(["-std=c11", "-Wall", "-Wextra", "-Werror"])
        .arg(manifest.join("tests/c_relation_affine_oracle.c"))
        .arg("-o")
        .arg(&oracle)
        .arg(format!("-I{}", build.join("include").display()))
        .arg(format!("-I{}", source_root.join("include").display()))
        .arg(format!("-I{}", build.display()))
        .arg(format!("-I{}", source_root.display()))
        .arg(build.join(".libs/libisl.a"));
    for flag in pkg_flags {
        compiler.arg(flag);
    }
    compiler.arg("-lm");
    checked_output(&mut compiler, "compile relation/affine C oracle");
    oracle
}

fn run_oracle_raw(input: &[u8]) -> Output {
    let executable = oracle_binary();
    let mut child = Command::new(executable)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|error| {
            panic!(
                "failed to launch relation/affine C oracle {}: {error}",
                executable.display()
            )
        });
    child
        .stdin
        .take()
        .expect("oracle stdin is piped")
        .write_all(input)
        .unwrap_or_else(|error| {
            panic!(
                "failed to write relation/affine C oracle request to {}: {error}",
                executable.display()
            )
        });
    child.wait_with_output().unwrap_or_else(|error| {
        panic!(
            "failed to wait for relation/affine C oracle {}: {error}",
            executable.display()
        )
    })
}

fn run_oracle(input: &[u8], operation: Operation) -> Vec<u8> {
    let output = run_oracle_raw(input);
    assert!(
        output.status.success(),
        "relation/affine C oracle {} for {} failed with {}\nstdout:\n{}\nstderr:\n{}",
        oracle_binary().display(),
        operation.token(),
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
    output.stdout
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Operation {
    ConstraintNegate,
    AffAdd,
}

impl Operation {
    fn token(self) -> &'static str {
        match self {
            Self::ConstraintNegate => "CONSTRAINT_NEGATE",
            Self::AffAdd => "AFF_ADD",
        }
    }

    fn parse(token: &[u8]) -> Result<Self, String> {
        match token {
            b"CONSTRAINT_NEGATE" => Ok(Self::ConstraintNegate),
            b"AFF_ADD" => Ok(Self::AffAdd),
            _ => Err("unknown operation discriminator".to_owned()),
        }
    }
}

#[derive(Default)]
struct WireWriter {
    bytes: Vec<u8>,
}

impl WireWriter {
    fn token(&mut self, token: &str) {
        self.token_bytes(token.as_bytes());
    }

    fn token_bytes(&mut self, token: &[u8]) {
        self.bytes
            .extend_from_slice(token.len().to_string().as_bytes());
        self.bytes.push(b':');
        self.bytes.extend_from_slice(token);
        self.bytes.push(b'\n');
    }

    fn count(&mut self, count: usize) {
        self.token(&count.to_string());
    }

    fn finish(self) -> Vec<u8> {
        self.bytes
    }
}

struct WireReader<'a> {
    bytes: &'a [u8],
    position: usize,
}

impl<'a> WireReader<'a> {
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, position: 0 }
    }

    fn next(&mut self) -> Result<&'a [u8], String> {
        if self.position >= self.bytes.len() {
            return Err("truncated token length".to_owned());
        }
        let start = self.position;
        if !self.bytes[self.position].is_ascii_digit() {
            return Err("token length is not decimal".to_owned());
        }
        let mut length = 0usize;
        while self.position < self.bytes.len() && self.bytes[self.position].is_ascii_digit() {
            let digit = usize::from(self.bytes[self.position] - b'0');
            length = length
                .checked_mul(10)
                .and_then(|value| value.checked_add(digit))
                .ok_or_else(|| "token length overflow".to_owned())?;
            self.position += 1;
        }
        if self.position - start > 1 && self.bytes[start] == b'0' {
            return Err("token length has a leading zero".to_owned());
        }
        if self.bytes.get(self.position) != Some(&b':') {
            return Err("token length is missing a colon".to_owned());
        }
        self.position += 1;
        let end = self
            .position
            .checked_add(length)
            .ok_or_else(|| "token payload length overflow".to_owned())?;
        let token = self
            .bytes
            .get(self.position..end)
            .ok_or_else(|| "truncated token payload".to_owned())?;
        self.position = end;
        if self.bytes.get(self.position) != Some(&b'\n') {
            return Err("token is missing its newline".to_owned());
        }
        self.position += 1;
        Ok(token)
    }

    fn expect(&mut self, expected: &str) -> Result<(), String> {
        let token = self.next()?;
        if token == expected.as_bytes() {
            Ok(())
        } else {
            Err(format!(
                "expected {expected} record, found {:?}",
                String::from_utf8_lossy(token)
            ))
        }
    }

    fn text(&mut self, field: &str) -> Result<String, String> {
        String::from_utf8(self.next()?.to_vec()).map_err(|_| format!("{field} is not UTF-8"))
    }

    fn count(&mut self) -> Result<usize, String> {
        let token = self.next()?;
        if token.is_empty() {
            return Err("empty count".to_owned());
        }
        if token.len() > 1 && token[0] == b'0' {
            return Err("count has a leading zero".to_owned());
        }
        let mut value = 0usize;
        for byte in token {
            if !byte.is_ascii_digit() {
                return Err("count is not canonical decimal".to_owned());
            }
            value = value
                .checked_mul(10)
                .and_then(|value| value.checked_add(usize::from(*byte - b'0')))
                .ok_or_else(|| "count overflow".to_owned())?;
        }
        if value > MAX_WIRE_COUNT {
            return Err("count exceeds protocol limit".to_owned());
        }
        Ok(value)
    }

    fn finish(&self) -> Result<(), String> {
        if self.position == self.bytes.len() {
            Ok(())
        } else {
            Err("trailing data after END record".to_owned())
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum IntegerSign {
    Negative,
    Zero,
    Positive,
}

impl IntegerSign {
    fn token(self) -> &'static str {
        match self {
            Self::Negative => "NEGATIVE",
            Self::Zero => "ZERO",
            Self::Positive => "POSITIVE",
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct IntegerWire {
    sign: IntegerSign,
    chunks: Vec<u8>,
}

impl IntegerWire {
    fn zero() -> Self {
        Self {
            sign: IntegerSign::Zero,
            chunks: vec![0],
        }
    }

    fn from_i64(value: i64) -> Self {
        if value == 0 {
            return Self::zero();
        }
        let mut chunks = value.unsigned_abs().to_le_bytes().to_vec();
        while chunks.last() == Some(&0) {
            chunks.pop();
        }
        Self {
            sign: if value < 0 {
                IntegerSign::Negative
            } else {
                IntegerSign::Positive
            },
            chunks,
        }
    }

    fn from_chunks(sign: IntegerSign, chunks: Vec<u8>) -> Self {
        let value = Self { sign, chunks };
        value.validate().expect("canonical test integer chunks");
        value
    }

    fn validate(&self) -> Result<(), String> {
        if self.chunks.is_empty() {
            return Err("integer has no chunks".to_owned());
        }
        match self.sign {
            IntegerSign::Zero => {
                if self.chunks != [0] {
                    return Err("zero integer has noncanonical chunks".to_owned());
                }
            }
            IntegerSign::Negative | IntegerSign::Positive => {
                if self.chunks.last() == Some(&0) {
                    return Err("nonzero integer has a zero high chunk".to_owned());
                }
            }
        }
        Ok(())
    }

    fn is_zero(&self) -> bool {
        self.sign == IntegerSign::Zero
    }

    fn is_positive(&self) -> bool {
        self.sign == IntegerSign::Positive
    }

    fn to_val<'id>(&self, ctx: &Context<'id>) -> Val<'id> {
        self.validate().expect("validated wire integer");
        let value = ctx.val_from_chunks(1, &self.chunks);
        match self.sign {
            IntegerSign::Negative => -value,
            IntegerSign::Zero | IntegerSign::Positive => value,
        }
    }

    fn from_val(value: &Val<'_>) -> Self {
        assert!(value.is_integer(), "wire integer must be integral");
        let sign = match value.sign().expect("wire integer is rational") {
            std::cmp::Ordering::Less => IntegerSign::Negative,
            std::cmp::Ordering::Equal => IntegerSign::Zero,
            std::cmp::Ordering::Greater => IntegerSign::Positive,
        };
        let result = Self {
            sign,
            chunks: value
                .abs_num_chunks(1)
                .expect("wire integer is finite rational"),
        };
        result
            .validate()
            .expect("Val exports canonical integer chunks");
        result
    }

    fn summary(&self) -> String {
        let mut chunks = String::with_capacity(self.chunks.len() * 2);
        for byte in &self.chunks {
            write!(&mut chunks, "{byte:02x}").expect("writing to String cannot fail");
        }
        format!("{}:{chunks}", self.sign.token())
    }
}

fn write_integer(writer: &mut WireWriter, value: &IntegerWire) {
    value.validate().expect("valid wire integer");
    writer.token("INT");
    writer.token("SIGN");
    writer.token(value.sign.token());
    writer.token("CHUNKS");
    let mut chunks = String::with_capacity(value.chunks.len() * 2);
    for byte in &value.chunks {
        write!(&mut chunks, "{byte:02x}").expect("writing to String cannot fail");
    }
    writer.token(&chunks);
}

fn hex_nibble(byte: u8) -> Result<u8, String> {
    match byte {
        b'0'..=b'9' => Ok(byte - b'0'),
        b'a'..=b'f' => Ok(byte - b'a' + 10),
        _ => Err("integer chunk payload is not lowercase hexadecimal".to_owned()),
    }
}

fn read_integer(reader: &mut WireReader<'_>) -> Result<IntegerWire, String> {
    reader.expect("INT")?;
    reader.expect("SIGN")?;
    let sign = match reader.next()? {
        b"NEGATIVE" => IntegerSign::Negative,
        b"ZERO" => IntegerSign::Zero,
        b"POSITIVE" => IntegerSign::Positive,
        _ => return Err("invalid integer sign".to_owned()),
    };
    reader.expect("CHUNKS")?;
    let encoded = reader.next()?;
    if encoded.len() < 2 || encoded.len() % 2 != 0 {
        return Err("integer chunk payload has invalid length".to_owned());
    }
    let mut chunks = Vec::with_capacity(encoded.len() / 2);
    for pair in encoded.chunks_exact(2) {
        chunks.push((hex_nibble(pair[0])? << 4) | hex_nibble(pair[1])?);
    }
    let value = IntegerWire { sign, chunks };
    value.validate()?;
    Ok(value)
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct IdWire {
    name: Option<String>,
}

fn write_ids(writer: &mut WireWriter, ids: &[IdWire]) {
    writer.token("IDS");
    writer.count(ids.len());
    for id in ids {
        writer.token("ID");
        writer.token("NAME");
        match &id.name {
            Some(name) => {
                assert!(!name.as_bytes().contains(&0), "ID name contains NUL");
                writer.token("SOME");
                writer.token(name);
            }
            None => writer.token("NONE"),
        }
    }
}

fn read_ids(reader: &mut WireReader<'_>) -> Result<Vec<IdWire>, String> {
    reader.expect("IDS")?;
    let count = reader.count()?;
    let mut ids = Vec::with_capacity(count);
    for _ in 0..count {
        reader.expect("ID")?;
        reader.expect("NAME")?;
        let name = match reader.next()? {
            b"NONE" => None,
            b"SOME" => {
                let name = reader.text("ID name")?;
                if name.as_bytes().contains(&0) {
                    return Err("ID name contains NUL".to_owned());
                }
                Some(name)
            }
            _ => return Err("invalid ID name presence marker".to_owned()),
        };
        ids.push(IdWire { name });
    }
    Ok(ids)
}

fn write_ref(writer: &mut WireWriter, reference: Option<usize>, id_count: usize) {
    writer.token("REF");
    match reference {
        Some(index) => {
            assert!(index < id_count, "ID reference is out of bounds");
            writer.token("SOME");
            writer.count(index);
        }
        None => writer.token("NONE"),
    }
}

fn read_ref(reader: &mut WireReader<'_>, id_count: usize) -> Result<Option<usize>, String> {
    reader.expect("REF")?;
    match reader.next()? {
        b"NONE" => Ok(None),
        b"SOME" => {
            let index = reader.count()?;
            if index >= id_count {
                return Err("ID reference is out of bounds".to_owned());
            }
            Ok(Some(index))
        }
        _ => Err("invalid ID reference presence marker".to_owned()),
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum SpaceShape {
    Params,
    Set,
    Map,
}

impl SpaceShape {
    fn token(self) -> &'static str {
        match self {
            Self::Params => "PARAMS",
            Self::Set => "SET",
            Self::Map => "MAP",
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct SpaceWire {
    shape: SpaceShape,
    params: Vec<Option<usize>>,
    domain_tuple: Option<usize>,
    range_tuple: Option<usize>,
    domain: Vec<Option<usize>>,
    range: Vec<Option<usize>>,
}

impl SpaceWire {
    fn validate(&self, id_count: usize) -> Result<(), String> {
        for reference in self
            .params
            .iter()
            .chain(self.domain.iter())
            .chain(self.range.iter())
            .copied()
            .chain([self.domain_tuple, self.range_tuple])
            .flatten()
        {
            if reference >= id_count {
                return Err("ID reference is out of bounds".to_owned());
            }
        }
        match self.shape {
            SpaceShape::Params => {
                if self.domain_tuple.is_some()
                    || self.range_tuple.is_some()
                    || !self.domain.is_empty()
                    || !self.range.is_empty()
                {
                    return Err("parameter space contains tuple metadata".to_owned());
                }
            }
            SpaceShape::Set => {
                if self.range_tuple.is_some() || !self.range.is_empty() {
                    return Err("set space contains range metadata".to_owned());
                }
            }
            SpaceShape::Map => {}
        }
        Ok(())
    }

    fn total_dim(&self) -> usize {
        self.params
            .len()
            .checked_add(self.domain.len())
            .and_then(|value| value.checked_add(self.range.len()))
            .expect("space dimension count overflow")
    }
}

fn write_refs(writer: &mut WireWriter, tag: &str, refs: &[Option<usize>], id_count: usize) {
    writer.token(tag);
    writer.count(refs.len());
    for reference in refs {
        write_ref(writer, *reference, id_count);
    }
}

fn write_space(writer: &mut WireWriter, space: &SpaceWire, id_count: usize) {
    space.validate(id_count).expect("valid wire space");
    writer.token("SPACE");
    writer.token(space.shape.token());
    write_refs(writer, "PARAMS", &space.params, id_count);
    writer.token("TUPLES");
    write_ref(writer, space.domain_tuple, id_count);
    write_ref(writer, space.range_tuple, id_count);
    write_refs(writer, "DOMAIN", &space.domain, id_count);
    write_refs(writer, "RANGE", &space.range, id_count);
}

fn read_refs(
    reader: &mut WireReader<'_>,
    tag: &str,
    id_count: usize,
) -> Result<Vec<Option<usize>>, String> {
    reader.expect(tag)?;
    let count = reader.count()?;
    (0..count).map(|_| read_ref(reader, id_count)).collect()
}

fn read_space(reader: &mut WireReader<'_>, id_count: usize) -> Result<SpaceWire, String> {
    reader.expect("SPACE")?;
    let shape = match reader.next()? {
        b"PARAMS" => SpaceShape::Params,
        b"SET" => SpaceShape::Set,
        b"MAP" => SpaceShape::Map,
        _ => return Err("invalid space shape".to_owned()),
    };
    let params = read_refs(reader, "PARAMS", id_count)?;
    reader.expect("TUPLES")?;
    let domain_tuple = read_ref(reader, id_count)?;
    let range_tuple = read_ref(reader, id_count)?;
    let domain = read_refs(reader, "DOMAIN", id_count)?;
    let range = read_refs(reader, "RANGE", id_count)?;
    let space = SpaceWire {
        shape,
        params,
        domain_tuple,
        range_tuple,
        domain,
        range,
    };
    space.validate(id_count)?;
    Ok(space)
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct DivisionWire {
    known: bool,
    denominator: IntegerWire,
    coefficients: Vec<IntegerWire>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct LocalSpaceWire {
    space: SpaceWire,
    divisions: Vec<DivisionWire>,
}

impl LocalSpaceWire {
    fn validate(&self, id_count: usize) -> Result<(), String> {
        self.space.validate(id_count)?;
        let count = self.divisions.len();
        let coefficient_count = self
            .space
            .total_dim()
            .checked_add(count)
            .ok_or_else(|| "local division width overflow".to_owned())?;
        for division in &self.divisions {
            if division.coefficients.len() != coefficient_count {
                return Err("local division coefficient count mismatch".to_owned());
            }
            if division.known {
                if !division.denominator.is_positive() {
                    return Err("known division denominator is not positive".to_owned());
                }
            } else if !division.denominator.is_zero()
                || division.coefficients.iter().any(|value| !value.is_zero())
            {
                return Err("unknown division has represented coefficients".to_owned());
            }
        }
        Ok(())
    }
}

fn write_local_space(writer: &mut WireWriter, local: &LocalSpaceWire, id_count: usize) {
    local.validate(id_count).expect("valid wire local space");
    writer.token("LOCAL");
    write_space(writer, &local.space, id_count);
    writer.token("DIVS");
    writer.count(local.divisions.len());
    for division in &local.divisions {
        writer.token("DIV");
        writer.token("STATE");
        writer.token(if division.known { "KNOWN" } else { "UNKNOWN" });
        write_integer(writer, &division.denominator);
        writer.token("COEFFS");
        writer.count(division.coefficients.len());
        for coefficient in &division.coefficients {
            write_integer(writer, coefficient);
        }
    }
}

fn read_local_space(
    reader: &mut WireReader<'_>,
    id_count: usize,
) -> Result<LocalSpaceWire, String> {
    reader.expect("LOCAL")?;
    let space = read_space(reader, id_count)?;
    reader.expect("DIVS")?;
    let count = reader.count()?;
    let expected = space
        .total_dim()
        .checked_add(count)
        .ok_or_else(|| "local division width overflow".to_owned())?;
    let mut divisions = Vec::with_capacity(count);
    for _ in 0..count {
        reader.expect("DIV")?;
        reader.expect("STATE")?;
        let known = match reader.next()? {
            b"KNOWN" => true,
            b"UNKNOWN" => false,
            _ => return Err("invalid local division state".to_owned()),
        };
        let denominator = read_integer(reader)?;
        reader.expect("COEFFS")?;
        let coefficient_count = reader.count()?;
        if coefficient_count != expected {
            return Err("local division coefficient count mismatch".to_owned());
        }
        let coefficients = (0..coefficient_count)
            .map(|_| read_integer(reader))
            .collect::<Result<Vec<_>, _>>()?;
        divisions.push(DivisionWire {
            known,
            denominator,
            coefficients,
        });
    }
    let local = LocalSpaceWire { space, divisions };
    local.validate(id_count)?;
    Ok(local)
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct ConstraintWire {
    kind: ConstraintKind,
    local_space: LocalSpaceWire,
    coefficients: Vec<IntegerWire>,
}

impl ConstraintWire {
    fn validate(&self, id_count: usize) -> Result<(), String> {
        self.local_space.validate(id_count)?;
        let expected = self
            .local_space
            .space
            .total_dim()
            .checked_add(self.local_space.divisions.len())
            .and_then(|value| value.checked_add(1))
            .ok_or_else(|| "constraint width overflow".to_owned())?;
        if self.coefficients.len() != expected {
            return Err("constraint coefficient count mismatch".to_owned());
        }
        Ok(())
    }
}

fn write_constraint(writer: &mut WireWriter, constraint: &ConstraintWire, id_count: usize) {
    constraint
        .validate(id_count)
        .expect("valid wire constraint");
    writer.token("CONSTRAINT");
    writer.token("KIND");
    writer.token(match constraint.kind {
        ConstraintKind::Equality => "EQUALITY",
        ConstraintKind::Inequality => "INEQUALITY",
    });
    write_local_space(writer, &constraint.local_space, id_count);
    writer.token("COEFFS");
    writer.count(constraint.coefficients.len());
    for coefficient in &constraint.coefficients {
        write_integer(writer, coefficient);
    }
}

fn read_constraint(reader: &mut WireReader<'_>, id_count: usize) -> Result<ConstraintWire, String> {
    reader.expect("CONSTRAINT")?;
    reader.expect("KIND")?;
    let kind = match reader.next()? {
        b"EQUALITY" => ConstraintKind::Equality,
        b"INEQUALITY" => ConstraintKind::Inequality,
        _ => return Err("invalid constraint kind".to_owned()),
    };
    let local_space = read_local_space(reader, id_count)?;
    reader.expect("COEFFS")?;
    let count = reader.count()?;
    let coefficients = (0..count)
        .map(|_| read_integer(reader))
        .collect::<Result<Vec<_>, _>>()?;
    let constraint = ConstraintWire {
        kind,
        local_space,
        coefficients,
    };
    constraint.validate(id_count)?;
    Ok(constraint)
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum AffineStateWire {
    NaN,
    Finite {
        denominator: IntegerWire,
        coefficients: Vec<IntegerWire>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct AffineInputWire {
    local_space: LocalSpaceWire,
    state: AffineStateWire,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct AffineResultWire {
    local_space: LocalSpaceWire,
    function_space: SpaceWire,
    state: AffineStateWire,
}

fn validate_affine_state(
    state: &AffineStateWire,
    local_space: &LocalSpaceWire,
) -> Result<(), String> {
    let AffineStateWire::Finite {
        denominator,
        coefficients,
    } = state
    else {
        return Ok(());
    };
    if !denominator.is_positive() {
        return Err("affine denominator is not positive".to_owned());
    }
    let expected = local_space
        .space
        .total_dim()
        .checked_add(local_space.divisions.len())
        .and_then(|value| value.checked_add(1))
        .ok_or_else(|| "affine width overflow".to_owned())?;
    if coefficients.len() != expected {
        return Err("affine coefficient count mismatch".to_owned());
    }
    Ok(())
}

fn write_affine_input(writer: &mut WireWriter, affine: &AffineInputWire, id_count: usize) {
    affine
        .local_space
        .validate(id_count)
        .expect("valid affine local space");
    validate_affine_state(&affine.state, &affine.local_space).expect("valid affine state");
    writer.token("AFF_INPUT");
    write_local_space(writer, &affine.local_space, id_count);
    write_affine_state(writer, &affine.state);
}

fn write_affine_state(writer: &mut WireWriter, state: &AffineStateWire) {
    writer.token("STATE");
    match state {
        AffineStateWire::NaN => writer.token("NAN"),
        AffineStateWire::Finite {
            denominator,
            coefficients,
        } => {
            writer.token("FINITE");
            write_integer(writer, denominator);
            writer.token("COEFFS");
            writer.count(coefficients.len());
            for coefficient in coefficients {
                write_integer(writer, coefficient);
            }
        }
    }
}

fn read_affine_state(
    reader: &mut WireReader<'_>,
    local_space: &LocalSpaceWire,
) -> Result<AffineStateWire, String> {
    reader.expect("STATE")?;
    let state = match reader.next()? {
        b"NAN" => AffineStateWire::NaN,
        b"FINITE" => {
            let denominator = read_integer(reader)?;
            reader.expect("COEFFS")?;
            let count = reader.count()?;
            let coefficients = (0..count)
                .map(|_| read_integer(reader))
                .collect::<Result<Vec<_>, _>>()?;
            AffineStateWire::Finite {
                denominator,
                coefficients,
            }
        }
        _ => return Err("invalid affine state".to_owned()),
    };
    validate_affine_state(&state, local_space)?;
    Ok(state)
}

fn read_affine_input(
    reader: &mut WireReader<'_>,
    id_count: usize,
) -> Result<AffineInputWire, String> {
    reader.expect("AFF_INPUT")?;
    let local_space = read_local_space(reader, id_count)?;
    let state = read_affine_state(reader, &local_space)?;
    Ok(AffineInputWire { local_space, state })
}

fn read_affine_result(
    reader: &mut WireReader<'_>,
    id_count: usize,
) -> Result<AffineResultWire, String> {
    reader.expect("AFF_RESULT")?;
    let local_space = read_local_space(reader, id_count)?;
    reader.expect("FUNCTION")?;
    let function_space = read_space(reader, id_count)?;
    let state = read_affine_state(reader, &local_space)?;
    Ok(AffineResultWire {
        local_space,
        function_space,
        state,
    })
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum RequestPayload {
    Constraint(ConstraintWire),
    Affines(AffineInputWire, AffineInputWire),
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct RequestWire {
    operation: Operation,
    ids: Vec<IdWire>,
    payload: RequestPayload,
}

fn encode_request(request: &RequestWire) -> Vec<u8> {
    let mut writer = WireWriter::default();
    writer.token(WIRE_MAGIC);
    writer.token(WIRE_VERSION);
    writer.token("REQUEST");
    writer.token(request.operation.token());
    write_ids(&mut writer, &request.ids);
    match (&request.operation, &request.payload) {
        (Operation::ConstraintNegate, RequestPayload::Constraint(constraint)) => {
            write_constraint(&mut writer, constraint, request.ids.len());
        }
        (Operation::AffAdd, RequestPayload::Affines(left, right)) => {
            write_affine_input(&mut writer, left, request.ids.len());
            write_affine_input(&mut writer, right, request.ids.len());
        }
        _ => panic!("operation and request payload disagree"),
    }
    writer.token("END");
    writer.finish()
}
fn decode_request(bytes: &[u8]) -> Result<RequestWire, String> {
    let mut reader = WireReader::new(bytes);
    reader.expect(WIRE_MAGIC)?;
    reader.expect(WIRE_VERSION)?;
    reader.expect("REQUEST")?;
    let operation = Operation::parse(reader.next()?)?;
    let ids = read_ids(&mut reader)?;
    let payload = match operation {
        Operation::ConstraintNegate => {
            RequestPayload::Constraint(read_constraint(&mut reader, ids.len())?)
        }
        Operation::AffAdd => RequestPayload::Affines(
            read_affine_input(&mut reader, ids.len())?,
            read_affine_input(&mut reader, ids.len())?,
        ),
    };
    reader.expect("END")?;
    reader.finish()?;
    Ok(RequestWire {
        operation,
        ids,
        payload,
    })
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum FailureKind {
    InvalidOperation,
    IncompatibleSpace,
    OracleError,
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum ResultPayload {
    Constraint(ConstraintWire),
    Affine(AffineResultWire),
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum OutcomeWire {
    Ok(ResultPayload),
    Failure(FailureKind),
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct ResponseWire {
    operation: Operation,
    ids: Vec<IdWire>,
    outcome: OutcomeWire,
}

fn decode_response(bytes: &[u8]) -> Result<ResponseWire, String> {
    let mut reader = WireReader::new(bytes);
    reader.expect(WIRE_MAGIC)?;
    reader.expect(WIRE_VERSION)?;
    reader.expect("RESPONSE")?;
    let operation = Operation::parse(reader.next()?)?;
    reader.expect("OUTCOME")?;
    let outcome_token = reader.next()?;
    let (ids, outcome) = match outcome_token {
        b"OK" => {
            let ids = read_ids(&mut reader)?;
            let payload = match operation {
                Operation::ConstraintNegate => {
                    ResultPayload::Constraint(read_constraint(&mut reader, ids.len())?)
                }
                Operation::AffAdd => {
                    ResultPayload::Affine(read_affine_result(&mut reader, ids.len())?)
                }
            };
            (ids, OutcomeWire::Ok(payload))
        }
        b"INVALID_OPERATION" => (
            Vec::new(),
            OutcomeWire::Failure(FailureKind::InvalidOperation),
        ),
        b"INCOMPATIBLE_SPACE" => (
            Vec::new(),
            OutcomeWire::Failure(FailureKind::IncompatibleSpace),
        ),
        b"ORACLE_ERROR" => (Vec::new(), OutcomeWire::Failure(FailureKind::OracleError)),
        _ => return Err("invalid outcome classification".to_owned()),
    };
    reader.expect("END")?;
    reader.finish()?;
    Ok(ResponseWire {
        operation,
        ids,
        outcome,
    })
}

fn build_ids<'id>(ctx: &Context<'id>, specs: &[IdWire]) -> Vec<Id<'id>> {
    specs
        .iter()
        .map(|spec| {
            let token = IdToken::fresh();
            match &spec.name {
                Some(name) => ctx.id_with_token(name.as_str(), token),
                None => ctx.anonymous_id_with_token(token),
            }
        })
        .collect()
}

fn set_space_dim_ids<'id>(
    mut space: Space<'id>,
    dimension: SpaceDim,
    refs: &[Option<usize>],
    ids: &[Id<'id>],
) -> Space<'id> {
    for (position, reference) in refs.iter().enumerate() {
        if let Some(index) = reference {
            space = space.set_dim_id(dimension, position, &ids[*index]);
        }
    }
    space
}

fn build_space<'id>(ctx: &Context<'id>, wire: &SpaceWire, ids: &[Id<'id>]) -> Space<'id> {
    wire.validate(ids.len()).expect("valid wire space");
    let mut space = match wire.shape {
        SpaceShape::Params => ctx.params_space(wire.params.len()),
        SpaceShape::Set => ctx.set_space(wire.params.len(), wire.domain.len()),
        SpaceShape::Map => ctx.map_space(wire.params.len(), wire.domain.len(), wire.range.len()),
    };
    space = set_space_dim_ids(space, SpaceDim::Param, &wire.params, ids);
    match wire.shape {
        SpaceShape::Params => {}
        SpaceShape::Set => {
            if let Some(index) = wire.domain_tuple {
                space = space.set_tuple_id(SpaceTuple::Set, &ids[index]);
            }
            space = set_space_dim_ids(space, SpaceDim::Set, &wire.domain, ids);
        }
        SpaceShape::Map => {
            if let Some(index) = wire.domain_tuple {
                space = space.set_tuple_id(SpaceTuple::In, &ids[index]);
            }
            if let Some(index) = wire.range_tuple {
                space = space.set_tuple_id(SpaceTuple::Out, &ids[index]);
            }
            space = set_space_dim_ids(space, SpaceDim::In, &wire.domain, ids);
            space = set_space_dim_ids(space, SpaceDim::Out, &wire.range, ids);
        }
    }
    space
}

fn vector_from_integers<'id>(ctx: &Context<'id>, values: &[IntegerWire]) -> IntVec<'id> {
    let mut vector = IntVec::zero(ctx, values.len());
    for (position, value) in values.iter().enumerate() {
        vector = vector.set_element(position, value.to_val(ctx));
    }
    vector
}

fn build_local_space<'id>(
    ctx: &Context<'id>,
    wire: &LocalSpaceWire,
    ids: &[Id<'id>],
) -> LocalSpace<'id> {
    wire.validate(ids.len()).expect("valid wire local space");
    let mut local = LocalSpace::from(build_space(ctx, &wire.space, ids));
    let base = wire
        .space
        .total_dim()
        .checked_add(1)
        .expect("local division base width overflow");
    for (position, division) in wire.divisions.iter().enumerate() {
        if !division.known {
            local = local.add_unknown();
            continue;
        }
        let prefix = base
            .checked_add(position)
            .expect("local division prefix overflow");
        assert!(
            division.coefficients[prefix..]
                .iter()
                .all(IntegerWire::is_zero),
            "input division references a later local"
        );
        let coefficients = vector_from_integers(ctx, &division.coefficients[..prefix]);
        local = local.add_division(division.denominator.to_val(ctx), coefficients);
    }
    local
}

fn build_constraint<'id>(
    ctx: &Context<'id>,
    wire: &ConstraintWire,
    ids: &[Id<'id>],
) -> Constraint<'id> {
    wire.validate(ids.len()).expect("valid wire constraint");
    Constraint::new(
        build_local_space(ctx, &wire.local_space, ids),
        wire.kind,
        vector_from_integers(ctx, &wire.coefficients),
    )
}

fn build_affine<'id>(ctx: &Context<'id>, wire: &AffineInputWire, ids: &[Id<'id>]) -> Aff<'id> {
    wire.local_space
        .validate(ids.len())
        .expect("valid affine local space");
    validate_affine_state(&wire.state, &wire.local_space).expect("valid affine state");
    let local = build_local_space(ctx, &wire.local_space, ids);
    match &wire.state {
        AffineStateWire::NaN => Aff::nan_on_domain(local),
        AffineStateWire::Finite {
            denominator,
            coefficients,
        } => Aff::from_coefficients(
            local,
            denominator.to_val(ctx),
            vector_from_integers(ctx, coefficients),
        ),
    }
}

struct IdCollector<'id> {
    ids: Vec<Id<'id>>,
}

impl<'id> IdCollector<'id> {
    fn new() -> Self {
        Self { ids: Vec::new() }
    }

    fn observe(&mut self, id: Option<&Id<'id>>) -> Option<usize> {
        let id = id?;
        if let Some(index) = self.ids.iter().position(|known| known == id) {
            return Some(index);
        }
        let index = self.ids.len();
        self.ids.push(id.clone());
        Some(index)
    }

    fn wire_ids(&self) -> Vec<IdWire> {
        self.ids
            .iter()
            .map(|id| IdWire {
                name: id.name().map(str::to_owned),
            })
            .collect()
    }
}

fn observe_space<'id>(space: &Space<'id>, ids: &mut IdCollector<'id>) -> SpaceWire {
    let shape = if space.is_params() {
        SpaceShape::Params
    } else if space.is_set() {
        SpaceShape::Set
    } else {
        assert!(space.is_map(), "unrecognized runtime space shape");
        SpaceShape::Map
    };
    let params = (0..space.dim(SpaceDim::Param).expect("parameter dimensions"))
        .map(|position| ids.observe(space.dim_id(SpaceDim::Param, position)))
        .collect::<Vec<_>>();
    let (domain_tuple, range_tuple) = match shape {
        SpaceShape::Params => (None, None),
        SpaceShape::Set => (ids.observe(space.tuple_id(SpaceTuple::Set)), None),
        SpaceShape::Map => (
            ids.observe(space.tuple_id(SpaceTuple::In)),
            ids.observe(space.tuple_id(SpaceTuple::Out)),
        ),
    };
    let domain_dimension = match shape {
        SpaceShape::Params => None,
        SpaceShape::Set => Some(SpaceDim::Set),
        SpaceShape::Map => Some(SpaceDim::In),
    };
    let domain = domain_dimension.map_or_else(Vec::new, |dimension| {
        (0..space.dim(dimension).expect("domain dimensions"))
            .map(|position| ids.observe(space.dim_id(dimension, position)))
            .collect()
    });
    let range = if shape == SpaceShape::Map {
        (0..space.dim(SpaceDim::Out).expect("range dimensions"))
            .map(|position| ids.observe(space.dim_id(SpaceDim::Out, position)))
            .collect()
    } else {
        Vec::new()
    };
    SpaceWire {
        shape,
        params,
        domain_tuple,
        range_tuple,
        domain,
        range,
    }
}

fn integers_from_vector(vector: &IntVec<'_>) -> Vec<IntegerWire> {
    (0..vector.len())
        .map(|position| IntegerWire::from_val(&vector.element(position)))
        .collect()
}

fn observe_local_space<'id>(local: &LocalSpace<'id>, ids: &mut IdCollector<'id>) -> LocalSpaceWire {
    let space = observe_space(local.space(), ids);
    let coefficient_count = space
        .total_dim()
        .checked_add(local.n_div())
        .expect("local division width overflow");
    let divisions = (0..local.n_div())
        .map(|position| match local.division(position) {
            Some((denominator, coefficients)) => DivisionWire {
                known: true,
                denominator: IntegerWire::from_val(&denominator),
                coefficients: integers_from_vector(&coefficients),
            },
            None => DivisionWire {
                known: false,
                denominator: IntegerWire::zero(),
                coefficients: vec![IntegerWire::zero(); coefficient_count],
            },
        })
        .collect();
    LocalSpaceWire { space, divisions }
}

fn response_from_constraint(constraint: &Constraint<'_>) -> ResponseWire {
    let mut collector = IdCollector::new();
    let local_space = observe_local_space(constraint.local_space(), &mut collector);
    let payload = ConstraintWire {
        kind: constraint.kind(),
        local_space,
        coefficients: integers_from_vector(&constraint.coefficients()),
    };
    ResponseWire {
        operation: Operation::ConstraintNegate,
        ids: collector.wire_ids(),
        outcome: OutcomeWire::Ok(ResultPayload::Constraint(payload)),
    }
}

fn response_from_affine(affine: &Aff<'_>) -> ResponseWire {
    let mut collector = IdCollector::new();
    let local_space = observe_local_space(affine.local_space(), &mut collector);
    let function_space = observe_space(&affine.function_space().into_space(), &mut collector);
    let state = if affine.is_nan() {
        AffineStateWire::NaN
    } else {
        AffineStateWire::Finite {
            denominator: IntegerWire::from_val(&affine.denominator()),
            coefficients: integers_from_vector(
                &affine.coefficients().expect("finite affine coefficients"),
            ),
        }
    };
    ResponseWire {
        operation: Operation::AffAdd,
        ids: collector.wire_ids(),
        outcome: OutcomeWire::Ok(ResultPayload::Affine(AffineResultWire {
            local_space,
            function_space,
            state,
        })),
    }
}

fn run_rust(request: &RequestWire) -> ResponseWire {
    Context::with(|ctx| {
        let ids = build_ids(&ctx, &request.ids);
        match (&request.operation, &request.payload) {
            (Operation::ConstraintNegate, RequestPayload::Constraint(wire)) => {
                response_from_constraint(&build_constraint(&ctx, wire, &ids).negate())
            }
            (Operation::AffAdd, RequestPayload::Affines(left, right)) => {
                let left = build_affine(&ctx, left, &ids);
                let right = build_affine(&ctx, right, &ids);
                match left.add(right) {
                    Ok(result) => response_from_affine(&result),
                    Err(error) => ResponseWire {
                        operation: Operation::AffAdd,
                        ids: Vec::new(),
                        outcome: OutcomeWire::Failure(match error.kind() {
                            CompatibilityKind::ParameterAlignment
                            | CompatibilityKind::Space
                            | CompatibilityKind::LocalSpace => FailureKind::IncompatibleSpace,
                        }),
                    },
                }
            }
            _ => panic!("operation and request payload disagree"),
        }
    })
}

fn compare_value<T: std::fmt::Debug + PartialEq>(
    path: &str,
    expected: &T,
    actual: &T,
) -> Result<(), String> {
    if expected == actual {
        Ok(())
    } else {
        Err(format!("{path}: expected {expected:?}, actual {actual:?}"))
    }
}

fn compare_integer(path: &str, expected: &IntegerWire, actual: &IntegerWire) -> Result<(), String> {
    if expected == actual {
        Ok(())
    } else {
        Err(format!(
            "{path}: expected {}, actual {}",
            expected.summary(),
            actual.summary()
        ))
    }
}

fn compare_refs(
    path: &str,
    expected: &[Option<usize>],
    actual: &[Option<usize>],
) -> Result<(), String> {
    compare_value(&format!("{path}.len"), &expected.len(), &actual.len())?;
    for (index, (expected, actual)) in expected.iter().zip(actual).enumerate() {
        compare_value(&format!("{path}[{index}]"), expected, actual)?;
    }
    Ok(())
}

fn compare_space(path: &str, expected: &SpaceWire, actual: &SpaceWire) -> Result<(), String> {
    compare_value(&format!("{path}.shape"), &expected.shape, &actual.shape)?;
    compare_refs(&format!("{path}.params"), &expected.params, &actual.params)?;
    compare_value(
        &format!("{path}.domain_tuple"),
        &expected.domain_tuple,
        &actual.domain_tuple,
    )?;
    compare_value(
        &format!("{path}.range_tuple"),
        &expected.range_tuple,
        &actual.range_tuple,
    )?;
    compare_refs(&format!("{path}.domain"), &expected.domain, &actual.domain)?;
    compare_refs(&format!("{path}.range"), &expected.range, &actual.range)
}

fn compare_integers(
    path: &str,
    expected: &[IntegerWire],
    actual: &[IntegerWire],
) -> Result<(), String> {
    compare_value(&format!("{path}.len"), &expected.len(), &actual.len())?;
    for (index, (expected, actual)) in expected.iter().zip(actual).enumerate() {
        compare_integer(&format!("{path}[{index}]"), expected, actual)?;
    }
    Ok(())
}

fn compare_local_space(
    path: &str,
    expected: &LocalSpaceWire,
    actual: &LocalSpaceWire,
) -> Result<(), String> {
    compare_space(&format!("{path}.space"), &expected.space, &actual.space)?;
    compare_value(
        &format!("{path}.divisions.len"),
        &expected.divisions.len(),
        &actual.divisions.len(),
    )?;
    for (index, (expected, actual)) in expected.divisions.iter().zip(&actual.divisions).enumerate()
    {
        let division_path = format!("{path}.divisions[{index}]");
        compare_value(
            &format!("{division_path}.known"),
            &expected.known,
            &actual.known,
        )?;
        compare_integer(
            &format!("{division_path}.denominator"),
            &expected.denominator,
            &actual.denominator,
        )?;
        compare_integers(
            &format!("{division_path}.coefficients"),
            &expected.coefficients,
            &actual.coefficients,
        )?;
    }
    Ok(())
}

fn compare_constraint(
    path: &str,
    expected: &ConstraintWire,
    actual: &ConstraintWire,
) -> Result<(), String> {
    compare_value(&format!("{path}.kind"), &expected.kind, &actual.kind)?;
    compare_local_space(
        &format!("{path}.local_space"),
        &expected.local_space,
        &actual.local_space,
    )?;
    compare_integers(
        &format!("{path}.coefficients"),
        &expected.coefficients,
        &actual.coefficients,
    )
}

fn compare_affine_state(
    path: &str,
    expected: &AffineStateWire,
    actual: &AffineStateWire,
) -> Result<(), String> {
    match (expected, actual) {
        (AffineStateWire::NaN, AffineStateWire::NaN) => Ok(()),
        (
            AffineStateWire::Finite {
                denominator: expected_denominator,
                coefficients: expected_coefficients,
            },
            AffineStateWire::Finite {
                denominator: actual_denominator,
                coefficients: actual_coefficients,
            },
        ) => {
            compare_integer(
                &format!("{path}.denominator"),
                expected_denominator,
                actual_denominator,
            )?;
            compare_integers(
                &format!("{path}.coefficients"),
                expected_coefficients,
                actual_coefficients,
            )
        }
        _ => Err(format!(
            "{path}.kind: expected {expected:?}, actual {actual:?}"
        )),
    }
}

fn compare_affine(
    path: &str,
    expected: &AffineResultWire,
    actual: &AffineResultWire,
) -> Result<(), String> {
    compare_local_space(
        &format!("{path}.local_space"),
        &expected.local_space,
        &actual.local_space,
    )?;
    compare_space(
        &format!("{path}.function_space"),
        &expected.function_space,
        &actual.function_space,
    )?;
    compare_affine_state(path, &expected.state, &actual.state)
}

fn compare_responses(expected: &ResponseWire, actual: &ResponseWire) -> Result<(), String> {
    compare_value("operation", &expected.operation, &actual.operation)?;
    compare_value("ids.len", &expected.ids.len(), &actual.ids.len())?;
    for (index, (expected, actual)) in expected.ids.iter().zip(&actual.ids).enumerate() {
        compare_value(&format!("ids[{index}].name"), &expected.name, &actual.name)?;
    }
    match (&expected.outcome, &actual.outcome) {
        (OutcomeWire::Failure(expected), OutcomeWire::Failure(actual)) => {
            compare_value("outcome", expected, actual)
        }
        (
            OutcomeWire::Ok(ResultPayload::Constraint(expected)),
            OutcomeWire::Ok(ResultPayload::Constraint(actual)),
        ) => compare_constraint("result.constraint", expected, actual),
        (
            OutcomeWire::Ok(ResultPayload::Affine(expected)),
            OutcomeWire::Ok(ResultPayload::Affine(actual)),
        ) => compare_affine("result.aff", expected, actual),
        _ => Err(format!(
            "outcome.kind: expected {:?}, actual {:?}",
            expected.outcome, actual.outcome
        )),
    }
}

fn set_space(ids: &[Option<usize>], tuple: Option<usize>) -> SpaceWire {
    SpaceWire {
        shape: SpaceShape::Set,
        params: vec![ids[0]],
        domain_tuple: tuple,
        range_tuple: None,
        domain: vec![ids[1]],
        range: Vec::new(),
    }
}

fn known_division(denominator: i64, coefficients: impl IntoIterator<Item = i64>) -> DivisionWire {
    DivisionWire {
        known: true,
        denominator: IntegerWire::from_i64(denominator),
        coefficients: coefficients
            .into_iter()
            .map(IntegerWire::from_i64)
            .collect(),
    }
}

fn constraint_request() -> RequestWire {
    let ids = vec![
        IdWire {
            name: Some("S".to_owned()),
        },
        IdWire {
            name: Some("coord".to_owned()),
        },
    ];
    let local_space = LocalSpaceWire {
        space: set_space(&[Some(1), Some(1)], Some(0)),
        divisions: vec![known_division(5, [2, 1, 3])],
    };
    let large = IntegerWire::from_chunks(
        IntegerSign::Positive,
        vec![0x7b, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    );
    RequestWire {
        operation: Operation::ConstraintNegate,
        ids,
        payload: RequestPayload::Constraint(ConstraintWire {
            kind: ConstraintKind::Inequality,
            local_space,
            coefficients: vec![
                IntegerWire::from_i64(7),
                large,
                IntegerWire::from_i64(-5),
                IntegerWire::from_i64(9),
            ],
        }),
    }
}

fn affine_request() -> RequestWire {
    let ids = vec![
        IdWire {
            name: Some("A".to_owned()),
        },
        IdWire {
            name: Some("p".to_owned()),
        },
        IdWire {
            name: Some("i".to_owned()),
        },
    ];
    let space = set_space(&[Some(1), Some(2)], Some(0));
    let left = AffineInputWire {
        local_space: LocalSpaceWire {
            space: space.clone(),
            divisions: vec![known_division(5, [1, 1, 2])],
        },
        state: AffineStateWire::Finite {
            denominator: IntegerWire::from_i64(6),
            coefficients: vec![
                IntegerWire::from_chunks(
                    IntegerSign::Positive,
                    vec![0x7b, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
                ),
                IntegerWire::from_i64(7),
                IntegerWire::from_i64(-5),
                IntegerWire::from_i64(11),
            ],
        },
    };
    let right = AffineInputWire {
        local_space: LocalSpaceWire {
            space,
            divisions: vec![known_division(7, [3, 2, -1])],
        },
        state: AffineStateWire::Finite {
            denominator: IntegerWire::from_i64(10),
            coefficients: vec![
                IntegerWire::from_chunks(
                    IntegerSign::Negative,
                    vec![0x13, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2],
                ),
                IntegerWire::from_i64(-4),
                IntegerWire::from_i64(13),
                IntegerWire::from_i64(-9),
            ],
        },
    };
    RequestWire {
        operation: Operation::AffAdd,
        ids,
        payload: RequestPayload::Affines(left, right),
    }
}

fn run_rust_from_wire(request: &RequestWire) -> ResponseWire {
    let encoded = encode_request(request);
    let decoded = decode_request(&encoded)
        .unwrap_or_else(|error| panic!("failed to decode Rust oracle request: {error}"));
    run_rust(&decoded)
}

fn run_c(request: &RequestWire) -> ResponseWire {
    let encoded = encode_request(request);
    decode_response(&run_oracle(&encoded, request.operation))
        .unwrap_or_else(|error| panic!("failed to decode C oracle response: {error}"))
}

#[test]
fn constraint_negation_matches_same_source_c() {
    let request = constraint_request();
    let RequestPayload::Constraint(input) = &request.payload else {
        unreachable!();
    };
    assert!(
        input.coefficients[1].chunks.len() > std::mem::size_of::<i64>(),
        "probe coefficient must exceed i64"
    );
    let rust = run_rust_from_wire(&request);
    let c = run_c(&request);
    compare_responses(&rust, &c).unwrap_or_else(|mismatch| panic!("{mismatch}"));

    let OutcomeWire::Ok(ResultPayload::Constraint(result)) = rust.outcome else {
        panic!("constraint negation did not succeed");
    };
    assert_eq!(result.coefficients[0], IntegerWire::from_i64(-8));
    assert_eq!(result.local_space.divisions.len(), 1);
    assert_eq!(
        result.local_space.space.params[0], result.local_space.space.domain[0],
        "metadata alias pattern must survive negation"
    );
}

#[test]
fn affine_addition_matches_same_source_c() {
    let request = affine_request();
    let RequestPayload::Affines(left, right) = &request.payload else {
        unreachable!();
    };
    let AffineStateWire::Finite {
        denominator: left_denominator,
        coefficients: left_coefficients,
    } = &left.state
    else {
        unreachable!();
    };
    let AffineStateWire::Finite {
        denominator: right_denominator,
        coefficients: right_coefficients,
    } = &right.state
    else {
        unreachable!();
    };
    assert!(left_coefficients[0].chunks.len() > std::mem::size_of::<i64>());
    assert!(right_coefficients[0].chunks.len() > std::mem::size_of::<i64>());
    assert_eq!(left_denominator, &IntegerWire::from_i64(6));
    assert_eq!(right_denominator, &IntegerWire::from_i64(10));

    let rust = run_rust_from_wire(&request);
    let c = run_c(&request);
    compare_responses(&rust, &c).unwrap_or_else(|mismatch| panic!("{mismatch}"));

    let OutcomeWire::Ok(ResultPayload::Affine(result)) = rust.outcome else {
        panic!("affine addition did not succeed");
    };
    let AffineStateWire::Finite { denominator, .. } = result.state else {
        panic!("affine addition returned NaN");
    };
    assert_eq!(denominator, IntegerWire::from_i64(30));
    assert_eq!(result.local_space.divisions.len(), 2);
    assert_eq!(result.function_space.shape, SpaceShape::Map);
    assert_eq!(result.function_space.range.len(), 1);
}

#[test]
fn structural_comparator_names_the_changed_nested_field() {
    let request = affine_request();
    let expected = run_c(&request);
    let mut actual = expected.clone();
    let OutcomeWire::Ok(ResultPayload::Affine(affine)) = &mut actual.outcome else {
        panic!("valid affine oracle record expected");
    };
    let AffineStateWire::Finite { coefficients, .. } = &mut affine.state else {
        panic!("finite affine oracle record expected");
    };
    coefficients[2] = IntegerWire::from_i64(999);
    let mismatch = compare_responses(&expected, &actual).expect_err("mutation must be detected");
    assert!(
        mismatch.starts_with("result.aff.coefficients[2]:"),
        "unexpected mismatch path: {mismatch}"
    );
}

fn decode_tokens(bytes: &[u8]) -> Vec<Vec<u8>> {
    let mut reader = WireReader::new(bytes);
    let mut tokens = Vec::new();
    while reader.position < bytes.len() {
        tokens.push(reader.next().expect("valid token stream").to_vec());
    }
    tokens
}

fn encode_tokens(tokens: &[Vec<u8>]) -> Vec<u8> {
    let mut writer = WireWriter::default();
    for token in tokens {
        writer.token_bytes(token);
    }
    writer.finish()
}

fn replace_token_after(tokens: &mut [Vec<u8>], marker: &[u8], replacement: &[u8]) {
    let position = tokens
        .iter()
        .position(|token| token == marker)
        .expect("marker token exists");
    tokens[position + 1] = replacement.to_vec();
}

#[test]
fn c_oracle_rejects_malformed_protocol_records() {
    let valid = encode_request(&constraint_request());
    let valid_tokens = decode_tokens(&valid);
    let mut cases = Vec::<(&str, Vec<u8>)>::new();

    let mut tokens = valid_tokens.clone();
    tokens[1] = b"2".to_vec();
    cases.push(("version", encode_tokens(&tokens)));

    let mut tokens = valid_tokens.clone();
    tokens[2] = b"BOGUS".to_vec();
    cases.push(("tag", encode_tokens(&tokens)));

    let mut tokens = valid_tokens.clone();
    tokens[3] = b"UNKNOWN_OPERATION".to_vec();
    cases.push(("operation", encode_tokens(&tokens)));

    let mut tokens = valid_tokens.clone();
    replace_token_after(&mut tokens, b"IDS", b"99999999999999999999999999999999");
    cases.push(("count", encode_tokens(&tokens)));

    let mut tokens = valid_tokens.clone();
    replace_token_after(&mut tokens, b"SIGN", b"SIDEWAYS");
    cases.push(("sign", encode_tokens(&tokens)));

    let mut tokens = valid_tokens.clone();
    replace_token_after(&mut tokens, b"CHUNKS", b"0g");
    cases.push(("chunks", encode_tokens(&tokens)));

    let mut trailing = valid.clone();
    trailing.extend_from_slice(b"1:x\n");
    cases.push(("trailing", trailing));
    cases.push(("length", b"01:X\n".to_vec()));
    cases.push(("truncated", b"5:abc".to_vec()));

    for (case, input) in cases {
        let rust_error =
            decode_request(&input).expect_err("malformed request must be rejected in Rust");
        assert!(
            !rust_error.is_empty(),
            "malformed {case} request had no Rust diagnostic"
        );
        let output = run_oracle_raw(&input);
        assert_eq!(
            output.status.code(),
            Some(2),
            "malformed {case} record was not classified as a protocol error\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr),
        );
        assert!(
            String::from_utf8_lossy(&output.stderr).contains("wire protocol error"),
            "malformed {case} record lacked useful diagnostics: {}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
}

#[test]
fn rust_decoder_rejects_malformed_protocol_records() {
    let valid = run_oracle(
        &encode_request(&constraint_request()),
        Operation::ConstraintNegate,
    );
    let valid_tokens = decode_tokens(&valid);
    let mut cases = Vec::<(&str, Vec<u8>)>::new();

    let mut tokens = valid_tokens.clone();
    tokens[1] = b"2".to_vec();
    cases.push(("version", encode_tokens(&tokens)));

    let mut tokens = valid_tokens.clone();
    tokens[2] = b"BOGUS".to_vec();
    cases.push(("tag", encode_tokens(&tokens)));

    let mut tokens = valid_tokens.clone();
    replace_token_after(&mut tokens, b"IDS", b"99999999999999999999999999999999");
    cases.push(("count", encode_tokens(&tokens)));

    let mut tokens = valid_tokens.clone();
    replace_token_after(&mut tokens, b"SIGN", b"SIDEWAYS");
    cases.push(("sign", encode_tokens(&tokens)));

    let mut tokens = valid_tokens.clone();
    replace_token_after(&mut tokens, b"CHUNKS", b"0g");
    cases.push(("chunks", encode_tokens(&tokens)));

    let mut trailing = valid.clone();
    trailing.extend_from_slice(b"1:x\n");
    cases.push(("trailing", trailing));
    cases.push(("length", b"01:X\n".to_vec()));
    cases.push(("truncated", b"5:abc".to_vec()));

    for (case, input) in cases {
        let error = decode_response(&input)
            .expect_err("malformed response must be rejected by the Rust decoder");
        assert!(
            !error.is_empty(),
            "malformed {case} record had no diagnostic"
        );
    }
}

fn helper_oracle_path(output: &Output) -> PathBuf {
    assert!(
        output.status.success(),
        "oracle path helper failed with {}\nstdout:\n{}\nstderr:\n{}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
    let stdout = String::from_utf8(output.stdout.clone()).expect("helper stdout is UTF-8");
    let path = stdout
        .lines()
        .find_map(|line| line.split_once(PATH_MARKER).map(|(_, path)| path.trim()))
        .expect("helper printed its oracle path");
    PathBuf::from(path)
}

#[test]
fn concurrent_test_processes_use_distinct_oracle_executables() {
    let _ = oracle_binary();
    let current_exe = env::current_exe().expect("current integration test executable");
    let launch = || {
        Command::new(&current_exe)
            .args([
                "--exact",
                "relation_affine_oracle_path_process_helper",
                "--nocapture",
                "--test-threads=1",
            ])
            .env(PATH_HELPER_ENV, "1")
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("launch oracle path helper process")
    };
    let first = launch();
    let second = launch();
    let first = helper_oracle_path(&first.wait_with_output().expect("wait for first helper"));
    let second = helper_oracle_path(&second.wait_with_output().expect("wait for second helper"));
    assert_ne!(
        first, second,
        "fresh processes reused one oracle executable"
    );
    assert!(first.is_file(), "first process oracle does not exist");
    assert!(second.is_file(), "second process oracle does not exist");
}

#[test]
fn relation_affine_oracle_path_process_helper() {
    if env::var_os(PATH_HELPER_ENV).is_some() {
        println!("{PATH_MARKER}{}", oracle_binary().display());
    }
}
