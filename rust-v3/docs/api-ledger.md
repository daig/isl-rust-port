# `isl` Complete Public API Signature Ledger

> Auto-generated from `cargo doc --no-deps --all-features` via `rust-v3/scripts/gen_api_ledger.py`.
> Verified against live `rustdoc` output by `tests/api_ledger.rs` — **do not edit manually**.
> **Coverage:** 120 top-level public items, 2922 inherent public methods (all macros expanded).

## Table of Contents

- [1. Context, Options, Cancellation & Errors](#1-context-options-cancellation--errors) (26 items)
- [2. Values, Identifiers, Dense Storage & Graphs](#2-values-identifiers-dense-storage--graphs) (14 items)
- [3. Spaces, Local Spaces & Constraints](#3-spaces-local-spaces--constraints) (12 items)
- [4. Sets, Maps, Unions, Points & Derived Geometry](#4-sets-maps-unions-points--derived-geometry) (14 items)
- [5. Affine, Piecewise & Multi-Valued Expressions](#5-affine-piecewise--multi-valued-expressions) (10 items)
- [6. Quasi-Polynomials, Folds & Bounds (feature: polynomial)](#6-quasi-polynomials-folds--bounds-feature-polynomial) (8 items)
- [7. Dependence & Dataflow Analysis](#7-dependence--dataflow-analysis) (8 items)
- [8. Schedules, Scheduler & Tree Transforms](#8-schedules-scheduler--tree-transforms) (10 items)
- [9. Polyhedral AST & Code Generation](#9-polyhedral-ast--code-generation) (9 items)
- [10. Printing, Parsing & Streaming I/O](#10-printing-parsing--streaming-io) (9 items)

## 1. Context, Options, Cancellation & Errors

### `Context` (struct) — `!Send + !Sync`

```rust
pub struct Context();
```

**Traits:** `Clone`, `Debug`, `Default`

- `pub fn abort(&self)`
- `pub fn anonymous_id(&self) -> Id`
- `pub fn anonymous_id_with_token(&self, token: IdToken) -> Id`
- `pub fn ast_always_print_block(&self) -> bool`
- `pub fn ast_block(&self, children: Vec<AstNode>) -> AstNode`
- `pub fn ast_build_allow_else(&self) -> bool`
- `pub fn ast_build_allow_or(&self) -> bool`
- `pub fn ast_build_atomic_upper_bound(&self) -> bool`
- `pub fn ast_build_detect_min_max(&self) -> bool`
- `pub fn ast_build_exploit_nested_bounds(&self) -> bool`
- `pub fn ast_build_group_coscheduled(&self) -> bool`
- `pub fn ast_build_prefer_pdiv(&self) -> bool`
- `pub fn ast_build_scale_strides(&self) -> bool`
- `pub fn ast_build_separation_bounds(&self) -> SeparationBounds`
- `pub fn ast_iterator_type(&self) -> String`
- `pub fn ast_print_macro_once(&self) -> bool`
- `pub fn ast_print_outermost_block(&self) -> bool`
- `pub fn bernstein_recurse(&self) -> BernsteinRecurse`
- `pub fn bernstein_triangulate(&self) -> bool`
- `pub fn bound_algorithm(&self) -> BoundAlgorithm`
- `pub fn cancel_token(&self) -> CancelToken`
- `pub fn check(&self) -> LimitResult<()>`
- `pub fn closure(&self) -> ClosureAlgorithm`
- `pub fn coalesce_bounded_wrapping(&self) -> bool`
- `pub fn coalesce_preserve_locals(&self) -> bool`
- `pub fn convex_hull(&self) -> ConvexHullAlgorithm`
- `pub fn gbr(&self) -> GbrMode`
- `pub fn gbr_only_first(&self) -> bool`
- `pub fn id<'name>(&self, name: impl IntoName<'name>) -> Id`
- `pub fn id_with_token<'name>(&self, name: impl IntoName<'name>, token: IdToken) -> Id`
- `pub fn int_mat(&self, rows: Vec<Vec<i64>>) -> IntMat`
- `pub fn int_vec(&self, values: impl IntoIterator<Item = i64>) -> IntVec`
- `pub fn is_aborted(&self) -> bool`
- `pub fn map_space(&self, parameters: usize, input_dimensions: usize, output_dimensions: usize) -> MapSpace`
- `pub fn max_operations(&self) -> u64`
- `pub fn new() -> Self`
- `pub fn operations(&self) -> u64`
- `pub fn params_space(&self, parameters: usize) -> Space`
- `pub fn pip_context(&self) -> PipContext`
- `pub fn pip_symmetry(&self) -> bool`
- `pub fn read_aff(&self, input: &str) -> ParseResult<Aff>`
- `pub fn read_basic_map(&self, input: &str) -> ParseResult<BasicMap>`
- `pub fn read_basic_set(&self, input: &str) -> ParseResult<BasicSet>`
- `pub fn read_map(&self, input: &str) -> ParseResult<Map>`
- `pub fn read_multi_aff(&self, input: &str) -> ParseResult<MultiAff>`
- `pub fn read_multi_pw_aff(&self, input: &str) -> ParseResult<MultiPwAff>`
- `pub fn read_multi_union_pw_aff(&self, input: &str) -> ParseResult<MultiUnionPwAff>`
- `pub fn read_pw_aff(&self, input: &str) -> ParseResult<PwAff>`
- `pub fn read_pw_multi_aff(&self, input: &str) -> ParseResult<PwMultiAff>`
- `pub fn read_pw_qpolynomial(&self, input: &str) -> ParseResult<PwQPolynomial>`
- `pub fn read_pw_qpolynomial_fold(&self, input: &str) -> ParseResult<PwQPolynomialFold>`
- `pub fn read_qpolynomial(&self, input: &str) -> ParseResult<QPolynomial>`
- `pub fn read_schedule(&self, input: &str) -> ParseResult<Schedule>`
- `pub fn read_schedule_constraints(&self, input: &str) -> ParseResult<ScheduleConstraints>`
- `pub fn read_set(&self, input: &str) -> ParseResult<Set>`
- `pub fn read_space(&self, input: &str) -> ParseResult<Space>`
- `pub fn read_union_access_info(&self, input: &str) -> ParseResult<UnionAccessInfo>`
- `pub fn read_union_map(&self, input: &str) -> ParseResult<UnionMap>`
- `pub fn read_union_pw_aff(&self, input: &str) -> ParseResult<UnionPwAff>`
- `pub fn read_union_pw_multi_aff(&self, input: &str) -> ParseResult<UnionPwMultiAff>`
- `pub fn read_union_pw_qpolynomial(&self, input: &str) -> ParseResult<UnionPwQPolynomial>`
- `pub fn read_union_pw_qpolynomial_fold(&self, input: &str) -> ParseResult<UnionPwQPolynomialFold>`
- `pub fn read_union_set(&self, input: &str) -> ParseResult<UnionSet>`
- `pub fn read_val(&self, input: &str) -> ParseResult<Val>`
- `pub fn reset_operations(&self)`
- `pub fn resume(&self)`
- `pub fn same_context(&self, other: &Self) -> bool`
- `pub fn schedule_algorithm(&self) -> ScheduleAlgorithm`
- `pub fn schedule_carry_self_first(&self) -> bool`
- `pub fn schedule_max_coefficient(&self) -> i32`
- `pub fn schedule_max_constant_term(&self) -> i32`
- `pub fn schedule_maximize_band_depth(&self) -> bool`
- `pub fn schedule_maximize_coincidence(&self) -> bool`
- `pub fn schedule_outer_coincidence(&self) -> bool`
- `pub fn schedule_parametric(&self) -> bool`
- `pub fn schedule_separate_components(&self) -> bool`
- `pub fn schedule_serialize_sccs(&self) -> bool`
- `pub fn schedule_split_scaled(&self) -> bool`
- `pub fn schedule_treat_coalescing(&self) -> bool`
- `pub fn schedule_whole_component(&self) -> bool`
- `pub fn set_ast_always_print_block(&self, value: bool)`
- `pub fn set_ast_build_allow_else(&self, value: bool)`
- `pub fn set_ast_build_allow_or(&self, value: bool)`
- `pub fn set_ast_build_atomic_upper_bound(&self, value: bool)`
- `pub fn set_ast_build_detect_min_max(&self, value: bool)`
- `pub fn set_ast_build_exploit_nested_bounds(&self, value: bool)`
- `pub fn set_ast_build_group_coscheduled(&self, value: bool)`
- `pub fn set_ast_build_prefer_pdiv(&self, value: bool)`
- `pub fn set_ast_build_scale_strides(&self, value: bool)`
- `pub fn set_ast_build_separation_bounds(&self, value: SeparationBounds)`
- `pub fn set_ast_iterator_type(&self, value: impl Into<String>)`
- `pub fn set_ast_print_macro_once(&self, value: bool)`
- `pub fn set_ast_print_outermost_block(&self, value: bool)`
- `pub fn set_bernstein_recurse(&self, value: BernsteinRecurse)`
- `pub fn set_bernstein_triangulate(&self, value: bool)`
- `pub fn set_bound_algorithm(&self, value: BoundAlgorithm)`
- `pub fn set_closure(&self, value: ClosureAlgorithm)`
- `pub fn set_coalesce_bounded_wrapping(&self, value: bool)`
- `pub fn set_coalesce_preserve_locals(&self, value: bool)`
- `pub fn set_convex_hull(&self, value: ConvexHullAlgorithm)`
- `pub fn set_gbr(&self, value: GbrMode)`
- `pub fn set_gbr_only_first(&self, value: bool)`
- `pub fn set_max_operations(&self, limit: u64)`
- `pub fn set_pip_context(&self, value: PipContext)`
- `pub fn set_pip_symmetry(&self, value: bool)`
- `pub fn set_schedule_algorithm(&self, value: ScheduleAlgorithm)`
- `pub fn set_schedule_carry_self_first(&self, value: bool)`
- `pub fn set_schedule_max_coefficient(&self, value: i32)`
- `pub fn set_schedule_max_constant_term(&self, value: i32)`
- `pub fn set_schedule_maximize_band_depth(&self, value: bool)`
- `pub fn set_schedule_maximize_coincidence(&self, value: bool)`
- `pub fn set_schedule_outer_coincidence(&self, value: bool)`
- `pub fn set_schedule_parametric(&self, value: bool)`
- `pub fn set_schedule_separate_components(&self, value: bool)`
- `pub fn set_schedule_serialize_sccs(&self, value: bool)`
- `pub fn set_schedule_split_scaled(&self, value: bool)`
- `pub fn set_schedule_treat_coalescing(&self, value: bool)`
- `pub fn set_schedule_whole_component(&self, value: bool)`
- `pub fn set_space(&self, parameters: usize, dimensions: usize) -> SetSpace`
- `pub fn set_tile_scale_tile_loops(&self, value: bool)`
- `pub fn set_tile_shift_point_loops(&self, value: bool)`
- `pub fn stream_str<'a>(&self, input: &'a str) -> Stream<'a>`
- `pub fn tile_scale_tile_loops(&self) -> bool`
- `pub fn tile_shift_point_loops(&self) -> bool`
- `pub fn val(&self, value: impl IntoVal) -> Val`
- `pub fn val_fraction(&self, numerator: i64, denominator: i64) -> Val`
- `pub fn val_from_chunks(&self, chunk_bytes: usize, chunks: &[u8]) -> Val`
- `pub fn val_infty(&self) -> Val`
- `pub fn val_nan(&self) -> Val`
- `pub fn val_neg_infty(&self) -> Val`
- `pub fn with<R>(f: impl FnOnce(Context) -> R) -> R`
- `pub fn with_configured<R>(options: ContextOptions, f: impl FnOnce(Context) -> R) -> R`
- `pub fn with_max_operations<T, E: From<LimitError>>(&self, max_operations: u64, f: impl FnOnce(&Self) -> Result<T, E>) -> Result<T, E>`
- `pub fn with_options(options: ContextOptions) -> Self`

### `ContextOptions` (struct) — `Send + Sync`

```rust
pub struct ContextOptions { }
```

**Traits:** `Clone`, `Debug`, `Default`, `Eq`, `PartialEq`

- `pub fn ast_always_print_block(&self) -> bool`
- `pub fn ast_build_allow_else(&self) -> bool`
- `pub fn ast_build_allow_or(&self) -> bool`
- `pub fn ast_build_atomic_upper_bound(&self) -> bool`
- `pub fn ast_build_detect_min_max(&self) -> bool`
- `pub fn ast_build_exploit_nested_bounds(&self) -> bool`
- `pub fn ast_build_group_coscheduled(&self) -> bool`
- `pub fn ast_build_prefer_pdiv(&self) -> bool`
- `pub fn ast_build_scale_strides(&self) -> bool`
- `pub fn ast_build_separation_bounds(&self) -> SeparationBounds`
- `pub fn ast_iterator_type(&self) -> &str`
- `pub fn ast_print_macro_once(&self) -> bool`
- `pub fn ast_print_outermost_block(&self) -> bool`
- `pub fn bernstein_recurse(&self) -> BernsteinRecurse`
- `pub fn bernstein_triangulate(&self) -> bool`
- `pub fn bound_algorithm(&self) -> BoundAlgorithm`
- `pub fn closure(&self) -> ClosureAlgorithm`
- `pub fn coalesce_bounded_wrapping(&self) -> bool`
- `pub fn coalesce_preserve_locals(&self) -> bool`
- `pub fn convex_hull(&self) -> ConvexHullAlgorithm`
- `pub fn gbr(&self) -> GbrMode`
- `pub fn gbr_only_first(&self) -> bool`
- `pub fn max_operations(&self) -> u64`
- `pub fn pip_context(&self) -> PipContext`
- `pub fn pip_symmetry(&self) -> bool`
- `pub fn schedule_algorithm(&self) -> ScheduleAlgorithm`
- `pub fn schedule_carry_self_first(&self) -> bool`
- `pub fn schedule_max_coefficient(&self) -> i32`
- `pub fn schedule_max_constant_term(&self) -> i32`
- `pub fn schedule_maximize_band_depth(&self) -> bool`
- `pub fn schedule_maximize_coincidence(&self) -> bool`
- `pub fn schedule_outer_coincidence(&self) -> bool`
- `pub fn schedule_parametric(&self) -> bool`
- `pub fn schedule_separate_components(&self) -> bool`
- `pub fn schedule_serialize_sccs(&self) -> bool`
- `pub fn schedule_split_scaled(&self) -> bool`
- `pub fn schedule_treat_coalescing(&self) -> bool`
- `pub fn schedule_whole_component(&self) -> bool`
- `pub fn tile_scale_tile_loops(&self) -> bool`
- `pub fn tile_shift_point_loops(&self) -> bool`
- `pub fn with_ast_always_print_block(self, value: bool) -> Self`
- `pub fn with_ast_build_allow_else(self, value: bool) -> Self`
- `pub fn with_ast_build_allow_or(self, value: bool) -> Self`
- `pub fn with_ast_build_atomic_upper_bound(self, value: bool) -> Self`
- `pub fn with_ast_build_detect_min_max(self, value: bool) -> Self`
- `pub fn with_ast_build_exploit_nested_bounds(self, value: bool) -> Self`
- `pub fn with_ast_build_group_coscheduled(self, value: bool) -> Self`
- `pub fn with_ast_build_prefer_pdiv(self, value: bool) -> Self`
- `pub fn with_ast_build_scale_strides(self, value: bool) -> Self`
- `pub fn with_ast_build_separation_bounds(self, value: SeparationBounds) -> Self`
- `pub fn with_ast_iterator_type(self, value: impl Into<String>) -> Self`
- `pub fn with_ast_print_macro_once(self, value: bool) -> Self`
- `pub fn with_ast_print_outermost_block(self, value: bool) -> Self`
- `pub fn with_bernstein_recurse(self, value: BernsteinRecurse) -> Self`
- `pub fn with_bernstein_triangulate(self, value: bool) -> Self`
- `pub fn with_bound_algorithm(self, value: BoundAlgorithm) -> Self`
- `pub fn with_closure(self, value: ClosureAlgorithm) -> Self`
- `pub fn with_coalesce_bounded_wrapping(self, value: bool) -> Self`
- `pub fn with_coalesce_preserve_locals(self, value: bool) -> Self`
- `pub fn with_convex_hull(self, value: ConvexHullAlgorithm) -> Self`
- `pub fn with_gbr(self, value: GbrMode) -> Self`
- `pub fn with_gbr_only_first(self, value: bool) -> Self`
- `pub fn with_max_operations(self, limit: u64) -> Self`
- `pub fn with_pip_context(self, value: PipContext) -> Self`
- `pub fn with_pip_symmetry(self, value: bool) -> Self`
- `pub fn with_schedule_algorithm(self, value: ScheduleAlgorithm) -> Self`
- `pub fn with_schedule_carry_self_first(self, value: bool) -> Self`
- `pub fn with_schedule_max_coefficient(self, value: i32) -> Self`
- `pub fn with_schedule_max_constant_term(self, value: i32) -> Self`
- `pub fn with_schedule_maximize_band_depth(self, value: bool) -> Self`
- `pub fn with_schedule_maximize_coincidence(self, value: bool) -> Self`
- `pub fn with_schedule_outer_coincidence(self, value: bool) -> Self`
- `pub fn with_schedule_parametric(self, value: bool) -> Self`
- `pub fn with_schedule_separate_components(self, value: bool) -> Self`
- `pub fn with_schedule_serialize_sccs(self, value: bool) -> Self`
- `pub fn with_schedule_split_scaled(self, value: bool) -> Self`
- `pub fn with_schedule_treat_coalescing(self, value: bool) -> Self`
- `pub fn with_schedule_whole_component(self, value: bool) -> Self`
- `pub fn with_tile_scale_tile_loops(self, value: bool) -> Self`
- `pub fn with_tile_shift_point_loops(self, value: bool) -> Self`

### `CancelToken` (struct) — `Send + Sync`

```rust
pub struct CancelToken { }
```

**Traits:** `Clone`, `Debug`

- `pub fn cancel(&self)`
- `pub fn is_cancelled(&self) -> bool`

### `SeparationBounds` (enum)

```rust
pub enum SeparationBounds { Explicit = 0, Implicit = 1, }
```

**Traits:** `Clone`, `Copy`, `Debug`, `Eq`, `Hash`, `PartialEq`

### `ScheduleAlgorithm` (enum)

```rust
pub enum ScheduleAlgorithm { Isl = 0, Feautrier = 1, }
```

**Traits:** `Clone`, `Copy`, `Debug`, `Eq`, `Hash`, `PartialEq`

### `BoundAlgorithm` (enum)

```rust
pub enum BoundAlgorithm { Bernstein = 0, Range = 1, }
```

**Traits:** `Clone`, `Copy`, `Debug`, `Eq`, `Hash`, `PartialEq`

### `PipContext` (enum)

```rust
pub enum PipContext { Gbr = 0, Lexmin = 1, }
```

**Traits:** `Clone`, `Copy`, `Debug`, `Eq`, `Hash`, `PartialEq`

### `GbrMode` (enum)

```rust
pub enum GbrMode { Never = 0, Once = 1, Always = 2, }
```

**Traits:** `Clone`, `Copy`, `Debug`, `Eq`, `Hash`, `PartialEq`

### `ClosureAlgorithm` (enum)

```rust
pub enum ClosureAlgorithm { Isl = 0, Box = 1, }
```

**Traits:** `Clone`, `Copy`, `Debug`, `Eq`, `Hash`, `PartialEq`

### `ConvexHullAlgorithm` (enum)

```rust
pub enum ConvexHullAlgorithm { Wrap = 0, FourierMotzkin = 1, }
```

**Traits:** `Clone`, `Copy`, `Debug`, `Eq`, `Hash`, `PartialEq`

### `BernsteinRecurse` (enum)

```rust
pub enum BernsteinRecurse { None = 0, Factors = 1, Intervals = 2, Full = 3, }
```

**Traits:** `Clone`, `Copy`, `Debug`, `Eq`, `Hash`, `PartialEq`

### `LimitError` (enum)

```rust
pub enum LimitError { Aborted, QuotaExceeded { max_operations: u64, }, }
```

**Traits:** `Clone`, `Copy`, `Debug`, `Display`, `Eq`, `Error`, `From<LimitError> for LexOptError`, `From<LimitError> for ScanError`, `From<LimitError> for MatrixError`, `From<LimitError> for ParseError`, `From<LimitError> for PrintError`, `From<LimitError> for ScheduleError`, `From<LimitError> for CodegenError`, `From<LimitError> for IslError`, `Hash`, `PartialEq`

### `LimitResult` (type)

```rust
pub type LimitResult<T> = Result<T, LimitError>;
```

### `LexOptError` (enum)

```rust
pub enum LexOptError { Limit(LimitError), Unbounded, }
```

**Traits:** `Clone`, `Copy`, `Debug`, `Display`, `Eq`, `Error`, `From<LexOptError> for IslError`, `From<LimitError>`, `Hash`, `PartialEq`

### `ScanError` (enum)

```rust
pub enum ScanError { Limit(LimitError), Unbounded, }
```

**Traits:** `Clone`, `Copy`, `Debug`, `Display`, `Eq`, `Error`, `From<LimitError>`, `From<ScanError> for IslError`, `Hash`, `PartialEq`

### `MatrixError` (enum)

```rust
pub enum MatrixError { Singular, RankDeficient, NonPrimitive, Limit(LimitError), }
```

**Traits:** `Clone`, `Copy`, `Debug`, `Display`, `Eq`, `Error`, `From<LimitError>`, `From<MatrixError> for IslError`, `Hash`, `PartialEq`

### `ParseError` (enum)

```rust
pub enum ParseError { Syntax { message: String, offset: Option<usize>, }, Io(String), DisabledFeature(&'static str), Limit(LimitError), }
```

**Traits:** `Clone`, `Debug`, `Display`, `Eq`, `Error`, `From<LimitError>`, `From<ParseError> for IslError`, `PartialEq`

### `ParseResult` (type)

```rust
pub type ParseResult<T> = Result<T, ParseError>;
```

### `PrintError` (enum)

```rust
pub enum PrintError { UnnamedIdentifier, Io(String), UnsupportedFormat { format: OutputFormat, object: &'static str, }, InvalidYamlState(&'static str), Callback(String), Limit(LimitError), }
```

**Traits:** `Clone`, `Debug`, `Display`, `Eq`, `Error`, `From<LimitError>`, `From<PrintError> for IslError`, `PartialEq`

### `PrintResult` (type)

```rust
pub type PrintResult<T> = Result<T, PrintError>;
```

### `ScheduleError` (enum)

```rust
pub enum ScheduleError { CannotCarryDependences, DomainRootRequired, AnchoredBandDelete, AnchoredBandInsert, AnchoredBandTransform, NonDisjointDomains, AnchoredDomainGraft, ExpansionPullback, ExtendedTreeGrouping, ExtensionSubtreeSchedule, GroupAlreadyPresent, GroupOutsideDomain, GroupOutsideExpansion, GroupLocalParameter, InvalidSpec(String), Limit(LimitError), }
```

**Traits:** `Clone`, `Debug`, `Display`, `Eq`, `Error`, `From<LimitError>`, `From<ScheduleError> for IslError`, `PartialEq`

### `ScheduleResult` (type)

```rust
pub type ScheduleResult<T> = Result<T, ScheduleError>;
```

### `CodegenError` (enum)

```rust
pub enum CodegenError { CyclicOverlappingRegions, Callback(String), Limit(LimitError), }
```

**Traits:** `Clone`, `Debug`, `Display`, `Eq`, `Error`, `From<CodegenError> for IslError`, `From<LimitError>`, `PartialEq`

### `CodegenResult` (type)

```rust
pub type CodegenResult<T> = Result<T, CodegenError>;
```

### `IslError` (enum)

```rust
#[non_exhaustive] pub enum IslError { Limit(LimitError), LexOpt(LexOptError), Scan(ScanError), Parse(ParseError), Print(PrintError), Matrix(MatrixError), Schedule(ScheduleError), Codegen(CodegenError), }
```

**Traits:** `Clone`, `Debug`, `Display`, `Eq`, `Error`, `From<CodegenError>`, `From<LexOptError>`, `From<LimitError>`, `From<MatrixError>`, `From<ParseError>`, `From<PrintError>`, `From<ScanError>`, `From<ScheduleError>`, `PartialEq`

### `IslResult` (type)

```rust
pub type IslResult<T> = Result<T, IslError>;
```

## 2. Values, Identifiers, Dense Storage & Graphs

### `Val` (struct) — `!Send + !Sync`

```rust
pub struct Val();
```

**Traits:** `Add<&Val> for i8`, `Add<&Val> for i16`, `Add<&Val> for i32`, `Add<&Val> for i64`, `Add<&Val> for i128`, `Add<&Val> for isize`, `Add<&Val> for u8`, `Add<&Val> for u16`, `Add<&Val> for u32`, `Add<&Val> for u64`, `Add<&Val> for u128`, `Add<&Val> for usize`, `impl<T: IntoVal> Add<T>`, `impl<T: IntoVal> Add<T> for &Val`, `Add<Val> for i8`, `Add<Val> for i16`, `Add<Val> for i32`, `Add<Val> for i64`, `Add<Val> for i128`, `Add<Val> for isize`, `Add<Val> for u8`, `Add<Val> for u16`, `Add<Val> for u32`, `Add<Val> for u64`, `Add<Val> for u128`, `Add<Val> for usize`, `Clone`, `Debug`, `Display`, `Div<&Val> for i8`, `Div<&Val> for i16`, `Div<&Val> for i32`, `Div<&Val> for i64`, `Div<&Val> for i128`, `Div<&Val> for isize`, `Div<&Val> for u8`, `Div<&Val> for u16`, `Div<&Val> for u32`, `Div<&Val> for u64`, `Div<&Val> for u128`, `Div<&Val> for usize`, `impl<T: IntoVal> Div<T>`, `impl<T: IntoVal> Div<T> for &Val`, `Div<Val> for i8`, `Div<Val> for i16`, `Div<Val> for i32`, `Div<Val> for i64`, `Div<Val> for i128`, `Div<Val> for isize`, `Div<Val> for u8`, `Div<Val> for u16`, `Div<Val> for u32`, `Div<Val> for u64`, `Div<Val> for u128`, `Div<Val> for usize`, `From<&Val>`, `IntoVal`, `IntoVal for &Val`, `Mul<&Val> for i8`, `Mul<&Val> for i16`, `Mul<&Val> for i32`, `Mul<&Val> for i64`, `Mul<&Val> for i128`, `Mul<&Val> for isize`, `Mul<&Val> for u8`, `Mul<&Val> for u16`, `Mul<&Val> for u32`, `Mul<&Val> for u64`, `Mul<&Val> for u128`, `Mul<&Val> for usize`, `impl<T: IntoVal> Mul<T>`, `impl<T: IntoVal> Mul<T> for &Val`, `Mul<Val> for i8`, `Mul<Val> for i16`, `Mul<Val> for i32`, `Mul<Val> for i64`, `Mul<Val> for i128`, `Mul<Val> for isize`, `Mul<Val> for u8`, `Mul<Val> for u16`, `Mul<Val> for u32`, `Mul<Val> for u64`, `Mul<Val> for u128`, `Mul<Val> for usize`, `Neg`, `Neg for &Val`, `PartialEq`, `PartialOrd`, `Sub<&Val> for i8`, `Sub<&Val> for i16`, `Sub<&Val> for i32`, `Sub<&Val> for i64`, `Sub<&Val> for i128`, `Sub<&Val> for isize`, `Sub<&Val> for u8`, `Sub<&Val> for u16`, `Sub<&Val> for u32`, `Sub<&Val> for u64`, `Sub<&Val> for u128`, `Sub<&Val> for usize`, `impl<T: IntoVal> Sub<T>`, `impl<T: IntoVal> Sub<T> for &Val`, `Sub<Val> for i8`, `Sub<Val> for i16`, `Sub<Val> for i32`, `Sub<Val> for i64`, `Sub<Val> for i128`, `Sub<Val> for isize`, `Sub<Val> for u8`, `Sub<Val> for u16`, `Sub<Val> for u32`, `Sub<Val> for u64`, `Sub<Val> for u128`, `Sub<Val> for usize`

- `pub fn abs(self) -> Self`
- `pub fn abs_eq(&self, other: &Val) -> bool`
- `pub fn abs_num_chunks(&self, chunk_bytes: usize) -> Option<Vec<u8>>`
- `pub fn ceil(self) -> Self`
- `pub fn ctx(&self) -> &Context`
- `pub fn den_i64(&self) -> Option<i64>`
- `pub fn denominator(&self) -> Option<Val>`
- `pub fn floor(self) -> Self`
- `pub fn gcd(self, other: Self) -> Self`
- `pub fn gcdext(self, other: Self) -> (Self, Self, Self)`
- `pub fn inv(self) -> Self`
- `pub fn is_divisible_by(&self, other: &Val) -> bool`
- `pub fn is_finite(&self) -> bool`
- `pub fn is_infinity(&self) -> bool`
- `pub fn is_integer(&self) -> bool`
- `pub fn is_nan(&self) -> bool`
- `pub fn is_ne(&self, other: &Val) -> bool`
- `pub fn is_neg_infinity(&self) -> bool`
- `pub fn is_neg_one(&self) -> bool`
- `pub fn is_negative(&self) -> bool`
- `pub fn is_non_negative(&self) -> bool`
- `pub fn is_non_positive(&self) -> bool`
- `pub fn is_one(&self) -> bool`
- `pub fn is_pos_infinity(&self) -> bool`
- `pub fn is_positive(&self) -> bool`
- `pub fn is_rational(&self) -> bool`
- `pub fn is_zero(&self) -> bool`
- `pub fn max(self, other: Self) -> Self`
- `pub fn min(self, other: Self) -> Self`
- `pub fn mod_floor(self, other: Self) -> Self`
- `pub fn num_i64(&self) -> Option<i64>`
- `pub fn numerator(&self) -> Option<Val>`
- `pub fn pow2(self) -> Self`
- `pub fn read_from<R: BufRead>(ctx: &Context, reader: R) -> ParseResult<Self>`
- `pub fn read_from_str(ctx: &Context, input: &str) -> ParseResult<Self>`
- `pub fn sign(&self) -> Option<Ordering>`
- `pub fn to_f64(&self) -> f64`
- `pub fn to_i64(&self) -> Option<i64>`
- `pub fn to_str(&self) -> LimitResult<String>`
- `pub fn to_u64(&self) -> Option<u64>`
- `pub fn trunc(self) -> Self`

### `IntoVal` (trait)

```rust
pub trait IntoVal: Sealed { // Required method fn into_val(self, ctx: &Context) -> Val; }
```

**Foreign Impls:** `impl IntoVal for i8`, `impl IntoVal for i16`, `impl IntoVal for i32`, `impl IntoVal for i64`, `impl IntoVal for i128`, `impl IntoVal for isize`, `impl IntoVal for u8`, `impl IntoVal for u16`, `impl IntoVal for u32`, `impl IntoVal for u64`, `impl IntoVal for u128`, `impl IntoVal for usize`

**Implementors:** `impl IntoVal for &Val`, `impl IntoVal for Val`

### `Id` (struct) — `!Send + !Sync`

```rust
pub struct Id();
```

**Traits:** `Clone`, `Debug`, `Display`, `Eq`, `From<&Id>`, `Hash`, `impl<'name> IntoIdArg<'name>`, `impl<'name> IntoIdArg<'name> for &Id`, `PartialEq`

- `pub fn cmp_c(&self, other: &Id) -> Ordering`
- `pub fn ctx(&self) -> &Context`
- `pub fn name(&self) -> Option<&str>`
- `pub fn read_from<R: BufRead>(ctx: &Context, reader: R) -> ParseResult<Self>`
- `pub fn read_from_str(ctx: &Context, input: &str) -> ParseResult<Self>`
- `pub fn to_str(&self) -> LimitResult<String>`
- `pub fn token(&self) -> Option<IdToken>`

### `IdToken` (struct) — `Send + Sync`

```rust
pub struct IdToken();
```

**Traits:** `Clone`, `Copy`, `Debug`, `Eq`, `Hash`, `PartialEq`

- `pub fn fresh() -> Self`

### `IdMap` (struct) — `Send + Sync`

```rust
pub struct IdMap<V>();
```

**Traits:** `impl<V: Clone> Clone`, `impl<V: Debug> Debug`, `impl<V> Default`

- `pub fn bind<'name>(&mut self, ctx: &Context, name: impl IntoName<'name>, value: V) -> Id`
- `pub fn bind_anonymous(&mut self, ctx: &Context, value: V) -> Id`
- `pub fn clear(&mut self)`
- `pub fn contains(&self, id: &Id) -> bool`
- `pub fn get(&self, id: &Id) -> Option<&V>`
- `pub fn get_by_token(&self, token: IdToken) -> Option<&V>`
- `pub fn get_mut(&mut self, id: &Id) -> Option<&mut V>`
- `pub fn insert_for_id(&mut self, id: &Id, value: V) -> Option<V>`
- `pub fn insert_token(&mut self, value: V) -> IdToken`
- `pub fn is_empty(&self) -> bool`
- `pub fn len(&self) -> usize`
- `pub fn new() -> Self`
- `pub fn remove(&mut self, id: &Id) -> Option<V>`
- `pub fn with_capacity(capacity: usize) -> Self`

### `IdArg` (enum)

```rust
pub enum IdArg<'a> { Id(Id), Name(Cow<'a, str>), }
```

**Traits:** `impl<'a> Clone`, `impl<'a> Debug`, `impl<'a> IntoIdArg<'a>`

### `IntoIdArg` (trait)

```rust
pub trait IntoIdArg<'name>: Sealed { // Required method fn into_id_arg(self) -> IdArg<'name>; }
```

**Foreign Impls:** `impl<'name> IntoIdArg<'name> for &'name String`, `impl<'name> IntoIdArg<'name> for &'name str`, `impl<'name> IntoIdArg<'name> for Cow<'name, str>`, `impl<'name> IntoIdArg<'name> for String`

**Implementors:** `impl<'a> IntoIdArg<'a> for IdArg<'a>`, `impl<'name> IntoIdArg<'name> for &Id`, `impl<'name> IntoIdArg<'name> for Id`

### `IntoName` (trait)

```rust
pub trait IntoName<'name>: Sealed { // Required method fn into_name(self) -> Cow<'name, str>; }
```

**Foreign Impls:** `impl<'name> IntoName<'name> for &'name String`, `impl<'name> IntoName<'name> for &'name str`, `impl<'name> IntoName<'name> for Cow<'name, str>`, `impl<'name> IntoName<'name> for String`

### `IntVec` (struct) — `!Send + !Sync`

```rust
pub struct IntVec();
```

**Traits:** `Add for &IntVec`, `Add`, `Add<&IntVec>`, `Add<IntVec> for &IntVec`, `Clone`, `Debug`, `Display`, `From<&IntVec>`, `Neg for &IntVec`, `Neg`, `Sub for &IntVec`, `Sub`, `Sub<&IntVec>`, `Sub<IntVec> for &IntVec`

- `pub fn ceil(self) -> Self`
- `pub fn clear(self) -> Self`
- `pub fn cmp_element(&self, other: &Self, pos: usize) -> Ordering`
- `pub fn concat(self, other: Self) -> Self`
- `pub fn ctx(&self) -> &Context`
- `pub fn drop(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn element(&self, position: usize) -> Val`
- `pub fn fill(self, value: impl IntoVal) -> Self`
- `pub fn insert_zeros(self, pos: usize, n: usize) -> Self`
- `pub fn is_empty(&self) -> bool`
- `pub fn is_equal(&self, other: &Self) -> bool`
- `pub fn is_zero(&self) -> bool`
- `pub fn len(&self) -> usize`
- `pub fn linear_to_affine(self) -> Self`
- `pub fn move_elements(self, dst: usize, src: impl RangeBounds<usize>) -> Self`
- `pub fn mul_matrix(self, matrix: IntMat) -> Self`
- `pub fn normalize(self) -> Self`
- `pub fn read_from<R: BufRead>(ctx: &Context, reader: R) -> ParseResult<Self>`
- `pub fn read_from_str(ctx: &Context, input: &str) -> ParseResult<Self>`
- `pub fn resize_zeroed(self, len: usize) -> Self`
- `pub fn scale(self, value: impl IntoVal) -> Self`
- `pub fn scale_down(self, value: impl IntoVal) -> Self`
- `pub fn set_element(self, position: usize, value: impl IntoVal) -> Self`
- `pub fn sort(self) -> Self`
- `pub fn to_str(&self) -> LimitResult<String>`
- `pub fn zero(ctx: &Context, len: usize) -> Self`

### `IntMat` (struct) — `!Send + !Sync`

```rust
pub struct IntMat();
```

**Traits:** `Clone`, `Debug`, `From<&IntMat>`, `Neg`

- `pub fn affine_direct_sum(self, other: Self) -> Self`
- `pub fn affine_to_linear(self) -> Self`
- `pub fn append_row(self, bottom: IntVec) -> Self`
- `pub fn append_zero_cols(self, n: usize) -> Self`
- `pub fn append_zero_rows(self, n: usize) -> Self`
- `pub fn block_diagonal(self, other: Self) -> Self`
- `pub fn cols(&self) -> usize`
- `pub fn concat_rows(self, bottom: Self) -> Self`
- `pub fn ctx(&self) -> &Context`
- `pub fn drop_cols(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn drop_rows(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn element(&self, row: usize, column: usize) -> Val`
- `pub fn final_variable_compression(&self, first: usize) -> LimitResult<(Self, Self)>`
- `pub fn from_row(row: IntVec) -> Self`
- `pub fn has_linearly_independent_rows(&self, other: &Self) -> bool`
- `pub fn identity(ctx: &Context, size: usize) -> Self`
- `pub fn initial_non_zero_cols(&self) -> usize`
- `pub fn insert_zero_cols(self, pos: usize, n: usize) -> Self`
- `pub fn insert_zero_rows(self, pos: usize, n: usize) -> Self`
- `pub fn is_equal(&self, other: &Self) -> bool`
- `pub fn is_scaled_identity(&self) -> bool`
- `pub fn left_hermite(self, neg: bool) -> (Self, Self, Self)`
- `pub fn linear_to_affine(self) -> Self`
- `pub fn move_cols(self, dst: usize, src: impl RangeBounds<usize>) -> Self`
- `pub fn mul_vector(self, vector: IntVec) -> IntVec`
- `pub fn negate_row(self, row: usize) -> Self`
- `pub fn normalize(self) -> Self`
- `pub fn normalize_row(self, row: usize) -> Self`
- `pub fn parameter_compression(&self, d: &IntVec) -> LimitResult<Self>`
- `pub fn parameter_compression_ext(&self, a: &Self) -> LimitResult<Self>`
- `pub fn product(self, other: Self) -> Self`
- `pub fn rank(&self) -> usize`
- `pub fn right_inverse(&self) -> Result<Self, MatrixError>`
- `pub fn right_kernel(self) -> Self`
- `pub fn row_basis(self) -> Self`
- `pub fn row_basis_extension(self, basis: Self) -> Self`
- `pub fn rows(&self) -> usize`
- `pub fn set_element(self, row: usize, column: usize, value: impl IntoVal) -> Self`
- `pub fn solve_matrix(self, right: Self) -> Result<Self, MatrixError>`
- `pub fn solve_vector(self, vector: IntVec) -> Result<IntVec, MatrixError>`
- `pub fn swap_cols(self, a: usize, b: usize) -> Self`
- `pub fn swap_rows(self, a: usize, b: usize) -> Self`
- `pub fn transpose(self) -> Self`
- `pub fn unimodular_complete(self, rows: usize) -> Result<Self, MatrixError>`
- `pub fn variable_compression(&self) -> LimitResult<(Self, Self)>`
- `pub fn zero(ctx: &Context, rows: usize, columns: usize) -> Self`

### `sccs_by` (fn)

```rust
pub fn sccs_by<T>(items: impl IntoIterator<Item = T>, follows: impl FnMut(&T, &T) -> bool) -> Vec<Vec<T>>
```

### `try_sccs_by` (fn)

```rust
pub fn try_sccs_by<T, E>(items: impl IntoIterator<Item = T>, follows: impl FnMut(&T, &T) -> Result<bool, E>) -> Result<Vec<Vec<T>>, E>
```

### `component_sccs_by` (fn)

```rust
pub fn component_sccs_by<T>(items: impl IntoIterator<Item = T>, root: usize, follows: impl FnMut(&T, &T) -> bool) -> Vec<Vec<T>>
```

### `try_component_sccs_by` (fn)

```rust
pub fn try_component_sccs_by<T, E>(items: impl IntoIterator<Item = T>, root: usize, follows: impl FnMut(&T, &T) -> Result<bool, E>) -> Result<Vec<Vec<T>>, E>
```

## 3. Spaces, Local Spaces & Constraints

### `Space` (struct) — `!Send + !Sync`

```rust
pub struct Space();
```

**Traits:** `AsRef<Space> for SetSpace`, `AsRef<Space> for MapSpace`, `Clone`, `Debug`, `Display`, `Eq`, `From<&Space>`, `From<MapSpace>`, `From<SetSpace>`, `From<Space> for LocalSpace`, `Hash`, `PartialEq`, `TryFrom<Space> for SetSpace`, `TryFrom<Space> for MapSpace`

- `pub fn add_dims(self, dimension: SpaceDim, count: usize) -> Self`
- `pub fn add_named_tuple<'name>(self, id: impl IntoIdArg<'name>, arity: usize) -> Self`
- `pub fn add_param<'name>(self, id: impl IntoIdArg<'name>) -> Self`
- `pub fn add_unnamed_tuple(self, arity: usize) -> Self`
- `pub fn align_params(self, model: &Self) -> Self`
- `pub fn clear_nested(self, tuple: SpaceTuple) -> Self`
- `pub fn ctx(&self) -> &Context`
- `pub fn dim(&self, dimension: SpaceDim) -> Option<usize>`
- `pub fn dim_id(&self, dimension: SpaceDim, position: usize) -> Option<&Id>`
- `pub fn dim_name(&self, dimension: SpaceDim, position: usize) -> Option<&str>`
- `pub fn domain_tuple_id(&self) -> Option<&Id>`
- `pub fn drop_dims(self, dimension: SpaceDim, position: usize, count: usize) -> Self`
- `pub fn find_dim_by_id(&self, dimension: SpaceDim, id: &Id) -> Option<usize>`
- `pub fn find_dim_by_name(&self, dimension: SpaceDim, name: &str) -> Option<usize>`
- `pub fn has_dim_id(&self, dimension: SpaceDim, position: usize) -> bool`
- `pub fn has_dim_name(&self, dimension: SpaceDim, position: usize) -> bool`
- `pub fn has_domain_tuple_id(&self) -> bool`
- `pub fn has_equal_params(&self, other: &Self) -> bool`
- `pub fn has_equal_tuples(&self, other: &Self) -> bool`
- `pub fn has_range_tuple_id(&self) -> bool`
- `pub fn has_tuple_id(&self, tuple: SpaceTuple) -> bool`
- `pub fn has_tuple_name(&self, tuple: SpaceTuple) -> bool`
- `pub fn insert_dims(self, dimension: SpaceDim, position: usize, count: usize) -> Self`
- `pub fn is_domain_of(&self, other: &Self) -> bool`
- `pub fn is_map(&self) -> bool`
- `pub fn is_params(&self) -> bool`
- `pub fn is_proper_set(&self) -> bool`
- `pub fn is_range_of(&self, other: &Self) -> bool`
- `pub fn is_set(&self) -> bool`
- `pub fn move_dims(self, destination: SpaceDim, destination_position: usize, source: SpaceDim, source_position: usize, count: usize) -> Self`
- `pub fn n_param(&self) -> usize`
- `pub fn nested(&self, tuple: SpaceTuple) -> Option<&Space>`
- `pub fn params(self) -> Self`
- `pub fn project_out_all_params(self) -> Self`
- `pub fn range_tuple_id(&self) -> Option<&Id>`
- `pub fn read_from<R: BufRead>(ctx: &Context, reader: R) -> ParseResult<Self>`
- `pub fn read_from_str(ctx: &Context, input: &str) -> ParseResult<Self>`
- `pub fn reset_tuple_id(self, tuple: SpaceTuple) -> Self`
- `pub fn set_dim_id<'name>(self, dimension: SpaceDim, position: usize, id: impl IntoIdArg<'name>) -> Self`
- `pub fn set_dim_name<'a>(self, dimension: SpaceDim, position: usize, name: impl IntoName<'a>) -> Self`
- `pub fn set_domain_tuple_id<'name>(self, id: impl IntoIdArg<'name>) -> Self`
- `pub fn set_nested(self, tuple: SpaceTuple, nested: Space) -> Self`
- `pub fn set_range_tuple_id<'name>(self, id: impl IntoIdArg<'name>) -> Self`
- `pub fn set_tuple_id<'name>(self, tuple: SpaceTuple, id: impl IntoIdArg<'name>) -> Self`
- `pub fn set_tuple_name<'a>(self, tuple: SpaceTuple, name: impl IntoName<'a>) -> Self`
- `pub fn to_str(&self) -> LimitResult<String>`
- `pub fn total_dim(&self) -> usize`
- `pub fn try_into_map(self) -> Result<MapSpace, Self>`
- `pub fn try_into_set(self) -> Result<SetSpace, Self>`
- `pub fn tuple_dim(&self, tuple: SpaceTuple) -> Option<usize>`
- `pub fn tuple_id(&self, tuple: SpaceTuple) -> Option<&Id>`
- `pub fn tuple_is_equal(&self, tuple: SpaceTuple, other: &Self, other_tuple: SpaceTuple) -> bool`
- `pub fn tuple_name(&self, tuple: SpaceTuple) -> Option<&str>`
- `pub fn unit(ctx: &Context) -> Self`

### `SetSpace` (struct) — `!Send + !Sync`

```rust
pub struct SetSpace { }
```

**Traits:** `AsRef<Space>`, `Clone`, `Debug`, `Display`, `Eq`, `From<&SetSpace>`, `From<SetSpace> for LocalSpace`, `From<SetSpace> for Space`, `Hash`, `PartialEq`, `TryFrom<Space>`

- `pub const fn is_set(&self) -> bool`
- `pub fn add_params(self, count: usize) -> Self`
- `pub fn add_set_dims(self, count: usize) -> Self`
- `pub fn anonymous(ctx: &Context, n_params: usize, n_set: usize) -> Self`
- `pub fn as_space(&self) -> &Space`
- `pub fn ctx(&self) -> &Context`
- `pub fn drop_params(self, position: usize, count: usize) -> Self`
- `pub fn drop_set_dims(self, position: usize, count: usize) -> Self`
- `pub fn factor_domain(self) -> Self`
- `pub fn factor_range(self) -> Self`
- `pub fn flatten(self) -> Self`
- `pub fn insert_params(self, position: usize, count: usize) -> Self`
- `pub fn insert_set_dims(self, position: usize, count: usize) -> Self`
- `pub fn into_space(self) -> Space`
- `pub fn is_params(&self) -> bool`
- `pub fn is_product(&self) -> bool`
- `pub fn is_proper_set(&self) -> bool`
- `pub fn is_wrapping(&self) -> bool`
- `pub fn n_param(&self) -> usize`
- `pub fn n_set(&self) -> usize`
- `pub fn params(self) -> Space`
- `pub fn product(self, other: Self) -> Self`
- `pub fn reset_tuple_id(self) -> Self`
- `pub fn set_dim_id<'a>(self, dim: SetDim, pos: usize, id: impl IntoIdArg<'a>) -> Self`
- `pub fn set_dim_name<'a>(self, dim: SetDim, pos: usize, name: impl IntoName<'a>) -> Self`
- `pub fn set_from_params(space: Space) -> Self`
- `pub fn set_param_id<'a>(self, pos: usize, id: impl IntoIdArg<'a>) -> Self`
- `pub fn set_param_name<'a>(self, pos: usize, name: impl IntoName<'a>) -> Self`
- `pub fn set_tuple_id<'a>(self, id: impl IntoIdArg<'a>) -> Self`
- `pub fn set_tuple_name<'a>(self, name: impl IntoName<'a>) -> Self`
- `pub fn to_str(&self) -> LimitResult<String>`
- `pub fn try_from_space(space: Space) -> Result<Self, Space>`
- `pub fn unwrap(self) -> MapSpace`
- `pub fn wrapped_reverse(self) -> Self`

### `MapSpace` (struct) — `!Send + !Sync`

```rust
pub struct MapSpace { }
```

**Traits:** `AsRef<Space>`, `Clone`, `Debug`, `Display`, `Eq`, `From<&MapSpace>`, `From<MapSpace> for LocalSpace`, `From<MapSpace> for Space`, `Hash`, `PartialEq`, `TryFrom<Space>`

- `pub const fn is_map(&self) -> bool`
- `pub fn add_domain_dims(self, count: usize) -> Self`
- `pub fn add_params(self, count: usize) -> Self`
- `pub fn add_range_dims(self, count: usize) -> Self`
- `pub fn anonymous(ctx: &Context, n_params: usize, n_domain: usize, n_range: usize) -> Self`
- `pub fn as_space(&self) -> &Space`
- `pub fn can_curry(&self) -> bool`
- `pub fn can_range_curry(&self) -> bool`
- `pub fn can_uncurry(&self) -> bool`
- `pub fn can_zip(&self) -> bool`
- `pub fn ctx(&self) -> &Context`
- `pub fn curry(self) -> Self`
- `pub fn domain(self) -> SetSpace`
- `pub fn domain_factor_domain(self) -> Self`
- `pub fn domain_factor_range(self) -> Self`
- `pub fn domain_is_wrapping(&self) -> bool`
- `pub fn domain_map(self) -> Self`
- `pub fn domain_product(self, other: Self) -> Self`
- `pub fn domain_reverse(self) -> Self`
- `pub fn domain_wrapped_domain(self) -> SetSpace`
- `pub fn domain_wrapped_range(self) -> SetSpace`
- `pub fn drop_input_dims(self, position: usize, count: usize) -> Self`
- `pub fn drop_output_dims(self, position: usize, count: usize) -> Self`
- `pub fn drop_params(self, position: usize, count: usize) -> Self`
- `pub fn factor_domain(self) -> Self`
- `pub fn factor_range(self) -> Self`
- `pub fn flatten_domain(self) -> Self`
- `pub fn flatten_range(self) -> Self`
- `pub fn from_domain(space: SetSpace) -> Self`
- `pub fn from_domain_and_range(domain: SetSpace, range: SetSpace) -> Self`
- `pub fn from_range(space: SetSpace) -> Self`
- `pub fn from_set(space: SetSpace) -> Self`
- `pub fn insert_input_dims(self, position: usize, count: usize) -> Self`
- `pub fn insert_output_dims(self, position: usize, count: usize) -> Self`
- `pub fn insert_params(self, position: usize, count: usize) -> Self`
- `pub fn into_space(self) -> Space`
- `pub fn is_product(&self) -> bool`
- `pub fn join(self, right: Self) -> Self`
- `pub fn n_domain(&self) -> usize`
- `pub fn n_param(&self) -> usize`
- `pub fn n_range(&self) -> usize`
- `pub fn params(self) -> Space`
- `pub fn product(self, other: Self) -> Self`
- `pub fn range(self) -> SetSpace`
- `pub fn range_curry(self) -> Self`
- `pub fn range_factor_domain(self) -> Self`
- `pub fn range_factor_range(self) -> Self`
- `pub fn range_is_wrapping(&self) -> bool`
- `pub fn range_map(self) -> Self`
- `pub fn range_product(self, other: Self) -> Self`
- `pub fn range_reverse(self) -> Self`
- `pub fn range_wrapped_domain(self) -> SetSpace`
- `pub fn range_wrapped_range(self) -> SetSpace`
- `pub fn reset_domain_tuple_id(self) -> Self`
- `pub fn reset_range_tuple_id(self) -> Self`
- `pub fn reverse(self) -> Self`
- `pub fn set_dim_id<'a>(self, dim: MapDim, pos: usize, id: impl IntoIdArg<'a>) -> Self`
- `pub fn set_dim_name<'a>(self, dim: MapDim, pos: usize, name: impl IntoName<'a>) -> Self`
- `pub fn set_domain_tuple_id<'a>(self, id: impl IntoIdArg<'a>) -> Self`
- `pub fn set_domain_tuple_name<'a>(self, name: impl IntoName<'a>) -> Self`
- `pub fn set_param_id<'a>(self, pos: usize, id: impl IntoIdArg<'a>) -> Self`
- `pub fn set_param_name<'a>(self, pos: usize, name: impl IntoName<'a>) -> Self`
- `pub fn set_range_tuple_id<'a>(self, id: impl IntoIdArg<'a>) -> Self`
- `pub fn set_range_tuple_name<'a>(self, name: impl IntoName<'a>) -> Self`
- `pub fn to_str(&self) -> LimitResult<String>`
- `pub fn try_from_space(space: Space) -> Result<Self, Space>`
- `pub fn uncurry(self) -> Self`
- `pub fn wrap(self) -> SetSpace`
- `pub fn zip(self) -> Self`

### `SpaceTuple` (enum)

```rust
pub enum SpaceTuple { Set, In, Out, }
```

**Traits:** `Clone`, `Copy`, `Debug`, `Eq`, `Hash`, `PartialEq`

### `SpaceDim` (enum)

```rust
pub enum SpaceDim { Param, Set, In, Out, }
```

**Traits:** `Clone`, `Copy`, `Debug`, `Eq`, `From<MapDim>`, `From<SetDim>`, `Hash`, `PartialEq`

### `SetDim` (enum)

```rust
pub enum SetDim { Param, Set, }
```

**Traits:** `Clone`, `Copy`, `Debug`, `Eq`, `From<SetDim> for SpaceDim`, `Hash`, `PartialEq`

### `MapDim` (enum)

```rust
pub enum MapDim { Param, In, Out, }
```

**Traits:** `Clone`, `Copy`, `Debug`, `Eq`, `From<MapDim> for SpaceDim`, `Hash`, `PartialEq`

### `AffCoeffDim` (enum)

```rust
pub enum AffCoeffDim { Constant, Param, In, Div, }
```

**Traits:** `Clone`, `Copy`, `Debug`, `Eq`, `Hash`, `PartialEq`

### `LocalSpace` (struct) — `!Send + !Sync`

```rust
pub struct LocalSpace();
```

**Traits:** `Clone`, `Debug`, `Display`, `From<&LocalSpace>`, `From<MapSpace>`, `From<SetSpace>`, `From<Space>`

- `pub fn add_dims(self, dimension: LocalSpaceDim, n: usize) -> Self`
- `pub fn add_division(self, denominator: impl IntoVal, coefficients: impl Borrow<IntVec>) -> Self`
- `pub fn add_unknown(self) -> Self`
- `pub fn align_params(self, model: &Space) -> Self`
- `pub fn cmp_divisions(&self, other: &Self) -> Ordering`
- `pub fn ctx(&self) -> &Context`
- `pub fn dim(&self, dimension: LocalSpaceDim) -> usize`
- `pub fn dim_id(&self, dimension: LocalSpaceDim, position: usize) -> Option<&Id>`
- `pub fn dim_name(&self, dimension: LocalSpaceDim, position: usize) -> Option<&str>`
- `pub fn div(&self, position: usize) -> Aff`
- `pub fn div_is_known(&self, position: usize) -> bool`
- `pub fn div_is_marked_unknown(&self, position: usize) -> bool`
- `pub fn division(&self, position: usize) -> Option<(Val, IntVec)>`
- `pub fn divs_known(&self) -> bool`
- `pub fn domain(self) -> Self`
- `pub fn drop_dims(self, dimension: LocalSpaceDim, range: impl RangeBounds<usize>) -> Self`
- `pub fn drop_unused_dims(self, dimension: LocalSpaceDim, position: usize, count: usize) -> Self`
- `pub fn extend_point_vec(&self, v: IntVec) -> IntVec`
- `pub fn find_dim_by_name(&self, dimension: LocalSpaceDim, name: &str) -> Option<usize>`
- `pub fn flatten_domain(self) -> Self`
- `pub fn flatten_range(self) -> Self`
- `pub fn from_domain(self) -> Self`
- `pub fn has_dim_id(&self, dimension: LocalSpaceDim, position: usize) -> bool`
- `pub fn has_dim_name(&self, dimension: LocalSpaceDim, position: usize) -> bool`
- `pub fn insert_dims(self, dimension: LocalSpaceDim, position: usize, count: usize) -> Self`
- `pub fn intersect(self, other: impl Borrow<Self>) -> Self`
- `pub fn involves_dims(&self, dimension: LocalSpaceDim, first: usize, count: usize) -> bool`
- `pub fn is_equal(&self, other: impl Borrow<Self>) -> bool`
- `pub fn is_params(&self) -> bool`
- `pub fn is_set(&self) -> bool`
- `pub fn lifting(self) -> BasicMap`
- `pub fn move_dims(self, destination: LocalSpaceDim, destination_position: usize, source: LocalSpaceDim, source_position: usize, count: usize) -> Self`
- `pub fn n_div(&self) -> usize`
- `pub fn project_out_all_params(self) -> Self`
- `pub fn range(self) -> Self`
- `pub fn set_dim_id<'name>(self, dimension: LocalSpaceDim, position: usize, id: impl IntoIdArg<'name>) -> Self`
- `pub fn set_dim_name<'a>(self, dimension: LocalSpaceDim, position: usize, name: impl IntoName<'a>) -> Self`
- `pub fn set_from_params(self) -> Self`
- `pub fn set_tuple_id<'name>(self, tuple: SpaceTuple, id: impl IntoIdArg<'name>) -> Self`
- `pub fn space(&self) -> &Space`
- `pub fn to_str(&self) -> LimitResult<String>`
- `pub fn wrap(self) -> Self`

### `LocalSpaceDim` (enum)

```rust
pub enum LocalSpaceDim { Param, Set, In, Out, Div, }
```

**Traits:** `Clone`, `Copy`, `Debug`, `Eq`, `Hash`, `PartialEq`

### `Constraint` (struct) — `!Send + !Sync`

```rust
pub struct Constraint();
```

**Traits:** `Clone`, `Debug`, `Display`, `From<&Constraint>`

- `pub fn bound(&self, dim: SetDim, pos: usize) -> LimitResult<Aff>`
- `pub fn coefficient(&self, dim: LocalSpaceDim, pos: usize) -> Val`
- `pub fn coefficients(&self) -> IntVec`
- `pub fn constant(&self) -> Val`
- `pub fn ctx(&self) -> &Context`
- `pub fn equality(local_space: LocalSpace, coefficients: IntVec) -> Self`
- `pub fn equality_from_aff(aff: impl Borrow<Aff>) -> Self`
- `pub fn equality_zero(local_space: impl Into<LocalSpace>) -> Self`
- `pub fn inequality(local_space: LocalSpace, coefficients: IntVec) -> Self`
- `pub fn inequality_from_aff(aff: impl Borrow<Aff>) -> Self`
- `pub fn inequality_zero(local_space: impl Into<LocalSpace>) -> Self`
- `pub fn is_equality(&self) -> bool`
- `pub fn is_inequality(&self) -> bool`
- `pub fn kind(&self) -> ConstraintKind`
- `pub fn local_space(&self) -> &LocalSpace`
- `pub fn new(local_space: LocalSpace, kind: ConstraintKind, coefficients: IntVec) -> Self`
- `pub fn plain_is_equal(&self, other: impl Borrow<Self>) -> bool`
- `pub fn set_coefficient(self, dim: LocalSpaceDim, pos: usize, value: impl IntoVal) -> Self`
- `pub fn set_constant(self, value: impl IntoVal) -> Self`
- `pub fn to_str(&self) -> LimitResult<String>`

### `ConstraintKind` (enum)

```rust
pub enum ConstraintKind { Equality, Inequality, }
```

**Traits:** `Clone`, `Copy`, `Debug`, `Eq`, `Hash`, `PartialEq`

## 4. Sets, Maps, Unions, Points & Derived Geometry

### `BasicSet` (struct) — `!Send + !Sync`

```rust
pub struct BasicSet { }
```

**Traits:** `Clone`, `Debug`, `Display`, `From<&BasicSet>`

- `pub fn add_constraint(self, constraint: impl Borrow<Constraint>) -> Self`
- `pub fn add_params(self, count: usize) -> Self`
- `pub fn add_set_dims(self, count: usize) -> Self`
- `pub fn affine_hull(self) -> LimitResult<Self>`
- `pub fn align_divs(self, model: &Self) -> LimitResult<Self>`
- `pub fn align_params(self, space: impl Borrow<Space>) -> Self`
- `pub fn apply(self, map: impl Borrow<BasicMap>) -> LimitResult<Self>`
- `pub fn coefficients(self) -> LimitResult<BasicSet>`
- `pub fn complement(self) -> LimitResult<Set>`
- `pub fn compute_divs(self) -> LimitResult<Set>`
- `pub fn compute_vertices(&self) -> LimitResult<Vertices>`
- `pub fn constraints(&self) -> Vec<Constraint>`
- `pub fn contains_point(&self, point: &Point) -> LimitResult<bool>`
- `pub fn count_upto(&self, max: impl IntoVal) -> Result<Val, ScanError>`
- `pub fn count_val(&self) -> Result<Val, ScanError>`
- `pub fn ctx(&self) -> &Context`
- `pub fn detect_equalities(self) -> LimitResult<Self>`
- `pub fn detect_inequality_pairs(self) -> LimitResult<Self>`
- `pub fn dim_has_lower_bound(&self, dim: SetDim, pos: usize) -> LimitResult<bool>`
- `pub fn dim_has_upper_bound(&self, dim: SetDim, pos: usize) -> LimitResult<bool>`
- `pub fn dim_is_bounded(&self, dim: SetDim, pos: usize) -> LimitResult<bool>`
- `pub fn dim_max(self, pos: usize) -> Result<PwAff, LexOptError>`
- `pub fn dim_max_val(self, pos: usize) -> LimitResult<Val>`
- `pub fn dim_min(self, pos: usize) -> Result<PwAff, LexOptError>`
- `pub fn dim_min_val(self, pos: usize) -> LimitResult<Val>`
- `pub fn dim_residue_class(&self, position: usize) -> LimitResult<(Val, Val)>`
- `pub fn divs_known(&self) -> bool`
- `pub fn drop_constraints_involving_dims(self, dim: SetDim, first: usize, count: usize) -> LimitResult<Self>`
- `pub fn drop_constraints_involving_unknown_divs(self) -> LimitResult<Self>`
- `pub fn drop_constraints_not_involving_dims(self, dim: SetDim, first: usize, count: usize) -> LimitResult<Self>`
- `pub fn drop_redundant_divs(self) -> LimitResult<Self>`
- `pub fn eliminate(self, dim: SetDim, first: usize, count: usize) -> LimitResult<Self>`
- `pub fn eliminate_divs_eq(self) -> LimitResult<Self>`
- `pub fn eliminate_integral_divs(self) -> LimitResult<Self>`
- `pub fn eliminate_pure_unit_divs(self) -> LimitResult<Self>`
- `pub fn eliminate_unit_divs(self) -> LimitResult<Self>`
- `pub fn empty(space: SetSpace) -> Self`
- `pub fn equate(self, left: SetDim, a: usize, right: SetDim, b: usize) -> LimitResult<Self>`
- `pub fn expand_divs(self, local_space: impl Borrow<LocalSpace>, expansion: &[usize]) -> LimitResult<Self>`
- `pub fn finalize(self) -> LimitResult<Self>`
- `pub fn fix_si(self, dim: SetDim, position: usize, value: i64) -> LimitResult<Self>`
- `pub fn fix_val(self, dim: SetDim, position: usize, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn flat_product(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn flatten(self) -> LimitResult<Self>`
- `pub fn from_constraint(constraint: Constraint) -> Self`
- `pub fn from_constraints(local_space: impl Borrow<LocalSpace>, constraints: Vec<Constraint>) -> Self`
- `pub fn from_local_space(local_space: LocalSpace) -> Self`
- `pub fn from_multi_aff(value: MultiAff) -> LimitResult<Self>`
- `pub fn from_params(self) -> Self`
- `pub fn from_underlying_set(self, like: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn gauss(self) -> LimitResult<Self>`
- `pub fn gist(self, context: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn gist_params(self, context: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn implicit_equalities(self) -> LimitResult<Self>`
- `pub fn insert_params(self, position: usize, count: usize) -> Self`
- `pub fn insert_set_dims(self, position: usize, count: usize) -> Self`
- `pub fn intersect(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn intersect_params(self, other: impl Borrow<BasicSet>) -> LimitResult<Self>`
- `pub fn is_bounded(&self) -> LimitResult<bool>`
- `pub fn is_box(&self) -> LimitResult<bool>`
- `pub fn is_disjoint(&self, other: impl Borrow<Self>) -> LimitResult<bool>`
- `pub fn is_disjoint_from(&self, other: impl Borrow<Self>) -> LimitResult<bool>`
- `pub fn is_empty(&self) -> LimitResult<bool>`
- `pub fn is_equal(&self, other: impl Borrow<Self>) -> LimitResult<bool>`
- `pub fn is_explicit_empty(&self) -> bool`
- `pub fn is_rational(&self) -> bool`
- `pub fn is_singleton(&self) -> LimitResult<bool>`
- `pub fn is_strict_subset(&self, other: impl Borrow<Self>) -> LimitResult<bool>`
- `pub fn is_subset(&self, other: impl Borrow<Self>) -> LimitResult<bool>`
- `pub fn is_universe(&self) -> LimitResult<bool>`
- `pub fn lexmax(self) -> Result<Set, LexOptError>`
- `pub fn lexmax_pw_multi_aff(self) -> Result<PwMultiAff, LexOptError>`
- `pub fn lexmin(self) -> Result<Set, LexOptError>`
- `pub fn lexmin_pw_multi_aff(self) -> Result<PwMultiAff, LexOptError>`
- `pub fn lift(self) -> LimitResult<Self>`
- `pub fn lineality_space(self) -> LimitResult<Self>`
- `pub fn local_div(&self, position: usize) -> Aff`
- `pub fn local_space(&self) -> &LocalSpace`
- `pub fn lower_bound_si(self, dim: SetDim, position: usize, value: i64) -> LimitResult<Self>`
- `pub fn lower_bound_val(self, dim: SetDim, position: usize, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn max_lp_val(&self, objective: &Aff) -> LimitResult<Val>`
- `pub fn max_val(&self, objective: &Aff) -> LimitResult<Val>`
- `pub fn min_lp_val(&self, objective: &Aff) -> LimitResult<Val>`
- `pub fn min_val(&self, objective: &Aff) -> LimitResult<Val>`
- `pub fn move_dims(self, destination: (SetDim, usize), source: (SetDim, usize), count: usize) -> Self`
- `pub fn multiplicative_call(self, f: impl FnMut(Self) -> LimitResult<PwQPolynomial>) -> LimitResult<PwQPolynomial>`
- `pub fn n_equality(&self) -> usize`
- `pub fn n_inequality(&self) -> usize`
- `pub fn neg(self) -> Self`
- `pub fn normalize(self) -> LimitResult<Self>`
- `pub fn normalize_constraints(self) -> LimitResult<Self>`
- `pub fn normalize_div_expressions(self) -> LimitResult<Self>`
- `pub fn normalize_divs(self) -> LimitResult<Self>`
- `pub fn oppose(self, first: SetDim, a: usize, second: SetDim, b: usize) -> LimitResult<Self>`
- `pub fn order_divs(self) -> LimitResult<Self>`
- `pub fn order_ge(self, left: SetDim, a: usize, right: SetDim, b: usize) -> LimitResult<Self>`
- `pub fn order_gt(self, left: SetDim, a: usize, right: SetDim, b: usize) -> LimitResult<Self>`
- `pub fn order_le(self, left: SetDim, a: usize, right: SetDim, b: usize) -> LimitResult<Self>`
- `pub fn order_lt(self, left: SetDim, a: usize, right: SetDim, b: usize) -> LimitResult<Self>`
- `pub fn params(self) -> LimitResult<Self>`
- `pub fn partial_lexmax(self, domain: impl Borrow<BasicSet>) -> Result<(Set, Set), LexOptError>`
- `pub fn partial_lexmax_pw_multi_aff(self, domain: impl Borrow<BasicSet>) -> Result<(PwMultiAff, Set), LexOptError>`
- `pub fn partial_lexmin(self, domain: impl Borrow<BasicSet>) -> Result<(Set, Set), LexOptError>`
- `pub fn partial_lexmin_pw_multi_aff(self, domain: impl Borrow<BasicSet>) -> Result<(PwMultiAff, Set), LexOptError>`
- `pub fn plain_affine_hull(self) -> LimitResult<Self>`
- `pub fn plain_gist(self, context: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn plain_is_disjoint(&self, other: impl Borrow<Self>) -> bool`
- `pub fn plain_is_empty(&self) -> bool`
- `pub fn plain_is_equal(&self, other: impl Borrow<Self>) -> bool`
- `pub fn plain_is_fixed(&self, dim: SetDim, pos: usize) -> bool`
- `pub fn plain_is_non_empty(&self) -> bool`
- `pub fn plain_is_singleton(&self) -> bool`
- `pub fn plain_is_universe(&self) -> bool`
- `pub fn plain_unshifted_simple_hull(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn plain_val_if_fixed(&self, dim: SetDim, pos: usize) -> Val`
- `pub fn points(&self) -> Result<Points, ScanError>`
- `pub fn preimage_mat(self, transform: impl Borrow<IntMat>) -> LimitResult<Self>`
- `pub fn preimage_multi_aff(self, affine: impl Borrow<MultiAff>) -> LimitResult<Self>`
- `pub fn product(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn project_out(self, dim: SetDim, first: usize, count: usize) -> LimitResult<Self>`
- `pub fn read_from<R: BufRead>(ctx: &Context, reader: R) -> ParseResult<Self>`
- `pub fn read_from_str(ctx: &Context, input: &str) -> ParseResult<Self>`
- `pub fn recession_cone(self) -> LimitResult<Self>`
- `pub fn reduce_coefficients(self) -> LimitResult<Self>`
- `pub fn reduce_div_coefficients(self) -> LimitResult<Self>`
- `pub fn reduced_basis(&self) -> LimitResult<IntMat>`
- `pub fn remove_dims(self, dim: SetDim, first: usize, count: usize) -> LimitResult<Self>`
- `pub fn remove_divs_involving_dims(self, dim: SetDim, first: usize, count: usize) -> LimitResult<Self>`
- `pub fn remove_duplicate_constraints(self, detect_divs: bool) -> LimitResult<Self>`
- `pub fn remove_duplicate_divs(self) -> LimitResult<Self>`
- `pub fn remove_equalities(self) -> LimitResult<(Self, IntMat, IntMat)>`
- `pub fn remove_local_divs(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn remove_params(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn remove_redundancies(self) -> LimitResult<Self>`
- `pub fn remove_set_dims(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn remove_shifted_constraints(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn remove_unknown_divs(self) -> LimitResult<Self>`
- `pub fn sample(self) -> LimitResult<Self>`
- `pub fn sample_point(&self) -> LimitResult<Option<Point>>`
- `pub fn set_rational(self, rational: bool) -> Self`
- `pub fn set_space(&self) -> SetSpace`
- `pub fn simplify(self) -> LimitResult<Self>`
- `pub fn solutions(self) -> LimitResult<BasicSet>`
- `pub fn solve_lp(&self, maximize: bool, objective: &IntVec, denominator: impl IntoVal) -> LimitResult<LpResult>`
- `pub fn solve_lp_rounded(&self, maximize: bool, objective: &IntVec, denominator: impl IntoVal) -> LimitResult<LpResult>`
- `pub fn sort_constraints(self) -> Self`
- `pub fn sort_divs(self) -> LimitResult<Self>`
- `pub fn space(&self) -> &Space`
- `pub fn subtract(self, other: impl Borrow<Self>) -> LimitResult<Set>`
- `pub fn sum(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn to_str(&self) -> LimitResult<String>`
- `pub fn underlying_set(self) -> BasicSet`
- `pub fn union(self, other: impl Borrow<Self>) -> Set`
- `pub fn universe(space: SetSpace) -> Self`
- `pub fn unwrap(self) -> BasicMap`
- `pub fn upper_bound_si(self, dim: SetDim, position: usize, value: i64) -> LimitResult<Self>`
- `pub fn upper_bound_val(self, dim: SetDim, position: usize, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn wrapped_reverse(self) -> Self`

### `BasicMap` (struct) — `!Send + !Sync`

```rust
pub struct BasicMap { }
```

**Traits:** `Clone`, `Debug`, `Display`, `From<&BasicMap>`

- `pub fn add_constraint(self, constraint: impl Borrow<Constraint>) -> Self`
- `pub fn add_domain_dims(self, count: usize) -> Self`
- `pub fn add_params(self, count: usize) -> Self`
- `pub fn add_range_dims(self, count: usize) -> Self`
- `pub fn affine_hull(self) -> LimitResult<Self>`
- `pub fn align_divs(self, model: &Self) -> LimitResult<Self>`
- `pub fn align_params(self, space: impl Borrow<Space>) -> Self`
- `pub fn apply_domain(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn apply_range(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn complement(self) -> LimitResult<Map>`
- `pub fn compute_divs(self) -> LimitResult<Map>`
- `pub fn constraints(&self) -> Vec<Constraint>`
- `pub fn ctx(&self) -> &Context`
- `pub fn deltas(self) -> LimitResult<BasicSet>`
- `pub fn deltas_map(self) -> LimitResult<Self>`
- `pub fn detect_equalities(self) -> LimitResult<Self>`
- `pub fn detect_inequality_pairs(self) -> LimitResult<Self>`
- `pub fn dim_has_lower_bound(&self, dim: MapDim, pos: usize) -> LimitResult<bool>`
- `pub fn dim_has_upper_bound(&self, dim: MapDim, pos: usize) -> LimitResult<bool>`
- `pub fn dim_is_bounded(&self, dim: MapDim, pos: usize) -> LimitResult<bool>`
- `pub fn dim_max(self, pos: usize) -> Result<PwAff, LexOptError>`
- `pub fn dim_min(self, pos: usize) -> Result<PwAff, LexOptError>`
- `pub fn divs_known(&self) -> bool`
- `pub fn domain(self) -> LimitResult<BasicSet>`
- `pub fn domain_factor_domain(self) -> LimitResult<Self>`
- `pub fn domain_factor_range(self) -> LimitResult<Self>`
- `pub fn domain_map(self) -> LimitResult<Self>`
- `pub fn domain_product(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn domain_reverse(self) -> Self`
- `pub fn drop_constraints_involving_dims(self, dim: MapDim, first: usize, count: usize) -> LimitResult<Self>`
- `pub fn drop_constraints_involving_unknown_divs(self) -> LimitResult<Self>`
- `pub fn drop_constraints_not_involving_dims(self, dim: MapDim, first: usize, count: usize) -> LimitResult<Self>`
- `pub fn drop_redundant_divs(self) -> LimitResult<Self>`
- `pub fn eliminate(self, dim: MapDim, first: usize, count: usize) -> LimitResult<Self>`
- `pub fn eliminate_divs_eq(self) -> LimitResult<Self>`
- `pub fn eliminate_integral_divs(self) -> LimitResult<Self>`
- `pub fn eliminate_pure_unit_divs(self) -> LimitResult<Self>`
- `pub fn eliminate_unit_divs(self) -> LimitResult<Self>`
- `pub fn empty(space: MapSpace) -> Self`
- `pub fn equate(self, left: MapDim, a: usize, right: MapDim, b: usize) -> LimitResult<Self>`
- `pub fn expand_divs(self, local_space: impl Borrow<LocalSpace>, expansion: &[usize]) -> LimitResult<Self>`
- `pub fn factor_domain(self) -> LimitResult<Self>`
- `pub fn factor_range(self) -> LimitResult<Self>`
- `pub fn finalize(self) -> LimitResult<Self>`
- `pub fn fix_si(self, dim: MapDim, position: usize, value: i64) -> LimitResult<Self>`
- `pub fn fix_val(self, dim: MapDim, position: usize, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn flat_domain_product(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn flat_product(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn flat_range_product(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn flatten(self) -> LimitResult<Self>`
- `pub fn flatten_domain(self) -> LimitResult<Self>`
- `pub fn flatten_range(self) -> LimitResult<Self>`
- `pub fn floordiv_val(self, denominator: impl IntoVal) -> LimitResult<Self>`
- `pub fn from_aff(value: Aff) -> LimitResult<Self>`
- `pub fn from_constraint(constraint: Constraint) -> Self`
- `pub fn from_constraints(local_space: impl Borrow<LocalSpace>, constraints: Vec<Constraint>) -> Self`
- `pub fn from_domain(set: impl Borrow<BasicSet>) -> Self`
- `pub fn from_domain_and_range(domain: impl Borrow<BasicSet>, range: impl Borrow<BasicSet>) -> LimitResult<Self>`
- `pub fn from_local_space(local_space: LocalSpace) -> Self`
- `pub fn from_multi_aff(value: MultiAff) -> LimitResult<Self>`
- `pub fn from_qpolynomial(qp: QPolynomial) -> LimitResult<Self>`
- `pub fn from_range(set: BasicSet) -> Self`
- `pub fn gauss(self) -> LimitResult<Self>`
- `pub fn gist(self, context: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn gist_domain(self, context: impl Borrow<BasicSet>) -> LimitResult<Self>`
- `pub fn gist_params(self, context: impl Borrow<BasicSet>) -> LimitResult<Self>`
- `pub fn gist_range(self, context: impl Borrow<BasicSet>) -> LimitResult<Self>`
- `pub fn image_is_bounded(&self) -> LimitResult<bool>`
- `pub fn implicit_equalities(self) -> LimitResult<Self>`
- `pub fn insert_domain_dims(self, position: usize, count: usize) -> Self`
- `pub fn insert_params(self, position: usize, count: usize) -> Self`
- `pub fn insert_range_dims(self, position: usize, count: usize) -> Self`
- `pub fn intersect(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn intersect_domain(self, other: impl Borrow<BasicSet>) -> LimitResult<Self>`
- `pub fn intersect_params(self, other: impl Borrow<BasicSet>) -> LimitResult<Self>`
- `pub fn intersect_range(self, other: impl Borrow<BasicSet>) -> LimitResult<Self>`
- `pub fn is_bijective(&self) -> LimitResult<bool>`
- `pub fn is_disjoint(&self, other: impl Borrow<Self>) -> LimitResult<bool>`
- `pub fn is_disjoint_from(&self, other: impl Borrow<Self>) -> LimitResult<bool>`
- `pub fn is_empty(&self) -> LimitResult<bool>`
- `pub fn is_equal(&self, other: impl Borrow<Self>) -> LimitResult<bool>`
- `pub fn is_explicit_empty(&self) -> bool`
- `pub fn is_identity(&self) -> LimitResult<bool>`
- `pub fn is_injective(&self) -> LimitResult<bool>`
- `pub fn is_rational(&self) -> bool`
- `pub fn is_single_valued(&self) -> LimitResult<bool>`
- `pub fn is_strict_subset(&self, other: impl Borrow<Self>) -> LimitResult<bool>`
- `pub fn is_subset(&self, other: impl Borrow<Self>) -> LimitResult<bool>`
- `pub fn is_translation(&self) -> LimitResult<bool>`
- `pub fn is_universe(&self) -> LimitResult<bool>`
- `pub fn lexmax(self) -> Result<Map, LexOptError>`
- `pub fn lexmax_pw_multi_aff(self) -> Result<PwMultiAff, LexOptError>`
- `pub fn lexmin(self) -> Result<Map, LexOptError>`
- `pub fn lexmin_pw_multi_aff(self) -> Result<PwMultiAff, LexOptError>`
- `pub fn lineality_space(self) -> LimitResult<Self>`
- `pub fn local_space(&self) -> &LocalSpace`
- `pub fn lower_bound_si(self, dim: MapDim, position: usize, value: i64) -> LimitResult<Self>`
- `pub fn lower_bound_val(self, dim: MapDim, position: usize, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn map_space(&self) -> MapSpace`
- `pub fn move_dims(self, destination: (MapDim, usize), source: (MapDim, usize), count: usize) -> Self`
- `pub fn n_equality(&self) -> usize`
- `pub fn n_inequality(&self) -> usize`
- `pub fn neg(self) -> Self`
- `pub fn normalize(self) -> LimitResult<Self>`
- `pub fn normalize_constraints(self) -> LimitResult<Self>`
- `pub fn normalize_div_expressions(self) -> LimitResult<Self>`
- `pub fn normalize_divs(self) -> LimitResult<Self>`
- `pub fn oppose(self, first: MapDim, a: usize, second: MapDim, b: usize) -> LimitResult<Self>`
- `pub fn order_divs(self) -> LimitResult<Self>`
- `pub fn order_ge(self, left: MapDim, a: usize, right: MapDim, b: usize) -> LimitResult<Self>`
- `pub fn order_gt(self, left: MapDim, a: usize, right: MapDim, b: usize) -> LimitResult<Self>`
- `pub fn order_le(self, left: MapDim, a: usize, right: MapDim, b: usize) -> LimitResult<Self>`
- `pub fn order_lt(self, left: MapDim, a: usize, right: MapDim, b: usize) -> LimitResult<Self>`
- `pub fn overlying_set(set: BasicSet, like: Self) -> LimitResult<Self>`
- `pub fn partial_lexmax(self, domain: impl Borrow<BasicSet>) -> Result<(Map, Set), LexOptError>`
- `pub fn partial_lexmax_pw_multi_aff(self, domain: impl Borrow<BasicSet>) -> Result<(PwMultiAff, Set), LexOptError>`
- `pub fn partial_lexmin(self, domain: impl Borrow<BasicSet>) -> Result<(Map, Set), LexOptError>`
- `pub fn partial_lexmin_pw_multi_aff(self, domain: impl Borrow<BasicSet>) -> Result<(PwMultiAff, Set), LexOptError>`
- `pub fn plain_affine_hull(self) -> LimitResult<Self>`
- `pub fn plain_gist(self, context: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn plain_is_disjoint(&self, other: impl Borrow<Self>) -> bool`
- `pub fn plain_is_empty(&self) -> bool`
- `pub fn plain_is_equal(&self, other: impl Borrow<Self>) -> bool`
- `pub fn plain_is_fixed(&self, dim: MapDim, pos: usize) -> bool`
- `pub fn plain_is_injective(&self) -> bool`
- `pub fn plain_is_non_empty(&self) -> bool`
- `pub fn plain_is_single_valued(&self) -> bool`
- `pub fn plain_is_singleton(&self) -> bool`
- `pub fn plain_is_universe(&self) -> bool`
- `pub fn plain_unshifted_simple_hull(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn plain_val_if_fixed(&self, dim: MapDim, pos: usize) -> Val`
- `pub fn preimage_domain_multi_aff(self, affine: impl Borrow<MultiAff>) -> LimitResult<Self>`
- `pub fn preimage_range_multi_aff(self, affine: impl Borrow<MultiAff>) -> LimitResult<Self>`
- `pub fn product(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn project_out(self, dim: MapDim, first: usize, count: usize) -> LimitResult<Self>`
- `pub fn range(self) -> LimitResult<BasicSet>`
- `pub fn range_factor_domain(self) -> LimitResult<Self>`
- `pub fn range_factor_range(self) -> LimitResult<Self>`
- `pub fn range_map(self) -> LimitResult<Self>`
- `pub fn range_product(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn range_reverse(self) -> Self`
- `pub fn read_from<R: BufRead>(ctx: &Context, reader: R) -> ParseResult<Self>`
- `pub fn read_from_str(ctx: &Context, input: &str) -> ParseResult<Self>`
- `pub fn reduce_coefficients(self) -> LimitResult<Self>`
- `pub fn reduce_div_coefficients(self) -> LimitResult<Self>`
- `pub fn remove_dims(self, dim: MapDim, first: usize, count: usize) -> LimitResult<Self>`
- `pub fn remove_divs_involving_dims(self, dim: MapDim, first: usize, count: usize) -> LimitResult<Self>`
- `pub fn remove_domain_dims(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn remove_duplicate_constraints(self, detect_divs: bool) -> LimitResult<Self>`
- `pub fn remove_duplicate_divs(self) -> LimitResult<Self>`
- `pub fn remove_local_divs(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn remove_params(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn remove_range_dims(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn remove_redundancies(self) -> LimitResult<Self>`
- `pub fn remove_shifted_constraints(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn remove_unknown_divs(self) -> LimitResult<Self>`
- `pub fn reverse(self) -> Self`
- `pub fn sample(self) -> LimitResult<Self>`
- `pub fn set_rational(self, rational: bool) -> Self`
- `pub fn simplify(self) -> LimitResult<Self>`
- `pub fn solve_lp(&self, maximize: bool, objective: &IntVec, denominator: impl IntoVal) -> LimitResult<LpResult>`
- `pub fn solve_lp_rounded(&self, maximize: bool, objective: &IntVec, denominator: impl IntoVal) -> LimitResult<LpResult>`
- `pub fn sort_constraints(self) -> Self`
- `pub fn sort_divs(self) -> LimitResult<Self>`
- `pub fn space(&self) -> &Space`
- `pub fn subtract(self, other: impl Borrow<Self>) -> LimitResult<Map>`
- `pub fn sum(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn to_str(&self) -> LimitResult<String>`
- `pub fn underlying_set(self) -> BasicSet`
- `pub fn union(self, other: impl Borrow<Self>) -> Map`
- `pub fn universe(space: MapSpace) -> Self`
- `pub fn upper_bound_si(self, dim: MapDim, position: usize, value: i64) -> LimitResult<Self>`
- `pub fn upper_bound_val(self, dim: MapDim, position: usize, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn wrap(self) -> BasicSet`

### `Set` (struct) — `!Send + !Sync`

```rust
pub struct Set { }
```

**Traits:** `Clone`, `Debug`, `Display`, `Extend<Set> for UnionSet`, `From<&Set>`, `impl<'a> IntoIterator for &'a Set`

- `pub fn add_basic_set(self, basic: impl Borrow<BasicSet>) -> Self`
- `pub fn add_params(self, count: usize) -> Self`
- `pub fn add_set_dims(self, count: usize) -> Self`
- `pub fn affine_hull(self) -> LimitResult<BasicSet>`
- `pub fn align_divs(self) -> LimitResult<Self>`
- `pub fn align_known_divs(self) -> LimitResult<Self>`
- `pub fn align_params(self, space: impl Borrow<Space>) -> Self`
- `pub fn apply(self, map: impl Borrow<Map>) -> LimitResult<Self>`
- `pub fn apply_pw_qpolynomial_fold(self, fold: impl Borrow<PwQPolynomialFold>) -> LimitResult<(PwQPolynomialFold, bool)>`
- `pub fn as_pw_multi_aff(self) -> LimitResult<Option<PwMultiAff>>`
- `pub fn basic_sets(&self) -> impl ExactSizeIterator<Item = BasicSet> + '_`
- `pub fn bounded_simple_hull(self) -> LimitResult<BasicSet>`
- `pub fn coalesce(self) -> LimitResult<Self>`
- `pub fn coefficients(self) -> LimitResult<BasicSet>`
- `pub fn combined_lineality_space(self) -> LimitResult<BasicSet>`
- `pub fn complement(self) -> LimitResult<Self>`
- `pub fn compute_divs(self) -> LimitResult<Self>`
- `pub fn contains_point(&self, point: &Point) -> LimitResult<bool>`
- `pub fn convex_hull(self) -> LimitResult<BasicSet>`
- `pub fn count_upto(&self, max: impl IntoVal) -> Result<Val, ScanError>`
- `pub fn count_val(&self) -> Result<Val, ScanError>`
- `pub fn ctx(&self) -> &Context`
- `pub fn detect_equalities(self) -> LimitResult<Self>`
- `pub fn dim_is_bounded(&self, dim: SetDim, pos: usize) -> LimitResult<bool>`
- `pub fn dim_max(self, pos: usize) -> Result<PwAff, LexOptError>`
- `pub fn dim_max_val(self, pos: usize) -> LimitResult<Val>`
- `pub fn dim_min(self, pos: usize) -> Result<PwAff, LexOptError>`
- `pub fn dim_min_val(self, pos: usize) -> LimitResult<Val>`
- `pub fn dim_residue_class(&self, position: usize) -> LimitResult<(Val, Val)>`
- `pub fn divs_known(&self) -> bool`
- `pub fn drop_constraints_involving_dims(self, dim: SetDim, first: usize, count: usize) -> LimitResult<Self>`
- `pub fn drop_constraints_involving_unknown_divs(self) -> LimitResult<Self>`
- `pub fn drop_constraints_not_involving_dims(self, dim: SetDim, first: usize, count: usize) -> LimitResult<Self>`
- `pub fn eliminate(self, dim: SetDim, first: usize, count: usize) -> LimitResult<Self>`
- `pub fn empty(space: SetSpace) -> Self`
- `pub fn equate(self, first: SetDim, a: usize, second: SetDim, b: usize) -> LimitResult<Self>`
- `pub fn factor_domain(self) -> LimitResult<Self>`
- `pub fn factor_range(self) -> LimitResult<Self>`
- `pub fn fix_si(self, dim: SetDim, position: usize, value: i64) -> LimitResult<Self>`
- `pub fn fix_val(self, dim: SetDim, position: usize, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn flat_product(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn flatten(self) -> LimitResult<Self>`
- `pub fn flatten_map(self) -> LimitResult<Map>`
- `pub fn from_basic_set(basic: BasicSet) -> Self`
- `pub fn from_multi_aff(value: MultiAff) -> LimitResult<Self>`
- `pub fn from_multi_pw_aff(value: MultiPwAff) -> LimitResult<Self>`
- `pub fn from_params(self) -> Self`
- `pub fn from_pw_aff(value: PwAff) -> LimitResult<Self>`
- `pub fn from_pw_multi_aff(value: PwMultiAff) -> LimitResult<Self>`
- `pub fn from_union_set(union: UnionSet) -> LimitResult<Self>`
- `pub fn gist(self, context: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn gist_basic_set(self, context: impl Borrow<BasicSet>) -> LimitResult<Self>`
- `pub fn gist_params(self, context: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn gist_params_basic_set(self, context: impl Borrow<BasicSet>) -> LimitResult<Self>`
- `pub fn indicator_function(self) -> LimitResult<PwAff>`
- `pub fn insert_params(self, position: usize, count: usize) -> Self`
- `pub fn insert_set_dims(self, position: usize, count: usize) -> Self`
- `pub fn intersect(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn intersect_factor_domain(self, factor: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn intersect_factor_range(self, factor: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn intersect_params(self, params: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn is_bounded(&self) -> LimitResult<bool>`
- `pub fn is_box(&self) -> LimitResult<bool>`
- `pub fn is_disjoint(&self) -> bool`
- `pub fn is_disjoint_from(&self, other: impl Borrow<Self>) -> LimitResult<bool>`
- `pub fn is_empty(&self) -> LimitResult<bool>`
- `pub fn is_equal(&self, other: impl Borrow<Self>) -> LimitResult<bool>`
- `pub fn is_singleton(&self) -> LimitResult<bool>`
- `pub fn is_strict_subset(&self, other: impl Borrow<Self>) -> LimitResult<bool>`
- `pub fn is_subset(&self, other: impl Borrow<Self>) -> LimitResult<bool>`
- `pub fn is_universe(&self) -> LimitResult<bool>`
- `pub fn lattice_tile(&self) -> LimitResult<FixedBox>`
- `pub fn lex_ge_set(self, other: impl Borrow<Self>) -> LimitResult<Map>`
- `pub fn lex_gt_set(self, other: impl Borrow<Self>) -> LimitResult<Map>`
- `pub fn lex_le_set(self, other: impl Borrow<Self>) -> LimitResult<Map>`
- `pub fn lex_lt_set(self, other: impl Borrow<Self>) -> LimitResult<Map>`
- `pub fn lexmax(self) -> Result<Set, LexOptError>`
- `pub fn lexmax_pw_multi_aff(self) -> Result<PwMultiAff, LexOptError>`
- `pub fn lexmin(self) -> Result<Set, LexOptError>`
- `pub fn lexmin_pw_multi_aff(self) -> Result<PwMultiAff, LexOptError>`
- `pub fn lift(self) -> LimitResult<Self>`
- `pub fn lower_bound_multi_pw_aff(self, other: impl Borrow<MultiPwAff>) -> LimitResult<Self>`
- `pub fn lower_bound_multi_val(self, bounds: impl Borrow<MultiVal>) -> LimitResult<Self>`
- `pub fn lower_bound_si(self, dim: SetDim, position: usize, value: i64) -> LimitResult<Self>`
- `pub fn lower_bound_val(self, dim: SetDim, position: usize, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn make_disjoint(self) -> LimitResult<Self>`
- `pub fn max_lp_val(&self, objective: &Aff) -> LimitResult<Val>`
- `pub fn max_val(&self, objective: &Aff) -> LimitResult<Val>`
- `pub fn min_lp_val(&self, objective: &Aff) -> LimitResult<Val>`
- `pub fn min_val(&self, objective: &Aff) -> LimitResult<Val>`
- `pub fn move_dims(self, destination: (SetDim, usize), source: (SetDim, usize), count: usize) -> Self`
- `pub fn n_basic_set(&self) -> usize`
- `pub fn neg(self) -> Self`
- `pub fn normalize(self) -> LimitResult<Self>`
- `pub fn oppose(self, first: SetDim, a: usize, second: SetDim, b: usize) -> LimitResult<Self>`
- `pub fn order_divs(self) -> LimitResult<Self>`
- `pub fn order_ge(self, left: SetDim, a: usize, right: SetDim, b: usize) -> LimitResult<Self>`
- `pub fn order_gt(self, first: SetDim, a: usize, second: SetDim, b: usize) -> LimitResult<Self>`
- `pub fn order_le(self, left: SetDim, a: usize, right: SetDim, b: usize) -> LimitResult<Self>`
- `pub fn order_lt(self, first: SetDim, a: usize, second: SetDim, b: usize) -> LimitResult<Self>`
- `pub fn params(self) -> LimitResult<Self>`
- `pub fn partial_lexmax(self, domain: impl Borrow<Set>) -> Result<(Set, Set), LexOptError>`
- `pub fn partial_lexmax_pw_multi_aff(self, domain: impl Borrow<Set>) -> Result<(PwMultiAff, Set), LexOptError>`
- `pub fn partial_lexmin(self, domain: impl Borrow<Set>) -> Result<(Set, Set), LexOptError>`
- `pub fn partial_lexmin_pw_multi_aff(self, domain: impl Borrow<Set>) -> Result<(PwMultiAff, Set), LexOptError>`
- `pub fn plain_gist(self, context: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn plain_gist_basic_set(self, context: impl Borrow<BasicSet>) -> LimitResult<Self>`
- `pub fn plain_is_disjoint(&self, other: impl Borrow<Self>) -> LimitResult<bool>`
- `pub fn plain_is_empty(&self) -> bool`
- `pub fn plain_is_equal(&self, other: impl Borrow<Self>) -> bool`
- `pub fn plain_is_fixed(&self, dim: SetDim, pos: usize) -> bool`
- `pub fn plain_is_singleton(&self) -> bool`
- `pub fn plain_is_universe(&self) -> bool`
- `pub fn plain_multi_val_if_fixed(&self) -> MultiVal`
- `pub fn plain_unshifted_simple_hull(self) -> LimitResult<BasicSet>`
- `pub fn plain_val_if_fixed(&self, dim: SetDim, pos: usize) -> Val`
- `pub fn points(&self) -> Result<Points, ScanError>`
- `pub fn polyhedral_hull(self) -> LimitResult<BasicSet>`
- `pub fn preimage_multi_aff(self, affine: impl Borrow<MultiAff>) -> LimitResult<Self>`
- `pub fn preimage_multi_pw_aff(self, value: impl Borrow<MultiPwAff>) -> LimitResult<Self>`
- `pub fn preimage_pw_multi_aff(self, affine: impl Borrow<PwMultiAff>) -> LimitResult<Self>`
- `pub fn product(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn project_onto(self, dim: SetDim, first: usize, count: usize) -> LimitResult<Self>`
- `pub fn project_onto_map(self, dim: SetDim, first: usize, count: usize) -> LimitResult<Map>`
- `pub fn project_out(self, dim: SetDim, first: usize, count: usize) -> LimitResult<Self>`
- `pub fn project_out_all_params(self) -> LimitResult<Self>`
- `pub fn read_from<R: BufRead>(ctx: &Context, reader: R) -> ParseResult<Self>`
- `pub fn read_from_str(ctx: &Context, input: &str) -> ParseResult<Self>`
- `pub fn remove_dims(self, dim: SetDim, first: usize, count: usize) -> LimitResult<Self>`
- `pub fn remove_divs_involving_dims(self, dim: SetDim, first: usize, count: usize) -> LimitResult<Self>`
- `pub fn remove_empty_parts(self) -> LimitResult<Self>`
- `pub fn remove_obvious_duplicates(self) -> LimitResult<Self>`
- `pub fn remove_params(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn remove_redundancies(self) -> LimitResult<Self>`
- `pub fn remove_set_dims(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn remove_unknown_divs(self) -> LimitResult<Self>`
- `pub fn sample(self) -> LimitResult<BasicSet>`
- `pub fn sample_point(&self) -> LimitResult<Option<Point>>`
- `pub fn set_space(&self) -> SetSpace`
- `pub fn simple_fixed_box_hull(&self) -> LimitResult<FixedBox>`
- `pub fn simple_hull(self) -> LimitResult<BasicSet>`
- `pub fn solutions(self) -> LimitResult<BasicSet>`
- `pub fn solve_lp(&self, maximize: bool, objective: &IntVec, denominator: impl IntoVal) -> LimitResult<LpResult>`
- `pub fn solve_lp_rounded(&self, maximize: bool, objective: &IntVec, denominator: impl IntoVal) -> LimitResult<LpResult>`
- `pub fn space(&self) -> &Space`
- `pub fn split_dims(self, dim: SetDim, range: impl RangeBounds<usize>) -> LimitResult<Self>`
- `pub fn stride(&self, pos: usize) -> LimitResult<Val>`
- `pub fn stride_info(&self, pos: usize) -> LimitResult<StrideInfo>`
- `pub fn subtract(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn sum(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn to_str(&self) -> LimitResult<String>`
- `pub fn underlying_set(self) -> Set`
- `pub fn union(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn union_disjoint(self, other: impl Borrow<Self>) -> Self`
- `pub fn universe(space: SetSpace) -> Self`
- `pub fn unshifted_simple_hull(self) -> LimitResult<BasicSet>`
- `pub fn unshifted_simple_hull_from_set_list(self, list: &[Self]) -> LimitResult<BasicSet>`
- `pub fn unwrap(self) -> Map`
- `pub fn upper_bound_multi_pw_aff(self, other: impl Borrow<MultiPwAff>) -> LimitResult<Self>`
- `pub fn upper_bound_multi_val(self, bounds: impl Borrow<MultiVal>) -> LimitResult<Self>`
- `pub fn upper_bound_si(self, dim: SetDim, position: usize, value: i64) -> LimitResult<Self>`
- `pub fn upper_bound_val(self, dim: SetDim, position: usize, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn wrapped_reverse(self) -> Self`

### `Map` (struct) — `!Send + !Sync`

```rust
pub struct Map { }
```

**Traits:** `Clone`, `Debug`, `Display`, `Extend<Map> for UnionMap`, `From<&Map>`, `impl<'a> IntoIterator for &'a Map`

- `pub fn add_basic_map(self, basic: impl Borrow<BasicMap>) -> Self`
- `pub fn add_domain_dims(self, count: usize) -> Self`
- `pub fn add_params(self, count: usize) -> Self`
- `pub fn add_range_dims(self, count: usize) -> Self`
- `pub fn affine_hull(self) -> LimitResult<BasicMap>`
- `pub fn align_divs(self) -> LimitResult<Self>`
- `pub fn align_known_divs(self) -> LimitResult<Self>`
- `pub fn align_params(self, space: impl Borrow<Space>) -> Self`
- `pub fn apply_domain(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn apply_pw_qpolynomial_fold(self, fold: impl Borrow<PwQPolynomialFold>) -> LimitResult<(PwQPolynomialFold, bool)>`
- `pub fn apply_range(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn as_pw_multi_aff(self) -> LimitResult<Option<PwMultiAff>>`
- `pub fn basic_maps(&self) -> impl ExactSizeIterator<Item = BasicMap> + '_`
- `pub fn coalesce(self) -> LimitResult<Self>`
- `pub fn combined_lineality_space(self) -> LimitResult<BasicMap>`
- `pub fn complement(self) -> LimitResult<Self>`
- `pub fn compute_divs(self) -> LimitResult<Self>`
- `pub fn convex_hull(self) -> LimitResult<BasicMap>`
- `pub fn ctx(&self) -> &Context`
- `pub fn deltas(self) -> LimitResult<Set>`
- `pub fn deltas_map(self) -> LimitResult<Self>`
- `pub fn detect_equalities(self) -> LimitResult<Self>`
- `pub fn dim_is_bounded(&self, dim: MapDim, pos: usize) -> LimitResult<bool>`
- `pub fn dim_max(self, pos: usize) -> Result<PwAff, LexOptError>`
- `pub fn dim_min(self, pos: usize) -> Result<PwAff, LexOptError>`
- `pub fn divs_known(&self) -> bool`
- `pub fn domain(self) -> LimitResult<Set>`
- `pub fn domain_factor_domain(self) -> LimitResult<Self>`
- `pub fn domain_factor_range(self) -> LimitResult<Self>`
- `pub fn domain_map(self) -> LimitResult<Self>`
- `pub fn domain_product(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn domain_reverse(self) -> Self`
- `pub fn drop_constraints_involving_dims(self, dim: MapDim, first: usize, count: usize) -> LimitResult<Self>`
- `pub fn drop_constraints_involving_unknown_divs(self) -> LimitResult<Self>`
- `pub fn drop_constraints_not_involving_dims(self, dim: MapDim, first: usize, count: usize) -> LimitResult<Self>`
- `pub fn eliminate(self, dim: MapDim, first: usize, count: usize) -> LimitResult<Self>`
- `pub fn empty(space: MapSpace) -> Self`
- `pub fn equate(self, first: MapDim, a: usize, second: MapDim, b: usize) -> LimitResult<Self>`
- `pub fn factor_domain(self) -> LimitResult<Self>`
- `pub fn factor_range(self) -> LimitResult<Self>`
- `pub fn fix_si(self, dim: MapDim, position: usize, value: i64) -> LimitResult<Self>`
- `pub fn fix_val(self, dim: MapDim, position: usize, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn fixed_power(self, exp: impl IntoVal) -> LimitResult<Self>`
- `pub fn flat_domain_product(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn flat_product(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn flat_range_product(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn flatten(self) -> LimitResult<Self>`
- `pub fn flatten_domain(self) -> LimitResult<Self>`
- `pub fn flatten_range(self) -> LimitResult<Self>`
- `pub fn floordiv_val(self, denominator: impl IntoVal) -> LimitResult<Self>`
- `pub fn from_aff(value: Aff) -> LimitResult<Self>`
- `pub fn from_basic_map(basic: BasicMap) -> Self`
- `pub fn from_domain(set: impl Borrow<Set>) -> Self`
- `pub fn from_domain_and_range(domain: impl Borrow<Set>, range: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn from_multi_aff(value: MultiAff) -> LimitResult<Self>`
- `pub fn from_multi_pw_aff(value: MultiPwAff) -> LimitResult<Self>`
- `pub fn from_pw_aff(value: PwAff) -> LimitResult<Self>`
- `pub fn from_pw_multi_aff(value: PwMultiAff) -> LimitResult<Self>`
- `pub fn from_range(set: Set) -> Self`
- `pub fn from_union_map(union: UnionMap) -> LimitResult<Self>`
- `pub fn gist(self, context: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn gist_basic_map(self, context: impl Borrow<BasicMap>) -> LimitResult<Self>`
- `pub fn gist_domain(self, context: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn gist_params(self, context: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn gist_range(self, context: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn image_is_bounded(&self) -> LimitResult<bool>`
- `pub fn insert_domain_dims(self, position: usize, count: usize) -> Self`
- `pub fn insert_params(self, position: usize, count: usize) -> Self`
- `pub fn insert_range_dims(self, position: usize, count: usize) -> Self`
- `pub fn intersect(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn intersect_domain(self, set: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn intersect_domain_factor_domain(self, factor: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn intersect_domain_factor_range(self, factor: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn intersect_domain_wrapped_domain(self, factor: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn intersect_params(self, params: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn intersect_range(self, set: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn intersect_range_factor_domain(self, factor: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn intersect_range_factor_range(self, factor: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn intersect_range_wrapped_domain(self, factor: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn is_bijective(&self) -> LimitResult<bool>`
- `pub fn is_disjoint(&self) -> bool`
- `pub fn is_disjoint_from(&self, other: impl Borrow<Self>) -> LimitResult<bool>`
- `pub fn is_empty(&self) -> LimitResult<bool>`
- `pub fn is_equal(&self, other: impl Borrow<Self>) -> LimitResult<bool>`
- `pub fn is_identity(&self) -> LimitResult<bool>`
- `pub fn is_injective(&self) -> LimitResult<bool>`
- `pub fn is_single_valued(&self) -> LimitResult<bool>`
- `pub fn is_strict_subset(&self, other: impl Borrow<Self>) -> LimitResult<bool>`
- `pub fn is_subset(&self, other: impl Borrow<Self>) -> LimitResult<bool>`
- `pub fn is_transitively_closed(&self) -> LimitResult<bool>`
- `pub fn is_translation(&self) -> LimitResult<bool>`
- `pub fn is_universe(&self) -> LimitResult<bool>`
- `pub fn lex_ge(space: impl Borrow<SetSpace>) -> LimitResult<Self>`
- `pub fn lex_ge_first(space: impl Borrow<MapSpace>, n: usize) -> LimitResult<Self>`
- `pub fn lex_ge_map(self, other: impl Borrow<Self>) -> LimitResult<Map>`
- `pub fn lex_gt(space: impl Borrow<SetSpace>) -> LimitResult<Self>`
- `pub fn lex_gt_first(space: impl Borrow<MapSpace>, n: usize) -> LimitResult<Self>`
- `pub fn lex_gt_map(self, other: impl Borrow<Self>) -> LimitResult<Map>`
- `pub fn lex_le(space: impl Borrow<SetSpace>) -> LimitResult<Self>`
- `pub fn lex_le_first(space: impl Borrow<MapSpace>, n: usize) -> LimitResult<Self>`
- `pub fn lex_le_map(self, other: impl Borrow<Self>) -> LimitResult<Map>`
- `pub fn lex_lt(space: impl Borrow<SetSpace>) -> LimitResult<Self>`
- `pub fn lex_lt_first(space: impl Borrow<MapSpace>, n: usize) -> LimitResult<Self>`
- `pub fn lex_lt_map(self, other: impl Borrow<Self>) -> LimitResult<Map>`
- `pub fn lexmax(self) -> Result<Map, LexOptError>`
- `pub fn lexmax_pw_multi_aff(self) -> Result<PwMultiAff, LexOptError>`
- `pub fn lexmin(self) -> Result<Map, LexOptError>`
- `pub fn lexmin_pw_multi_aff(self) -> Result<PwMultiAff, LexOptError>`
- `pub fn lower_bound_multi_pw_aff(self, other: impl Borrow<MultiPwAff>) -> LimitResult<Self>`
- `pub fn lower_bound_si(self, dim: MapDim, position: usize, value: i64) -> LimitResult<Self>`
- `pub fn lower_bound_val(self, dim: MapDim, position: usize, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn make_disjoint(self) -> LimitResult<Self>`
- `pub fn map_space(&self) -> MapSpace`
- `pub fn move_dims(self, destination: (MapDim, usize), source: (MapDim, usize), count: usize) -> Self`
- `pub fn n_basic_map(&self) -> usize`
- `pub fn neg(self) -> Self`
- `pub fn normalize(self) -> LimitResult<Self>`
- `pub fn oppose(self, first: MapDim, a: usize, second: MapDim, b: usize) -> LimitResult<Self>`
- `pub fn order_divs(self) -> LimitResult<Self>`
- `pub fn order_ge(self, left: MapDim, a: usize, right: MapDim, b: usize) -> LimitResult<Self>`
- `pub fn order_gt(self, first: MapDim, a: usize, second: MapDim, b: usize) -> LimitResult<Self>`
- `pub fn order_le(self, left: MapDim, a: usize, right: MapDim, b: usize) -> LimitResult<Self>`
- `pub fn order_lt(self, first: MapDim, a: usize, second: MapDim, b: usize) -> LimitResult<Self>`
- `pub fn params(self) -> LimitResult<Set>`
- `pub fn partial_lexmax(self, domain: impl Borrow<Set>) -> Result<(Map, Set), LexOptError>`
- `pub fn partial_lexmax_pw_multi_aff(self, domain: impl Borrow<Set>) -> Result<(PwMultiAff, Set), LexOptError>`
- `pub fn partial_lexmin(self, domain: impl Borrow<Set>) -> Result<(Map, Set), LexOptError>`
- `pub fn partial_lexmin_pw_multi_aff(self, domain: impl Borrow<Set>) -> Result<(PwMultiAff, Set), LexOptError>`
- `pub fn plain_gist(self, context: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn plain_gist_basic_map(self, context: impl Borrow<BasicMap>) -> LimitResult<Self>`
- `pub fn plain_is_disjoint(&self, other: impl Borrow<Self>) -> LimitResult<bool>`
- `pub fn plain_is_empty(&self) -> bool`
- `pub fn plain_is_equal(&self, other: impl Borrow<Self>) -> bool`
- `pub fn plain_is_fixed(&self, dim: MapDim, pos: usize) -> bool`
- `pub fn plain_is_injective(&self) -> bool`
- `pub fn plain_is_single_valued(&self) -> bool`
- `pub fn plain_is_singleton(&self) -> bool`
- `pub fn plain_is_universe(&self) -> bool`
- `pub fn plain_unshifted_simple_hull(self) -> LimitResult<BasicMap>`
- `pub fn plain_val_if_fixed(&self, dim: MapDim, pos: usize) -> Val`
- `pub fn polyhedral_hull(self) -> LimitResult<BasicMap>`
- `pub fn power(self) -> LimitResult<(Self, bool)>`
- `pub fn preimage_domain_multi_aff(self, affine: impl Borrow<MultiAff>) -> LimitResult<Self>`
- `pub fn preimage_domain_multi_pw_aff(self, value: impl Borrow<MultiPwAff>) -> LimitResult<Self>`
- `pub fn preimage_domain_pw_multi_aff(self, affine: impl Borrow<PwMultiAff>) -> LimitResult<Self>`
- `pub fn preimage_range_multi_aff(self, affine: impl Borrow<MultiAff>) -> LimitResult<Self>`
- `pub fn preimage_range_multi_pw_aff(self, value: impl Borrow<MultiPwAff>) -> LimitResult<Self>`
- `pub fn preimage_range_pw_multi_aff(self, affine: impl Borrow<PwMultiAff>) -> LimitResult<Self>`
- `pub fn product(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn project_onto(self, dim: MapDim, first: usize, count: usize) -> LimitResult<Self>`
- `pub fn project_out(self, dim: MapDim, first: usize, count: usize) -> LimitResult<Self>`
- `pub fn project_out_all_params(self) -> LimitResult<Self>`
- `pub fn range(self) -> LimitResult<Set>`
- `pub fn range_factor_domain(self) -> LimitResult<Self>`
- `pub fn range_factor_range(self) -> LimitResult<Self>`
- `pub fn range_lattice_tile(&self) -> LimitResult<FixedBox>`
- `pub fn range_map(self) -> LimitResult<Self>`
- `pub fn range_product(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn range_reverse(self) -> Self`
- `pub fn range_simple_fixed_box_hull(&self) -> LimitResult<FixedBox>`
- `pub fn range_stride_info(&self, pos: usize) -> LimitResult<StrideInfo>`
- `pub fn reaching_path_lengths(self) -> LimitResult<(Self, bool)>`
- `pub fn read_from<R: BufRead>(ctx: &Context, reader: R) -> ParseResult<Self>`
- `pub fn read_from_str(ctx: &Context, input: &str) -> ParseResult<Self>`
- `pub fn remove_dims(self, dim: MapDim, first: usize, count: usize) -> LimitResult<Self>`
- `pub fn remove_divs_involving_dims(self, dim: MapDim, first: usize, count: usize) -> LimitResult<Self>`
- `pub fn remove_domain_dims(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn remove_empty_parts(self) -> LimitResult<Self>`
- `pub fn remove_obvious_duplicates(self) -> LimitResult<Self>`
- `pub fn remove_params(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn remove_range_dims(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn remove_redundancies(self) -> LimitResult<Self>`
- `pub fn remove_unknown_divs(self) -> LimitResult<Self>`
- `pub fn reverse(self) -> Self`
- `pub fn sample(self) -> LimitResult<BasicMap>`
- `pub fn simple_hull(self) -> LimitResult<BasicMap>`
- `pub fn solve_lp(&self, maximize: bool, objective: &IntVec, denominator: impl IntoVal) -> LimitResult<LpResult>`
- `pub fn solve_lp_rounded(&self, maximize: bool, objective: &IntVec, denominator: impl IntoVal) -> LimitResult<LpResult>`
- `pub fn space(&self) -> &Space`
- `pub fn subtract(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn subtract_domain(self, domain: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn subtract_range(self, range: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn sum(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn to_str(&self) -> LimitResult<String>`
- `pub fn transitive_closure(self) -> LimitResult<(Self, bool)>`
- `pub fn underlying_set(self) -> Set`
- `pub fn union(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn union_disjoint(self, other: impl Borrow<Self>) -> Self`
- `pub fn universe(space: MapSpace) -> Self`
- `pub fn unshifted_simple_hull(self) -> LimitResult<BasicMap>`
- `pub fn unshifted_simple_hull_from_map_list(self, list: &[Self]) -> LimitResult<BasicMap>`
- `pub fn upper_bound_multi_pw_aff(self, other: impl Borrow<MultiPwAff>) -> LimitResult<Self>`
- `pub fn upper_bound_si(self, dim: MapDim, position: usize, value: i64) -> LimitResult<Self>`
- `pub fn upper_bound_val(self, dim: MapDim, position: usize, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn wrap(self) -> Set`

### `UnionSet` (struct) — `!Send + !Sync`

```rust
pub struct UnionSet { }
```

**Traits:** `Clone`, `Debug`, `Display`, `Extend<Set>`, `From<&UnionSet>`, `impl<'a> IntoIterator for &'a UnionSet`

- `pub fn add_set(self, set: impl Borrow<Set>) -> Self`
- `pub fn affine_hull(self) -> LimitResult<Self>`
- `pub fn align_params(self, model: &Space) -> Self`
- `pub fn apply(self, other: impl Borrow<UnionMap>) -> LimitResult<Self>`
- `pub fn apply_union_pw_qpolynomial_fold(self, fold: impl Borrow<UnionPwQPolynomialFold>) -> LimitResult<(UnionPwQPolynomialFold, bool)>`
- `pub fn as_set(self) -> LimitResult<Set>`
- `pub fn coalesce(self) -> LimitResult<Self>`
- `pub fn coefficients(self) -> LimitResult<UnionSet>`
- `pub fn combined_lineality_space(self) -> LimitResult<Self>`
- `pub fn compute_divs(self) -> LimitResult<Self>`
- `pub fn compute_schedule(self, validity: impl Borrow<UnionMap>, proximity: impl Borrow<UnionMap>) -> ScheduleResult<Schedule>`
- `pub fn contains(&self, space: &Space) -> bool`
- `pub fn count_val(&self) -> Result<Val, ScanError>`
- `pub fn ctx(&self) -> &Context`
- `pub fn detect_equalities(self) -> LimitResult<Self>`
- `pub fn drop_params(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn drop_unused_params(self) -> LimitResult<Self>`
- `pub fn empty(parameter_space: Space) -> Self`
- `pub fn entries(&self) -> impl ExactSizeIterator<Item = Set> + '_`
- `pub fn extract_set(&self, space: SetSpace) -> Set`
- `pub fn from_basic_set(member: BasicSet) -> Self`
- `pub fn from_point(point: Point) -> LimitResult<Self>`
- `pub fn from_set(member: Set) -> Self`
- `pub fn from_union_pw_multi_aff(value: UnionPwMultiAff) -> LimitResult<Self>`
- `pub fn gist(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn gist_params(self, other: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn identity(self) -> LimitResult<UnionMap>`
- `pub fn identity_union_pw_multi_aff(self) -> LimitResult<UnionPwMultiAff>`
- `pub fn intersect(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn intersect_params(self, other: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn is_disjoint(&self, other: impl Borrow<Self>) -> LimitResult<bool>`
- `pub fn is_disjoint_from(&self, other: impl Borrow<Self>) -> LimitResult<bool>`
- `pub fn is_empty(&self) -> LimitResult<bool>`
- `pub fn is_equal(&self, other: impl Borrow<Self>) -> LimitResult<bool>`
- `pub fn is_params(&self) -> bool`
- `pub fn is_strict_subset(&self, other: impl Borrow<Self>) -> LimitResult<bool>`
- `pub fn is_subset(&self, other: impl Borrow<Self>) -> LimitResult<bool>`
- `pub fn isa_set(&self) -> bool`
- `pub fn len(&self) -> usize`
- `pub fn lex_ge_union_set(self, other: impl Borrow<Self>) -> LimitResult<UnionMap>`
- `pub fn lex_gt_union_set(self, other: impl Borrow<Self>) -> LimitResult<UnionMap>`
- `pub fn lex_le_union_set(self, other: impl Borrow<Self>) -> LimitResult<UnionMap>`
- `pub fn lex_lt_union_set(self, other: impl Borrow<Self>) -> LimitResult<UnionMap>`
- `pub fn lexmax(self) -> Result<Self, LexOptError>`
- `pub fn lexmin(self) -> Result<Self, LexOptError>`
- `pub fn lift(self) -> LimitResult<Self>`
- `pub fn max_multi_union_pw_aff(&self, value: &MultiUnionPwAff) -> LimitResult<MultiVal>`
- `pub fn min_multi_union_pw_aff(&self, value: &MultiUnionPwAff) -> LimitResult<MultiVal>`
- `pub fn n_set(&self) -> usize`
- `pub fn parameter_space(&self) -> &Space`
- `pub fn params(self) -> LimitResult<Set>`
- `pub fn plain_gist(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn plain_is_empty(&self) -> bool`
- `pub fn plain_is_equal(&self, other: &Self) -> bool`
- `pub fn plain_unshifted_simple_hull(self) -> LimitResult<Self>`
- `pub fn polyhedral_hull(self) -> LimitResult<Self>`
- `pub fn preimage_multi_aff(self, other: impl Borrow<MultiAff>) -> LimitResult<Self>`
- `pub fn preimage_pw_multi_aff(self, other: impl Borrow<PwMultiAff>) -> LimitResult<Self>`
- `pub fn preimage_union_pw_multi_aff(self, other: impl Borrow<UnionPwMultiAff>) -> LimitResult<Self>`
- `pub fn product(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn project_out_all_params(self) -> LimitResult<Self>`
- `pub fn read_from<R: BufRead>(ctx: &Context, reader: R) -> ParseResult<Self>`
- `pub fn read_from_str(ctx: &Context, input: &str) -> ParseResult<Self>`
- `pub fn remove_divs(self) -> LimitResult<Self>`
- `pub fn remove_redundancies(self) -> LimitResult<Self>`
- `pub fn sample(self) -> LimitResult<BasicSet>`
- `pub fn sample_point(self) -> LimitResult<Option<Point>>`
- `pub fn simple_hull(self) -> LimitResult<Self>`
- `pub fn solutions(self) -> LimitResult<UnionSet>`
- `pub fn subtract(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn to_str(&self) -> LimitResult<String>`
- `pub fn union(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn universe(self) -> LimitResult<Self>`
- `pub fn unwrap(self) -> LimitResult<UnionMap>`

### `UnionMap` (struct) — `!Send + !Sync`

```rust
pub struct UnionMap { }
```

**Traits:** `Clone`, `Debug`, `Display`, `Extend<Map>`, `From<&UnionMap>`, `impl<'a> IntoIterator for &'a UnionMap`

- `pub fn add_map(self, map: impl Borrow<Map>) -> Self`
- `pub fn affine_hull(self) -> LimitResult<Self>`
- `pub fn align_params(self, model: &Space) -> Self`
- `pub fn apply_domain(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn apply_range(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn apply_union_pw_qpolynomial_fold(self, fold: impl Borrow<UnionPwQPolynomialFold>) -> LimitResult<(UnionPwQPolynomialFold, bool)>`
- `pub fn as_map(self) -> LimitResult<Map>`
- `pub fn as_multi_union_pw_aff(self) -> LimitResult<Option<MultiUnionPwAff>>`
- `pub fn as_union_pw_multi_aff(self) -> LimitResult<Option<UnionPwMultiAff>>`
- `pub fn coalesce(self) -> LimitResult<Self>`
- `pub fn compute_divs(self) -> LimitResult<Self>`
- `pub fn compute_flow(self, must_source: Self, may_source: Self, schedule: Self) -> LimitResult<UnionFlow>`
- `pub fn contains(&self, space: &Space) -> bool`
- `pub fn ctx(&self) -> &Context`
- `pub fn curry(self) -> LimitResult<Self>`
- `pub fn deltas(self) -> LimitResult<UnionSet>`
- `pub fn deltas_map(self) -> LimitResult<Self>`
- `pub fn detect_equalities(self) -> LimitResult<Self>`
- `pub fn domain(self) -> LimitResult<UnionSet>`
- `pub fn domain_factor_domain(self) -> LimitResult<Self>`
- `pub fn domain_factor_range(self) -> LimitResult<Self>`
- `pub fn domain_map(self) -> LimitResult<Self>`
- `pub fn domain_product(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn domain_reverse(self) -> LimitResult<Self>`
- `pub fn drop_params(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn drop_unused_params(self) -> LimitResult<Self>`
- `pub fn empty(parameter_space: Space) -> Self`
- `pub fn entries(&self) -> impl ExactSizeIterator<Item = Map> + '_`
- `pub fn eq_at_multi_union_pw_aff(self, other: impl Borrow<MultiUnionPwAff>) -> LimitResult<Self>`
- `pub fn extract_map(&self, space: MapSpace) -> Map`
- `pub fn factor_domain(self) -> LimitResult<Self>`
- `pub fn factor_range(self) -> LimitResult<Self>`
- `pub fn fixed_power(self, exp: impl IntoVal) -> LimitResult<Self>`
- `pub fn flat_domain_product(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn flat_range_product(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn from_basic_map(member: BasicMap) -> Self`
- `pub fn from_domain(set: impl Borrow<UnionSet>) -> LimitResult<Self>`
- `pub fn from_domain_and_range(domain: impl Borrow<UnionSet>, range: impl Borrow<UnionSet>) -> LimitResult<Self>`
- `pub fn from_map(member: Map) -> Self`
- `pub fn from_multi_union_pw_aff(value: MultiUnionPwAff) -> LimitResult<Self>`
- `pub fn from_range(set: UnionSet) -> LimitResult<Self>`
- `pub fn from_union_pw_aff(value: UnionPwAff) -> LimitResult<Self>`
- `pub fn from_union_pw_multi_aff(value: UnionPwMultiAff) -> LimitResult<Self>`
- `pub fn gist(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn gist_domain(self, other: impl Borrow<UnionSet>) -> LimitResult<Self>`
- `pub fn gist_params(self, other: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn gist_range(self, other: impl Borrow<UnionSet>) -> LimitResult<Self>`
- `pub fn intersect(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn intersect_domain(self, other: impl Borrow<UnionSet>) -> LimitResult<Self>`
- `pub fn intersect_domain_space(self, other: impl Borrow<Space>) -> LimitResult<Self>`
- `pub fn intersect_params(self, other: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn intersect_range(self, other: impl Borrow<UnionSet>) -> LimitResult<Self>`
- `pub fn intersect_range_space(self, other: impl Borrow<Space>) -> LimitResult<Self>`
- `pub fn is_bijective(&self) -> LimitResult<bool>`
- `pub fn is_disjoint(&self, other: impl Borrow<Self>) -> LimitResult<bool>`
- `pub fn is_disjoint_from(&self, other: impl Borrow<Self>) -> LimitResult<bool>`
- `pub fn is_empty(&self) -> LimitResult<bool>`
- `pub fn is_equal(&self, other: impl Borrow<Self>) -> LimitResult<bool>`
- `pub fn is_identity(&self) -> LimitResult<bool>`
- `pub fn is_injective(&self) -> LimitResult<bool>`
- `pub fn is_single_valued(&self) -> LimitResult<bool>`
- `pub fn is_strict_subset(&self, other: impl Borrow<Self>) -> LimitResult<bool>`
- `pub fn is_subset(&self, other: impl Borrow<Self>) -> LimitResult<bool>`
- `pub fn is_transitively_closed(&self) -> LimitResult<bool>`
- `pub fn isa_map(&self) -> bool`
- `pub fn len(&self) -> usize`
- `pub fn lex_ge_at_multi_union_pw_aff(self, other: impl Borrow<MultiUnionPwAff>) -> LimitResult<Self>`
- `pub fn lex_ge_union_map(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn lex_gt_at_multi_union_pw_aff(self, other: impl Borrow<MultiUnionPwAff>) -> LimitResult<Self>`
- `pub fn lex_gt_union_map(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn lex_le_at_multi_union_pw_aff(self, other: impl Borrow<MultiUnionPwAff>) -> LimitResult<Self>`
- `pub fn lex_le_union_map(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn lex_lt_at_multi_union_pw_aff(self, other: impl Borrow<MultiUnionPwAff>) -> LimitResult<Self>`
- `pub fn lex_lt_union_map(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn lexmax(self) -> Result<Self, LexOptError>`
- `pub fn lexmin(self) -> Result<Self, LexOptError>`
- `pub fn n_map(&self) -> usize`
- `pub fn parameter_space(&self) -> &Space`
- `pub fn params(self) -> LimitResult<Set>`
- `pub fn plain_gist(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn plain_is_empty(&self) -> bool`
- `pub fn plain_is_equal(&self, other: &Self) -> bool`
- `pub fn plain_is_injective(&self) -> bool`
- `pub fn plain_unshifted_simple_hull(self) -> LimitResult<Self>`
- `pub fn polyhedral_hull(self) -> LimitResult<Self>`
- `pub fn power(self) -> LimitResult<(Self, bool)>`
- `pub fn preimage_domain_multi_aff(self, other: impl Borrow<MultiAff>) -> LimitResult<Self>`
- `pub fn preimage_domain_multi_pw_aff(self, other: impl Borrow<MultiPwAff>) -> LimitResult<Self>`
- `pub fn preimage_domain_pw_multi_aff(self, other: impl Borrow<PwMultiAff>) -> LimitResult<Self>`
- `pub fn preimage_domain_union_pw_multi_aff(self, other: impl Borrow<UnionPwMultiAff>) -> LimitResult<Self>`
- `pub fn preimage_range_multi_aff(self, other: impl Borrow<MultiAff>) -> LimitResult<Self>`
- `pub fn preimage_range_pw_multi_aff(self, other: impl Borrow<PwMultiAff>) -> LimitResult<Self>`
- `pub fn preimage_range_union_pw_multi_aff(self, other: impl Borrow<UnionPwMultiAff>) -> LimitResult<Self>`
- `pub fn product(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn project_out_all_params(self) -> LimitResult<Self>`
- `pub fn range(self) -> LimitResult<UnionSet>`
- `pub fn range_curry(self) -> LimitResult<Self>`
- `pub fn range_factor_domain(self) -> LimitResult<Self>`
- `pub fn range_factor_range(self) -> LimitResult<Self>`
- `pub fn range_map(self) -> LimitResult<Self>`
- `pub fn range_product(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn range_reverse(self) -> LimitResult<Self>`
- `pub fn read_from<R: BufRead>(ctx: &Context, reader: R) -> ParseResult<Self>`
- `pub fn read_from_str(ctx: &Context, input: &str) -> ParseResult<Self>`
- `pub fn remove_divs(self) -> LimitResult<Self>`
- `pub fn remove_redundancies(self) -> LimitResult<Self>`
- `pub fn reverse(self) -> LimitResult<Self>`
- `pub fn sample(self) -> LimitResult<BasicMap>`
- `pub fn simple_hull(self) -> LimitResult<Self>`
- `pub fn subtract(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn subtract_domain(self, other: impl Borrow<UnionSet>) -> LimitResult<Self>`
- `pub fn subtract_range(self, other: impl Borrow<UnionSet>) -> LimitResult<Self>`
- `pub fn to_str(&self) -> LimitResult<String>`
- `pub fn transitive_closure(self) -> LimitResult<(Self, bool)>`
- `pub fn uncurry(self) -> LimitResult<Self>`
- `pub fn union(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn universe(self) -> LimitResult<Self>`
- `pub fn wrap(self) -> LimitResult<UnionSet>`
- `pub fn zip(self) -> LimitResult<Self>`

### `Point` (struct) — `!Send + !Sync`

```rust
pub struct Point { }
```

**Traits:** `Clone`, `Display`, `From<&Point>`

- `pub fn align_params(self, model: &Space) -> Self`
- `pub fn coordinate(&self, dimension: SetDim, position: usize) -> Val`
- `pub fn coordinates(&self) -> MultiVal`
- `pub fn ctx(&self) -> &Context`
- `pub fn denominator(&self) -> Option<Val>`
- `pub fn drop_params(self, position: usize, count: usize) -> Self`
- `pub fn drop_set_dims(self, position: usize, count: usize) -> Self`
- `pub fn insert_params(self, position: usize, count: usize) -> Self`
- `pub fn insert_set_dims(self, position: usize, count: usize) -> Self`
- `pub fn is_void(&self) -> bool`
- `pub fn new(space: SetSpace, denominator: impl IntoVal, numerators: IntVec) -> Self`
- `pub fn plain_is_equal(&self, other: impl Borrow<Self>) -> bool`
- `pub fn read_from<R: BufRead>(ctx: &Context, reader: R) -> ParseResult<Self>`
- `pub fn read_from_str(ctx: &Context, input: &str) -> ParseResult<Self>`
- `pub fn set_coordinate(self, dimension: SetDim, position: usize, value: impl IntoVal) -> Self`
- `pub fn set_space(&self) -> SetSpace`
- `pub fn space(&self) -> &Space`
- `pub fn to_str(&self) -> LimitResult<String>`
- `pub fn void(space: SetSpace) -> Self`

### `Points` (struct) — `!Send + !Sync`

```rust
pub struct Points { }
```

**Traits:** `Iterator`

### `LpResult` (enum)

```rust
pub enum LpResult { Empty, Unbounded, Optimal { value: Val, witness: IntVec, }, }
```

**Traits:** `Clone`, `Debug`

### `StrideInfo` (struct) — `!Send + !Sync`

```rust
pub struct StrideInfo();
```

**Traits:** `Clone`, `Debug`

- `pub fn ctx(&self) -> &Context`
- `pub fn offset(&self) -> &Aff`
- `pub fn stride(&self) -> Val`

### `FixedBox` (struct) — `!Send + !Sync`

```rust
pub struct FixedBox();
```

**Traits:** `Clone`, `Debug`, `Display`

- `pub fn ctx(&self) -> &Context`
- `pub fn is_valid(&self) -> bool`
- `pub fn offset(&self) -> &MultiAff`
- `pub fn plain_is_equal(&self, other: &Self) -> bool`
- `pub fn read_from<R: BufRead>(ctx: &Context, reader: R) -> ParseResult<Self>`
- `pub fn read_from_str(ctx: &Context, input: &str) -> ParseResult<Self>`
- `pub fn size(&self) -> &MultiVal`
- `pub fn space(&self) -> &Space`
- `pub fn to_str(&self) -> LimitResult<String>`

### `Vertices` (struct) — `!Send + !Sync`

```rust
pub struct Vertices();
```

**Traits:** `Clone`, `Debug`

- `pub fn cell(&self, position: usize) -> Cell`
- `pub fn cells(&self) -> impl ExactSizeIterator<Item = Cell> + '_`
- `pub fn ctx(&self) -> &Context`
- `pub fn foreach_cell(&self, f: impl FnMut(Cell) -> LimitResult<()>) -> LimitResult<()>`
- `pub fn foreach_disjoint_cell(&self, f: impl FnMut(Cell) -> LimitResult<()>) -> LimitResult<()>`
- `pub fn foreach_vertex(&self, f: impl FnMut(Vertex) -> LimitResult<()>) -> LimitResult<()>`
- `pub fn n_cell(&self) -> usize`
- `pub fn n_vertex(&self) -> usize`
- `pub fn source(&self) -> &BasicSet`
- `pub fn vertex(&self, id: usize) -> Vertex`
- `pub fn vertices(&self) -> impl ExactSizeIterator<Item = Vertex> + '_`

### `Vertex` (struct) — `!Send + !Sync`

```rust
pub struct Vertex { }
```

**Traits:** `Clone`, `Debug`

- `pub fn activity_domain(&self) -> Option<&BasicSet>`
- `pub fn ctx(&self) -> &Context`
- `pub fn domain(&self) -> LimitResult<BasicSet>`
- `pub fn expr(&self) -> LimitResult<MultiAff>`
- `pub fn id(&self) -> usize`
- `pub fn set(&self) -> &BasicSet`

### `Cell` (struct) — `!Send + !Sync`

```rust
pub struct Cell { }
```

**Traits:** `Clone`, `Debug`

- `pub fn ctx(&self) -> &Context`
- `pub fn domain(&self) -> &BasicSet`
- `pub fn foreach_simplex(&self, f: impl FnMut(Cell) -> LimitResult<()>) -> LimitResult<()>`
- `pub fn foreach_vertex(&self, f: impl FnMut(Vertex) -> LimitResult<()>) -> LimitResult<()>`
- `pub fn vertex(&self, position: usize) -> Vertex`
- `pub fn vertex_ids(&self) -> &[usize]`

## 5. Affine, Piecewise & Multi-Valued Expressions

### `Aff` (struct) — `!Send + !Sync`

```rust
pub struct Aff { }
```

**Traits:** `Add`, `Add<&Aff>`, `Add<&Aff> for &Aff`, `Add<&Aff> for i8`, `Add<&Aff> for i16`, `Add<&Aff> for i32`, `Add<&Aff> for i64`, `Add<&Aff> for i128`, `Add<&Aff> for isize`, `Add<&Aff> for u8`, `Add<&Aff> for u16`, `Add<&Aff> for u32`, `Add<&Aff> for u64`, `Add<&Aff> for u128`, `Add<&Aff> for usize`, `Add<Aff> for &Aff`, `Add<Aff> for i8`, `Add<Aff> for i16`, `Add<Aff> for i32`, `Add<Aff> for i64`, `Add<Aff> for i128`, `Add<Aff> for isize`, `Add<Aff> for u8`, `Add<Aff> for u16`, `Add<Aff> for u32`, `Add<Aff> for u64`, `Add<Aff> for u128`, `Add<Aff> for usize`, `impl<T: IntoVal> Add<T>`, `impl<T: IntoVal> Add<T> for &Aff`, `Clone`, `Debug`, `Display`, `impl<T: IntoVal> Div<T>`, `impl<T: IntoVal> Div<T> for &Aff`, `From<&Aff>`, `Mul<&Aff> for i8`, `Mul<&Aff> for i16`, `Mul<&Aff> for i32`, `Mul<&Aff> for i64`, `Mul<&Aff> for i128`, `Mul<&Aff> for isize`, `Mul<&Aff> for u8`, `Mul<&Aff> for u16`, `Mul<&Aff> for u32`, `Mul<&Aff> for u64`, `Mul<&Aff> for u128`, `Mul<&Aff> for usize`, `Mul<Aff> for i8`, `Mul<Aff> for i16`, `Mul<Aff> for i32`, `Mul<Aff> for i64`, `Mul<Aff> for i128`, `Mul<Aff> for isize`, `Mul<Aff> for u8`, `Mul<Aff> for u16`, `Mul<Aff> for u32`, `Mul<Aff> for u64`, `Mul<Aff> for u128`, `Mul<Aff> for usize`, `impl<T: IntoVal> Mul<T>`, `impl<T: IntoVal> Mul<T> for &Aff`, `Neg`, `Neg for &Aff`, `impl<T: IntoVal> Rem<T>`, `impl<T: IntoVal> Rem<T> for &Aff`, `Sub`, `Sub<&Aff>`, `Sub<&Aff> for &Aff`, `Sub<&Aff> for i8`, `Sub<&Aff> for i16`, `Sub<&Aff> for i32`, `Sub<&Aff> for i64`, `Sub<&Aff> for i128`, `Sub<&Aff> for isize`, `Sub<&Aff> for u8`, `Sub<&Aff> for u16`, `Sub<&Aff> for u32`, `Sub<&Aff> for u64`, `Sub<&Aff> for u128`, `Sub<&Aff> for usize`, `Sub<Aff> for &Aff`, `Sub<Aff> for i8`, `Sub<Aff> for i16`, `Sub<Aff> for i32`, `Sub<Aff> for i64`, `Sub<Aff> for i128`, `Sub<Aff> for isize`, `Sub<Aff> for u8`, `Sub<Aff> for u16`, `Sub<Aff> for u32`, `Sub<Aff> for u64`, `Sub<Aff> for u128`, `Sub<Aff> for usize`, `impl<T: IntoVal> Sub<T>`, `impl<T: IntoVal> Sub<T> for &Aff`

- `pub fn add(self, other: impl Borrow<Self>) -> Self`
- `pub fn add_constant(self, value: impl IntoVal) -> Self`
- `pub fn add_constant_val(self, value: impl IntoVal) -> Self`
- `pub fn add_domain_dims(self, count: usize) -> Self`
- `pub fn add_local_divs(self, count: usize) -> Self`
- `pub fn add_params(self, count: usize) -> Self`
- `pub fn align_params(self, model: &Space) -> Self`
- `pub fn ceil(self) -> Self`
- `pub fn coefficients(&self) -> Option<IntVec>`
- `pub fn ctx(&self) -> &Context`
- `pub fn denominator(&self) -> Option<Val>`
- `pub fn div(&self, position: usize) -> Self`
- `pub fn drop_domain_dims(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn drop_local_divs(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn drop_params(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn eq_basic_set(self, other: impl Borrow<Self>) -> LimitResult<BasicSet>`
- `pub fn eq_set(self, other: impl Borrow<Self>) -> LimitResult<Set>`
- `pub fn eval(&self, point: &Point) -> Val`
- `pub fn floor(self) -> Self`
- `pub fn from_coefficients(local_space: LocalSpace, denominator: impl IntoVal, coefficients: IntVec) -> Self`
- `pub fn ge_basic_set(self, other: impl Borrow<Self>) -> LimitResult<BasicSet>`
- `pub fn ge_set(self, other: impl Borrow<Self>) -> LimitResult<Set>`
- `pub fn gist(self, context: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn gist_params(self, context: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn gt_basic_set(self, other: impl Borrow<Self>) -> LimitResult<BasicSet>`
- `pub fn gt_set(self, other: impl Borrow<Self>) -> LimitResult<Set>`
- `pub fn insert_domain_dims(self, at: usize, count: usize) -> Self`
- `pub fn insert_local_divs(self, at: usize, count: usize) -> Self`
- `pub fn insert_params(self, at: usize, count: usize) -> Self`
- `pub fn involves_dims(&self, dim: SetDim, first: usize, count: usize) -> bool`
- `pub fn involves_locals(&self) -> bool`
- `pub fn is_cst(&self) -> bool`
- `pub fn is_nan(&self) -> bool`
- `pub fn le_basic_set(self, other: impl Borrow<Self>) -> LimitResult<BasicSet>`
- `pub fn le_set(self, other: impl Borrow<Self>) -> LimitResult<Set>`
- `pub fn local_space(&self) -> &LocalSpace`
- `pub fn lt_basic_set(self, other: impl Borrow<Self>) -> LimitResult<BasicSet>`
- `pub fn lt_set(self, other: impl Borrow<Self>) -> LimitResult<Set>`
- `pub fn mod_val(self, value: impl IntoVal) -> Self`
- `pub fn move_domain_to_params(self, destination: usize, source: impl RangeBounds<usize>) -> Self`
- `pub fn move_params_to_domain(self, destination: usize, source: impl RangeBounds<usize>) -> Self`
- `pub fn nan_on_domain(local_space: LocalSpace) -> Self`
- `pub fn ne_set(self, other: impl Borrow<Self>) -> LimitResult<Set>`
- `pub fn neg(self) -> Self`
- `pub fn neg_basic_set(self) -> LimitResult<BasicSet>`
- `pub fn nonneg_basic_set(self) -> LimitResult<BasicSet>`
- `pub fn plain_is_equal(&self, other: impl Borrow<Self>) -> bool`
- `pub fn plain_is_zero(&self) -> bool`
- `pub fn pos_basic_set(self) -> LimitResult<BasicSet>`
- `pub fn pullback_aff(self, other: impl Borrow<Self>) -> Self`
- `pub fn pullback_multi_aff(self, other: impl Borrow<MultiAff>) -> Self`
- `pub fn read_from<R: BufRead>(ctx: &Context, reader: R) -> ParseResult<Self>`
- `pub fn read_from_str(ctx: &Context, input: &str) -> ParseResult<Self>`
- `pub fn scale(self, factor: impl IntoVal) -> Self`
- `pub fn scale_down(self, divisor: impl IntoVal) -> Self`
- `pub fn scale_down_val(self, value: impl IntoVal) -> Self`
- `pub fn scale_val(self, value: impl IntoVal) -> Self`
- `pub fn sub(self, other: impl Borrow<Self>) -> Self`
- `pub fn to_str(&self) -> LimitResult<String>`
- `pub fn val_on_domain(local: LocalSpace, value: impl IntoVal) -> Self`
- `pub fn var_on_domain(local: LocalSpace, dim: SetDim, position: usize) -> Self`
- `pub fn zero_basic_set(self) -> LimitResult<BasicSet>`
- `pub fn zero_on_domain(local_space: LocalSpace) -> Self`

### `MultiAff` (struct) — `!Send + !Sync`

```rust
pub struct MultiAff { }
```

**Traits:** `Add`, `Add<&MultiAff>`, `Add<&MultiAff> for &MultiAff`, `Add<MultiAff> for &MultiAff`, `Clone`, `Debug`, `Display`, `impl<T: IntoVal> Div<T>`, `impl<T: IntoVal> Div<T> for &MultiAff`, `From<&MultiAff>`, `impl<'a> IntoIterator for &'a MultiAff`, `impl<T: IntoVal> Mul<T>`, `impl<T: IntoVal> Mul<T> for &MultiAff`, `Neg`, `Neg for &MultiAff`, `Sub`, `Sub<&MultiAff>`, `Sub<&MultiAff> for &MultiAff`, `Sub<MultiAff> for &MultiAff`

- `pub fn add(self, other: impl Borrow<Self>) -> Self`
- `pub fn add_domain_dims(self, count: usize) -> Self`
- `pub fn add_params(self, count: usize) -> Self`
- `pub fn align_divs(self) -> Self`
- `pub fn align_params(self, model: &Space) -> Self`
- `pub fn at(&self, position: usize) -> &Aff`
- `pub fn ctx(&self) -> &Context`
- `pub fn dim(&self, dim: SpaceDim) -> usize`
- `pub fn dim_id(&self, dim: SpaceDim, position: usize) -> Option<&Id>`
- `pub fn drop_domain_dims(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn drop_params(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn drop_range_dims(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn factor_range(self) -> Self`
- `pub fn find_dim_by_id(&self, dim: SpaceDim, id: &Id) -> Option<usize>`
- `pub fn find_dim_by_name(&self, dim: SpaceDim, name: &str) -> Option<usize>`
- `pub fn flat_range_product(self, other: Self) -> Self`
- `pub fn flatten_range(self) -> Self`
- `pub fn floor(self) -> Self`
- `pub fn from_aff(affine: Aff) -> Self`
- `pub fn from_basic_map(map: impl Borrow<BasicMap>) -> LimitResult<Option<Self>>`
- `pub fn from_basic_set_equalities(set: BasicSet) -> LimitResult<Self>`
- `pub fn gist(self, context: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn gist_params(self, context: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn has_range_tuple_id(&self) -> bool`
- `pub fn has_tuple_id(&self, tuple: SpaceTuple) -> bool`
- `pub fn identity(space: MapSpace) -> Self`
- `pub fn identity_on_domain(space: SetSpace) -> Self`
- `pub fn insert_domain_dims(self, position: usize, count: usize) -> Self`
- `pub fn insert_params(self, position: usize, count: usize) -> Self`
- `pub fn involves_nan(&self) -> bool`
- `pub fn is_empty(&self) -> bool`
- `pub fn iter(&self) -> impl ExactSizeIterator<Item = &Aff>`
- `pub fn len(&self) -> usize`
- `pub fn lex_ge_set(self, other: impl Borrow<Self>) -> LimitResult<Set>`
- `pub fn lex_gt_set(self, other: impl Borrow<Self>) -> LimitResult<Set>`
- `pub fn lex_le_set(self, other: impl Borrow<Self>) -> LimitResult<Set>`
- `pub fn lex_lt_set(self, other: impl Borrow<Self>) -> LimitResult<Set>`
- `pub fn move_domain_to_params(self, destination: usize, source: impl RangeBounds<usize>) -> Self`
- `pub fn move_params_to_domain(self, destination: usize, source: impl RangeBounds<usize>) -> Self`
- `pub fn neg(self) -> Self`
- `pub fn new(space: MapSpace, elements: Vec<Aff>) -> Self`
- `pub fn new_in_space(runtime: Space, elements: Vec<Aff>) -> Self`
- `pub fn plain_is_equal(&self, other: &Self) -> bool`
- `pub fn pullback_multi_aff(self, other: impl Borrow<Self>) -> Self`
- `pub fn range_factor_domain(self) -> Self`
- `pub fn range_factor_range(self) -> Self`
- `pub fn range_is_wrapping(&self) -> bool`
- `pub fn range_product(self, other: Self) -> Self`
- `pub fn range_splice(self, position: usize, other: Self) -> Self`
- `pub fn range_tuple_id(&self) -> Option<&Id>`
- `pub fn read_from<R: BufRead>(ctx: &Context, reader: R) -> ParseResult<Self>`
- `pub fn read_from_str(ctx: &Context, input: &str) -> ParseResult<Self>`
- `pub fn reset_range_tuple_id(self) -> Self`
- `pub fn reset_tuple_id(self, tuple: SpaceTuple) -> Self`
- `pub fn scale(self, factor: impl IntoVal) -> Self`
- `pub fn scale_down(self, divisor: impl IntoVal) -> Self`
- `pub fn scale_down_val(self, value: impl IntoVal) -> Self`
- `pub fn scale_val(self, value: impl IntoVal) -> Self`
- `pub fn set_dim_id<'n>(self, dim: SpaceDim, position: usize, id: impl IntoIdArg<'n>) -> Self`
- `pub fn set_dim_name<'a>(self, dim: SpaceDim, position: usize, name: impl IntoName<'a>) -> Self`
- `pub fn set_range_tuple_id<'n>(self, id: impl IntoIdArg<'n>) -> Self`
- `pub fn set_tuple_id<'n>(self, tuple: SpaceTuple, id: impl IntoIdArg<'n>) -> Self`
- `pub fn set_tuple_name<'a>(self, tuple: SpaceTuple, name: impl IntoName<'a>) -> Self`
- `pub fn space(&self) -> &Space`
- `pub fn sub(self, other: impl Borrow<Self>) -> Self`
- `pub fn to_str(&self) -> LimitResult<String>`
- `pub fn total_dim(&self) -> usize`
- `pub fn tuple_id(&self, tuple: SpaceTuple) -> Option<&Id>`
- `pub fn tuple_name(&self, tuple: SpaceTuple) -> Option<&str>`
- `pub fn zero(space: Space) -> Self`

### `MultiVal` (struct) — `!Send + !Sync`

```rust
pub struct MultiVal { }
```

**Traits:** `Add`, `Add for &MultiVal`, `Clone`, `Debug`, `Display`, `From<&MultiVal>`, `impl<'a> IntoIterator for &'a MultiVal`, `Neg`, `Neg for &MultiVal`, `Sub`, `Sub for &MultiVal`

- `pub fn add(self, other: impl Borrow<Self>) -> Self`
- `pub fn add_constant(self, value: impl IntoVal) -> Self`
- `pub fn add_domain_dims(self, count: usize) -> Self`
- `pub fn add_params(self, count: usize) -> Self`
- `pub fn align_params(self, model: &Space) -> Self`
- `pub fn at(&self, position: usize) -> Val`
- `pub fn ctx(&self) -> &Context`
- `pub fn dim(&self, dim: SpaceDim) -> usize`
- `pub fn dim_id(&self, dim: SpaceDim, position: usize) -> Option<&Id>`
- `pub fn domain_space(&self) -> Space`
- `pub fn drop_params(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn drop_range_dims(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn factor_range(self) -> Self`
- `pub fn find_dim_by_id(&self, dim: SpaceDim, id: &Id) -> Option<usize>`
- `pub fn find_dim_by_name(&self, dim: SpaceDim, name: &str) -> Option<usize>`
- `pub fn flat_range_product(self, other: Self) -> Self`
- `pub fn flatten_range(self) -> Self`
- `pub fn from_iter(space: SetSpace, elements: impl IntoIterator<Item = Val>) -> Self`
- `pub fn from_range(self) -> Self`
- `pub fn has_range_tuple_id(&self) -> bool`
- `pub fn has_tuple_id(&self, tuple: SpaceTuple) -> bool`
- `pub fn insert_domain_dims(self, position: usize, count: usize) -> Self`
- `pub fn insert_params(self, position: usize, count: usize) -> Self`
- `pub fn involves_dims(&self, dim: SpaceDim, range: impl RangeBounds<usize>) -> bool`
- `pub fn involves_nan(&self) -> bool`
- `pub fn is_empty(&self) -> bool`
- `pub fn is_equal(&self, other: impl Borrow<Self>) -> bool`
- `pub fn is_zero(&self) -> bool`
- `pub fn iter(&self) -> impl ExactSizeIterator<Item = Val> + '_`
- `pub fn len(&self) -> usize`
- `pub fn max(self, other: impl Borrow<Self>) -> Self`
- `pub fn min(self, other: impl Borrow<Self>) -> Self`
- `pub fn mod_floor(self, value: impl IntoVal) -> Self`
- `pub fn mod_floor_multi(self, other: impl Borrow<Self>) -> Self`
- `pub fn neg(self) -> Self`
- `pub fn new(space: SetSpace, elements: Vec<Val>) -> Self`
- `pub fn plain_is_equal(&self, other: &Self) -> bool`
- `pub fn product(self, other: Self) -> Self`
- `pub fn project_domain_on_params(self) -> Self`
- `pub fn project_out_domain(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn project_out_params(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn project_out_range(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn range_factor_domain(self) -> Self`
- `pub fn range_factor_range(self) -> Self`
- `pub fn range_is_wrapping(&self) -> bool`
- `pub fn range_product(self, other: Self) -> Self`
- `pub fn range_splice(self, position: usize, other: Self) -> Self`
- `pub fn range_tuple_id(&self) -> Option<&Id>`
- `pub fn read_from<R: BufRead>(ctx: &Context, reader: R) -> ParseResult<Self>`
- `pub fn read_from_str(ctx: &Context, input: &str) -> ParseResult<Self>`
- `pub fn reset_range_tuple_id(self) -> Self`
- `pub fn reset_tuple_id(self, tuple: SpaceTuple) -> Self`
- `pub fn scale(self, value: impl IntoVal) -> Self`
- `pub fn scale_down(self, value: impl IntoVal) -> Self`
- `pub fn scale_down_multi(self, other: impl Borrow<Self>) -> Self`
- `pub fn scale_multi(self, other: impl Borrow<Self>) -> Self`
- `pub fn set_at(self, position: usize, value: impl IntoVal) -> Self`
- `pub fn set_dim_id<'n>(self, dim: SpaceDim, position: usize, id: impl IntoIdArg<'n>) -> Self`
- `pub fn set_dim_name<'a>(self, dim: SpaceDim, position: usize, name: impl IntoName<'a>) -> Self`
- `pub fn set_range_tuple_id<'n>(self, id: impl IntoIdArg<'n>) -> Self`
- `pub fn set_space(&self) -> SetSpace`
- `pub fn set_tuple_id<'n>(self, tuple: SpaceTuple, id: impl IntoIdArg<'n>) -> Self`
- `pub fn set_tuple_name<'a>(self, tuple: SpaceTuple, name: impl IntoName<'a>) -> Self`
- `pub fn space(&self) -> &Space`
- `pub fn splice(self, domain_position: usize, range_position: usize, other: Self) -> Self`
- `pub fn sub(self, other: impl Borrow<Self>) -> Self`
- `pub fn to_str(&self) -> LimitResult<String>`
- `pub fn total_dim(&self) -> usize`
- `pub fn tuple_id(&self, tuple: SpaceTuple) -> Option<&Id>`
- `pub fn tuple_name(&self, tuple: SpaceTuple) -> Option<&str>`
- `pub fn zero(space: SetSpace) -> Self`

### `MultiId` (struct) — `!Send + !Sync`

```rust
pub struct MultiId { }
```

**Traits:** `Clone`, `Debug`, `Display`, `From<&MultiId>`, `impl<'a> IntoIterator for &'a MultiId`

- `pub fn add_domain_dims(self, count: usize) -> Self`
- `pub fn add_params(self, count: usize) -> Self`
- `pub fn align_params(self, model: &Space) -> Self`
- `pub fn at(&self, position: usize) -> Id`
- `pub fn ctx(&self) -> &Context`
- `pub fn dim(&self, dim: SpaceDim) -> usize`
- `pub fn dim_id(&self, dim: SpaceDim, position: usize) -> Option<&Id>`
- `pub fn domain_space(&self) -> Space`
- `pub fn drop_params(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn drop_range_dims(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn factor_range(self) -> Self`
- `pub fn find_dim_by_id(&self, dim: SpaceDim, id: &Id) -> Option<usize>`
- `pub fn find_dim_by_name(&self, dim: SpaceDim, name: &str) -> Option<usize>`
- `pub fn flat_range_product(self, other: Self) -> Self`
- `pub fn flatten_range(self) -> Self`
- `pub fn from_iter(space: SetSpace, elements: impl IntoIterator<Item = Id>) -> Self`
- `pub fn from_range(self) -> Self`
- `pub fn has_range_tuple_id(&self) -> bool`
- `pub fn has_tuple_id(&self, tuple: SpaceTuple) -> bool`
- `pub fn insert_domain_dims(self, position: usize, count: usize) -> Self`
- `pub fn insert_params(self, position: usize, count: usize) -> Self`
- `pub fn involves_dims(&self, dim: SpaceDim, range: impl RangeBounds<usize>) -> bool`
- `pub fn involves_nan(&self) -> bool`
- `pub fn is_empty(&self) -> bool`
- `pub fn iter(&self) -> impl ExactSizeIterator<Item = Id> + '_`
- `pub fn len(&self) -> usize`
- `pub fn new(space: SetSpace, elements: Vec<Id>) -> Self`
- `pub fn plain_is_equal(&self, other: &Self) -> bool`
- `pub fn product(self, other: Self) -> Self`
- `pub fn project_domain_on_params(self) -> Self`
- `pub fn project_out_domain(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn project_out_params(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn project_out_range(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn range_factor_domain(self) -> Self`
- `pub fn range_factor_range(self) -> Self`
- `pub fn range_is_wrapping(&self) -> bool`
- `pub fn range_product(self, other: Self) -> Self`
- `pub fn range_splice(self, position: usize, other: Self) -> Self`
- `pub fn range_tuple_id(&self) -> Option<&Id>`
- `pub fn read_from<R: BufRead>(ctx: &Context, reader: R) -> ParseResult<Self>`
- `pub fn read_from_str(ctx: &Context, input: &str) -> ParseResult<Self>`
- `pub fn reset_range_tuple_id(self) -> Self`
- `pub fn reset_tuple_id(self, tuple: SpaceTuple) -> Self`
- `pub fn set_at(self, position: usize, value: impl Borrow<Id>) -> Self`
- `pub fn set_dim_id<'n>(self, dim: SpaceDim, position: usize, id: impl IntoIdArg<'n>) -> Self`
- `pub fn set_dim_name<'a>(self, dim: SpaceDim, position: usize, name: impl IntoName<'a>) -> Self`
- `pub fn set_range_tuple_id<'n>(self, id: impl IntoIdArg<'n>) -> Self`
- `pub fn set_space(&self) -> SetSpace`
- `pub fn set_tuple_id<'n>(self, tuple: SpaceTuple, id: impl IntoIdArg<'n>) -> Self`
- `pub fn set_tuple_name<'a>(self, tuple: SpaceTuple, name: impl IntoName<'a>) -> Self`
- `pub fn space(&self) -> &Space`
- `pub fn splice(self, domain_position: usize, range_position: usize, other: Self) -> Self`
- `pub fn to_str(&self) -> LimitResult<String>`
- `pub fn total_dim(&self) -> usize`
- `pub fn tuple_id(&self, tuple: SpaceTuple) -> Option<&Id>`
- `pub fn tuple_name(&self, tuple: SpaceTuple) -> Option<&str>`

### `PwAff` (struct) — `!Send + !Sync`

```rust
pub struct PwAff { }
```

**Traits:** `Clone`, `Debug`, `Display`, `From<&PwAff>`, `impl<'a> IntoIterator for &'a PwAff`

- `pub fn add(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn add_constant_val(self, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn add_disjoint(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn add_domain_dims(self, count: usize) -> Self`
- `pub fn add_params(self, count: usize) -> Self`
- `pub fn align_params(self, model: &Space) -> Self`
- `pub fn ceil(self) -> LimitResult<Self>`
- `pub fn coalesce(self) -> LimitResult<Self>`
- `pub fn cond(self, on_true: Self, on_false: Self) -> LimitResult<Self>`
- `pub fn ctx(&self) -> &Context`
- `pub fn domain(&self) -> LimitResult<Set>`
- `pub fn domain_space(&self) -> &Space`
- `pub fn drop_domain_dims(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn drop_params(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn empty(space: SetSpace) -> Self`
- `pub fn empty_in_space(space: Space) -> Self`
- `pub fn eq_map(self, other: impl Borrow<Self>) -> LimitResult<Map>`
- `pub fn eq_set(self, other: impl Borrow<Self>) -> LimitResult<Set>`
- `pub fn eval(&self, point: &Point) -> LimitResult<Val>`
- `pub fn floor(self) -> LimitResult<Self>`
- `pub fn from_aff(value: Aff) -> Self`
- `pub fn from_piece(domain: Set, value: Aff) -> LimitResult<Self>`
- `pub fn ge_map(self, other: impl Borrow<Self>) -> LimitResult<Map>`
- `pub fn ge_set(self, other: impl Borrow<Self>) -> LimitResult<Set>`
- `pub fn gist(self, other: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn gist_params(self, other: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn gt_map(self, other: impl Borrow<Self>) -> LimitResult<Map>`
- `pub fn gt_set(self, other: impl Borrow<Self>) -> LimitResult<Set>`
- `pub fn insert_domain_dims(self, position: usize, count: usize) -> Self`
- `pub fn insert_params(self, position: usize, count: usize) -> Self`
- `pub fn intersect_domain(self, other: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn intersect_params(self, other: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn is_cst(&self) -> bool`
- `pub fn is_disjoint(&self) -> LimitResult<bool>`
- `pub fn is_empty(&self) -> LimitResult<bool>`
- `pub fn is_equal(&self, other: impl Borrow<Self>) -> LimitResult<bool>`
- `pub fn le_map(self, other: impl Borrow<Self>) -> LimitResult<Map>`
- `pub fn le_set(self, other: impl Borrow<Self>) -> LimitResult<Set>`
- `pub fn len(&self) -> usize`
- `pub fn lt_map(self, other: impl Borrow<Self>) -> LimitResult<Map>`
- `pub fn lt_set(self, other: impl Borrow<Self>) -> LimitResult<Set>`
- `pub fn max(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn max_val(self) -> LimitResult<Val>`
- `pub fn min(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn min_val(self) -> LimitResult<Val>`
- `pub fn mod_val(self, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn move_domain_to_params(self, destination: usize, source: impl RangeBounds<usize>) -> Self`
- `pub fn move_params_to_domain(self, destination: usize, source: impl RangeBounds<usize>) -> Self`
- `pub fn nan_on_domain(local: LocalSpace) -> Self`
- `pub fn ne_set(self, other: impl Borrow<Self>) -> LimitResult<Set>`
- `pub fn neg(self) -> LimitResult<Self>`
- `pub fn non_zero_set(self) -> LimitResult<Set>`
- `pub fn nonneg_set(self) -> LimitResult<Set>`
- `pub fn params(self) -> LimitResult<Set>`
- `pub fn pieces(&self) -> impl ExactSizeIterator<Item = (Set, Aff)> + '_`
- `pub fn plain_is_empty(&self) -> bool`
- `pub fn plain_is_equal(&self, other: &Self) -> bool`
- `pub fn pos_set(self) -> LimitResult<Set>`
- `pub fn pullback_multi_aff(self, other: impl Borrow<MultiAff>) -> LimitResult<Self>`
- `pub fn pullback_multi_pw_aff(self, other: impl Borrow<MultiPwAff>) -> LimitResult<Self>`
- `pub fn pullback_pw_multi_aff(self, other: impl Borrow<PwMultiAff>) -> LimitResult<Self>`
- `pub fn read_from<R: BufRead>(ctx: &Context, reader: R) -> ParseResult<Self>`
- `pub fn read_from_str(ctx: &Context, input: &str) -> ParseResult<Self>`
- `pub fn scale_down_val(self, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn scale_val(self, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn set_range_tuple_id<'name>(self, id: impl IntoIdArg<'name>) -> Self`
- `pub fn space(&self) -> &Space`
- `pub fn sub(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn subtract_domain(self, other: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn to_str(&self) -> LimitResult<String>`
- `pub fn union_add(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn union_max(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn union_min(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn val_on_domain(domain: Set, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn var_on_domain(local: LocalSpace, dim: SetDim, position: usize) -> Self`
- `pub fn zero_set(self) -> LimitResult<Set>`

### `PwMultiAff` (struct) — `!Send + !Sync`

```rust
pub struct PwMultiAff { }
```

**Traits:** `Clone`, `Debug`, `Display`, `From<&PwMultiAff>`, `impl<'a> IntoIterator for &'a PwMultiAff`

- `pub fn add(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn add_disjoint(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn add_domain_dims(self, count: usize) -> Self`
- `pub fn add_params(self, count: usize) -> Self`
- `pub fn align_params(self, model: &Space) -> Self`
- `pub fn coalesce(self) -> LimitResult<Self>`
- `pub fn ctx(&self) -> &Context`
- `pub fn domain(&self) -> LimitResult<Set>`
- `pub fn drop_domain_dims(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn drop_params(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn drop_range_dims(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn empty(space: MapSpace, explicit_domain: Option<Set>) -> Self`
- `pub fn empty_in_space(space: Space, explicit_domain: Option<Set>) -> Self`
- `pub fn explicit_domain(&self) -> Option<Set>`
- `pub fn flat_range_product(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn from_map(map: impl Borrow<Map>) -> LimitResult<Option<Self>>`
- `pub fn from_multi_aff(value: MultiAff) -> Self`
- `pub fn from_multi_pw_aff(value: MultiPwAff) -> LimitResult<Self>`
- `pub fn from_piece(domain: Set, value: MultiAff) -> LimitResult<Self>`
- `pub fn from_pw_aff(value: PwAff) -> Self`
- `pub fn from_set(set: impl Borrow<Set>) -> LimitResult<Option<Self>>`
- `pub fn gist(self, other: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn gist_params(self, other: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn identity(space: MapSpace) -> Self`
- `pub fn insert_domain_dims(self, position: usize, count: usize) -> Self`
- `pub fn insert_params(self, position: usize, count: usize) -> Self`
- `pub fn intersect_domain(self, domain: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn intersect_params(self, other: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn is_disjoint(&self) -> LimitResult<bool>`
- `pub fn is_empty(&self) -> LimitResult<bool>`
- `pub fn is_equal(&self, other: impl Borrow<Self>) -> LimitResult<bool>`
- `pub fn len(&self) -> usize`
- `pub fn max_multi_val(self) -> LimitResult<MultiVal>`
- `pub fn min_multi_val(self) -> LimitResult<MultiVal>`
- `pub fn move_domain_to_params(self, destination: usize, source: impl RangeBounds<usize>) -> Self`
- `pub fn move_params_to_domain(self, destination: usize, source: impl RangeBounds<usize>) -> Self`
- `pub fn neg(self) -> LimitResult<Self>`
- `pub fn params(self) -> LimitResult<Set>`
- `pub fn pieces(&self) -> impl ExactSizeIterator<Item = (Set, MultiAff)> + '_`
- `pub fn plain_is_empty(&self) -> bool`
- `pub fn plain_is_equal(&self, other: &Self) -> bool`
- `pub fn project_out(self, dim: MapDim, first: usize, count: usize) -> LimitResult<Self>`
- `pub fn pullback_multi_aff(self, affine: impl Borrow<MultiAff>) -> LimitResult<Self>`
- `pub fn pullback_multi_pw_aff(self, other: impl Borrow<MultiPwAff>) -> LimitResult<Self>`
- `pub fn pullback_pw_multi_aff(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn pw_aff_at(&self, position: usize) -> LimitResult<PwAff>`
- `pub fn range_factor_domain(self) -> LimitResult<Self>`
- `pub fn range_factor_range(self) -> LimitResult<Self>`
- `pub fn range_product(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn read_from<R: BufRead>(ctx: &Context, reader: R) -> ParseResult<Self>`
- `pub fn read_from_str(ctx: &Context, input: &str) -> ParseResult<Self>`
- `pub fn scale_down_val(self, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn scale_val(self, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn set_range_tuple_id<'name>(self, id: impl IntoIdArg<'name>) -> Self`
- `pub fn space(&self) -> &Space`
- `pub fn sub(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn substitute(self, pos: usize, subs: &PwAff) -> LimitResult<Self>`
- `pub fn subtract_domain(self, other: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn to_str(&self) -> LimitResult<String>`
- `pub fn union_add(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn union_lexmax(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn union_lexmin(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn zero(space: Space) -> Self`

### `MultiPwAff` (struct) — `!Send + !Sync`

```rust
pub struct MultiPwAff { }
```

**Traits:** `Clone`, `Debug`, `Display`, `From<&MultiPwAff>`, `impl<'a> IntoIterator for &'a MultiPwAff`

- `pub fn add(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn add_domain_dims(self, count: usize) -> Self`
- `pub fn add_params(self, count: usize) -> Self`
- `pub fn align_params(self, model: &Space) -> Self`
- `pub fn at(&self, position: usize) -> PwAff`
- `pub fn coalesce(self) -> LimitResult<Self>`
- `pub fn ctx(&self) -> &Context`
- `pub fn dim(&self, dim: SpaceDim) -> usize`
- `pub fn dim_id(&self, dim: SpaceDim, position: usize) -> Option<&Id>`
- `pub fn domain(&self) -> LimitResult<Set>`
- `pub fn drop_domain_dims(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn drop_params(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn drop_range_dims(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn explicit_domain(&self) -> Option<&Set>`
- `pub fn find_dim_by_id(&self, dim: SpaceDim, id: &Id) -> Option<usize>`
- `pub fn find_dim_by_name(&self, dim: SpaceDim, name: &str) -> Option<usize>`
- `pub fn flatten_range(self) -> Self`
- `pub fn from_aff(value: Aff) -> Self`
- `pub fn from_multi_aff(value: MultiAff) -> Self`
- `pub fn from_pw_aff(value: PwAff) -> Self`
- `pub fn from_pw_multi_aff(value: PwMultiAff) -> LimitResult<Self>`
- `pub fn gist(self, other: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn gist_params(self, other: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn has_range_tuple_id(&self) -> bool`
- `pub fn has_tuple_id(&self, tuple: SpaceTuple) -> bool`
- `pub fn identity(space: MapSpace) -> Self`
- `pub fn identity_on_domain(space: SetSpace) -> Self`
- `pub fn insert_domain_dims(self, position: usize, count: usize) -> Self`
- `pub fn insert_params(self, position: usize, count: usize) -> Self`
- `pub fn intersect_domain(self, other: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn intersect_params(self, other: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn involves_nan(&self) -> bool`
- `pub fn is_empty(&self) -> bool`
- `pub fn is_equal(&self, other: impl Borrow<Self>) -> LimitResult<bool>`
- `pub fn iter(&self) -> impl ExactSizeIterator<Item = PwAff> + '_`
- `pub fn len(&self) -> usize`
- `pub fn max_multi_val(self) -> LimitResult<MultiVal>`
- `pub fn min_multi_val(self) -> LimitResult<MultiVal>`
- `pub fn move_domain_to_params(self, destination: usize, source: impl RangeBounds<usize>) -> Self`
- `pub fn move_params_to_domain(self, destination: usize, source: impl RangeBounds<usize>) -> Self`
- `pub fn neg(self) -> LimitResult<Self>`
- `pub fn new(space: MapSpace, elements: Vec<PwAff>, explicit_domain: Option<Set>) -> Self`
- `pub fn new_in_space(runtime: Space, elements: Vec<PwAff>, explicit_domain: Option<Set>) -> Self`
- `pub fn params(self) -> LimitResult<Set>`
- `pub fn plain_is_equal(&self, other: &Self) -> bool`
- `pub fn pullback_multi_aff(self, other: impl Borrow<MultiAff>) -> LimitResult<Self>`
- `pub fn pullback_multi_pw_aff(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn pullback_pw_multi_aff(self, other: impl Borrow<PwMultiAff>) -> LimitResult<Self>`
- `pub fn range_is_wrapping(&self) -> bool`
- `pub fn range_tuple_id(&self) -> Option<&Id>`
- `pub fn read_from<R: BufRead>(ctx: &Context, reader: R) -> ParseResult<Self>`
- `pub fn read_from_str(ctx: &Context, input: &str) -> ParseResult<Self>`
- `pub fn reset_range_tuple_id(self) -> Self`
- `pub fn reset_tuple_id(self, tuple: SpaceTuple) -> Self`
- `pub fn scale_down_val(self, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn scale_val(self, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn set_dim_id<'n>(self, dim: SpaceDim, position: usize, id: impl IntoIdArg<'n>) -> Self`
- `pub fn set_dim_name<'a>(self, dim: SpaceDim, position: usize, name: impl IntoName<'a>) -> Self`
- `pub fn set_range_tuple_id<'n>(self, id: impl IntoIdArg<'n>) -> Self`
- `pub fn set_tuple_id<'n>(self, tuple: SpaceTuple, id: impl IntoIdArg<'n>) -> Self`
- `pub fn set_tuple_name<'a>(self, tuple: SpaceTuple, name: impl IntoName<'a>) -> Self`
- `pub fn space(&self) -> &Space`
- `pub fn sub(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn to_str(&self) -> LimitResult<String>`
- `pub fn total_dim(&self) -> usize`
- `pub fn tuple_id(&self, tuple: SpaceTuple) -> Option<&Id>`
- `pub fn tuple_name(&self, tuple: SpaceTuple) -> Option<&str>`
- `pub fn zero(space: Space) -> Self`

### `UnionPwAff` (struct) — `!Send + !Sync`

```rust
pub struct UnionPwAff { }
```

**Traits:** `Clone`, `Debug`, `Display`, `From<&UnionPwAff>`, `impl<'a> IntoIterator for &'a UnionPwAff`

- `pub fn add(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn add_pw_aff(self, value: impl Borrow<PwAff>) -> LimitResult<Self>`
- `pub fn align_params(self, model: &Space) -> Self`
- `pub fn ceil(self) -> LimitResult<Self>`
- `pub fn coalesce(self) -> LimitResult<Self>`
- `pub fn ctx(&self) -> &Context`
- `pub fn domain(&self) -> LimitResult<UnionSet>`
- `pub fn drop_params(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn empty(parameter_space: Space) -> Self`
- `pub fn entries(&self) -> impl ExactSizeIterator<Item = PwAff> + '_`
- `pub fn extract_pw_aff(&self, space: Space) -> LimitResult<PwAff>`
- `pub fn floor(self) -> LimitResult<Self>`
- `pub fn from_aff(value: Aff) -> LimitResult<Self>`
- `pub fn from_pw_aff(value: PwAff) -> LimitResult<Self>`
- `pub fn gist(self, other: impl Borrow<UnionSet>) -> LimitResult<Self>`
- `pub fn gist_params(self, other: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn intersect_domain(self, other: impl Borrow<UnionSet>) -> LimitResult<Self>`
- `pub fn intersect_domain_space(self, other: impl Borrow<Space>) -> LimitResult<Self>`
- `pub fn intersect_params(self, other: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn involves_nan(&self) -> bool`
- `pub fn is_empty(&self) -> LimitResult<bool>`
- `pub fn len(&self) -> usize`
- `pub fn max_val(self) -> LimitResult<Val>`
- `pub fn min_val(self) -> LimitResult<Val>`
- `pub fn mod_val(self, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn neg(self) -> LimitResult<Self>`
- `pub fn parameter_space(&self) -> &Space`
- `pub fn plain_is_empty(&self) -> bool`
- `pub fn plain_is_equal(&self, other: &Self) -> bool`
- `pub fn pullback_union_pw_multi_aff(self, other: impl Borrow<UnionPwMultiAff>) -> LimitResult<Self>`
- `pub fn pw_aff_on_domain(domain: UnionSet, value: PwAff) -> LimitResult<Self>`
- `pub fn read_from<R: BufRead>(ctx: &Context, reader: R) -> ParseResult<Self>`
- `pub fn read_from_str(ctx: &Context, input: &str) -> ParseResult<Self>`
- `pub fn scale_down_val(self, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn scale_val(self, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn sub(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn subtract_domain(self, other: impl Borrow<UnionSet>) -> LimitResult<Self>`
- `pub fn to_str(&self) -> LimitResult<String>`
- `pub fn union_add(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn val_on_domain(domain: UnionSet, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn zero_union_set(self) -> LimitResult<UnionSet>`

### `UnionPwMultiAff` (struct) — `!Send + !Sync`

```rust
pub struct UnionPwMultiAff { }
```

**Traits:** `Clone`, `Debug`, `Display`, `From<&UnionPwMultiAff>`, `impl<'a> IntoIterator for &'a UnionPwMultiAff`

- `pub fn add(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn add_pw_multi_aff(self, value: impl Borrow<PwMultiAff>) -> LimitResult<Self>`
- `pub fn align_params(self, model: &Space) -> Self`
- `pub fn as_multi_union_pw_aff(self) -> LimitResult<Option<MultiUnionPwAff>>`
- `pub fn coalesce(self) -> LimitResult<Self>`
- `pub fn ctx(&self) -> &Context`
- `pub fn domain(&self) -> LimitResult<UnionSet>`
- `pub fn drop_params(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn empty(parameter_space: Space) -> Self`
- `pub fn entries(&self) -> impl ExactSizeIterator<Item = PwMultiAff> + '_`
- `pub fn extract_pw_multi_aff(&self, space: Space) -> LimitResult<PwMultiAff>`
- `pub fn flat_range_product(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn from_aff(value: Aff) -> LimitResult<Self>`
- `pub fn from_domain(value: impl Borrow<UnionSet>) -> LimitResult<Self>`
- `pub fn from_multi_aff(value: MultiAff) -> LimitResult<Self>`
- `pub fn from_multi_union_pw_aff(value: impl Borrow<MultiUnionPwAff>) -> LimitResult<Self>`
- `pub fn from_pw_multi_aff(value: PwMultiAff) -> LimitResult<Self>`
- `pub fn from_union_map(value: impl Borrow<UnionMap>) -> LimitResult<Option<Self>>`
- `pub fn from_union_pw_aff(value: impl Borrow<UnionPwAff>) -> LimitResult<Self>`
- `pub fn from_union_set(value: impl Borrow<UnionSet>) -> LimitResult<Option<Self>>`
- `pub fn gist(self, other: impl Borrow<UnionSet>) -> LimitResult<Self>`
- `pub fn gist_params(self, other: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn intersect_domain(self, other: impl Borrow<UnionSet>) -> LimitResult<Self>`
- `pub fn intersect_domain_space(self, other: impl Borrow<Space>) -> LimitResult<Self>`
- `pub fn intersect_params(self, other: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn is_empty(&self) -> LimitResult<bool>`
- `pub fn len(&self) -> usize`
- `pub fn neg(self) -> LimitResult<Self>`
- `pub fn parameter_space(&self) -> &Space`
- `pub fn plain_is_empty(&self) -> bool`
- `pub fn plain_is_equal(&self, other: &Self) -> bool`
- `pub fn pullback_union_pw_multi_aff(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn range_factor_domain(self) -> LimitResult<Self>`
- `pub fn range_factor_range(self) -> LimitResult<Self>`
- `pub fn range_product(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn read_from<R: BufRead>(ctx: &Context, reader: R) -> ParseResult<Self>`
- `pub fn read_from_str(ctx: &Context, input: &str) -> ParseResult<Self>`
- `pub fn scale_down_val(self, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn scale_val(self, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn sub(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn subtract_domain(self, other: impl Borrow<UnionSet>) -> LimitResult<Self>`
- `pub fn to_str(&self) -> LimitResult<String>`
- `pub fn union_add(self, other: impl Borrow<Self>) -> LimitResult<Self>`

### `MultiUnionPwAff` (struct) — `!Send + !Sync`

```rust
pub struct MultiUnionPwAff { }
```

**Traits:** `Clone`, `Debug`, `Display`, `From<&MultiUnionPwAff>`, `impl<'a> IntoIterator for &'a MultiUnionPwAff`

- `pub fn add(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn align_params(self, model: &Space) -> Self`
- `pub fn at(&self, position: usize) -> UnionPwAff`
- `pub fn coalesce(self) -> LimitResult<Self>`
- `pub fn ctx(&self) -> &Context`
- `pub fn dim(&self, dim: SpaceDim) -> usize`
- `pub fn dim_id(&self, dim: SpaceDim, position: usize) -> Option<&Id>`
- `pub fn domain(&self) -> LimitResult<UnionSet>`
- `pub fn drop_params(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn drop_range_dims(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn explicit_domain(&self) -> Option<&UnionSet>`
- `pub fn find_dim_by_id(&self, dim: SpaceDim, id: &Id) -> Option<usize>`
- `pub fn find_dim_by_name(&self, dim: SpaceDim, name: &str) -> Option<usize>`
- `pub fn flat_range_product(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn flatten_range(self) -> Self`
- `pub fn from_multi_aff(value: MultiAff) -> LimitResult<Self>`
- `pub fn from_multi_pw_aff(value: MultiPwAff) -> LimitResult<Self>`
- `pub fn from_union_map(value: impl Borrow<UnionMap>) -> LimitResult<Option<Self>>`
- `pub fn from_union_pw_aff(value: impl Borrow<UnionPwAff>) -> Self`
- `pub fn from_union_pw_multi_aff(value: impl Borrow<UnionPwMultiAff>) -> LimitResult<Option<Self>>`
- `pub fn gist(self, other: impl Borrow<UnionSet>) -> LimitResult<Self>`
- `pub fn gist_params(self, other: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn has_range_tuple_id(&self) -> bool`
- `pub fn has_tuple_id(&self, tuple: SpaceTuple) -> bool`
- `pub fn intersect_domain(self, other: impl Borrow<UnionSet>) -> LimitResult<Self>`
- `pub fn intersect_params(self, other: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn involves_nan(&self) -> bool`
- `pub fn is_empty(&self) -> bool`
- `pub fn iter(&self) -> impl ExactSizeIterator<Item = UnionPwAff> + '_`
- `pub fn len(&self) -> usize`
- `pub fn max_multi_val(self) -> LimitResult<MultiVal>`
- `pub fn min_multi_val(self) -> LimitResult<MultiVal>`
- `pub fn multi_aff_on_domain(domain: impl Borrow<UnionSet>, value: impl Borrow<MultiAff>) -> LimitResult<Self>`
- `pub fn multi_val_on_domain(domain: impl Borrow<UnionSet>, value: impl Borrow<MultiVal>) -> LimitResult<Self>`
- `pub fn neg(self) -> LimitResult<Self>`
- `pub fn new(space: SetSpace, elements: Vec<UnionPwAff>, explicit_domain: Option<UnionSet>) -> Self`
- `pub fn plain_is_equal(&self, other: &Self) -> bool`
- `pub fn pullback_union_pw_multi_aff(self, other: impl Borrow<UnionPwMultiAff>) -> LimitResult<Self>`
- `pub fn pw_multi_aff_on_domain(domain: UnionSet, value: PwMultiAff) -> LimitResult<Self>`
- `pub fn range_is_wrapping(&self) -> bool`
- `pub fn range_tuple_id(&self) -> Option<&Id>`
- `pub fn read_from<R: BufRead>(ctx: &Context, reader: R) -> ParseResult<Self>`
- `pub fn read_from_str(ctx: &Context, input: &str) -> ParseResult<Self>`
- `pub fn reset_range_tuple_id(self) -> Self`
- `pub fn reset_tuple_id(self, tuple: SpaceTuple) -> Self`
- `pub fn scale_down_val(self, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn scale_val(self, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn set_dim_id<'n>(self, dim: SpaceDim, position: usize, id: impl IntoIdArg<'n>) -> Self`
- `pub fn set_dim_name<'a>(self, dim: SpaceDim, position: usize, name: impl IntoName<'a>) -> Self`
- `pub fn set_range_tuple_id<'n>(self, id: impl IntoIdArg<'n>) -> Self`
- `pub fn set_space(&self) -> SetSpace`
- `pub fn set_tuple_id<'n>(self, tuple: SpaceTuple, id: impl IntoIdArg<'n>) -> Self`
- `pub fn set_tuple_name<'a>(self, tuple: SpaceTuple, name: impl IntoName<'a>) -> Self`
- `pub fn space(&self) -> &Space`
- `pub fn sub(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn to_str(&self) -> LimitResult<String>`
- `pub fn total_dim(&self) -> usize`
- `pub fn tuple_id(&self, tuple: SpaceTuple) -> Option<&Id>`
- `pub fn tuple_name(&self, tuple: SpaceTuple) -> Option<&str>`
- `pub fn union_add(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn zero(space: SetSpace) -> Self`
- `pub fn zero_union_set(self) -> LimitResult<UnionSet>`

## 6. Quasi-Polynomials, Folds & Bounds (feature: polynomial)

### `Term` (struct) — `!Send + !Sync`

```rust
pub struct Term { }
```

**Traits:** `Clone`, `Display`, `From<&Term>`

- `pub fn coefficient(&self) -> Val`
- `pub fn ctx(&self) -> &Context`
- `pub fn dim(&self, dim: LocalSpaceDim) -> usize`
- `pub fn div(&self, pos: usize) -> Aff`
- `pub fn exponent(&self, dim: LocalSpaceDim, pos: usize) -> u32`
- `pub fn exponents(&self) -> &[u32]`
- `pub fn local_space(&self) -> &LocalSpace`
- `pub fn new(local_space: LocalSpace, coefficient: Val, exponents: Vec<u32>) -> Self`
- `pub fn plain_is_equal(&self, other: impl Borrow<Self>) -> bool`
- `pub fn to_str(&self) -> LimitResult<String>`

### `QPolynomial` (struct) — `!Send + !Sync`

```rust
pub struct QPolynomial { }
```

**Traits:** `Add`, `Clone`, `Display`, `From<&QPolynomial>`, `Mul`, `Neg`, `Sub`

- `pub fn add(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn add_dims(self, dim: SetDim, count: usize) -> Self`
- `pub fn add_domain_dims(self, count: usize) -> Self`
- `pub fn add_params(self, count: usize) -> Self`
- `pub fn align_params(self, model: &Space) -> Self`
- `pub fn as_aff(self) -> Option<Aff>`
- `pub fn as_polynomial_on_domain(&self, domain: &BasicSet, f: impl FnOnce(BasicSet, Self) -> LimitResult<()>) -> LimitResult<()>`
- `pub fn coeff(&self, dim: SetDim, pos: usize, degree: u32) -> LimitResult<Self>`
- `pub fn coefficient(&self, position: usize) -> Self`
- `pub fn coefficient_count(&self) -> usize`
- `pub fn constant(local_space: LocalSpace, value: Val) -> Self`
- `pub fn constant_val(&self) -> Val`
- `pub fn constant_value(&self) -> Option<Val>`
- `pub fn ctx(&self) -> &Context`
- `pub fn degree(&self) -> LimitResult<i32>`
- `pub fn dim(&self, dim: SetDim) -> usize`
- `pub fn domain_reverse(self) -> LimitResult<Self>`
- `pub fn domain_space(&self) -> &Space`
- `pub fn drop_dims(self, dim: SetDim, range: impl RangeBounds<usize>) -> Self`
- `pub fn drop_domain_dims(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn drop_params(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn eval(&self, point: &Point) -> LimitResult<Val>`
- `pub fn from_aff(aff: Aff) -> Self`
- `pub fn from_constraint(constraint: Constraint, dim: SetDim, pos: usize) -> Self`
- `pub fn from_term(term: Term) -> Self`
- `pub fn gist(self, context: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn gist_params(self, context: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn homogenize(self) -> LimitResult<Self>`
- `pub fn infty_on_domain(domain: SetSpace) -> Self`
- `pub fn insert_dims(self, dim: SetDim, pos: usize, count: usize) -> Self`
- `pub fn insert_domain_dims(self, pos: usize, count: usize) -> Self`
- `pub fn insert_params(self, pos: usize, count: usize) -> Self`
- `pub fn involves_dims(&self, dim: SetDim, range: impl RangeBounds<usize>) -> bool`
- `pub fn is_cst(&self) -> bool`
- `pub fn is_infinite(&self) -> bool`
- `pub fn is_infty(&self) -> bool`
- `pub fn is_nan(&self) -> bool`
- `pub fn is_negative_infinite(&self) -> bool`
- `pub fn is_neginfty(&self) -> bool`
- `pub fn is_one(&self) -> bool`
- `pub fn is_zero(&self) -> bool`
- `pub fn isa_aff(&self) -> bool`
- `pub fn local_space(&self) -> &LocalSpace`
- `pub fn move_dims(self, dst: SetDim, dst_pos: usize, src: SetDim, src_range: impl RangeBounds<usize>) -> Self`
- `pub fn move_domain_to_params(self, pos: usize, range: impl RangeBounds<usize>) -> Self`
- `pub fn move_params_to_domain(self, pos: usize, range: impl RangeBounds<usize>) -> Self`
- `pub fn mul(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn n_div(&self) -> usize`
- `pub fn nan_on_domain(domain: SetSpace) -> Self`
- `pub fn neg(self) -> LimitResult<Self>`
- `pub fn neginfty_on_domain(domain: SetSpace) -> Self`
- `pub fn node_kind(&self) -> QPolynomialNodeKind`
- `pub fn one_on_domain(domain: SetSpace) -> Self`
- `pub fn plain_is_equal(&self, other: impl Borrow<Self>) -> bool`
- `pub fn pow(self, power: u32) -> LimitResult<Self>`
- `pub fn project_domain_on_params(self) -> LimitResult<Self>`
- `pub fn read_from<R: BufRead>(ctx: &Context, reader: R) -> ParseResult<Self>`
- `pub fn read_from_str(ctx: &Context, input: &str) -> ParseResult<Self>`
- `pub fn scale_down_val(self, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn scale_val(self, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn set_dim_name<'a>(self, dim: SetDim, pos: usize, name: impl IntoName<'a>) -> Self`
- `pub fn sgn(&self) -> i32`
- `pub fn space(&self) -> Space`
- `pub fn sub(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn substitute(self, dim: SetDim, first: usize, subs: &[Self]) -> LimitResult<Self>`
- `pub fn substitute_equalities(self, equalities: impl Borrow<BasicSet>) -> LimitResult<Self>`
- `pub fn terms(&self) -> LimitResult<impl ExactSizeIterator<Item = Term> + use<>>`
- `pub fn to_str(&self) -> LimitResult<String>`
- `pub fn val_on_domain(domain: SetSpace, val: impl IntoVal) -> Self`
- `pub fn var_on_domain(domain: SetSpace, dim: SetDim, pos: usize) -> Self`
- `pub fn variable(local_space: LocalSpace, position: usize) -> Self`
- `pub fn variable_position(&self) -> Option<usize>`
- `pub fn zero_on_domain(domain: SetSpace) -> Self`

### `FoldKind` (enum)

```rust
pub enum FoldKind { Min, Max, List, }
```

**Traits:** `Clone`, `Copy`, `Debug`, `Eq`, `Hash`, `PartialEq`

- `pub fn negate(self) -> Self`

### `QPolynomialFold` (struct) — `!Send + !Sync`

```rust
pub struct QPolynomialFold { }
```

**Traits:** `Clone`, `Debug`, `Display`, `From<&QPolynomialFold>`, `impl<'a> IntoIterator for &'a QPolynomialFold`

- `pub fn add_dims(self, dim: SetDim, count: usize) -> Self`
- `pub fn add_domain_dims(self, count: usize) -> Self`
- `pub fn add_on_domain(self, domain: &Set, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn add_params(self, count: usize) -> Self`
- `pub fn add_piece(self, value: impl Borrow<QPolynomial>) -> Self`
- `pub fn add_qpolynomial(self, qp: impl Borrow<QPolynomial>) -> LimitResult<Self>`
- `pub fn align_params(self, model: &Space) -> Self`
- `pub fn ctx(&self) -> &Context`
- `pub fn dim(&self, dim: SetDim) -> usize`
- `pub fn domain_space(&self) -> &Space`
- `pub fn drop_dims(self, dim: SetDim, range: impl RangeBounds<usize>) -> Self`
- `pub fn drop_domain_dims(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn drop_params(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn empty(kind: FoldKind, space: SetSpace) -> Self`
- `pub fn eval(&self, point: &Point) -> LimitResult<Val>`
- `pub fn fold(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn fold_on_domain(self, domain: &Set, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn foreach_qpolynomial(&self, f: impl FnMut(QPolynomial) -> LimitResult<()>) -> LimitResult<()>`
- `pub fn from_qpolynomial(kind: FoldKind, qp: QPolynomial) -> Self`
- `pub fn gist(self, context: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn gist_params(self, context: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn insert_dims(self, dim: SetDim, pos: usize, count: usize) -> Self`
- `pub fn insert_domain_dims(self, pos: usize, count: usize) -> Self`
- `pub fn insert_params(self, pos: usize, count: usize) -> Self`
- `pub fn involves_dims(&self, dim: SetDim, range: impl RangeBounds<usize>) -> bool`
- `pub fn is_empty(&self) -> bool`
- `pub fn is_nan(&self) -> bool`
- `pub fn iter(&self) -> impl ExactSizeIterator<Item = QPolynomial> + '_`
- `pub fn kind(&self) -> FoldKind`
- `pub fn len(&self) -> usize`
- `pub fn move_dims(self, dst: SetDim, dst_pos: usize, src: SetDim, range: impl RangeBounds<usize>) -> Self`
- `pub fn move_domain_to_params(self, pos: usize, range: impl RangeBounds<usize>) -> Self`
- `pub fn move_params_to_domain(self, pos: usize, range: impl RangeBounds<usize>) -> Self`
- `pub fn plain_is_equal(&self, other: impl Borrow<Self>) -> bool`
- `pub fn project_domain_on_params(self) -> LimitResult<Self>`
- `pub fn read_from<R: BufRead>(ctx: &Context, reader: R) -> ParseResult<Self>`
- `pub fn read_from_str(ctx: &Context, input: &str) -> ParseResult<Self>`
- `pub fn scale_down_val(self, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn scale_val(self, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn set_dim_name<'a>(self, dim: SetDim, pos: usize, name: impl IntoName<'a>) -> Self`
- `pub fn space(&self) -> Space`
- `pub fn substitute(self, dim: SetDim, first: usize, subs: &[QPolynomial]) -> LimitResult<Self>`
- `pub fn substitute_equalities(self, equalities: impl Borrow<BasicSet>) -> LimitResult<Self>`
- `pub fn to_str(&self) -> LimitResult<String>`

### `PwQPolynomial` (struct) — `!Send + !Sync`

```rust
pub struct PwQPolynomial { }
```

**Traits:** `Clone`, `Debug`, `Display`, `Extend<PwQPolynomial> for UnionPwQPolynomial`, `From<&PwQPolynomial>`, `impl<'a> IntoIterator for &'a PwQPolynomial`

- `pub fn add(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn add_dims(self, dim: SetDim, count: usize) -> Self`
- `pub fn add_disjoint(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn add_domain_dims(self, count: usize) -> Self`
- `pub fn add_params(self, count: usize) -> Self`
- `pub fn align_params(self, model: &Space) -> Self`
- `pub fn as_qpolynomial(self) -> LimitResult<QPolynomial>`
- `pub fn bound(self, kind: FoldKind) -> LimitResult<(PwQPolynomialFold, bool)>`
- `pub fn coalesce(self) -> LimitResult<Self>`
- `pub fn ctx(&self) -> &Context`
- `pub fn dim(&self, dim: SetDim) -> usize`
- `pub fn domain(&self) -> Set`
- `pub fn domain_reverse(self) -> LimitResult<Self>`
- `pub fn domain_space(&self) -> &Space`
- `pub fn drop_dims(self, dim: SetDim, range: impl RangeBounds<usize>) -> Self`
- `pub fn drop_domain_dims(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn drop_params(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn drop_unused_params(self) -> LimitResult<Self>`
- `pub fn empty(space: SetSpace) -> Self`
- `pub fn empty_in_space(space: Space) -> Self`
- `pub fn eval(&self, point: &Point) -> LimitResult<Val>`
- `pub fn every_piece(&self, f: impl FnMut(Set, QPolynomial) -> LimitResult<bool>) -> LimitResult<bool>`
- `pub fn find_dim_by_name(&self, dim: SetDim, name: &str) -> Option<usize>`
- `pub fn fix_val(self, dim: SetDim, pos: usize, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn foreach_lifted_piece(&self, f: impl FnMut(Set, QPolynomial) -> LimitResult<()>) -> LimitResult<()>`
- `pub fn from_piece(domain: Set, qp: QPolynomial) -> Self`
- `pub fn from_pw_aff(value: PwAff) -> Self`
- `pub fn from_qpolynomial(qp: QPolynomial) -> Self`
- `pub fn from_range(self) -> LimitResult<Self>`
- `pub fn gist(self, context: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn gist_params(self, context: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn has_equal_space(&self, other: impl Borrow<Self>) -> bool`
- `pub fn insert_dims(self, dim: SetDim, pos: usize, count: usize) -> Self`
- `pub fn insert_domain_dims(self, position: usize, count: usize) -> Self`
- `pub fn insert_params(self, position: usize, count: usize) -> Self`
- `pub fn intersect_domain(self, domain: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn intersect_domain_wrapped_domain(self, domain: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn intersect_domain_wrapped_range(self, domain: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn intersect_params(self, params: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn involves_dims(&self, dim: SetDim, range: impl RangeBounds<usize>) -> bool`
- `pub fn involves_nan(&self) -> bool`
- `pub fn involves_param_id(&self, id: &Id) -> bool`
- `pub fn is_disjoint(&self) -> LimitResult<bool>`
- `pub fn is_empty(&self) -> bool`
- `pub fn is_zero(&self) -> bool`
- `pub fn isa_qpolynomial(&self) -> bool`
- `pub fn len(&self) -> usize`
- `pub fn max(self) -> LimitResult<Val>`
- `pub fn min(self) -> LimitResult<Val>`
- `pub fn move_dims(self, dst: SetDim, dst_pos: usize, src: SetDim, range: impl RangeBounds<usize>) -> Self`
- `pub fn move_domain_to_params(self, destination: usize, source: impl RangeBounds<usize>) -> Self`
- `pub fn move_params_to_domain(self, destination: usize, source: impl RangeBounds<usize>) -> Self`
- `pub fn mul(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn neg(self) -> LimitResult<Self>`
- `pub fn pieces(&self) -> impl ExactSizeIterator<Item = (Set, QPolynomial)> + '_`
- `pub fn plain_is_equal(&self, other: &Self) -> bool`
- `pub fn pow(self, exponent: u32) -> LimitResult<Self>`
- `pub fn project_domain_on_params(self) -> LimitResult<Self>`
- `pub fn read_from<R: BufRead>(ctx: &Context, reader: R) -> ParseResult<Self>`
- `pub fn read_from_str(ctx: &Context, input: &str) -> ParseResult<Self>`
- `pub fn reset_domain_space(self, space: impl Borrow<Space>) -> LimitResult<Self>`
- `pub fn reset_user(self) -> LimitResult<Self>`
- `pub fn scale_down_val(self, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn scale_val(self, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn set_dim_name<'a>(self, dim: SetDim, pos: usize, name: impl IntoName<'a>) -> Self`
- `pub fn set_range_tuple_id<'name>(self, id: impl IntoIdArg<'name>) -> Self`
- `pub fn space(&self) -> &Space`
- `pub fn split_dims(self, dim: SetDim, range: impl RangeBounds<usize>) -> LimitResult<Self>`
- `pub fn split_periods(self, max_periods: usize) -> LimitResult<Self>`
- `pub fn sub(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn subtract_domain(self, domain: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn to_polynomial(self, sign: i32) -> LimitResult<Self>`
- `pub fn to_str(&self) -> LimitResult<String>`
- `pub fn to_union_pw_qpolynomial(self) -> UnionPwQPolynomial`
- `pub fn zero(space: Space) -> Self`

### `PwQPolynomialFold` (struct) — `!Send + !Sync`

```rust
pub struct PwQPolynomialFold { }
```

**Traits:** `Clone`, `Debug`, `Display`, `Extend<PwQPolynomialFold> for UnionPwQPolynomialFold`, `From<&PwQPolynomialFold>`, `impl<'a> IntoIterator for &'a PwQPolynomialFold`

- `pub fn add(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn add_dims(self, dim: SetDim, count: usize) -> Self`
- `pub fn add_disjoint(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn add_domain_dims(self, count: usize) -> Self`
- `pub fn add_params(self, count: usize) -> Self`
- `pub fn align_params(self, model: &Space) -> Self`
- `pub fn as_qpolynomial_fold(self) -> LimitResult<QPolynomialFold>`
- `pub fn bound(self) -> LimitResult<(Self, bool)>`
- `pub fn coalesce(self) -> LimitResult<Self>`
- `pub fn covers(&self, other: &Self) -> LimitResult<bool>`
- `pub fn ctx(&self) -> &Context`
- `pub fn dim(&self, dim: SetDim) -> usize`
- `pub fn domain(&self) -> Set`
- `pub fn domain_space(&self) -> &Space`
- `pub fn drop_dims(self, dim: SetDim, range: impl RangeBounds<usize>) -> Self`
- `pub fn drop_domain_dims(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn drop_params(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn drop_unused_params(self) -> LimitResult<Self>`
- `pub fn empty(kind: FoldKind, space: SetSpace) -> Self`
- `pub fn empty_in_space(kind: FoldKind, space: Space) -> Self`
- `pub fn eval(&self, point: &Point) -> LimitResult<Val>`
- `pub fn every_piece(&self, f: impl FnMut(Set, QPolynomialFold) -> LimitResult<bool>) -> LimitResult<bool>`
- `pub fn find_dim_by_name(&self, dim: SetDim, name: &str) -> Option<usize>`
- `pub fn fix_val(self, dim: SetDim, pos: usize, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn fold(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn foreach_lifted_piece(&self, f: impl FnMut(Set, QPolynomialFold) -> LimitResult<()>) -> LimitResult<()>`
- `pub fn from_piece(domain: Set, fold: QPolynomialFold) -> Self`
- `pub fn from_pw_qpolynomial(kind: FoldKind, pwqp: PwQPolynomial) -> Self`
- `pub fn from_qpolynomial_fold(fold: QPolynomialFold) -> Self`
- `pub fn from_range(self) -> LimitResult<Self>`
- `pub fn gist(self, context: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn gist_params(self, context: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn has_equal_space(&self, other: impl Borrow<Self>) -> bool`
- `pub fn insert_dims(self, dim: SetDim, pos: usize, count: usize) -> Self`
- `pub fn insert_domain_dims(self, position: usize, count: usize) -> Self`
- `pub fn insert_params(self, position: usize, count: usize) -> Self`
- `pub fn intersect_domain(self, domain: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn intersect_domain_wrapped_domain(self, domain: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn intersect_domain_wrapped_range(self, domain: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn intersect_params(self, params: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn involves_dims(&self, dim: SetDim, range: impl RangeBounds<usize>) -> bool`
- `pub fn involves_nan(&self) -> bool`
- `pub fn involves_param_id(&self, id: &Id) -> bool`
- `pub fn is_disjoint(&self) -> LimitResult<bool>`
- `pub fn is_empty(&self) -> bool`
- `pub fn is_zero(&self) -> bool`
- `pub fn isa_qpolynomial_fold(&self) -> bool`
- `pub fn kind(&self) -> FoldKind`
- `pub fn len(&self) -> usize`
- `pub fn max(self) -> LimitResult<Val>`
- `pub fn min(self) -> LimitResult<Val>`
- `pub fn move_dims(self, dst: SetDim, dst_pos: usize, src: SetDim, range: impl RangeBounds<usize>) -> Self`
- `pub fn move_domain_to_params(self, destination: usize, source: impl RangeBounds<usize>) -> Self`
- `pub fn move_params_to_domain(self, destination: usize, source: impl RangeBounds<usize>) -> Self`
- `pub fn pieces(&self) -> impl ExactSizeIterator<Item = (Set, QPolynomialFold)> + '_`
- `pub fn plain_is_equal(&self, other: &Self) -> bool`
- `pub fn project_domain_on_params(self) -> LimitResult<Self>`
- `pub fn read_from<R: BufRead>(ctx: &Context, reader: R) -> ParseResult<Self>`
- `pub fn read_from_str(ctx: &Context, input: &str) -> ParseResult<Self>`
- `pub fn reset_domain_space(self, space: impl Borrow<Space>) -> LimitResult<Self>`
- `pub fn reset_space(self, space: impl Borrow<Space>) -> LimitResult<Self>`
- `pub fn reset_user(self) -> LimitResult<Self>`
- `pub fn scale_down_val(self, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn scale_val(self, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn set_dim_name<'a>(self, dim: SetDim, pos: usize, name: impl IntoName<'a>) -> Self`
- `pub fn set_range_tuple_id<'name>(self, id: impl IntoIdArg<'name>) -> Self`
- `pub fn size(&self) -> usize`
- `pub fn space(&self) -> &Space`
- `pub fn subtract_domain(self, domain: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn to_str(&self) -> LimitResult<String>`
- `pub fn to_union_pw_qpolynomial_fold(self) -> UnionPwQPolynomialFold`
- `pub fn zero(space: Space, kind: FoldKind) -> Self`

### `UnionPwQPolynomial` (struct) — `!Send + !Sync`

```rust
pub struct UnionPwQPolynomial { }
```

**Traits:** `Clone`, `Debug`, `Display`, `Extend<PwQPolynomial>`, `From<&UnionPwQPolynomial>`, `impl<'a> IntoIterator for &'a UnionPwQPolynomial`

- `pub fn add(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn add_piece(self, value: impl Borrow<PwQPolynomial>) -> Self`
- `pub fn add_pw_qpolynomial(self, value: impl Borrow<PwQPolynomial>) -> LimitResult<Self>`
- `pub fn align_params(self, model: &Space) -> Self`
- `pub fn bound(self, kind: FoldKind) -> LimitResult<(UnionPwQPolynomialFold, bool)>`
- `pub fn coalesce(self) -> LimitResult<Self>`
- `pub fn ctx(&self) -> &Context`
- `pub fn dim(&self, dim: SetDim) -> usize`
- `pub fn domain(&self) -> LimitResult<UnionSet>`
- `pub fn domain_reverse(self) -> LimitResult<Self>`
- `pub fn drop_params(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn drop_unused_params(self) -> LimitResult<Self>`
- `pub fn empty(parameter_space: Space) -> Self`
- `pub fn entries(&self) -> impl ExactSizeIterator<Item = PwQPolynomial> + '_`
- `pub fn eval(&self, point: &Point) -> LimitResult<Val>`
- `pub fn every_pw_qpolynomial(&self, f: impl FnMut(PwQPolynomial) -> LimitResult<bool>) -> LimitResult<bool>`
- `pub fn extract_pw_qpolynomial(&self, space: Space) -> LimitResult<PwQPolynomial>`
- `pub fn find_dim_by_name(&self, dim: SetDim, name: &str) -> Option<usize>`
- `pub fn from_pw_qpolynomial(value: PwQPolynomial) -> Self`
- `pub fn gist(self, domain: impl Borrow<UnionSet>) -> LimitResult<Self>`
- `pub fn gist_params(self, params: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn intersect_domain(self, domain: impl Borrow<UnionSet>) -> LimitResult<Self>`
- `pub fn intersect_domain_space(self, space: impl Borrow<Space>) -> LimitResult<Self>`
- `pub fn intersect_domain_wrapped_domain(self, domain: impl Borrow<UnionSet>) -> LimitResult<Self>`
- `pub fn intersect_domain_wrapped_range(self, domain: impl Borrow<UnionSet>) -> LimitResult<Self>`
- `pub fn intersect_params(self, params: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn involves_nan(&self) -> bool`
- `pub fn is_empty(&self) -> bool`
- `pub fn len(&self) -> usize`
- `pub fn mul(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn neg(self) -> LimitResult<Self>`
- `pub fn parameter_space(&self) -> &Space`
- `pub fn plain_is_equal(&self, other: &Self) -> bool`
- `pub fn read_from<R: BufRead>(ctx: &Context, reader: R) -> ParseResult<Self>`
- `pub fn read_from_str(ctx: &Context, input: &str) -> ParseResult<Self>`
- `pub fn reset_user(self) -> LimitResult<Self>`
- `pub fn scale_down_val(self, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn scale_val(self, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn set_dim_name<'a>(self, dim: SetDim, pos: usize, name: impl IntoName<'a>) -> Self`
- `pub fn sub(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn subtract_domain(self, domain: impl Borrow<UnionSet>) -> LimitResult<Self>`
- `pub fn subtract_domain_space(self, space: impl Borrow<Space>) -> LimitResult<Self>`
- `pub fn to_polynomial(self, sign: i32) -> LimitResult<Self>`
- `pub fn to_str(&self) -> LimitResult<String>`
- `pub fn zero(space: Space) -> Self`

### `UnionPwQPolynomialFold` (struct) — `!Send + !Sync`

```rust
pub struct UnionPwQPolynomialFold { }
```

**Traits:** `Clone`, `Debug`, `Display`, `Extend<PwQPolynomialFold>`, `From<&UnionPwQPolynomialFold>`, `impl<'a> IntoIterator for &'a UnionPwQPolynomialFold`

- `pub fn add_piece(self, value: impl Borrow<PwQPolynomialFold>) -> Self`
- `pub fn add_union_pw_qpolynomial(self, other: impl Borrow<UnionPwQPolynomial>) -> LimitResult<Self>`
- `pub fn align_params(self, model: &Space) -> Self`
- `pub fn coalesce(self) -> LimitResult<Self>`
- `pub fn ctx(&self) -> &Context`
- `pub fn dim(&self, dim: SetDim) -> usize`
- `pub fn domain(&self) -> LimitResult<UnionSet>`
- `pub fn drop_params(self, range: impl RangeBounds<usize>) -> Self`
- `pub fn drop_unused_params(self) -> LimitResult<Self>`
- `pub fn empty(kind: FoldKind, parameter_space: Space) -> Self`
- `pub fn entries(&self) -> impl ExactSizeIterator<Item = PwQPolynomialFold> + '_`
- `pub fn eval(&self, point: &Point) -> LimitResult<Val>`
- `pub fn every_pw_qpolynomial_fold(&self, f: impl FnMut(PwQPolynomialFold) -> LimitResult<bool>) -> LimitResult<bool>`
- `pub fn extract_pw_qpolynomial_fold(&self, space: Space) -> LimitResult<PwQPolynomialFold>`
- `pub fn find_dim_by_name(&self, dim: SetDim, name: &str) -> Option<usize>`
- `pub fn fold(self, other: impl Borrow<Self>) -> LimitResult<Self>`
- `pub fn fold_pw_qpolynomial_fold(self, value: impl Borrow<PwQPolynomialFold>) -> LimitResult<Self>`
- `pub fn from_pw_qpolynomial_fold(value: PwQPolynomialFold) -> Self`
- `pub fn gist(self, domain: impl Borrow<UnionSet>) -> LimitResult<Self>`
- `pub fn gist_params(self, params: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn intersect_domain(self, domain: impl Borrow<UnionSet>) -> LimitResult<Self>`
- `pub fn intersect_domain_space(self, space: impl Borrow<Space>) -> LimitResult<Self>`
- `pub fn intersect_domain_wrapped_domain(self, domain: impl Borrow<UnionSet>) -> LimitResult<Self>`
- `pub fn intersect_domain_wrapped_range(self, domain: impl Borrow<UnionSet>) -> LimitResult<Self>`
- `pub fn intersect_params(self, params: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn involves_nan(&self) -> bool`
- `pub fn is_empty(&self) -> bool`
- `pub fn kind(&self) -> FoldKind`
- `pub fn len(&self) -> usize`
- `pub fn parameter_space(&self) -> &Space`
- `pub fn plain_is_equal(&self, other: &Self) -> bool`
- `pub fn read_from<R: BufRead>(ctx: &Context, reader: R) -> ParseResult<Self>`
- `pub fn read_from_str(ctx: &Context, input: &str) -> ParseResult<Self>`
- `pub fn reset_user(self) -> LimitResult<Self>`
- `pub fn scale_down_val(self, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn scale_val(self, value: impl IntoVal) -> LimitResult<Self>`
- `pub fn set_dim_name<'a>(self, dim: SetDim, pos: usize, name: impl IntoName<'a>) -> Self`
- `pub fn subtract_domain(self, domain: impl Borrow<UnionSet>) -> LimitResult<Self>`
- `pub fn subtract_domain_space(self, space: impl Borrow<Space>) -> LimitResult<Self>`
- `pub fn to_str(&self) -> LimitResult<String>`
- `pub fn zero(space: Space, kind: FoldKind) -> Self`

## 7. Dependence & Dataflow Analysis

### `ExecutionOrder` (enum)

```rust
pub enum ExecutionOrder { Schedule(Schedule), ScheduleMap(UnionMap), }
```

**Traits:** `Clone`, `Debug`

### `UnionAccessInfoData` (struct) — `!Send + !Sync`

```rust
pub struct UnionAccessInfoData { pub sink: UnionMap, pub must_source: UnionMap, pub may_source: UnionMap, pub kill: UnionMap, pub order: ExecutionOrder, }
```

**Traits:** `Clone`, `Debug`

- `pub fn from_sink(sink: impl Borrow<UnionMap>) -> Self`

### `UnionAccessInfo` (struct) — `!Send + !Sync`

```rust
pub struct UnionAccessInfo();
```

**Traits:** `Clone`, `Debug`, `Display`, `From<&UnionAccessInfo>`

- `pub fn compute_flow(&self) -> LimitResult<UnionFlow>`
- `pub fn ctx(&self) -> &Context`
- `pub fn execution_order(&self) -> &ExecutionOrder`
- `pub fn from_sink(sink: impl Borrow<UnionMap>) -> Self`
- `pub fn kill(&self) -> &UnionMap`
- `pub fn may_source(&self) -> &UnionMap`
- `pub fn must_source(&self) -> &UnionMap`
- `pub fn new(data: UnionAccessInfoData) -> Self`
- `pub fn parameter_space(&self) -> &Space`
- `pub fn read_from<R: BufRead>(ctx: &Context, reader: R) -> ParseResult<Self>`
- `pub fn read_from_str(ctx: &Context, input: &str) -> ParseResult<Self>`
- `pub fn set_kill(self, relation: impl Borrow<UnionMap>) -> Self`
- `pub fn set_may_source(self, relation: impl Borrow<UnionMap>) -> Self`
- `pub fn set_must_source(self, relation: impl Borrow<UnionMap>) -> Self`
- `pub fn set_schedule(self, schedule: impl Borrow<Schedule>) -> Self`
- `pub fn set_schedule_map(self, schedule: impl Borrow<UnionMap>) -> Self`
- `pub fn sink(&self) -> &UnionMap`
- `pub fn to_str(&self) -> LimitResult<String>`

### `UnionFlow` (struct) — `!Send + !Sync`

```rust
pub struct UnionFlow();
```

**Traits:** `Clone`, `Debug`, `Display`, `From<&UnionFlow>`

- `pub fn ctx(&self) -> &Context`
- `pub fn full_may_dependence(&self) -> &UnionMap`
- `pub fn full_must_dependence(&self) -> &UnionMap`
- `pub fn full_non_must_dependence(&self) -> &UnionMap`
- `pub fn may_dependence(&self) -> &UnionMap`
- `pub fn may_no_source(&self) -> &UnionMap`
- `pub fn must_dependence(&self) -> &UnionMap`
- `pub fn must_no_source(&self) -> &UnionMap`
- `pub fn non_must_no_source(&self) -> &UnionMap`
- `pub fn to_str(&self) -> LimitResult<String>`

### `AccessRestriction` (enum)

```rust
pub enum AccessRestriction { Empty, None, Input(Set, Set), Output(Set), }
```

**Traits:** `Clone`, `Debug`

- `pub const fn empty() -> Self`
- `pub const fn none() -> Self`
- `pub fn input(source: Set, sink: Set) -> Self`
- `pub fn output(source: Set) -> Self`

### `AccessLevelBefore` (type)

```rust
pub type AccessLevelBefore<T> = dyn Fn(&T, &T) -> usize;
```

### `AccessInfo` (struct) — `!Send + !Sync`

```rust
pub struct AccessInfo<T = ()> { }
```

- `pub fn add_source(self, map: impl Borrow<Map>, must: bool, payload: T) -> Self`
- `pub fn compute_flow(self) -> LimitResult<Flow<T>>`
- `pub fn ctx(&self) -> &Context`
- `pub fn new(sink: Map, payload: T, level_before: impl Fn(&T, &T) -> usize + 'static) -> Self`
- `pub fn set_coscheduled(self, f: impl Fn(&T, &T) -> bool + 'static) -> Self`
- `pub fn set_level_before(self, f: impl Fn(&T, &T) -> usize + 'static) -> Self`
- `pub fn set_restrict(self, f: impl Fn(&Map, &Set, &T, bool) -> LimitResult<AccessRestriction> + 'static) -> Self`

### `Flow` (struct) — `!Send + !Sync`

```rust
pub struct Flow<T = ()> { }
```

**Traits:** `impl<'a, T> IntoIterator for &'a Flow<T>`

- `pub fn ctx(&self) -> &Context`
- `pub fn foreach(&self, f: impl FnMut(Map, bool, &T) -> LimitResult<()>) -> LimitResult<()>`
- `pub fn iter(&self) -> impl Iterator<Item = (Map, bool, &T)>`
- `pub fn no_source(&self, must: bool) -> LimitResult<Map>`

## 8. Schedules, Scheduler & Tree Transforms

### `Schedule` (struct) — `!Send + !Sync`

```rust
pub struct Schedule();
```

**Traits:** `Clone`, `Debug`, `Display`, `From<&Schedule>`

- `pub fn align_params(self, model: impl Borrow<Space>) -> Self`
- `pub fn at(&self, path: impl IntoIterator<Item = usize>) -> ScheduleNode`
- `pub fn ctx(&self) -> &Context`
- `pub fn domain(&self) -> &UnionSet`
- `pub fn empty(parameter_space: Space) -> Self`
- `pub fn expand(self, contraction: impl Borrow<UnionPwMultiAff>, expansion: impl Borrow<Self>) -> ScheduleResult<Self>`
- `pub fn from_domain(domain: impl Borrow<UnionSet>) -> Self`
- `pub fn from_extension(extension: UnionMap) -> Self`
- `pub fn from_spec(domain: impl Borrow<UnionSet>, spec: ScheduleSpec) -> ScheduleResult<Self>`
- `pub fn gist_domain_params(self, context: impl Borrow<Set>) -> ScheduleResult<Self>`
- `pub fn insert_context(self, context: impl Borrow<Set>) -> ScheduleResult<Self>`
- `pub fn insert_guard(self, guard: impl Borrow<Set>) -> ScheduleResult<Self>`
- `pub fn insert_partial_schedule(self, partial: impl Borrow<MultiUnionPwAff>) -> ScheduleResult<Self>`
- `pub fn intersect_domain(self, domain: impl Borrow<UnionSet>) -> ScheduleResult<Self>`
- `pub fn map(&self) -> ScheduleResult<UnionMap>`
- `pub fn map_schedule_node_bottom_up(self, f: impl FnMut(ScheduleNode) -> ScheduleResult<ScheduleNode>) -> ScheduleResult<Self>`
- `pub fn plain_is_equal(&self, other: impl Borrow<Self>) -> ScheduleResult<bool>`
- `pub fn pullback_union_pw_multi_aff(self, mapping: impl Borrow<UnionPwMultiAff>) -> ScheduleResult<Self>`
- `pub fn read_from<R: BufRead>(ctx: &Context, reader: R) -> ParseResult<Self>`
- `pub fn read_from_str(ctx: &Context, input: &str) -> ParseResult<Self>`
- `pub fn root(&self) -> ScheduleNode`
- `pub fn sequence(self, other: impl Borrow<Self>) -> ScheduleResult<Self>`
- `pub fn set(self, other: impl Borrow<Self>) -> ScheduleResult<Self>`
- `pub fn strip_id_tokens(self) -> LimitResult<Self>`
- `pub fn to_str(&self) -> LimitResult<String>`
- `pub fn try_walk_top_down<B, E: From<LimitError>>(&self, f: impl FnMut(&ScheduleNode) -> Result<ControlFlow<B, Walk>, E>) -> Result<ControlFlow<B>, E>`
- `pub fn walk_top_down<B>(&self, f: impl FnMut(&ScheduleNode) -> ControlFlow<B, Walk>) -> ControlFlow<B>`

### `ScheduleNode` (struct) — `!Send + !Sync`

```rust
pub struct ScheduleNode();
```

**Traits:** `Clone`, `Debug`, `Display`, `From<&ScheduleNode>`

- `pub fn align_params(self, model: impl Borrow<Space>) -> Self`
- `pub fn ancestor(self, generation: usize) -> Self`
- `pub fn ancestors(&self) -> impl DoubleEndedIterator<Item = Self> + '_`
- `pub fn at(self, path: impl IntoIterator<Item = usize>) -> Self`
- `pub fn band_ast_build_options(&self) -> &UnionSet`
- `pub fn band_ast_isolate_option(&self) -> ScheduleResult<Set>`
- `pub fn band_gist(self, context: impl Borrow<UnionSet>) -> ScheduleResult<Self>`
- `pub fn band_is_permutable(&self) -> bool`
- `pub fn band_member_ast_loop_type(&self, position: usize) -> AstLoopType`
- `pub fn band_member_is_coincident(&self, position: usize) -> bool`
- `pub fn band_member_isolate_ast_loop_type(&self, position: usize) -> AstLoopType`
- `pub fn band_member_set_ast_loop_type(self, position: usize, loop_type: AstLoopType) -> Self`
- `pub fn band_member_set_coincident(self, position: usize, coincident: bool) -> Self`
- `pub fn band_member_set_isolate_ast_loop_type(self, position: usize, loop_type: AstLoopType) -> Self`
- `pub fn band_mod(self, factors: impl Borrow<MultiVal>) -> ScheduleResult<Self>`
- `pub fn band_n_member(&self) -> usize`
- `pub fn band_partial_schedule(&self) -> &MultiUnionPwAff`
- `pub fn band_partial_schedule_union_map(&self) -> ScheduleResult<UnionMap>`
- `pub fn band_scale(self, factors: impl Borrow<MultiVal>) -> ScheduleResult<Self>`
- `pub fn band_scale_down(self, factors: impl Borrow<MultiVal>) -> ScheduleResult<Self>`
- `pub fn band_set_ast_build_options(self, options: impl Borrow<UnionSet>) -> Self`
- `pub fn band_set_permutable(self, permutable: bool) -> Self`
- `pub fn band_shift(self, shift: impl Borrow<MultiUnionPwAff>) -> ScheduleResult<Self>`
- `pub fn band_sink(self) -> ScheduleResult<Self>`
- `pub fn band_space(&self) -> &Space`
- `pub fn band_split(self, position: usize) -> ScheduleResult<Self>`
- `pub fn band_tile(self, sizes: impl Borrow<MultiVal>) -> ScheduleResult<Self>`
- `pub fn child(self, index: usize) -> Self`
- `pub fn child_at(&self, index: usize) -> Self`
- `pub fn child_count(&self) -> usize`
- `pub fn child_position(&self) -> usize`
- `pub fn context_set(&self) -> &Set`
- `pub fn ctx(&self) -> &Context`
- `pub fn cut(self) -> ScheduleResult<Self>`
- `pub fn delete(self) -> ScheduleResult<Self>`
- `pub fn depth(&self) -> usize`
- `pub fn domain(&self) -> ScheduleResult<UnionSet>`
- `pub fn domain_set(&self) -> &UnionSet`
- `pub fn every_descendant(&self, f: impl FnMut(&Self) -> ScheduleResult<bool>) -> ScheduleResult<bool>`
- `pub fn expand(self, contraction: impl Borrow<UnionPwMultiAff>, expansion: impl Borrow<Schedule>) -> ScheduleResult<Self>`
- `pub fn expansion_contraction(&self) -> &UnionPwMultiAff`
- `pub fn expansion_expansion(&self) -> &UnionMap`
- `pub fn extension_map(&self) -> &UnionMap`
- `pub fn filter_set(&self) -> &UnionSet`
- `pub fn first_child(self) -> Self`
- `pub fn graft_after(self, graft: impl Borrow<Self>) -> ScheduleResult<Self>`
- `pub fn graft_before(self, graft: impl Borrow<Self>) -> ScheduleResult<Self>`
- `pub fn grandchild(self, first: usize, second: usize) -> Self`
- `pub fn grandparent(self) -> Self`
- `pub fn group(self, id: Id) -> ScheduleResult<Self>`
- `pub fn guard_set(&self) -> &Set`
- `pub fn has_next_sibling(&self) -> bool`
- `pub fn has_parent(&self) -> bool`
- `pub fn has_previous_sibling(&self) -> bool`
- `pub fn insert_context(self, context: impl Borrow<Set>) -> ScheduleResult<Self>`
- `pub fn insert_expansion(self, contraction: impl Borrow<UnionPwMultiAff>, expansion: impl Borrow<UnionMap>) -> Self`
- `pub fn insert_extension(self, extension: impl Borrow<UnionMap>) -> Self`
- `pub fn insert_filter(self, filter: impl Borrow<UnionSet>) -> ScheduleResult<Self>`
- `pub fn insert_guard(self, guard: impl Borrow<Set>) -> ScheduleResult<Self>`
- `pub fn insert_mark(self, mark: impl Borrow<Id>) -> ScheduleResult<Self>`
- `pub fn insert_partial_schedule(self, partial_schedule: impl Borrow<MultiUnionPwAff>) -> ScheduleResult<Self>`
- `pub fn insert_sequence(self, filters: impl IntoIterator<Item = UnionSet>) -> ScheduleResult<Self>`
- `pub fn insert_set(self, filters: impl IntoIterator<Item = UnionSet>) -> ScheduleResult<Self>`
- `pub fn is_equal(&self, other: impl Borrow<Self>) -> ScheduleResult<bool>`
- `pub fn is_subtree_anchored(&self) -> bool`
- `pub fn kind(&self) -> ScheduleNodeKind`
- `pub fn map_descendant_bottom_up(self, f: impl FnMut(Self) -> ScheduleResult<Self>) -> ScheduleResult<Self>`
- `pub fn mark_id(&self) -> &Id`
- `pub fn next_sibling(self) -> Self`
- `pub fn order_after(self, filter: impl Borrow<UnionSet>) -> ScheduleResult<Self>`
- `pub fn order_before(self, filter: impl Borrow<UnionSet>) -> ScheduleResult<Self>`
- `pub fn parent(self) -> Self`
- `pub fn parent_kind(&self) -> ScheduleNodeKind`
- `pub fn plain_is_equal(&self, other: impl Borrow<Self>) -> ScheduleResult<bool>`
- `pub fn prefix_schedule_multi_union_pw_aff(&self) -> ScheduleResult<MultiUnionPwAff>`
- `pub fn prefix_schedule_relation(&self) -> ScheduleResult<UnionMap>`
- `pub fn prefix_schedule_union_map(&self) -> ScheduleResult<UnionMap>`
- `pub fn prefix_schedule_union_pw_multi_aff(&self) -> ScheduleResult<UnionPwMultiAff>`
- `pub fn previous_sibling(self) -> Self`
- `pub fn pullback_union_pw_multi_aff(self, mapping: impl Borrow<UnionPwMultiAff>) -> ScheduleResult<Self>`
- `pub fn replace_with(self, replacement: &Self) -> Self`
- `pub fn root(self) -> Self`
- `pub fn same_position(&self, other: &ScheduleNode) -> bool`
- `pub fn schedule(&self) -> &Schedule`
- `pub fn schedule_depth(&self) -> LimitResult<usize>`
- `pub fn sequence_splice_child(self, position: usize) -> ScheduleResult<Self>`
- `pub fn sequence_splice_children(self) -> ScheduleResult<Self>`
- `pub fn shared_ancestor(&self, other: &Self) -> LimitResult<Self>`
- `pub fn strip_id_tokens(self) -> LimitResult<Self>`
- `pub fn subtree_contraction(&self) -> ScheduleResult<UnionPwMultiAff>`
- `pub fn subtree_expansion(&self) -> ScheduleResult<UnionMap>`
- `pub fn subtree_schedule_union_map(&self) -> ScheduleResult<UnionMap>`
- `pub fn to_str(&self) -> LimitResult<String>`
- `pub fn try_walk_top_down<B, E: From<LimitError>>(&self, f: impl FnMut(&ScheduleNode) -> Result<ControlFlow<B, Walk>, E>) -> Result<ControlFlow<B>, E>`
- `pub fn universe_domain(&self) -> ScheduleResult<UnionSet>`
- `pub fn view(&self) -> ScheduleNodeView<'_>`
- `pub fn walk_top_down<B>(&self, f: impl FnMut(&ScheduleNode) -> ControlFlow<B, Walk>) -> ControlFlow<B>`

### `ScheduleNodeKind` (enum)

```rust
pub enum ScheduleNodeKind { Band, Context, Domain, Expansion, Extension, Filter, Leaf, Guard, Mark, Sequence, Set, }
```

**Traits:** `Clone`, `Copy`, `Debug`, `Eq`, `Hash`, `PartialEq`

### `ScheduleNodeView` (enum)

```rust
pub enum ScheduleNodeView<'a> { Band { partial_schedule: &'a MultiUnionPwAff, permutable: bool, coincident: &'a [bool], ast_loop_types: &'a [AstLoopType], isolate_ast_loop_types: &'a [AstLoopType], ast_build_options: &'a UnionSet, }, Context(&'a Set), Domain(&'a UnionSet), Expansion { contraction: &'a UnionPwMultiAff, expansion: &'a UnionMap, }, Extension(&'a UnionMap), Filter(&'a UnionSet), Guard(&'a Set), Leaf, Mark(&'a Id), Sequence, Set, }
```

**Traits:** `impl<'a> Clone`, `impl<'a> Copy`, `impl<'a> Debug`

### `AstLoopType` (enum)

```rust
pub enum AstLoopType { Default, Atomic, Unroll, Separate, }
```

**Traits:** `Clone`, `Copy`, `Debug`, `Default`, `Eq`, `Hash`, `PartialEq`

### `ScheduleConstraintsData` (struct) — `!Send + !Sync`

```rust
pub struct ScheduleConstraintsData { pub domain: UnionSet, pub context: Set, pub validity: UnionMap, pub proximity: UnionMap, pub coincidence: UnionMap, pub condition: UnionMap, pub conditional_validity: UnionMap, }
```

**Traits:** `Clone`, `Debug`

- `pub fn on_domain(domain: impl Borrow<UnionSet>) -> Self`

### `ScheduleConstraints` (struct) — `!Send + !Sync`

```rust
pub struct ScheduleConstraints();
```

**Traits:** `Clone`, `Debug`, `Display`, `From<&ScheduleConstraints>`

- `pub fn align_params(self) -> Self`
- `pub fn apply(self, mapping: impl Borrow<UnionMap>) -> LimitResult<Self>`
- `pub fn coincidence(&self) -> &UnionMap`
- `pub fn compute_schedule(&self) -> ScheduleResult<Schedule>`
- `pub fn condition(&self) -> &UnionMap`
- `pub fn conditional_validity(&self) -> &UnionMap`
- `pub fn context(&self) -> &Set`
- `pub fn ctx(&self) -> &Context`
- `pub fn domain(&self) -> &UnionSet`
- `pub fn new(data: ScheduleConstraintsData) -> Self`
- `pub fn on_domain(domain: impl Borrow<UnionSet>) -> Self`
- `pub fn proximity(&self) -> &UnionMap`
- `pub fn read_from<R: BufRead>(ctx: &Context, reader: R) -> ParseResult<Self>`
- `pub fn read_from_str(ctx: &Context, input: &str) -> ParseResult<Self>`
- `pub fn set_coincidence(self, coincidence: impl Borrow<UnionMap>) -> Self`
- `pub fn set_condition(self, condition: impl Borrow<UnionMap>) -> Self`
- `pub fn set_conditional_validity(self, conditional_validity: impl Borrow<UnionMap>) -> Self`
- `pub fn set_conditional_validity_pair(self, condition: impl Borrow<UnionMap>, validity: impl Borrow<UnionMap>) -> Self`
- `pub fn set_context(self, context: impl Borrow<Set>) -> Self`
- `pub fn set_proximity(self, proximity: impl Borrow<UnionMap>) -> Self`
- `pub fn set_validity(self, validity: impl Borrow<UnionMap>) -> Self`
- `pub fn to_str(&self) -> LimitResult<String>`
- `pub fn validity(&self) -> &UnionMap`

### `BandSpec` (struct) — `!Send + !Sync`

```rust
pub struct BandSpec { pub permutable: bool, pub coincident: Vec<bool>, pub ast_loop_types: Vec<AstLoopType>, pub isolate_ast_loop_types: Vec<AstLoopType>, pub ast_build_options: Option<UnionSet>, }
```

**Traits:** `Clone`, `Default`

### `ScheduleSpec` (struct) — `!Send + !Sync`

```rust
pub struct ScheduleSpec();
```

**Traits:** `Clone`

- `pub fn band(partial: impl Borrow<MultiUnionPwAff>, child: Self) -> Self`
- `pub fn band_with_options(partial: impl Borrow<MultiUnionPwAff>, options: BandSpec, child: Self) -> Self`
- `pub fn context(context: impl Borrow<Set>, child: Self) -> Self`
- `pub fn expansion(contraction: impl Borrow<UnionPwMultiAff>, expansion: impl Borrow<UnionMap>, child: Self) -> Self`
- `pub fn extension(extension: impl Borrow<UnionMap>, child: Self) -> Self`
- `pub fn filter(filter: impl Borrow<UnionSet>, child: Self) -> Self`
- `pub fn guard(guard: impl Borrow<Set>, child: Self) -> Self`
- `pub fn leaf() -> Self`
- `pub fn mark(id: impl Borrow<Id>, child: Self) -> Self`
- `pub fn sequence(branches: impl IntoIterator<Item = (UnionSet, Self)>) -> Self`
- `pub fn set(branches: impl IntoIterator<Item = (UnionSet, Self)>) -> Self`

### `Walk` (enum)

```rust
pub enum Walk { Descend, SkipChildren, }
```

**Traits:** `Clone`, `Copy`, `Debug`, `Eq`, `PartialEq`

## 9. Polyhedral AST & Code Generation

### `AstBuild` (struct) — `!Send + !Sync`

```rust
pub struct AstBuild();
```

**Traits:** `Clone`, `Debug`, `From<&AstBuild>`

- `pub fn access_from_multi_pw_aff(&self, mapping: impl Borrow<MultiPwAff>) -> LimitResult<AstExpr>`
- `pub fn access_from_pw_multi_aff(&self, mapping: impl Borrow<PwMultiAff>) -> LimitResult<AstExpr>`
- `pub fn call_from_multi_pw_aff(&self, mapping: impl Borrow<MultiPwAff>) -> LimitResult<AstExpr>`
- `pub fn call_from_pw_multi_aff(&self, mapping: impl Borrow<PwMultiAff>) -> LimitResult<AstExpr>`
- `pub fn clear_at_each_domain(self) -> Self`
- `pub fn context(&self) -> &Set`
- `pub fn ctx(&self) -> &Context`
- `pub fn expr_from_pw_aff(&self, expression: impl Borrow<PwAff>) -> LimitResult<AstExpr>`
- `pub fn expr_from_pw_multi_aff(&self, mapping: impl Borrow<PwMultiAff>) -> LimitResult<AstExpr>`
- `pub fn expr_from_set(&self, set: impl Borrow<Set>) -> LimitResult<AstExpr>`
- `pub fn from_context(context: impl Borrow<Set>) -> Self`
- `pub fn iterators(&self) -> &[Id]`
- `pub fn new(ctx: &Context) -> Self`
- `pub fn node_from_schedule(&self, schedule: impl Borrow<Schedule>) -> CodegenResult<AstNode>`
- `pub fn node_from_schedule_map(&self, schedule: impl Borrow<UnionMap>) -> CodegenResult<AstNode>`
- `pub fn options(&self) -> &UnionMap`
- `pub fn restrict(self, set: impl Borrow<Set>) -> LimitResult<Self>`
- `pub fn schedule(&self) -> LimitResult<UnionMap>`
- `pub fn schedule_space(&self) -> LimitResult<Space>`
- `pub fn set_after_each_for(self, callback: impl Fn(AstNode, &AstBuild) -> CodegenResult<AstNode> + 'static) -> Self`
- `pub fn set_after_each_mark(self, callback: impl Fn(AstNode, &AstBuild) -> CodegenResult<AstNode> + 'static) -> Self`
- `pub fn set_at_each_domain(self, callback: impl Fn(AstNode, &AstBuild) -> CodegenResult<AstNode> + 'static) -> Self`
- `pub fn set_before_each_for(self, callback: impl Fn(&AstBuild) -> CodegenResult<Id> + 'static) -> Self`
- `pub fn set_before_each_mark(self, callback: impl Fn(&Id, &AstBuild) -> CodegenResult<()> + 'static) -> Self`
- `pub fn set_context(self, context: impl Borrow<Set>) -> Self`
- `pub fn set_create_leaf(self, callback: impl Fn(AstBuild) -> CodegenResult<AstNode> + 'static) -> Self`
- `pub fn set_iterators(self, iterators: impl IntoIterator<Item = Id>) -> Self`
- `pub fn set_options(self, options: impl Borrow<UnionMap>) -> Self`

### `AstNode` (struct) — `!Send + !Sync`

```rust
pub struct AstNode();
```

**Traits:** `Clone`, `Debug`, `Display`, `From<&AstNode>`

- `pub fn annotation(&self) -> Option<&Id>`
- `pub fn block_replace_child(self, position: usize, child: Self) -> Self`
- `pub fn ctx(&self) -> &Context`
- `pub fn degenerate_for(iterator: Id, init: AstExpr, body: Self) -> Self`
- `pub fn for_condition(&self) -> AstExpr`
- `pub fn for_increment(&self) -> AstExpr`
- `pub fn for_node(iterator: Id, init: AstExpr, condition: AstExpr, increment: AstExpr, body: Self) -> Self`
- `pub fn for_print<'a, S: Sink>(&self, printer: &'a mut Printer<S>, options: &AstPrintOptions) -> PrintResult<&'a mut Printer<S>>`
- `pub fn for_set_body(self, body: Self) -> Self`
- `pub fn if_node(condition: AstExpr, then_node: Self, else_node: Option<Self>) -> Self`
- `pub fn if_print<'a, S: Sink>(&self, printer: &'a mut Printer<S>, options: &AstPrintOptions) -> PrintResult<&'a mut Printer<S>>`
- `pub fn if_set_else(self, else_node: Option<Self>) -> Self`
- `pub fn kind(&self) -> AstNodeKind`
- `pub fn map_descendant_bottom_up(self, f: impl FnMut(Self) -> LimitResult<Self>) -> LimitResult<Self>`
- `pub fn mark(mark: Id, node: Self) -> Self`
- `pub fn mark_set_node(self, node: Self) -> Self`
- `pub fn ops(&self) -> impl Iterator<Item = AstOp> + use<>`
- `pub fn print<'a, S: Sink>(&self, printer: &'a mut Printer<S>, options: &AstPrintOptions) -> PrintResult<&'a mut Printer<S>>`
- `pub fn print_macros<'a, S: Sink>(&self, printer: &'a mut Printer<S>) -> PrintResult<&'a mut Printer<S>>`
- `pub fn read_from<R: BufRead>(ctx: &Context, reader: R) -> ParseResult<Self>`
- `pub fn read_from_str(ctx: &Context, input: &str) -> ParseResult<Self>`
- `pub fn set_annotation(self, annotation: Option<Id>) -> Self`
- `pub fn to_c_str(&self) -> PrintResult<String>`
- `pub fn to_str(&self) -> LimitResult<String>`
- `pub fn try_walk_top_down<B, E: From<LimitError>>(&self, f: impl FnMut(&AstNode) -> Result<ControlFlow<B, Walk>, E>) -> Result<ControlFlow<B>, E>`
- `pub fn user(expression: AstExpr) -> Self`
- `pub fn view(&self) -> AstNodeView<'_>`
- `pub fn walk_top_down<B>(&self, f: impl FnMut(&AstNode) -> ControlFlow<B, Walk>) -> ControlFlow<B>`

### `AstNodeKind` (enum)

```rust
pub enum AstNodeKind { Block, If, For, User, Mark, }
```

**Traits:** `Clone`, `Copy`, `Debug`, `Eq`, `Hash`, `PartialEq`

### `AstNodeView` (enum)

```rust
pub enum AstNodeView<'a> { Block { children: &'a [AstNode], }, If { guard: &'a AstExpr, then_node: &'a AstNode, else_node: Option<&'a AstNode>, }, For { iterator: &'a Id, init: &'a AstExpr, condition: Option<&'a AstExpr>, increment: Option<&'a AstExpr>, body: &'a AstNode, is_degenerate: bool, }, User { expr: &'a AstExpr, }, Mark { id: &'a Id, node: &'a AstNode, }, }
```

**Traits:** `impl<'a> Clone`, `impl<'a> Copy`, `impl<'a> Debug`

### `AstExpr` (struct) — `!Send + !Sync`

```rust
pub struct AstExpr();
```

**Traits:** `Clone`, `Debug`, `Display`, `From<&AstExpr>`

- `pub fn access(self, indices: impl IntoIterator<Item = Self>) -> Self`
- `pub fn add(self, other: impl Borrow<Self>) -> Self`
- `pub fn address_of(self) -> Self`
- `pub fn and(self, other: impl Borrow<Self>) -> Self`
- `pub fn and_then(self, other: impl Borrow<Self>) -> Self`
- `pub fn arguments(&self) -> Option<&[AstExpr]>`
- `pub fn call(self, arguments: impl IntoIterator<Item = Self>) -> Self`
- `pub fn ctx(&self) -> &Context`
- `pub fn div(self, other: impl Borrow<Self>) -> Self`
- `pub fn eq(self, other: impl Borrow<Self>) -> Self`
- `pub fn ge(self, other: impl Borrow<Self>) -> Self`
- `pub fn gt(self, other: impl Borrow<Self>) -> Self`
- `pub fn identifier(id: Id) -> Self`
- `pub fn identifier_id(&self) -> Option<&Id>`
- `pub fn integer(value: Val) -> Self`
- `pub fn integer_val(&self) -> Option<&Val>`
- `pub fn is_equal(&self, other: impl Borrow<Self>) -> bool`
- `pub fn kind(&self) -> AstExprKind`
- `pub fn le(self, other: impl Borrow<Self>) -> Self`
- `pub fn lt(self, other: impl Borrow<Self>) -> Self`
- `pub fn mul(self, other: impl Borrow<Self>) -> Self`
- `pub fn neg(self) -> Self`
- `pub fn op(&self) -> Option<AstOp>`
- `pub fn operation(op: AstOp, arguments: Vec<Self>) -> Self`
- `pub fn ops(&self) -> impl Iterator<Item = AstOp> + use<>`
- `pub fn or(self, other: impl Borrow<Self>) -> Self`
- `pub fn or_else(self, other: impl Borrow<Self>) -> Self`
- `pub fn pdiv_q(self, other: impl Borrow<Self>) -> Self`
- `pub fn pdiv_r(self, other: impl Borrow<Self>) -> Self`
- `pub fn print_macros<'a, S: Sink>(&self, printer: &'a mut Printer<S>) -> PrintResult<&'a mut Printer<S>>`
- `pub fn read_from<R: BufRead>(ctx: &Context, reader: R) -> ParseResult<Self>`
- `pub fn read_from_str(ctx: &Context, input: &str) -> ParseResult<Self>`
- `pub fn replace_argument(self, position: usize, argument: Self) -> Self`
- `pub fn sub(self, other: impl Borrow<Self>) -> Self`
- `pub fn substitute_ids(self, mapping: impl IntoIterator<Item = (Id, Self)>) -> Self`
- `pub fn to_c_str(&self) -> PrintResult<String>`
- `pub fn to_str(&self) -> LimitResult<String>`
- `pub fn view(&self) -> AstExprView<'_>`

### `AstExprKind` (enum)

```rust
pub enum AstExprKind { Integer, Identifier, Operation, }
```

**Traits:** `Clone`, `Copy`, `Debug`, `Eq`, `Hash`, `PartialEq`

### `AstExprView` (enum)

```rust
pub enum AstExprView<'a> { Integer(&'a Val), Identifier(&'a Id), Operation { op: AstOp, arguments: &'a [AstExpr], }, }
```

**Traits:** `impl<'a> Clone`, `impl<'a> Copy`, `impl<'a> Debug`

### `AstOp` (enum)

```rust
pub enum AstOp { And, AndThen, Or, OrElse, Max, Min, Minus, Add, Sub, Mul, Div, FloorDivQ, PositiveDivQ, PositiveDivR, ZeroDivR, Conditional, Select, Eq, Le, Lt, Ge, Gt, Call, Access, Member, AddressOf, }
```

**Traits:** `Clone`, `Copy`, `Debug`, `Eq`, `Hash`, `PartialEq`

### `AstPrintOptions` (struct) — `!Send + !Sync`

```rust
pub struct AstPrintOptions { }
```

**Traits:** `Clone`, `Debug`

- `pub fn ctx(&self) -> &Context`
- `pub fn new(ctx: &Context) -> Self`
- `pub fn set_print_for(self, callback: impl Fn(&mut DynPrinter<'_>, &AstPrintOptions, &AstNode) -> PrintResult<()> + 'static) -> Self`
- `pub fn set_print_user(self, callback: impl Fn(&mut DynPrinter<'_>, &AstPrintOptions, &AstNode) -> PrintResult<()> + 'static) -> Self`

## 10. Printing, Parsing & Streaming I/O

### `Printer` (struct) — `!Send + !Sync`

```rust
pub struct Printer<S = String> { }
```

**Traits:** `impl<S> Debug`

*impl<S: Sink> Printer<S>:*
- `pub fn ctx(&self) -> &Context`
- `pub fn end_line(&mut self) -> PrintResult<&mut Self>`
- `pub fn flush(&mut self) -> PrintResult<&mut Self>`
- `pub fn get_note(&self, id: &Id) -> Option<Id>`
- `pub fn has_note(&self, id: &Id) -> bool`
- `pub fn indent(&mut self, delta: i32) -> &mut Self`
- `pub fn indent_level(&self) -> usize`
- `pub fn output_format(&self) -> OutputFormat`
- `pub fn print_aff(&mut self, value: &Aff) -> PrintResult<&mut Self>`
- `pub fn print_ast_expr(&mut self, value: &AstExpr) -> PrintResult<&mut Self>`
- `pub fn print_ast_node(&mut self, value: &AstNode) -> PrintResult<&mut Self>`
- `pub fn print_ast_op_macro(&mut self, op: AstOp) -> PrintResult<&mut Self>`
- `pub fn print_basic_map(&mut self, value: &BasicMap) -> PrintResult<&mut Self>`
- `pub fn print_basic_set(&mut self, value: &BasicSet) -> PrintResult<&mut Self>`
- `pub fn print_constraint(&mut self, value: &Constraint) -> PrintResult<&mut Self>`
- `pub fn print_double(&mut self, value: f64) -> PrintResult<&mut Self>`
- `pub fn print_fixed_box(&mut self, value: &FixedBox) -> PrintResult<&mut Self>`
- `pub fn print_id(&mut self, value: &Id) -> PrintResult<&mut Self>`
- `pub fn print_int(&mut self, value: i32) -> PrintResult<&mut Self>`
- `pub fn print_int_vec(&mut self, value: &IntVec) -> PrintResult<&mut Self>`
- `pub fn print_local_space(&mut self, value: &LocalSpace) -> PrintResult<&mut Self>`
- `pub fn print_map(&mut self, value: &Map) -> PrintResult<&mut Self>`
- `pub fn print_map_space(&mut self, value: &MapSpace) -> PrintResult<&mut Self>`
- `pub fn print_multi_aff(&mut self, value: &MultiAff) -> PrintResult<&mut Self>`
- `pub fn print_multi_id(&mut self, value: &MultiId) -> PrintResult<&mut Self>`
- `pub fn print_multi_pw_aff(&mut self, value: &MultiPwAff) -> PrintResult<&mut Self>`
- `pub fn print_multi_union_pw_aff(&mut self, value: &MultiUnionPwAff) -> PrintResult<&mut Self>`
- `pub fn print_multi_val(&mut self, value: &MultiVal) -> PrintResult<&mut Self>`
- `pub fn print_point(&mut self, value: &Point) -> PrintResult<&mut Self>`
- `pub fn print_pw_aff(&mut self, value: &PwAff) -> PrintResult<&mut Self>`
- `pub fn print_pw_multi_aff(&mut self, value: &PwMultiAff) -> PrintResult<&mut Self>`
- `pub fn print_pw_qpolynomial(&mut self, value: &PwQPolynomial) -> PrintResult<&mut Self>`
- `pub fn print_pw_qpolynomial_fold(&mut self, value: &PwQPolynomialFold) -> PrintResult<&mut Self>`
- `pub fn print_qpolynomial(&mut self, value: &QPolynomial) -> PrintResult<&mut Self>`
- `pub fn print_qpolynomial_fold(&mut self, value: &QPolynomialFold) -> PrintResult<&mut Self>`
- `pub fn print_schedule(&mut self, value: &Schedule) -> PrintResult<&mut Self>`
- `pub fn print_schedule_constraints(&mut self, value: &ScheduleConstraints) -> PrintResult<&mut Self>`
- `pub fn print_schedule_node(&mut self, value: &ScheduleNode) -> PrintResult<&mut Self>`
- `pub fn print_set(&mut self, value: &Set) -> PrintResult<&mut Self>`
- `pub fn print_set_space(&mut self, value: &SetSpace) -> PrintResult<&mut Self>`
- `pub fn print_space(&mut self, value: &Space) -> PrintResult<&mut Self>`
- `pub fn print_str(&mut self, value: &str) -> PrintResult<&mut Self>`
- `pub fn print_term(&mut self, value: &Term) -> PrintResult<&mut Self>`
- `pub fn print_union_access_info(&mut self, value: &UnionAccessInfo) -> PrintResult<&mut Self>`
- `pub fn print_union_flow(&mut self, value: &UnionFlow) -> PrintResult<&mut Self>`
- `pub fn print_union_map(&mut self, value: &UnionMap) -> PrintResult<&mut Self>`
- `pub fn print_union_pw_aff(&mut self, value: &UnionPwAff) -> PrintResult<&mut Self>`
- `pub fn print_union_pw_multi_aff(&mut self, value: &UnionPwMultiAff) -> PrintResult<&mut Self>`
- `pub fn print_union_pw_qpolynomial(&mut self, value: &UnionPwQPolynomial) -> PrintResult<&mut Self>`
- `pub fn print_union_pw_qpolynomial_fold(&mut self, value: &UnionPwQPolynomialFold) -> PrintResult<&mut Self>`
- `pub fn print_union_set(&mut self, value: &UnionSet) -> PrintResult<&mut Self>`
- `pub fn print_val(&mut self, value: &Val) -> PrintResult<&mut Self>`
- `pub fn print_vec(&mut self, value: &IntVec) -> PrintResult<&mut Self>`
- `pub fn set_ast_op_print_name(&mut self, op: AstOp, name: impl Into<String>) -> &mut Self`
- `pub fn set_indent(&mut self, indent: usize) -> &mut Self`
- `pub fn set_indent_prefix(&mut self, prefix: Option<&str>) -> &mut Self`
- `pub fn set_int_width(&mut self, width: usize) -> &mut Self`
- `pub fn set_note(&mut self, id: Id, note: Id) -> &mut Self`
- `pub fn set_output_format(&mut self, format: OutputFormat) -> &mut Self`
- `pub fn set_prefix(&mut self, prefix: Option<&str>) -> &mut Self`
- `pub fn set_suffix(&mut self, suffix: Option<&str>) -> &mut Self`
- `pub fn set_yaml_style(&mut self, style: YamlStyle) -> &mut Self`
- `pub fn start_line(&mut self) -> PrintResult<&mut Self>`
- `pub fn yaml_end_mapping(&mut self) -> PrintResult<&mut Self>`
- `pub fn yaml_end_sequence(&mut self) -> PrintResult<&mut Self>`
- `pub fn yaml_next(&mut self) -> PrintResult<&mut Self>`
- `pub fn yaml_start_mapping(&mut self) -> PrintResult<&mut Self>`
- `pub fn yaml_start_sequence(&mut self) -> PrintResult<&mut Self>`
- `pub fn yaml_style(&self) -> YamlStyle`
*impl Printer<String>:*
- `pub fn as_str(&self) -> &str`
- `pub fn get_str(&self) -> String`
- `pub fn into_string(self) -> String`
- `pub fn to_str(ctx: &Context) -> Self`
- `pub fn to_writer<W: Write>(ctx: &Context, writer: W) -> Printer<IoWriter<W>>`
*impl<W> Printer<IoWriter<W>>:*
- `pub fn into_writer(self) -> W`
- `pub fn writer(&self) -> &W`
- `pub fn writer_mut(&mut self) -> &mut W`

### `IoWriter` (struct) — `Send + Sync`

```rust
pub struct IoWriter<W>();
```

### `DynPrinter` (type)

```rust
pub type DynPrinter<'a> = Printer<&'a mut dyn Sink>;
```

### `OutputFormat` (enum)

```rust
pub enum OutputFormat { Isl, Polylib, PolylibConstraints, Omega, C, Latex, ExtPolylib, }
```

**Traits:** `Clone`, `Copy`, `Debug`, `Default`, `Eq`, `PartialEq`

### `YamlStyle` (enum)

```rust
pub enum YamlStyle { Block, Flow, }
```

**Traits:** `Clone`, `Copy`, `Debug`, `Default`, `Eq`, `PartialEq`

### `Stream` (struct) — `!Send + !Sync`

```rust
pub struct Stream<'a> { }
```

*impl Stream<'_>:*
- `pub fn read_aff(&mut self) -> ParseResult<Aff>`
- `pub fn read_ast_expr(&mut self) -> ParseResult<AstExpr>`
- `pub fn read_ast_node(&mut self) -> ParseResult<AstNode>`
- `pub fn read_basic_map(&mut self) -> ParseResult<BasicMap>`
- `pub fn read_basic_set(&mut self) -> ParseResult<BasicSet>`
- `pub fn read_fixed_box(&mut self) -> ParseResult<FixedBox>`
- `pub fn read_id(&mut self) -> ParseResult<Id>`
- `pub fn read_int_vec(&mut self) -> ParseResult<IntVec>`
- `pub fn read_map(&mut self) -> ParseResult<Map>`
- `pub fn read_multi_aff(&mut self) -> ParseResult<MultiAff>`
- `pub fn read_multi_id(&mut self) -> ParseResult<MultiId>`
- `pub fn read_multi_pw_aff(&mut self) -> ParseResult<MultiPwAff>`
- `pub fn read_multi_union_pw_aff(&mut self) -> ParseResult<MultiUnionPwAff>`
- `pub fn read_multi_val(&mut self) -> ParseResult<MultiVal>`
- `pub fn read_obj(&mut self) -> ParseResult<StreamObj>`
- `pub fn read_point(&mut self) -> ParseResult<Point>`
- `pub fn read_pw_aff(&mut self) -> ParseResult<PwAff>`
- `pub fn read_pw_multi_aff(&mut self) -> ParseResult<PwMultiAff>`
- `pub fn read_pw_qpolynomial(&mut self) -> ParseResult<PwQPolynomial>`
- `pub fn read_pw_qpolynomial_fold(&mut self) -> ParseResult<PwQPolynomialFold>`
- `pub fn read_qpolynomial(&mut self) -> ParseResult<QPolynomial>`
- `pub fn read_qpolynomial_fold(&mut self) -> ParseResult<QPolynomialFold>`
- `pub fn read_schedule(&mut self) -> ParseResult<Schedule>`
- `pub fn read_schedule_constraints(&mut self) -> ParseResult<ScheduleConstraints>`
- `pub fn read_set(&mut self) -> ParseResult<Set>`
- `pub fn read_space(&mut self) -> ParseResult<Space>`
- `pub fn read_union_access_info(&mut self) -> ParseResult<UnionAccessInfo>`
- `pub fn read_union_map(&mut self) -> ParseResult<UnionMap>`
- `pub fn read_union_pw_aff(&mut self) -> ParseResult<UnionPwAff>`
- `pub fn read_union_pw_multi_aff(&mut self) -> ParseResult<UnionPwMultiAff>`
- `pub fn read_union_pw_qpolynomial(&mut self) -> ParseResult<UnionPwQPolynomial>`
- `pub fn read_union_pw_qpolynomial_fold(&mut self) -> ParseResult<UnionPwQPolynomialFold>`
- `pub fn read_union_set(&mut self) -> ParseResult<UnionSet>`
- `pub fn read_val(&mut self) -> ParseResult<Val>`
- `pub fn yaml_next(&mut self) -> ParseResult<bool>`
- `pub fn yaml_read_end_mapping(&mut self) -> ParseResult<()>`
- `pub fn yaml_read_end_sequence(&mut self) -> ParseResult<()>`
- `pub fn yaml_read_start_mapping(&mut self) -> ParseResult<()>`
- `pub fn yaml_read_start_sequence(&mut self) -> ParseResult<()>`
*impl<'a> Stream<'a>:*
- `pub fn ctx(&self) -> &Context`
- `pub fn eat(&mut self, kind: TokenKind) -> ParseResult<()>`
- `pub fn eat_if_available(&mut self, kind: TokenKind) -> ParseResult<bool>`
- `pub fn flush_tokens(&mut self)`
- `pub fn is_empty(&mut self) -> ParseResult<bool>`
- `pub fn new_buf_read<R: BufRead + 'a>(ctx: &Context, reader: R) -> Self`
- `pub fn new_reader<R: Read + 'a>(ctx: &Context, reader: R) -> Self`
- `pub fn new_str(ctx: &Context, input: &'a str) -> Self`
- `pub fn next_token(&mut self) -> ParseResult<Option<Token>>`
- `pub fn next_token_is(&mut self, kind: TokenKind) -> ParseResult<bool>`
- `pub fn next_token_on_same_line(&mut self) -> ParseResult<Option<Token>>`
- `pub fn push_token(&mut self, token: Token)`
- `pub fn read_ident_if_available(&mut self) -> ParseResult<Option<String>>`
- `pub fn register_keyword(&mut self, name: &str) -> TokenKind`
- `pub fn skip_line(&mut self) -> ParseResult<bool>`

### `StreamObj` (enum)

```rust
#[non_exhaustive] pub enum StreamObj { Val(Val), Set(Set), Map(Map), UnionSet(UnionSet), UnionMap(UnionMap), PwMultiAff(PwMultiAff), Schedule(Schedule), PwQPolynomial(PwQPolynomial), UnionPwQPolynomial(UnionPwQPolynomial), PwQPolynomialFold(PwQPolynomialFold), UnionPwQPolynomialFold(UnionPwQPolynomialFold), }
```

**Traits:** `Debug`

### `Token` (struct) — `Send + Sync`

```rust
pub struct Token { }
```

**Traits:** `Clone`, `Debug`

- `pub fn as_str(&self) -> Option<&str>`
- `pub fn col(&self) -> usize`
- `pub fn has_str(&self) -> bool`
- `pub fn is_keyword(&self) -> bool`
- `pub fn kind(&self) -> TokenKind`
- `pub fn line(&self) -> usize`
- `pub fn offset(&self) -> usize`
- `pub fn on_new_line(&self) -> bool`
- `pub fn val(&self, ctx: &Context) -> ParseResult<Val>`

### `TokenKind` (enum)

```rust
pub enum TokenKind { Char(char), Unknown, Value, Ident, String, Ge, Le, Gt, Lt, Ne, EqEq, LexGe, LexLe, LexGt, LexLt, To, And, Or, Exists, Not, Def, Infty, Nan, Min, Max, Rat, True, False, Ceild, Floord, Mod, Ceil, Floor, Implies, IntDiv, Keyword(u32), }
```

**Traits:** `Clone`, `Copy`, `Debug`, `Eq`, `Hash`, `PartialEq`
