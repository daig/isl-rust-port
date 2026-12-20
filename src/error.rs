use crate::OutputFormat;
use core::fmt;

/// Interruptions reported by checked operations.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum LimitError {
    Aborted,
    QuotaExceeded { max_operations: u64 },
}

pub type LimitResult<T> = Result<T, LimitError>;

impl fmt::Display for LimitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Aborted => f.write_str("context is aborted"),
            Self::QuotaExceeded { max_operations } => {
                write!(f, "operation quota of {max_operations} exceeded")
            }
        }
    }
}

impl std::error::Error for LimitError {}

/// Lexicographic optimization can have an unbounded optimum.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum LexOptError {
    Limit(LimitError),
    Unbounded,
}

impl fmt::Display for LexOptError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Limit(e) => e.fmt(f),
            Self::Unbounded => f.write_str("unbounded lexicographic optimum"),
        }
    }
}

impl std::error::Error for LexOptError {}

impl From<LimitError> for LexOptError {
    fn from(e: LimitError) -> Self {
        Self::Limit(e)
    }
}

/// Only bounded sets can be scanned.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum ScanError {
    Limit(LimitError),
    Unbounded,
}

impl fmt::Display for ScanError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Limit(e) => e.fmt(f),
            Self::Unbounded => f.write_str("unbounded scan"),
        }
    }
}

impl std::error::Error for ScanError {}

impl From<LimitError> for ScanError {
    fn from(e: LimitError) -> Self {
        Self::Limit(e)
    }
}

/// Algebraic failure categories for integer matrix operations.

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum MatrixError {
    Singular,
    RankDeficient,
    NonPrimitive,
    Limit(LimitError),
}

impl fmt::Display for MatrixError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Limit(e) => e.fmt(f),
            Self::Singular => f.write_str("matrix is singular"),
            Self::RankDeficient => f.write_str("matrix is rank-deficient"),
            Self::NonPrimitive => f.write_str("matrix prefix is full-rank but non-primitive"),
        }
    }
}

impl std::error::Error for MatrixError {}

impl From<LimitError> for MatrixError {
    fn from(e: LimitError) -> Self {
        Self::Limit(e)
    }
}

/// Failures while reading an isl object.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ParseError {
    Syntax {
        message: String,
        offset: Option<usize>,
    },
    Io(String),
    DisabledFeature(&'static str),
    Limit(LimitError),
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Limit(e) => e.fmt(f),
            Self::Syntax {
                message,
                offset: Some(i),
            } => write!(f, "parse error at byte {i}: {message}"),
            Self::Syntax {
                message,
                offset: None,
            } => write!(f, "parse error: {message}"),
            Self::Io(s) => f.write_str(s),
            Self::DisabledFeature(s) => write!(f, "disabled feature: {s}"),
        }
    }
}

impl std::error::Error for ParseError {}

impl From<LimitError> for ParseError {
    fn from(e: LimitError) -> Self {
        Self::Limit(e)
    }
}

/// Failures while writing an isl object.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PrintError {
    UnnamedIdentifier,
    Io(String),
    UnsupportedFormat {
        format: OutputFormat,
        object: &'static str,
    },
    InvalidYamlState(&'static str),
    Callback(String),
    Limit(LimitError),
}

impl fmt::Display for PrintError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Limit(e) => e.fmt(f),
            Self::Io(s) | Self::Callback(s) => f.write_str(s),
            Self::UnnamedIdentifier => f.write_str("C AST identifier has no name"),
            Self::InvalidYamlState(s) => f.write_str(s),
            Self::UnsupportedFormat { format, object } => {
                write!(f, "unsupported {format:?} format for {object}")
            }
        }
    }
}

impl std::error::Error for PrintError {}

impl From<LimitError> for PrintError {
    fn from(e: LimitError) -> Self {
        Self::Limit(e)
    }
}

/// Failures while constructing or transforming a schedule.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ScheduleError {
    CannotCarryDependences,
    DomainRootRequired,
    AnchoredBandDelete,
    AnchoredBandInsert,
    AnchoredBandTransform,
    NonDisjointDomains,
    AnchoredDomainGraft,
    ExpansionPullback,
    ExtendedTreeGrouping,
    ExtensionSubtreeSchedule,
    GroupAlreadyPresent,
    GroupOutsideDomain,
    GroupOutsideExpansion,
    GroupLocalParameter,
    InvalidSpec(String),
    Limit(LimitError),
}

impl fmt::Display for ScheduleError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Limit(e) => e.fmt(f),
            Self::InvalidSpec(s) => f.write_str(s),
            Self::CannotCarryDependences => f.write_str("unable to carry dependences"),
            Self::DomainRootRequired => f.write_str("root node not a domain node"),
            Self::AnchoredBandDelete => {
                f.write_str("cannot delete band node with anchored subtree")
            }
            Self::AnchoredBandInsert => f.write_str("cannot insert band node in anchored subtree"),
            Self::AnchoredBandTransform => {
                f.write_str("cannot transform band node with anchored subtree")
            }
            Self::NonDisjointDomains => f.write_str("schedule domains not disjoint"),
            Self::AnchoredDomainGraft => f.write_str("cannot graft anchored tree with domain root"),
            Self::ExpansionPullback => f.write_str("cannot pullback expansion node"),
            Self::ExtendedTreeGrouping => f.write_str("grouping not allowed in extended tree"),
            Self::ExtensionSubtreeSchedule => {
                f.write_str("cannot construct subtree schedule of tree with extension nodes")
            }
            Self::GroupAlreadyPresent => f.write_str("group instances already reach node"),
            Self::GroupOutsideDomain => {
                f.write_str("grouped domain should be part of outer domain")
            }
            Self::GroupOutsideExpansion => {
                f.write_str("grouped domain should be part of outer expansion domain")
            }
            Self::GroupLocalParameter => {
                f.write_str("grouping above context uses a local parameter")
            }
        }
    }
}

impl std::error::Error for ScheduleError {}

impl From<LimitError> for ScheduleError {
    fn from(e: LimitError) -> Self {
        Self::Limit(e)
    }
}

/// Failures during AST generation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CodegenError {
    CyclicOverlappingRegions,
    Callback(String),
    Limit(LimitError),
}

impl fmt::Display for CodegenError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Limit(e) => e.fmt(f),
            Self::Callback(s) => f.write_str(s),
            Self::CyclicOverlappingRegions => f.write_str("cyclic overlapping regions"),
        }
    }
}

impl std::error::Error for CodegenError {}

impl From<LimitError> for CodegenError {
    fn from(e: LimitError) -> Self {
        Self::Limit(e)
    }
}

/// Errors from operations spanning multiple subsystems.
#[non_exhaustive]
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum IslError {
    Limit(LimitError),
    LexOpt(LexOptError),
    Scan(ScanError),
    Parse(ParseError),
    Print(PrintError),
    Matrix(MatrixError),
    Schedule(ScheduleError),
    Codegen(CodegenError),
}

pub type IslResult<T> = Result<T, IslError>;

impl fmt::Display for IslError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Limit(e) => e.fmt(f),
            Self::LexOpt(e) => e.fmt(f),
            Self::Scan(e) => e.fmt(f),
            Self::Matrix(e) => e.fmt(f),
            Self::Parse(e) => e.fmt(f),
            Self::Print(e) => e.fmt(f),
            Self::Schedule(e) => e.fmt(f),
            Self::Codegen(e) => e.fmt(f),
        }
    }
}

impl std::error::Error for IslError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Limit(e) => Some(e),
            Self::LexOpt(e) => Some(e),
            Self::Scan(e) => Some(e),
            Self::Matrix(e) => Some(e),
            Self::Parse(e) => Some(e),
            Self::Print(e) => Some(e),
            Self::Schedule(e) => Some(e),
            Self::Codegen(e) => Some(e),
        }
    }
}

impl From<LimitError> for IslError {
    fn from(e: LimitError) -> Self {
        Self::Limit(e)
    }
}

impl From<LexOptError> for IslError {
    fn from(e: LexOptError) -> Self {
        Self::LexOpt(e)
    }
}

impl From<ScanError> for IslError {
    fn from(e: ScanError) -> Self {
        Self::Scan(e)
    }
}

impl From<MatrixError> for IslError {
    fn from(e: MatrixError) -> Self {
        Self::Matrix(e)
    }
}

impl From<ParseError> for IslError {
    fn from(e: ParseError) -> Self {
        Self::Parse(e)
    }
}

impl From<PrintError> for IslError {
    fn from(e: PrintError) -> Self {
        Self::Print(e)
    }
}

impl From<ScheduleError> for IslError {
    fn from(e: ScheduleError) -> Self {
        Self::Schedule(e)
    }
}

impl From<CodegenError> for IslError {
    fn from(e: CodegenError) -> Self {
        Self::Codegen(e)
    }
}

impl LexOptError {
    pub(crate) fn bounded(self) -> LimitError {
        match self {
            Self::Limit(e) => e,
            Self::Unbounded => unreachable!("expected bounded optimum"),
        }
    }
}

impl MatrixError {
    pub(crate) fn full_rank(self) -> LimitError {
        match self {
            Self::Limit(e) => e,
            _ => panic!("matrix invariant failed: {self}"),
        }
    }
}

pub type ParseResult<T> = Result<T, ParseError>;

pub type PrintResult<T> = Result<T, PrintError>;

pub type ScheduleResult<T> = Result<T, ScheduleError>;

pub type CodegenResult<T> = Result<T, CodegenError>;

impl ScheduleError {
    #[track_caller]
    pub(crate) fn limit(self) -> LimitError {
        match self {
            Self::Limit(e) => e,
            _ => panic!("invalid schedule: {self}"),
        }
    }
}
impl ScanError {
    pub(crate) fn bounded(self) -> LimitError {
        match self {
            Self::Limit(e) => e,
            Self::Unbounded => panic!("expected a bounded domain"),
        }
    }
}
