use crate::ctx::ParseError;
use rug::Integer;
use rug::ops::{DivRounding, RemRounding};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum ParsedExpr {
    Const(Integer),
    Var(String),
    Add(Box<ParsedExpr>, Box<ParsedExpr>),
    Sub(Box<ParsedExpr>, Box<ParsedExpr>),
    Mul(Box<ParsedExpr>, Box<ParsedExpr>),
    ExactDiv(Box<ParsedExpr>, Box<ParsedExpr>),
    FloorDiv(Box<ParsedExpr>, Box<ParsedExpr>),
    Mod(Box<ParsedExpr>, Box<ParsedExpr>),
    Min(Vec<ParsedExpr>),
    Max(Vec<ParsedExpr>),
    Wildcard,
    NaN,
    Neg(Box<ParsedExpr>),
}

impl ParsedExpr {
    pub(crate) fn integer(value: impl Into<Integer>) -> Self {
        Self::Const(value.into())
    }

    pub(crate) fn var(name: impl Into<String>) -> Self {
        Self::Var(name.into())
    }

    pub(crate) fn substitute(&self, replacements: &BTreeMap<String, ParsedExpr>) -> Self {
        match self {
            ParsedExpr::Const(_) => self.clone(),
            ParsedExpr::Var(name) => replacements
                .get(name)
                .cloned()
                .unwrap_or_else(|| self.clone()),
            ParsedExpr::Add(left, right) => ParsedExpr::Add(
                Box::new(left.substitute(replacements)),
                Box::new(right.substitute(replacements)),
            ),
            ParsedExpr::Sub(left, right) => ParsedExpr::Sub(
                Box::new(left.substitute(replacements)),
                Box::new(right.substitute(replacements)),
            ),
            ParsedExpr::Mul(left, right) => ParsedExpr::Mul(
                Box::new(left.substitute(replacements)),
                Box::new(right.substitute(replacements)),
            ),
            ParsedExpr::ExactDiv(left, right) => ParsedExpr::ExactDiv(
                Box::new(left.substitute(replacements)),
                Box::new(right.substitute(replacements)),
            ),
            ParsedExpr::FloorDiv(left, right) => ParsedExpr::FloorDiv(
                Box::new(left.substitute(replacements)),
                Box::new(right.substitute(replacements)),
            ),
            ParsedExpr::Mod(left, right) => ParsedExpr::Mod(
                Box::new(left.substitute(replacements)),
                Box::new(right.substitute(replacements)),
            ),
            ParsedExpr::Min(values) => ParsedExpr::Min(
                values
                    .iter()
                    .map(|value| value.substitute(replacements))
                    .collect(),
            ),
            ParsedExpr::Max(values) => ParsedExpr::Max(
                values
                    .iter()
                    .map(|value| value.substitute(replacements))
                    .collect(),
            ),
            ParsedExpr::NaN => ParsedExpr::NaN,
            ParsedExpr::Wildcard => ParsedExpr::Wildcard,
            ParsedExpr::Neg(value) => ParsedExpr::Neg(Box::new(value.substitute(replacements))),
        }
        .simplify()
    }

    pub(crate) fn rename(&self, replacements: &BTreeMap<String, String>) -> Self {
        let expressions = replacements
            .iter()
            .map(|(from, to)| (from.clone(), ParsedExpr::Var(to.clone())))
            .collect();
        self.substitute(&expressions)
    }

    pub(crate) fn simplify(self) -> Self {
        match self {
            ParsedExpr::Add(left, right) => {
                let left = left.simplify();
                let right = right.simplify();
                match (&left, &right) {
                    (ParsedExpr::Const(left), ParsedExpr::Const(right)) => {
                        ParsedExpr::Const((left + right).into())
                    }
                    (ParsedExpr::Const(value), _) if value == &0 => right,
                    (_, ParsedExpr::Const(value)) if value == &0 => left,
                    _ => ParsedExpr::Add(Box::new(left), Box::new(right)),
                }
            }
            ParsedExpr::Sub(left, right) => {
                let left = left.simplify();
                let right = right.simplify();
                match (&left, &right) {
                    (ParsedExpr::Const(left), ParsedExpr::Const(right)) => {
                        ParsedExpr::Const((left - right).into())
                    }
                    (_, ParsedExpr::Const(value)) if value == &0 => left,
                    (ParsedExpr::Const(value), _) if value == &0 => {
                        ParsedExpr::Neg(Box::new(right)).simplify()
                    }
                    _ if left == right => ParsedExpr::integer(0),
                    _ => ParsedExpr::Sub(Box::new(left), Box::new(right)),
                }
            }
            ParsedExpr::Mul(left, right) => {
                let left = left.simplify();
                let right = right.simplify();
                match (&left, &right) {
                    (ParsedExpr::Const(left), ParsedExpr::Const(right)) => {
                        ParsedExpr::Const((left * right).into())
                    }
                    (ParsedExpr::Const(value), _) | (_, ParsedExpr::Const(value))
                        if value == &0 =>
                    {
                        ParsedExpr::integer(0)
                    }
                    (ParsedExpr::Const(scale), ParsedExpr::FloorDiv(numerator, denominator))
                        if matches!(
                            denominator.as_ref(),
                            ParsedExpr::Const(divisor) if divisor == scale && divisor > &0
                        ) =>
                    {
                        ParsedExpr::Sub(
                            Box::new(numerator.as_ref().clone()),
                            Box::new(
                                ParsedExpr::Mod(numerator.clone(), denominator.clone()).simplify(),
                            ),
                        )
                        .simplify()
                    }
                    (ParsedExpr::FloorDiv(numerator, denominator), ParsedExpr::Const(scale))
                        if matches!(
                            denominator.as_ref(),
                            ParsedExpr::Const(divisor) if divisor == scale && divisor > &0
                        ) =>
                    {
                        ParsedExpr::Sub(
                            Box::new(numerator.as_ref().clone()),
                            Box::new(
                                ParsedExpr::Mod(numerator.clone(), denominator.clone()).simplify(),
                            ),
                        )
                        .simplify()
                    }
                    (ParsedExpr::Const(value), _) if value == &1 => right,
                    (_, ParsedExpr::Const(value)) if value == &1 => left,
                    _ => ParsedExpr::Mul(Box::new(left), Box::new(right)),
                }
            }
            ParsedExpr::Neg(value) => {
                let value = value.simplify();
                match value {
                    ParsedExpr::Const(value) => ParsedExpr::Const(-value),
                    ParsedExpr::Neg(value) => *value,
                    ParsedExpr::Sub(left, right) => ParsedExpr::Sub(right, left).simplify(),
                    value => ParsedExpr::Neg(Box::new(value)),
                }
            }
            ParsedExpr::ExactDiv(left, right) => {
                let left = left.simplify();
                let right = right.simplify();
                match (&left, &right) {
                    (_, ParsedExpr::Const(value)) if value == &1 => left,
                    (ParsedExpr::Const(numerator), ParsedExpr::Const(denominator))
                        if denominator != &0 && numerator.is_divisible(denominator) =>
                    {
                        ParsedExpr::Const(numerator.clone() / denominator)
                    }
                    _ => ParsedExpr::ExactDiv(Box::new(left), Box::new(right)),
                }
            }
            ParsedExpr::FloorDiv(left, right) => {
                let left = left.simplify();
                let right = right.simplify();
                match (&left, &right) {
                    (_, ParsedExpr::Const(value)) if value == &1 => left,
                    (ParsedExpr::Mul(factor, value), ParsedExpr::Const(divisor))
                        if divisor != &0
                            && matches!(
                                factor.as_ref(),
                                ParsedExpr::Const(factor) if factor == divisor
                            ) =>
                    {
                        value.as_ref().clone()
                    }
                    (ParsedExpr::Mul(value, factor), ParsedExpr::Const(divisor))
                        if divisor != &0
                            && matches!(
                                factor.as_ref(),
                                ParsedExpr::Const(factor) if factor == divisor
                            ) =>
                    {
                        value.as_ref().clone()
                    }
                    (ParsedExpr::Const(numerator), ParsedExpr::Const(denominator))
                        if denominator != &0 =>
                    {
                        ParsedExpr::Const(numerator.clone().div_floor(denominator))
                    }
                    _ => ParsedExpr::FloorDiv(Box::new(left), Box::new(right)),
                }
            }
            ParsedExpr::Mod(left, right) => {
                let left = left.simplify();
                let right = right.simplify();
                match (&left, &right) {
                    (_, ParsedExpr::Const(value)) if value == &1 || value == &-1 => {
                        ParsedExpr::integer(0)
                    }
                    (ParsedExpr::Const(dividend), ParsedExpr::Const(divisor)) if divisor != &0 => {
                        ParsedExpr::Const(dividend.clone().rem_euc(divisor))
                    }
                    _ => ParsedExpr::Mod(Box::new(left), Box::new(right)),
                }
            }
            ParsedExpr::Min(values) => simplify_extrema(values, true),
            ParsedExpr::Max(values) => simplify_extrema(values, false),
            value => value,
        }
    }

    pub(crate) fn variables(&self, output: &mut BTreeSet<String>) {
        match self {
            ParsedExpr::NaN | ParsedExpr::Wildcard => {}
            ParsedExpr::Const(_) => {}
            ParsedExpr::Var(name) => {
                output.insert(name.clone());
            }
            ParsedExpr::Add(left, right)
            | ParsedExpr::Sub(left, right)
            | ParsedExpr::Mul(left, right)
            | ParsedExpr::ExactDiv(left, right)
            | ParsedExpr::FloorDiv(left, right)
            | ParsedExpr::Mod(left, right) => {
                left.variables(output);
                right.variables(output);
            }
            ParsedExpr::Min(values) | ParsedExpr::Max(values) => {
                for value in values {
                    value.variables(output);
                }
            }
            ParsedExpr::Neg(value) => value.variables(output),
        }
    }

    pub(crate) fn contains_variable(&self, name: &str) -> bool {
        let mut variables = BTreeSet::new();
        self.variables(&mut variables);
        variables.contains(name)
    }

    pub(crate) fn linear_split(&self, name: &str) -> Option<(Integer, ParsedExpr)> {
        match self {
            ParsedExpr::Const(_) => Some((Integer::from(0), self.clone())),
            ParsedExpr::Var(variable) if variable == name => {
                Some((Integer::from(1), ParsedExpr::integer(0)))
            }
            ParsedExpr::Var(_) => Some((Integer::from(0), self.clone())),
            ParsedExpr::Add(left, right) | ParsedExpr::Sub(left, right) => {
                let (left_coefficient, left_rest) = left.linear_split(name)?;
                let (mut right_coefficient, right_rest) = right.linear_split(name)?;
                let rest = if matches!(self, ParsedExpr::Add(_, _)) {
                    ParsedExpr::Add(Box::new(left_rest), Box::new(right_rest))
                } else {
                    right_coefficient = -right_coefficient;
                    ParsedExpr::Sub(Box::new(left_rest), Box::new(right_rest))
                };
                Some((left_coefficient + right_coefficient, rest.simplify()))
            }
            ParsedExpr::Neg(value) => {
                let (coefficient, rest) = value.linear_split(name)?;
                Some((-coefficient, ParsedExpr::Neg(Box::new(rest)).simplify()))
            }
            ParsedExpr::Mul(left, right) => {
                if let ParsedExpr::Const(factor) = left.as_ref() {
                    let (coefficient, rest) = right.linear_split(name)?;
                    Some((
                        coefficient * factor,
                        ParsedExpr::Mul(
                            Box::new(ParsedExpr::Const(factor.clone())),
                            Box::new(rest),
                        )
                        .simplify(),
                    ))
                } else if let ParsedExpr::Const(factor) = right.as_ref() {
                    let (coefficient, rest) = left.linear_split(name)?;
                    Some((
                        coefficient * factor,
                        ParsedExpr::Mul(
                            Box::new(rest),
                            Box::new(ParsedExpr::Const(factor.clone())),
                        )
                        .simplify(),
                    ))
                } else if !self.contains_variable(name) {
                    Some((Integer::from(0), self.clone()))
                } else {
                    None
                }
            }
            _ if !self.contains_variable(name) => Some((Integer::from(0), self.clone())),
            _ => None,
        }
    }
}

impl fmt::Display for ParsedExpr {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ParsedExpr::Const(value) => write!(formatter, "{value}"),
            ParsedExpr::Var(name) => formatter.write_str(name),
            ParsedExpr::Add(left, right) => write!(formatter, "({left} + {right})"),
            ParsedExpr::Sub(left, right) => write!(formatter, "({left} - {right})"),
            ParsedExpr::Mul(left, right) => write!(formatter, "({left} * {right})"),
            ParsedExpr::ExactDiv(left, right) => write!(formatter, "({left} / {right})"),
            ParsedExpr::FloorDiv(left, right) => write!(formatter, "floord({left}, {right})"),
            ParsedExpr::Mod(left, right) => write!(formatter, "({left} % {right})"),
            ParsedExpr::Min(values) => write!(
                formatter,
                "min({})",
                values
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            ParsedExpr::Max(values) => write!(
                formatter,
                "max({})",
                values
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            ParsedExpr::NaN => formatter.write_str("NaN"),
            ParsedExpr::Wildcard => formatter.write_str("*"),
            ParsedExpr::Neg(value) => write!(formatter, "(-{value})"),
        }
    }
}

fn simplify_extrema(values: Vec<ParsedExpr>, minimum: bool) -> ParsedExpr {
    let values = values
        .into_iter()
        .map(ParsedExpr::simplify)
        .collect::<Vec<_>>();
    if values
        .iter()
        .all(|value| matches!(value, ParsedExpr::Const(_)))
    {
        let selected = values
            .iter()
            .filter_map(|value| match value {
                ParsedExpr::Const(value) => Some(value),
                _ => None,
            })
            .reduce(|left, right| {
                if (minimum && left <= right) || (!minimum && left >= right) {
                    left
                } else {
                    right
                }
            })
            .expect("min/max requires at least one operand")
            .clone();
        ParsedExpr::Const(selected)
    } else if minimum {
        ParsedExpr::Min(values)
    } else {
        ParsedExpr::Max(values)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CompareOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl CompareOp {
    fn negate(self) -> Self {
        match self {
            CompareOp::Eq => CompareOp::Ne,
            CompareOp::Ne => CompareOp::Eq,
            CompareOp::Lt => CompareOp::Ge,
            CompareOp::Le => CompareOp::Gt,
            CompareOp::Gt => CompareOp::Le,
            CompareOp::Ge => CompareOp::Lt,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum ParsedFormula {
    True,
    False,
    Compare(CompareOp, ParsedExpr, ParsedExpr),
    And(Vec<ParsedFormula>),
    Or(Vec<ParsedFormula>),
    Not(Box<ParsedFormula>),
    Exists(Vec<String>, Box<ParsedFormula>),
}

impl ParsedFormula {
    pub(crate) fn and(self, other: ParsedFormula) -> ParsedFormula {
        match (self, other) {
            (ParsedFormula::False, _) | (_, ParsedFormula::False) => ParsedFormula::False,
            (ParsedFormula::True, right) => right,
            (left, ParsedFormula::True) => left,
            (ParsedFormula::And(mut left), ParsedFormula::And(right)) => {
                left.extend(right);
                ParsedFormula::And(left)
            }
            (ParsedFormula::And(mut left), right) => {
                left.push(right);
                ParsedFormula::And(left)
            }
            (left, ParsedFormula::And(mut right)) => {
                right.insert(0, left);
                ParsedFormula::And(right)
            }
            (left, right) => ParsedFormula::And(vec![left, right]),
        }
        .simplify()
    }

    pub(crate) fn or(self, other: ParsedFormula) -> ParsedFormula {
        match (self, other) {
            (ParsedFormula::True, _) | (_, ParsedFormula::True) => ParsedFormula::True,
            (ParsedFormula::False, right) => right,
            (left, ParsedFormula::False) => left,
            (ParsedFormula::Or(mut left), ParsedFormula::Or(right)) => {
                left.extend(right);
                ParsedFormula::Or(left)
            }
            (ParsedFormula::Or(mut left), right) => {
                left.push(right);
                ParsedFormula::Or(left)
            }
            (left, ParsedFormula::Or(mut right)) => {
                right.insert(0, left);
                ParsedFormula::Or(right)
            }
            (left, right) => ParsedFormula::Or(vec![left, right]),
        }
        .simplify()
    }

    pub(crate) fn not(self) -> ParsedFormula {
        match self {
            ParsedFormula::True => ParsedFormula::False,
            ParsedFormula::False => ParsedFormula::True,
            ParsedFormula::Not(value) => *value,
            ParsedFormula::Compare(op, left, right) => {
                ParsedFormula::Compare(op.negate(), left, right)
            }
            value => ParsedFormula::Not(Box::new(value)),
        }
    }

    pub(crate) fn exists(names: Vec<String>, body: ParsedFormula) -> ParsedFormula {
        let body = body.simplify();
        if names.is_empty() {
            body
        } else {
            ParsedFormula::Exists(names, Box::new(body))
        }
    }

    pub(crate) fn simplify(self) -> ParsedFormula {
        match self {
            ParsedFormula::And(values) => {
                let mut result = Vec::new();
                for value in values {
                    match value.simplify() {
                        ParsedFormula::True => {}
                        ParsedFormula::False => return ParsedFormula::False,
                        ParsedFormula::And(nested) => result.extend(nested),
                        value => result.push(value),
                    }
                }
                match result.len() {
                    0 => ParsedFormula::True,
                    1 => result.pop().unwrap(),
                    _ => ParsedFormula::And(result),
                }
            }
            ParsedFormula::Or(values) => {
                let mut result = Vec::new();
                for value in values {
                    match value.simplify() {
                        ParsedFormula::False => {}
                        ParsedFormula::True => return ParsedFormula::True,
                        ParsedFormula::Or(nested) => result.extend(nested),
                        value => result.push(value),
                    }
                }
                match result.len() {
                    0 => ParsedFormula::False,
                    1 => result.pop().unwrap(),
                    _ => ParsedFormula::Or(result),
                }
            }
            ParsedFormula::Not(value) => value.simplify().not(),
            ParsedFormula::Exists(names, body) => ParsedFormula::exists(names, body.simplify()),
            ParsedFormula::Compare(op, left, right) => {
                let left = left.simplify();
                let right = right.simplify();
                if left == right {
                    return match op {
                        CompareOp::Eq | CompareOp::Le | CompareOp::Ge => ParsedFormula::True,
                        CompareOp::Ne | CompareOp::Lt | CompareOp::Gt => ParsedFormula::False,
                    };
                }
                if let (ParsedExpr::Const(left_value), ParsedExpr::Const(right_value)) =
                    (&left, &right)
                {
                    let ordering = left_value.cmp(right_value);
                    let result = match op {
                        CompareOp::Eq => ordering == std::cmp::Ordering::Equal,
                        CompareOp::Ne => ordering != std::cmp::Ordering::Equal,
                        CompareOp::Lt => ordering == std::cmp::Ordering::Less,
                        CompareOp::Le => ordering != std::cmp::Ordering::Greater,
                        CompareOp::Gt => ordering == std::cmp::Ordering::Greater,
                        CompareOp::Ge => ordering != std::cmp::Ordering::Less,
                    };
                    return if result {
                        ParsedFormula::True
                    } else {
                        ParsedFormula::False
                    };
                }
                ParsedFormula::Compare(op, left, right)
            }
            value => value,
        }
    }

    pub(crate) fn substitute(&self, replacements: &BTreeMap<String, ParsedExpr>) -> ParsedFormula {
        match self {
            ParsedFormula::True | ParsedFormula::False => self.clone(),
            ParsedFormula::Compare(op, left, right) => ParsedFormula::Compare(
                *op,
                left.substitute(replacements),
                right.substitute(replacements),
            ),
            ParsedFormula::And(values) => ParsedFormula::And(
                values
                    .iter()
                    .map(|value| value.substitute(replacements))
                    .collect(),
            ),
            ParsedFormula::Or(values) => ParsedFormula::Or(
                values
                    .iter()
                    .map(|value| value.substitute(replacements))
                    .collect(),
            ),
            ParsedFormula::Not(value) => {
                ParsedFormula::Not(Box::new(value.substitute(replacements)))
            }
            ParsedFormula::Exists(names, body) => {
                let mut filtered = replacements.clone();
                for name in names {
                    filtered.remove(name);
                }
                ParsedFormula::Exists(names.clone(), Box::new(body.substitute(&filtered)))
            }
        }
        .simplify()
    }

    pub(crate) fn rename(&self, replacements: &BTreeMap<String, String>) -> ParsedFormula {
        let expressions = replacements
            .iter()
            .map(|(from, to)| (from.clone(), ParsedExpr::Var(to.clone())))
            .collect();
        self.substitute(&expressions)
    }

    pub(crate) fn variables(&self) -> BTreeSet<String> {
        let mut output = BTreeSet::new();
        self.collect_variables(&mut output);
        output
    }

    fn collect_variables(&self, output: &mut BTreeSet<String>) {
        match self {
            ParsedFormula::True | ParsedFormula::False => {}
            ParsedFormula::Compare(_, left, right) => {
                left.variables(output);
                right.variables(output);
            }
            ParsedFormula::And(values) | ParsedFormula::Or(values) => {
                for value in values {
                    value.collect_variables(output);
                }
            }
            ParsedFormula::Not(value) => value.collect_variables(output),
            ParsedFormula::Exists(names, body) => {
                body.collect_variables(output);
                for name in names {
                    output.remove(name);
                }
            }
        }
    }
}

impl fmt::Display for ParsedFormula {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ParsedFormula::True => formatter.write_str("true"),
            ParsedFormula::False => formatter.write_str("false"),
            ParsedFormula::Compare(op, left, right) => {
                let op = match op {
                    CompareOp::Eq => "=",
                    CompareOp::Ne => "!=",
                    CompareOp::Lt => "<",
                    CompareOp::Le => "<=",
                    CompareOp::Gt => ">",
                    CompareOp::Ge => ">=",
                };
                write!(formatter, "{left} {op} {right}")
            }
            ParsedFormula::And(values) => write!(
                formatter,
                "({})",
                values
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(" and ")
            ),
            ParsedFormula::Or(values) => write!(
                formatter,
                "({})",
                values
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(" or ")
            ),
            ParsedFormula::Not(value) => write!(formatter, "not ({value})"),
            ParsedFormula::Exists(names, value) => {
                write!(formatter, "exists ({} : {value})", names.join(", "))
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ParsedPolynomialPiece {
    pub(crate) domain: ParsedTuple,
    pub(crate) expression: ParsedExpr,
    pub(crate) condition: ParsedFormula,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ParsedPolynomialDocument {
    pub(crate) params: Vec<String>,
    pub(crate) pieces: Vec<ParsedPolynomialPiece>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ParsedTuple {
    pub(crate) name: Option<String>,
    pub(crate) elements: Vec<ParsedTupleElement>,
    pub(crate) nested: Option<Box<(ParsedTuple, ParsedTuple)>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ParsedTupleElement {
    pub(crate) binding: Option<String>,
    pub(crate) expression: ParsedExpr,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ParsedPiece {
    pub(crate) domain: ParsedTuple,
    pub(crate) range: Option<ParsedTuple>,
    pub(crate) condition: ParsedFormula,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ParsedDocument {
    pub(crate) params: Vec<String>,
    pub(crate) pieces: Vec<ParsedPiece>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum TokenKind {
    Ident(String),
    Integer(Integer),
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    LParen,
    RParen,
    Comma,
    Colon,
    Semicolon,
    Arrow,
    Plus,
    Minus,
    Star,
    Slash,
    FloorDiv,
    Percent,
    Caret,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    Not,
    Exists,
}

pub(crate) fn parse_polynomial_document(
    source: &str,
) -> Result<ParsedPolynomialDocument, ParseError> {
    let tokens = lex(source)?;
    Parser {
        source,
        tokens,
        position: 0,
    }
    .polynomial_document()
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Token {
    kind: TokenKind,
    offset: usize,
}

pub(crate) fn parse_document(source: &str) -> Result<ParsedDocument, ParseError> {
    let tokens = lex(source)?;
    Parser {
        source,
        tokens,
        position: 0,
    }
    .document()
}

fn lex(source: &str) -> Result<Vec<Token>, ParseError> {
    let bytes = source.as_bytes();
    let mut position = 0;
    let mut tokens = Vec::new();
    while position < bytes.len() {
        let byte = bytes[position];
        if byte.is_ascii_whitespace() {
            position += 1;
            continue;
        }
        if byte == b'#' {
            while position < bytes.len() && bytes[position] != b'\n' {
                position += 1;
            }
            continue;
        }
        let offset = position;
        let two = bytes.get(position..position + 2);
        let (kind, consumed) = match two {
            Some(b"&&") => (TokenKind::And, 2),
            Some(b"||") => (TokenKind::Or, 2),
            Some(b"->") => (TokenKind::Arrow, 2),
            Some(b"<=") => (TokenKind::Le, 2),
            Some(b">=") => (TokenKind::Ge, 2),
            Some(b"!=") => (TokenKind::Ne, 2),
            Some(b"//") => (TokenKind::FloorDiv, 2),
            _ => match byte {
                b'{' => (TokenKind::LBrace, 1),
                b'}' => (TokenKind::RBrace, 1),
                b'[' => (TokenKind::LBracket, 1),
                b']' => (TokenKind::RBracket, 1),
                b'(' => (TokenKind::LParen, 1),
                b')' => (TokenKind::RParen, 1),
                b',' => (TokenKind::Comma, 1),
                b':' => (TokenKind::Colon, 1),
                b';' => (TokenKind::Semicolon, 1),
                b'+' => (TokenKind::Plus, 1),
                b'-' => (TokenKind::Minus, 1),
                b'*' => (TokenKind::Star, 1),
                b'/' => (TokenKind::Slash, 1),
                b'^' => (TokenKind::Caret, 1),
                b'%' => (TokenKind::Percent, 1),
                b'&' => (TokenKind::And, 1),
                b'|' => (TokenKind::Or, 1),
                b'=' => (TokenKind::Eq, 1),
                b'<' => (TokenKind::Lt, 1),
                b'>' => (TokenKind::Gt, 1),
                b'0'..=b'9' => {
                    let mut end = position + 1;
                    while end < bytes.len() && bytes[end].is_ascii_digit() {
                        end += 1;
                    }
                    let integer = source[position..end]
                        .parse::<Integer>()
                        .map_err(|_| ParseError::new(offset, "invalid integer literal"))?;
                    tokens.push(Token {
                        kind: TokenKind::Integer(integer),
                        offset,
                    });
                    position = end;
                    continue;
                }
                b'a'..=b'z' | b'A'..=b'Z' | b'_' => {
                    let mut end = position + 1;
                    while end < bytes.len()
                        && (bytes[end].is_ascii_alphanumeric()
                            || bytes[end] == b'_'
                            || bytes[end] == b'\'')
                    {
                        end += 1;
                    }

                    let word = &source[position..end];
                    let kind = match word {
                        "and" => TokenKind::And,
                        "or" => TokenKind::Or,
                        "not" => TokenKind::Not,
                        "exists" | "Exists" => TokenKind::Exists,
                        "mod" => TokenKind::Percent,
                        _ => TokenKind::Ident(word.to_string()),
                    };
                    tokens.push(Token { kind, offset });
                    position = end;
                    continue;
                }
                _ => {
                    return Err(ParseError::new(
                        offset,
                        format!("unexpected character {:?}", char::from(byte)),
                    ));
                }
            },
        };
        tokens.push(Token { kind, offset });
        position += consumed;
    }
    Ok(tokens)
}

struct Parser<'a> {
    source: &'a str,
    tokens: Vec<Token>,
    position: usize,
}

impl Parser<'_> {
    fn document(mut self) -> Result<ParsedDocument, ParseError> {
        let (params, param_condition) = if self.at(&TokenKind::LBracket) {
            let params = self.identifier_list()?;
            self.expect(TokenKind::Arrow)?;
            params
        } else {
            (Vec::new(), ParsedFormula::True)
        };
        self.expect(TokenKind::LBrace)?;
        let mut pieces = Vec::new();
        while !self.at(&TokenKind::RBrace) {
            if matches!(self.peek(), Some(TokenKind::Ident(name)) if name == "rat")
                && matches!(self.peek_n(1), Some(TokenKind::Colon))
            {
                self.position += 2;
            }
            let domain = if self.at(&TokenKind::Colon) {
                ParsedTuple {
                    name: None,
                    elements: Vec::new(),
                    nested: None,
                }
            } else {
                self.tuple()?
            };
            let range = if self.take(&TokenKind::Arrow) {
                Some(self.tuple()?)
            } else {
                None
            };
            let condition = param_condition
                .clone()
                .and(if self.take(&TokenKind::Colon) {
                    if self.at(&TokenKind::RBrace) || self.at(&TokenKind::Semicolon) {
                        ParsedFormula::True
                    } else {
                        self.formula()?
                    }
                } else {
                    ParsedFormula::True
                });
            pieces.push(ParsedPiece {
                domain,
                range,
                condition,
            });
            if !self.take(&TokenKind::Semicolon) {
                break;
            }
        }
        self.expect(TokenKind::RBrace)?;
        if self.position != self.tokens.len() {
            return Err(self.error("trailing tokens after object"));
        }
        Ok(ParsedDocument { params, pieces })
    }

    fn polynomial_document(mut self) -> Result<ParsedPolynomialDocument, ParseError> {
        let (params, param_condition) = if self.at(&TokenKind::LBracket) {
            let params = self.identifier_list()?;
            self.expect(TokenKind::Arrow)?;
            params
        } else {
            (Vec::new(), ParsedFormula::True)
        };
        self.expect(TokenKind::LBrace)?;
        let mut pieces = Vec::new();
        while !self.at(&TokenKind::RBrace) {
            let domain = self.tuple()?;
            self.expect(TokenKind::Arrow)?;
            let expression = self.expression(0)?;
            let condition = param_condition
                .clone()
                .and(if self.take(&TokenKind::Colon) {
                    self.formula()?
                } else {
                    ParsedFormula::True
                });
            pieces.push(ParsedPolynomialPiece {
                domain,
                expression,
                condition,
            });
            if !self.take(&TokenKind::Semicolon) {
                break;
            }
        }
        self.expect(TokenKind::RBrace)?;
        if self.position != self.tokens.len() {
            return Err(self.error("trailing tokens after polynomial"));
        }
        Ok(ParsedPolynomialDocument { params, pieces })
    }

    fn identifier_list(&mut self) -> Result<(Vec<String>, ParsedFormula), ParseError> {
        self.expect(TokenKind::LBracket)?;
        let mut names = Vec::new();
        let mut condition = ParsedFormula::True;
        if !self.at(&TokenKind::RBracket) {
            loop {
                let name = self.identifier()?;
                names.push(name.clone());
                if self.take(&TokenKind::Eq) {
                    condition = condition.and(ParsedFormula::Compare(
                        CompareOp::Eq,
                        ParsedExpr::var(name),
                        self.expression(0)?,
                    ));
                }
                if !self.take(&TokenKind::Comma) {
                    break;
                }
            }
        }
        self.expect(TokenKind::RBracket)?;
        Ok((names, condition))
    }

    fn tuple(&mut self) -> Result<ParsedTuple, ParseError> {
        let name = if matches!(self.peek(), Some(TokenKind::Ident(_)))
            && matches!(self.peek_n(1), Some(TokenKind::LBracket))
        {
            Some(self.identifier()?)
        } else {
            None
        };
        self.expect(TokenKind::LBracket)?;
        if self.starts_tuple() {
            let left = self.tuple()?;
            self.expect(TokenKind::Arrow)?;
            let right = self.tuple()?;
            self.expect(TokenKind::RBracket)?;
            return Ok(ParsedTuple {
                name,
                elements: Vec::new(),
                nested: Some(Box::new((left, right))),
            });
        }
        let mut elements = Vec::new();
        if !self.at(&TokenKind::RBracket) {
            loop {
                let binding = if let (Some(TokenKind::Ident(name)), Some(TokenKind::Eq)) =
                    (self.peek(), self.peek_n(1))
                {
                    let name = name.clone();
                    self.position += 2;
                    Some(name)
                } else {
                    None
                };
                let expression = self.expression(0)?;
                let binding = binding.or_else(|| match &expression {
                    ParsedExpr::Var(name) => Some(name.clone()),
                    _ => None,
                });
                elements.push(ParsedTupleElement {
                    binding,
                    expression,
                });
                if !self.take(&TokenKind::Comma) {
                    break;
                }
            }
        }
        self.expect(TokenKind::RBracket)?;
        Ok(ParsedTuple {
            name,
            elements,
            nested: None,
        })
    }

    fn starts_tuple(&self) -> bool {
        matches!(self.peek(), Some(TokenKind::LBracket))
            || (matches!(self.peek(), Some(TokenKind::Ident(_)))
                && matches!(self.peek_n(1), Some(TokenKind::LBracket)))
    }

    fn formula(&mut self) -> Result<ParsedFormula, ParseError> {
        self.parse_or()
    }

    fn parse_or(&mut self) -> Result<ParsedFormula, ParseError> {
        let mut value = self.parse_and()?;
        while self.take(&TokenKind::Or) {
            value = value.or(self.parse_and()?);
        }
        Ok(value)
    }

    fn parse_and(&mut self) -> Result<ParsedFormula, ParseError> {
        let mut value = self.parse_formula_atom()?;
        while self.take(&TokenKind::And) {
            value = value.and(self.parse_formula_atom()?);
        }
        Ok(value)
    }

    fn parse_formula_atom(&mut self) -> Result<ParsedFormula, ParseError> {
        if self.take(&TokenKind::Not) {
            return Ok(self.parse_formula_atom()?.not());
        }
        if self.take(&TokenKind::Exists) {
            let parenthesized = self.take(&TokenKind::LParen);
            let mut names = Vec::new();
            let mut definitions = ParsedFormula::True;
            loop {
                let name = self.identifier()?;
                names.push(name.clone());
                if self.take(&TokenKind::Eq) {
                    let expression = self.expression(0)?;
                    definitions = definitions.and(ParsedFormula::Compare(
                        CompareOp::Eq,
                        ParsedExpr::var(name),
                        expression,
                    ));
                }
                if !self.take(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(TokenKind::Colon)?;
            let body = definitions.and(self.formula()?);
            if parenthesized {
                self.expect(TokenKind::RParen)?;
            }
            return Ok(ParsedFormula::exists(names, body));
        }
        if self.at(&TokenKind::LParen) {
            let checkpoint = self.position;
            self.position += 1;
            if let Ok(value) = self.formula() {
                if self.take(&TokenKind::RParen) {
                    return Ok(value);
                }
            }
            self.position = checkpoint;
        }
        if let Some(TokenKind::Ident(word)) = self.peek() {
            if word == "true" || word == "false" {
                let value = word == "true";
                self.position += 1;
                return Ok(if value {
                    ParsedFormula::True
                } else {
                    ParsedFormula::False
                });
            }
        }
        let mut left = vec![self.expression(0)?];
        while self.take(&TokenKind::Comma) {
            left.push(self.expression(0)?);
        }
        let Some(mut op) = self.take_compare() else {
            return Err(self.error("expected comparison in constraint"));
        };
        let mut right = vec![self.expression(0)?];
        while self.take(&TokenKind::Comma) {
            right.push(self.expression(0)?);
        }
        let mut comparisons = compare_lists(&left, op, &right);
        while let Some(next_op) = self.take_compare() {
            op = next_op;
            let mut next = vec![self.expression(0)?];
            while self.take(&TokenKind::Comma) {
                next.push(self.expression(0)?);
            }
            comparisons.extend(compare_lists(&right, op, &next));
            right = next;
        }
        Ok(ParsedFormula::And(comparisons).simplify())
    }

    fn expression(&mut self, minimum_precedence: u8) -> Result<ParsedExpr, ParseError> {
        let mut left = if self.take(&TokenKind::Minus) {
            ParsedExpr::Neg(Box::new(self.expression(30)?))
        } else if self.take(&TokenKind::Plus) {
            self.expression(30)?
        } else if self.take(&TokenKind::LBracket) {
            let value = self.expression(0)?;
            self.expect(TokenKind::RBracket)?;
            match value {
                ParsedExpr::ExactDiv(numerator, denominator) => {
                    ParsedExpr::FloorDiv(numerator, denominator)
                }
                value => ParsedExpr::FloorDiv(Box::new(value), Box::new(ParsedExpr::integer(1))),
            }
        } else if self.take(&TokenKind::LParen) {
            let value = self.expression(0)?;
            self.expect(TokenKind::RParen)?;
            value
        } else {
            match self.next() {
                Some(TokenKind::Integer(value)) => ParsedExpr::Const(value),
                Some(TokenKind::Star) => ParsedExpr::Wildcard,
                Some(TokenKind::Ident(name)) => match name.as_str() {
                    "NaN" | "nan" => ParsedExpr::NaN,
                    "floor" | "floord" if self.take(&TokenKind::LParen) => {
                        let value = self.expression(0)?;
                        if self.take(&TokenKind::Comma) {
                            let denominator = self.expression(0)?;
                            self.expect(TokenKind::RParen)?;
                            ParsedExpr::FloorDiv(Box::new(value), Box::new(denominator))
                        } else {
                            self.expect(TokenKind::RParen)?;
                            match value {
                                ParsedExpr::ExactDiv(numerator, denominator) => {
                                    ParsedExpr::FloorDiv(numerator, denominator)
                                }
                                value => ParsedExpr::FloorDiv(
                                    Box::new(value),
                                    Box::new(ParsedExpr::integer(1)),
                                ),
                            }
                        }
                    }
                    "ceil" if self.take(&TokenKind::LParen) => {
                        let value = self.expression(0)?;
                        self.expect(TokenKind::RParen)?;
                        let floor = match value {
                            ParsedExpr::ExactDiv(numerator, denominator) => ParsedExpr::FloorDiv(
                                Box::new(ParsedExpr::Neg(numerator)),
                                denominator,
                            ),
                            value => ParsedExpr::FloorDiv(
                                Box::new(ParsedExpr::Neg(Box::new(value))),
                                Box::new(ParsedExpr::integer(1)),
                            ),
                        };
                        ParsedExpr::Neg(Box::new(floor))
                    }
                    "min" | "max" if self.take(&TokenKind::LParen) => {
                        let mut values = Vec::new();
                        loop {
                            values.push(self.expression(0)?);
                            if !self.take(&TokenKind::Comma) {
                                break;
                            }
                        }
                        self.expect(TokenKind::RParen)?;
                        if name == "min" {
                            ParsedExpr::Min(values)
                        } else {
                            ParsedExpr::Max(values)
                        }
                    }
                    _ => ParsedExpr::Var(name),
                },
                _ => return Err(self.error("expected affine expression")),
            }
        };

        loop {
            let (precedence, operator, explicit) = match self.peek() {
                Some(TokenKind::Plus) => (10, TokenKind::Plus, true),
                Some(TokenKind::Caret) => (30, TokenKind::Caret, true),
                Some(TokenKind::Minus) => (10, TokenKind::Minus, true),
                Some(TokenKind::Star) => (20, TokenKind::Star, true),
                Some(TokenKind::Slash) => (20, TokenKind::Slash, true),
                Some(TokenKind::FloorDiv) => (20, TokenKind::FloorDiv, true),
                Some(TokenKind::Percent) => (20, TokenKind::Percent, true),
                token if token.map(starts_expression).unwrap_or(false) => {
                    (20, TokenKind::Star, false)
                }
                _ => break,
            };
            if precedence < minimum_precedence {
                break;
            }
            if explicit {
                self.position += 1;
            }
            let right = self.expression(precedence + 1)?;
            left = match operator {
                TokenKind::Plus => ParsedExpr::Add(Box::new(left), Box::new(right)),
                TokenKind::Minus => ParsedExpr::Sub(Box::new(left), Box::new(right)),
                TokenKind::Caret => {
                    let ParsedExpr::Const(exponent) = right else {
                        return Err(self.error("polynomial exponent must be a constant"));
                    };
                    let Some(exponent) = exponent.to_u32() else {
                        return Err(self.error("polynomial exponent must be nonnegative"));
                    };
                    let base = left;
                    (0..exponent).fold(ParsedExpr::integer(1), |power, _| {
                        ParsedExpr::Mul(Box::new(power), Box::new(base.clone())).simplify()
                    })
                }
                TokenKind::Star => ParsedExpr::Mul(Box::new(left), Box::new(right)),
                TokenKind::Slash => ParsedExpr::ExactDiv(Box::new(left), Box::new(right)),
                TokenKind::FloorDiv => ParsedExpr::FloorDiv(Box::new(left), Box::new(right)),
                TokenKind::Percent => ParsedExpr::Mod(Box::new(left), Box::new(right)),
                _ => unreachable!(),
            }
            .simplify();
        }
        Ok(left)
    }

    fn take_compare(&mut self) -> Option<CompareOp> {
        let op = match self.peek()? {
            TokenKind::Eq => CompareOp::Eq,
            TokenKind::Ne => CompareOp::Ne,
            TokenKind::Lt => CompareOp::Lt,
            TokenKind::Le => CompareOp::Le,
            TokenKind::Gt => CompareOp::Gt,
            TokenKind::Ge => CompareOp::Ge,
            _ => return None,
        };
        self.position += 1;
        Some(op)
    }

    fn identifier(&mut self) -> Result<String, ParseError> {
        match self.next() {
            Some(TokenKind::Ident(name)) => Ok(name),
            _ => Err(self.error("expected identifier")),
        }
    }

    fn peek(&self) -> Option<&TokenKind> {
        self.tokens.get(self.position).map(|token| &token.kind)
    }

    fn peek_n(&self, offset: usize) -> Option<&TokenKind> {
        self.tokens
            .get(self.position + offset)
            .map(|token| &token.kind)
    }

    fn next(&mut self) -> Option<TokenKind> {
        let token = self.tokens.get(self.position)?.kind.clone();
        self.position += 1;
        Some(token)
    }

    fn at(&self, expected: &TokenKind) -> bool {
        self.peek()
            .is_some_and(|actual| same_token(actual, expected))
    }

    fn take(&mut self, expected: &TokenKind) -> bool {
        if self.at(expected) {
            self.position += 1;
            true
        } else {
            false
        }
    }

    fn expect(&mut self, expected: TokenKind) -> Result<(), ParseError> {
        if self.take(&expected) {
            Ok(())
        } else {
            Err(self.error(format!("expected {expected:?}")))
        }
    }

    fn error(&self, message: impl Into<String>) -> ParseError {
        let offset = self
            .tokens
            .get(self.position)
            .map_or(self.source.len(), |token| token.offset);
        ParseError::new(offset, message)
    }
}

fn compare_lists(left: &[ParsedExpr], op: CompareOp, right: &[ParsedExpr]) -> Vec<ParsedFormula> {
    if left.len() == right.len() && left.len() > 1 {
        left.iter()
            .cloned()
            .zip(right.iter().cloned())
            .map(|(left, right)| ParsedFormula::Compare(op, left, right))
            .collect()
    } else {
        left.iter()
            .flat_map(|left| {
                right
                    .iter()
                    .map(move |right| ParsedFormula::Compare(op, left.clone(), right.clone()))
            })
            .collect()
    }
}

fn same_token(left: &TokenKind, right: &TokenKind) -> bool {
    std::mem::discriminant(left) == std::mem::discriminant(right)
}

fn starts_expression(token: &TokenKind) -> bool {
    matches!(
        token,
        TokenKind::Integer(_) | TokenKind::Ident(_) | TokenKind::LParen | TokenKind::LBracket
    )
}
