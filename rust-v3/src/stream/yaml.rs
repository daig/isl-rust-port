use super::{Char, Ident, Stream, TokenKind, parse_context, parse_error};
use crate::{
    AstExpr, AstNode, AstOp, Context, ExecutionOrder, FixedBox, IslError, IslResult, MultiAff,
    MultiVal, Schedule, ScheduleConstraints, ScheduleConstraintsData, Set, Space, SpaceTuple,
    UnionAccessInfo, UnionAccessInfoData, UnionMap, UnionSet,
};
use std::collections::HashMap;

#[derive(Clone, Copy, PartialEq, Eq)]
enum State {
    First,
    Key,
    Value,
    Item,
}

#[derive(Clone, Copy)]
pub(super) struct Frame {
    mapping: bool,
    indent: Option<usize>,
    state: State,
}

impl Stream<'_> {
    /// Enter a flow or block YAML mapping.
    ///
    /// # Errors
    ///
    /// Returns an error for malformed input or interruption.
    pub fn yaml_read_start_mapping(&mut self) -> IslResult<()> {
        self.start_container(true)
    }

    /// Enter a flow or block YAML sequence.
    ///
    /// # Errors
    ///
    /// Returns an error for malformed input or interruption.
    pub fn yaml_read_start_sequence(&mut self) -> IslResult<()> {
        self.start_container(false)
    }

    fn next_col(&mut self) -> IslResult<Option<usize>> {
        if let Some(token) = self.tokens.last() {
            return Ok(Some(token.col()));
        }
        Ok(self.skip_layout(false)?.map(|_| self.col))
    }

    fn start_container(&mut self, mapping: bool) -> IslResult<()> {
        self.ctx.check_tick()?;
        let opening = if mapping { b'{' } else { b'[' };
        let indent = if self.peek_punct(opening)? {
            self.eat(Char(char::from(opening)))?;
            None
        } else {
            let col = self
                .next_col()?
                .ok_or_else(|| self.error("expected YAML container"))?;
            if let Some(parent) = self.yaml.last().and_then(|frame| frame.indent)
                && (col < parent || mapping && col == parent)
            {
                return Err(self.error("invalid YAML indentation"));
            }
            if !mapping && !self.peek_punct(b'-')? {
                return Err(self.error("expected YAML sequence"));
            }
            Some(col)
        };
        self.yaml.push(Frame {
            mapping,
            indent,
            state: State::First,
        });
        Ok(())
    }

    /// Leave a YAML mapping.
    ///
    /// # Errors
    ///
    /// Returns an error for an unfinished mapping or interruption.
    pub fn yaml_read_end_mapping(&mut self) -> IslResult<()> {
        self.end_container(true)
    }

    /// Leave a YAML sequence.
    ///
    /// # Errors
    ///
    /// Returns an error for an unfinished sequence or interruption.
    pub fn yaml_read_end_sequence(&mut self) -> IslResult<()> {
        self.end_container(false)
    }

    fn end_container(&mut self, mapping: bool) -> IslResult<()> {
        self.ctx.check_tick()?;
        let frame = self
            .yaml
            .last()
            .copied()
            .ok_or_else(|| self.error("not in a YAML container"))?;
        if frame.mapping != mapping {
            return Err(self.error("unfinished YAML container"));
        }
        if let Some(indent) = frame.indent {
            if self.next_col()?.is_some_and(|col| col >= indent)
                && (mapping || self.peek_punct(b'-')?)
            {
                return Err(self.error("unfinished YAML container"));
            }
        } else {
            self.eat(Char(if mapping { '}' } else { ']' }))?;
        }
        self.yaml.pop();
        Ok(())
    }

    /// Advance to the next YAML key, value or sequence entry.
    ///
    /// # Errors
    ///
    /// Returns an error for malformed delimiters or indentation, or interruption.
    pub fn yaml_next(&mut self) -> IslResult<bool> {
        self.ctx.check_tick()?;
        let frame = self
            .yaml
            .last()
            .copied()
            .ok_or_else(|| self.error("not in a YAML container"))?;
        let state = match (frame.state, frame.mapping, frame.indent) {
            (State::Key, _, _) => {
                self.eat(Char(':'))?;
                State::Value
            }
            (State::First, _, None) => {
                if self.peek_punct(if frame.mapping { b'}' } else { b']' })? {
                    return Ok(false);
                }
                if frame.mapping {
                    State::Key
                } else {
                    State::Item
                }
            }
            (State::Value | State::Item, _, None) => {
                if !self.peek_punct(b',')? {
                    return Ok(false);
                }
                self.eat(Char(','))?;
                if frame.mapping {
                    State::Key
                } else {
                    State::Item
                }
            }
            (_, true, Some(indent)) => {
                let Some(col) = self.next_col()? else {
                    return Ok(false);
                };
                if col < indent {
                    return Ok(false);
                }
                if col != indent {
                    return Err(self.error("invalid YAML mapping indentation"));
                }
                State::Key
            }
            (_, false, Some(indent)) => {
                if self.next_col()? != Some(indent) || !self.peek_punct(b'-')? {
                    return Ok(false);
                }
                self.eat(Char('-'))?;
                State::Item
            }
        };
        if let Some(frame) = self.yaml.last_mut() {
            frame.state = state;
        }
        Ok(true)
    }

    pub(crate) fn yaml_key(&mut self) -> IslResult<Option<String>> {
        self.yaml_key_with_bare_leaf(false)
    }

    pub(crate) fn yaml_key_with_bare_leaf(&mut self, bare_leaf: bool) -> IslResult<Option<String>> {
        if !self.yaml_next()? {
            return Ok(None);
        }
        let token = self.required()?;
        let key = token
            .as_str()
            .filter(|_| {
                token.kind() == Ident || token.is_keyword() || token.kind() == TokenKind::String
            })
            .ok_or_else(|| token.error("expected YAML key"))?;
        if bare_leaf && key == "leaf" {
            if self.peek_punct(b':')? {
                self.eat(Char(':'))?;
            }
            if let Some(frame) = self.yaml.last_mut() {
                frame.state = State::Value;
            }
        } else {
            self.yaml_next()?;
        }
        Ok(Some(key.to_owned()))
    }

    pub(crate) fn in_string<T>(
        &mut self,
        parse_text: impl FnOnce(&Context, &str) -> IslResult<T>,
        parse_stream: impl FnOnce(&mut Self) -> IslResult<T>,
    ) -> IslResult<T> {
        if self.next_token_is(TokenKind::String)? {
            let token = self.required()?;
            let start = token.offset() + 1;
            parse_text(&self.ctx, token.as_str().unwrap_or_default()).map_err(|err| {
                if let IslError::Parse { message, offset } = err {
                    parse_error(message, start + offset.unwrap_or(0))
                } else {
                    match err {
                        IslError::Unsupported(_) => err,
                        _ => parse_context(err, start),
                    }
                }
            })
        } else {
            parse_stream(self)
        }
    }

    pub(crate) fn yaml_sequence<T>(
        &mut self,
        read: impl Fn(&mut Self) -> IslResult<T>,
    ) -> IslResult<Vec<T>> {
        self.yaml_read_start_sequence()?;
        let mut result = Vec::new();
        while self.yaml_next()? {
            result.push(read(self)?);
        }
        self.yaml_read_end_sequence()?;
        Ok(result)
    }

    pub(crate) fn yaml_flag(&mut self) -> IslResult<bool> {
        Ok(!self.parse_val()?.is_zero())
    }

    pub(crate) fn yaml_id(&mut self) -> IslResult<crate::Id> {
        self.parse_id()
    }

    pub(super) fn parse_fixed_box(&mut self) -> IslResult<FixedBox> {
        self.yaml_read_start_mapping()?;
        let mut offset = None;
        let mut size = None;
        while let Some(key) = self.yaml_key()? {
            match key.as_str() {
                "offset" => {
                    offset = Some(
                        self.in_string(MultiAff::try_read_from_str, Self::try_read_multi_aff)?,
                    );
                }
                "size" => {
                    size = Some(
                        self.in_string(MultiVal::try_read_from_str, Self::try_read_multi_val)?,
                    );
                }
                _ => return Err(self.error(format!("unknown fixed box key '{key}'"))),
            }
        }
        self.yaml_read_end_mapping()?;
        let offset = self.require_field(offset, "offset")?;
        let size = self.require_field(size, "size")?;
        offset.ctx().assert_same(size.ctx());
        self.ctx.check_tick()?;
        if size.space().n_param() != 0
            || offset.len() != size.len()
            || !crate::aff::tuples_match(
                offset.space(),
                crate::aff::multi_result_tuple(offset.space()),
                size.space(),
                SpaceTuple::Set,
            )
        {
            return Err(self.error("fixed box offset and size spaces disagree"));
        }
        if size
            .iter()
            .any(|value| value.is_nan() || value.is_negative())
        {
            return Err(self.error("expected nonnegative fixed box sizes"));
        }
        Ok(FixedBox::new(offset, size))
    }

    pub(crate) fn require_field<T>(&self, value: Option<T>, name: &str) -> IslResult<T> {
        value.ok_or_else(|| self.error(format!("missing '{name}'")))
    }

    pub(super) fn parse_schedule_constraints(&mut self) -> IslResult<ScheduleConstraints> {
        self.yaml_read_start_mapping()?;
        let mut domain = None;
        let mut context = None;
        let mut relations = HashMap::new();
        while let Some(key) = self.yaml_key()? {
            match key.as_str() {
                "domain" => {
                    domain = Some(
                        self.in_string(UnionSet::try_read_from_str, Self::try_read_union_set)?,
                    );
                }
                "context" => {
                    context = Some(self.in_string(Set::try_read_from_str, Self::try_read_set)?);
                }
                "validity" | "proximity" | "coincidence" | "condition" | "conditional_validity" => {
                    relations.insert(
                        key,
                        self.in_string(UnionMap::try_read_from_str, Self::try_read_union_map)?,
                    );
                }
                _ => return Err(self.error(format!("unknown schedule constraints key '{key}'"))),
            }
        }
        self.yaml_read_end_mapping()?;
        let domain = self.require_field(domain, "domain")?;
        let mut model = domain.parameter_space().clone();
        if let Some(set) = &context {
            if set.space().dim(crate::SpaceDim::Set).unwrap_or(0) != 0 {
                return Err(self.error("schedule context must have zero set dimensions"));
            }
            model = append_params(&model, set.space())?;
        }
        let keys = [
            "validity",
            "proximity",
            "coincidence",
            "condition",
            "conditional_validity",
        ];
        for map in keys.iter().filter_map(|key| relations.get(*key)) {
            model = append_params(&model, map.parameter_space())?;
        }
        let mut data = ScheduleConstraintsData::on_domain(domain.align_params(&model));
        if let Some(set) = context {
            data.context = set.align_params_to(&model);
        }
        for (key, field) in keys.into_iter().zip([
            &mut data.validity,
            &mut data.proximity,
            &mut data.coincidence,
            &mut data.condition,
            &mut data.conditional_validity,
        ]) {
            if let Some(map) = relations.remove(key) {
                *field = map.align_params(&model);
            }
        }
        Ok(ScheduleConstraints::new(data))
    }

    pub(super) fn parse_union_access_info(&mut self) -> IslResult<UnionAccessInfo> {
        self.yaml_read_start_mapping()?;
        let mut relations = HashMap::new();
        let mut order = None;
        while let Some(key) = self.yaml_key()? {
            match key.as_str() {
                "sink" | "must_source" | "may_source" | "kill" => {
                    relations.insert(
                        key,
                        self.in_string(UnionMap::try_read_from_str, Self::try_read_union_map)?,
                    );
                }
                "schedule_map" => {
                    order = Some(ExecutionOrder::ScheduleMap(
                        self.in_string(UnionMap::try_read_from_str, Self::try_read_union_map)?,
                    ));
                }
                "schedule" => {
                    order = Some(ExecutionOrder::Schedule(
                        self.in_string(Schedule::try_read_from_str, Self::try_read_schedule)?,
                    ));
                }
                _ => return Err(self.error(format!("unknown access info key '{key}'"))),
            }
        }
        self.yaml_read_end_mapping()?;
        let sink = self.require_field(relations.remove("sink"), "sink")?;
        let order = self.require_field(order, "schedule or schedule_map")?;
        let order_params = match &order {
            ExecutionOrder::Schedule(schedule) => schedule.parameter_space(),
            ExecutionOrder::ScheduleMap(map) => map.parameter_space(),
        };
        let mut model = sink.parameter_space().clone();
        let keys = ["must_source", "may_source", "kill"];
        for map in keys.iter().filter_map(|key| relations.get(*key)) {
            model = append_params(&model, map.parameter_space())?;
        }
        model = append_params(&model, order_params)?;
        let mut data = UnionAccessInfoData::from_sink(sink.align_params(&model));
        data.order = match order {
            ExecutionOrder::Schedule(schedule) => {
                ExecutionOrder::Schedule(schedule.try_align_read_params(&model)?)
            }
            ExecutionOrder::ScheduleMap(map) => {
                ExecutionOrder::ScheduleMap(map.align_params(&model))
            }
        };
        for (key, field) in
            keys.into_iter()
                .zip([&mut data.must_source, &mut data.may_source, &mut data.kill])
        {
            if let Some(map) = relations.remove(key) {
                *field = map.align_params(&model);
            }
        }
        Ok(UnionAccessInfo::new(data))
    }

    pub(super) fn parse_ast_expr(&mut self) -> IslResult<AstExpr> {
        self.nested(Self::ast_expr)
    }

    fn ast_expr(&mut self) -> IslResult<AstExpr> {
        self.yaml_read_start_mapping()?;
        let key = self
            .yaml_key()?
            .ok_or_else(|| self.error("expected AST expression"))?;
        let expr = match key.as_str() {
            "id" => AstExpr::identifier(self.parse_id()?),
            "val" => {
                let value = self.parse_val()?;
                if !value.is_integer() {
                    return Err(self.error("expected integer AST value"));
                }
                AstExpr::integer(value)
            }
            "op" => {
                let token = self.required()?;
                let op = ast_op(token.as_str().unwrap_or_default())
                    .ok_or_else(|| token.error("unknown AST operation"))?;
                if self.yaml_key()?.as_deref() != Some("args") {
                    return Err(self.error("expected AST arguments"));
                }
                let arguments = self.yaml_sequence(Self::parse_ast_expr)?;
                if !op.has_valid_arity(arguments.len()) {
                    return Err(self.error("invalid AST operation arity"));
                }
                AstExpr::operation(op, arguments)
            }
            _ => return Err(self.error("unknown AST expression key")),
        };
        if self.yaml_next()? {
            return Err(self.error("unexpected AST expression field"));
        }
        self.yaml_read_end_mapping()?;
        Ok(expr)
    }

    pub(super) fn parse_ast_node(&mut self) -> IslResult<AstNode> {
        self.nested(Self::ast_node)
    }

    fn ast_node(&mut self) -> IslResult<AstNode> {
        if self.peek_punct(b'[')? || self.peek_punct(b'-')? {
            let nodes = self.yaml_sequence(Self::parse_ast_node)?;
            return Ok(self.ctx.ast_block(nodes));
        }
        self.yaml_read_start_mapping()?;
        let key = self
            .yaml_key()?
            .ok_or_else(|| self.error("expected AST node"))?;
        let node = match key.as_str() {
            "user" => AstNode::user(self.parse_ast_expr()?),
            "mark" => {
                let mark = self.parse_id()?;
                self.eat_key("node")?;
                AstNode::mark(mark, self.parse_ast_node()?)
            }
            "iterator" => self.ast_for()?,
            "guard" => self.ast_if()?,
            _ => return Err(self.error("unknown AST node key")),
        };
        if self.yaml_next()? {
            return Err(self.error("unexpected AST node field"));
        }
        self.yaml_read_end_mapping()?;
        Ok(node)
    }

    fn eat_key(&mut self, expected: &str) -> IslResult<()> {
        if self.yaml_key()?.as_deref() == Some(expected) {
            Ok(())
        } else {
            Err(self.error(format!("expected '{expected}'")))
        }
    }

    fn ast_for(&mut self) -> IslResult<AstNode> {
        let expr = self.parse_ast_expr()?;
        let iterator = expr
            .identifier_id()
            .cloned()
            .ok_or_else(|| self.error("AST iterator must be an identifier"))?;
        let key = self
            .yaml_key()?
            .ok_or_else(|| self.error("expected loop initialization"))?;
        let init = self.parse_ast_expr()?;
        let bounds = match key.as_str() {
            "value" => None,
            "init" => {
                self.eat_key("cond")?;
                let cond = self.parse_ast_expr()?;
                self.eat_key("inc")?;
                Some((cond, self.parse_ast_expr()?))
            }
            _ => return Err(self.error("expected 'init' or 'value'")),
        };
        let body = match self.yaml_key()?.as_deref() {
            Some("body") => self.parse_ast_node()?,
            None => self.ctx.ast_block(Vec::new()),
            Some(_) => return Err(self.error("expected loop body")),
        };
        Ok(if let Some((condition, inc)) = bounds {
            AstNode::for_node(iterator, init, condition, inc, body)
        } else {
            AstNode::degenerate_for(iterator, init, body)
        })
    }

    fn ast_if(&mut self) -> IslResult<AstNode> {
        let guard = self.parse_ast_expr()?;
        let mut then_node = None;
        let mut else_node = None;
        while let Some(key) = self.yaml_key()? {
            match key.as_str() {
                "then" if then_node.is_none() => then_node = Some(self.parse_ast_node()?),
                "else" if else_node.is_none() => else_node = Some(self.parse_ast_node()?),
                _ => return Err(self.error("expected 'then' or 'else'")),
            }
        }
        Ok(AstNode::if_node(
            guard,
            then_node.unwrap_or_else(|| self.ctx.ast_block(Vec::new())),
            else_node,
        ))
    }
}

pub(crate) fn append_params(current: &Space, incoming: &Space) -> IslResult<Space> {
    current.ctx().assert_same(incoming.ctx());
    current.ctx().check_tick()?;
    Ok(incoming.clone().params().align_params_to_owned(current).0)
}

fn ast_op(name: &str) -> Option<AstOp> {
    use AstOp::{
        Access, Add, AddressOf, And, AndThen, Call, Conditional, Div, Eq, FloorDivQ, Ge, Gt, Le,
        Lt, Max, Member, Min, Minus, Mul, Or, OrElse, PositiveDivQ, PositiveDivR, Select, Sub,
        ZeroDivR,
    };
    Some(match name {
        "and" => And,
        "and_then" => AndThen,
        "or" => Or,
        "or_else" => OrElse,
        "max" => Max,
        "min" => Min,
        "minus" => Minus,
        "add" => Add,
        "sub" => Sub,
        "mul" => Mul,
        "div" => Div,
        "fdiv_q" => FloorDivQ,
        "pdiv_q" => PositiveDivQ,
        "pdiv_r" => PositiveDivR,
        "zdiv_r" => ZeroDivR,
        "cond" => Conditional,
        "select" => Select,
        "eq" => Eq,
        "le" => Le,
        "lt" => Lt,
        "ge" => Ge,
        "gt" => Gt,
        "call" => Call,
        "access" => Access,
        "member" => Member,
        "address_of" => AddressOf,
        _ => return None,
    })
}
