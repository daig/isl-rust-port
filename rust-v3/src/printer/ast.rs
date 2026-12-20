use super::{OutputFormat, Printer, objects::printable};
use crate::{
    AstExpr, AstExprView, AstNode, AstNodeKind, AstNodeView, AstOp, Context, IslError, IslResult,
};
use std::collections::HashSet;
use std::fmt;
use std::rc::Rc;

type Callback = Rc<dyn Fn(&mut super::DynPrinter<'_>, &AstPrintOptions, &AstNode) -> IslResult<()>>;

/// Context-owned callbacks for printing AST user statements and loops.
#[derive(Clone)]
pub struct AstPrintOptions {
    ctx: Context,
    user: Option<Callback>,
    for_loop: Option<Callback>,
}

impl fmt::Debug for AstPrintOptions {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AstPrintOptions")
            .field("ctx", &self.ctx)
            .field("has_print_user", &self.user.is_some())
            .field("has_print_for", &self.for_loop.is_some())
            .finish()
    }
}

impl AstPrintOptions {
    #[must_use]
    pub fn new(ctx: &Context) -> Self {
        Self {
            ctx: ctx.clone(),
            user: None,
            for_loop: None,
        }
    }

    #[must_use]
    pub fn ctx(&self) -> &Context {
        &self.ctx
    }

    #[must_use]
    pub fn set_print_user(
        mut self,
        callback: impl Fn(&mut super::DynPrinter<'_>, &AstPrintOptions, &AstNode) -> IslResult<()>
        + 'static,
    ) -> Self {
        self.user = Some(Rc::new(callback));
        self
    }

    #[must_use]
    pub fn set_print_for(
        mut self,
        callback: impl Fn(&mut super::DynPrinter<'_>, &AstPrintOptions, &AstNode) -> IslResult<()>
        + 'static,
    ) -> Self {
        self.for_loop = Some(Rc::new(callback));
        self
    }

    fn call(
        &self,
        callback: &Callback,
        printer: &mut Printer<impl super::sealed::Sink>,
        node: &AstNode,
    ) -> IslResult<()> {
        let mut view = Printer {
            ctx: printer.ctx.clone(),
            output: &mut printer.output as &mut dyn super::sealed::Sink,
            state: std::mem::take(&mut printer.state),
        };
        let result = callback(&mut view, self, node);
        printer.state = view.state;
        result?;
        self.ctx.check_tick().map_err(Into::into)
    }
}

printable!(AstExpr, try_print_ast_expr, print_ast_expr, write_ast_expr);
printable!(AstNode, try_print_ast_node, print_ast_node, write_ast_node);

macro_rules! ast_text {
    ($type:ty, $print:ident, $macros:ident) => {
        impl $type {
            /// Returns the C representation of this AST object.
            ///
            /// # Errors
            ///
            /// Returns an error if printing fails or the operation is interrupted.
            pub fn try_to_c_str(&self) -> IslResult<String> {
                Printer::to_str(self.ctx())
                    .set_output_format(OutputFormat::C)
                    .$print(self)?
                    .try_get_str()
            }

            /// Returns the C representation of this AST object.
            ///
            /// # Panics
            ///
            /// Panics if printing fails.
            #[must_use]
            pub fn to_c_str(&self) -> String {
                self.try_to_c_str().expect("printing C AST")
            }

            /// Emits the macro definitions needed by this AST object.
            ///
            /// # Errors
            ///
            /// Returns an error if printing fails or the operation is interrupted.
            ///
            /// # Panics
            ///
            /// Panics if the printer belongs to a different context.
            pub fn try_print_macros<'a, S: super::sealed::Sink>(
                &self,
                printer: &'a mut Printer<S>,
            ) -> IslResult<&'a mut Printer<S>> {
                self.ctx().assert_same(printer.ctx());
                printer.ctx().check_tick()?;
                let mut macros = HashSet::new();
                $macros(self, &mut macros)?;
                for op in [AstOp::Min, AstOp::Max, AstOp::FloorDivQ] {
                    if macros.contains(&op) {
                        printer.try_print_ast_op_macro(op)?;
                    }
                }
                Ok(printer)
            }

            /// Emits the macro definitions needed by this AST object.
            ///
            /// # Panics
            ///
            /// Panics if the printer belongs to a different context or printing fails.
            pub fn print_macros<'a, S: super::sealed::Sink>(
                &self,
                printer: &'a mut Printer<S>,
            ) -> &'a mut Printer<S> {
                self.try_print_macros(printer).expect("printing AST macros")
            }
        }
    };
}

ast_text!(AstExpr, try_print_ast_expr, expr_macros);
ast_text!(AstNode, try_print_ast_node, node_macros);

macro_rules! node_print {
    ($try:ident, $print:ident, $body:expr) => {
        /// Prints the node using the given callbacks and printer.
        ///
        /// # Errors
        ///
        /// Returns an error if printing fails, the node kind is invalid, or the operation is interrupted.
        ///
        /// # Panics
        ///
        /// Panics if the contexts differ.
        pub fn $try<'a, S: super::sealed::Sink>(
            &self,
            printer: &'a mut Printer<S>,
            options: &AstPrintOptions,
        ) -> IslResult<&'a mut Printer<S>> {
            self.ctx().assert_same(printer.ctx());
            self.ctx().assert_same(options.ctx());
            self.ctx().check_tick()?;
            $body(&mut *printer, self, options)?;
            Ok(printer)
        }

        /// Prints the node using the given callbacks and printer.
        ///
        /// # Panics
        ///
        /// Panics if the contexts differ or printing fails.
        pub fn $print<'a, S: super::sealed::Sink>(
            &self,
            printer: &'a mut Printer<S>,
            options: &AstPrintOptions,
        ) -> &'a mut Printer<S> {
            self.$try(printer, options).expect("printing C AST node")
        }
    };
}

impl AstNode {
    node_print!(try_print, print, outer_c);
    node_print!(try_for_print, for_print, |printer, node, options| for_c(
        printer, node, options, true
    ));
    node_print!(try_if_print, if_print, |printer, node, options| if_c(
        printer, node, options, true, false
    ));
}

impl<S: crate::printer::sealed::Sink> Printer<S> {
    pub fn set_ast_op_print_name(&mut self, op: AstOp, name: impl Into<String>) -> &mut Self {
        self.state.op_names.insert(op, name.into());
        self
    }

    /// Emits the C macro definition for an operator that requires one.
    ///
    /// # Errors
    ///
    /// Returns an error if printing fails or the operation is interrupted.
    pub fn try_print_ast_op_macro(&mut self, op: AstOp) -> IslResult<&mut Self> {
        self.ctx().check_tick()?;
        if self.ctx().ast_print_macro_once() && !self.state.printed_macros.insert(op) {
            return Ok(self);
        }
        let tail = match op {
            AstOp::Min => "(x,y)    ((x) < (y) ? (x) : (y))",
            AstOp::Max => "(x,y)    ((x) > (y) ? (x) : (y))",
            AstOp::FloorDivQ => "(n,d) (((n)<0) ? -((-(n)+(d)-1)/(d)) : (n)/(d))",
            _ => return Ok(self),
        };
        self.begin_line()?;
        self.text("#define ")?;
        self.op_text(op)?;
        self.text(tail)?;
        self.finish_line()?;
        Ok(self)
    }

    /// Emits the C macro definition for an operator that requires one.
    ///
    /// # Panics
    ///
    /// Panics if printing fails.
    pub fn print_ast_op_macro(&mut self, op: AstOp) -> &mut Self {
        self.try_print_ast_op_macro(op).expect("printing AST macro")
    }

    fn op_text(&mut self, op: AstOp) -> IslResult<()> {
        self.enter_yaml(false)?;
        let name = self
            .state
            .op_names
            .get(&op)
            .map_or(op.c_name(), String::as_str);
        Self::write(&mut self.output, name)
    }

    pub(super) fn write_ast_expr(&mut self, expr: &AstExpr) -> IslResult<()> {
        match self.output_format() {
            OutputFormat::Isl => expr_yaml(self, expr),
            OutputFormat::C => expr_c(self, expr),
            _ => Err(self.unsupported("ast_expr")),
        }
    }

    fn write_ast_node(&mut self, node: &AstNode) -> IslResult<()> {
        match self.output_format() {
            OutputFormat::Isl => node_yaml(self, node),
            OutputFormat::C => outer_c(self, node, &AstPrintOptions::new(node.ctx())),
            _ => Err(self.unsupported("ast_node")),
        }
    }
}

impl AstOp {
    const fn yaml_name(self) -> &'static str {
        match self {
            Self::And => "and",
            Self::AndThen => "and_then",
            Self::Or => "or",
            Self::OrElse => "or_else",
            Self::Max => "max",
            Self::Min => "min",
            Self::Minus => "minus",
            Self::Add => "add",
            Self::Sub => "sub",
            Self::Mul => "mul",
            Self::Div => "div",
            Self::FloorDivQ => "fdiv_q",
            Self::PositiveDivQ => "pdiv_q",
            Self::PositiveDivR => "pdiv_r",
            Self::ZeroDivR => "zdiv_r",
            Self::Conditional => "cond",
            Self::Select => "select",
            Self::Eq => "eq",
            Self::Le => "le",
            Self::Lt => "lt",
            Self::Ge => "ge",
            Self::Gt => "gt",
            Self::Call => "call",
            Self::Access => "access",
            Self::Member => "member",
            Self::AddressOf => "address_of",
        }
    }

    const fn c_name(self) -> &'static str {
        match self {
            Self::And | Self::AndThen => "&&",
            Self::Or | Self::OrElse => "||",
            Self::Max => "max",
            Self::Min => "min",
            Self::Minus | Self::Sub => "-",
            Self::Add => "+",
            Self::Mul => "*",
            Self::Div | Self::PositiveDivQ => "/",
            Self::FloorDivQ => "floord",
            Self::PositiveDivR | Self::ZeroDivR => "%",
            Self::Eq => "==",
            Self::Le => "<=",
            Self::Lt => "<",
            Self::Ge => ">=",
            Self::Gt => ">",
            Self::Member => ".",
            Self::AddressOf => "&",
            Self::Call | Self::Access | Self::Conditional | Self::Select => unreachable!(),
        }
    }

    const fn precedence(self) -> u8 {
        match self {
            Self::Min | Self::Max | Self::FloorDivQ | Self::Call | Self::Access | Self::Member => 2,
            Self::Minus | Self::AddressOf => 3,
            Self::Mul | Self::Div | Self::PositiveDivQ | Self::PositiveDivR | Self::ZeroDivR => 5,
            Self::Add | Self::Sub => 6,
            Self::Le | Self::Ge | Self::Lt | Self::Gt => 8,
            Self::Eq => 9,
            Self::And | Self::AndThen => 13,
            Self::Or | Self::OrElse => 14,
            Self::Conditional | Self::Select => 15,
        }
    }

    fn needs_parens(self, child: Self, left: bool) -> bool {
        let left_associative = !matches!(
            self,
            Self::Minus | Self::AddressOf | Self::Conditional | Self::Select
        );
        let equal_prec = child.precedence() == self.precedence();
        child.precedence() > self.precedence()
            || (equal_prec && left != left_associative)
            || (matches!(self, Self::Or | Self::OrElse)
                && matches!(child, Self::And | Self::AndThen))
            || (self == Self::Mul && child != Self::Mul && equal_prec)
            || (matches!(self, Self::Add | Self::Sub)
                && matches!(child, Self::Div | Self::PositiveDivR | Self::ZeroDivR))
    }
}

fn name(id: &crate::Id) -> IslResult<&str> {
    id.name()
        .ok_or_else(|| IslError::__Bridge("C AST identifier has no name".into()))
}

fn sub_expr(
    p: &mut Printer<impl super::sealed::Sink>,
    op: AstOp,
    expr: &AstExpr,
    left: bool,
) -> IslResult<()> {
    let parens = expr.op().is_some_and(|child| op.needs_parens(child, left));
    if parens {
        p.text("(")?;
    }
    expr_c(p, expr)?;
    if parens {
        p.text(")")?;
    }
    Ok(())
}

fn expr_c(p: &mut Printer<impl super::sealed::Sink>, expr: &AstExpr) -> IslResult<()> {
    p.ctx().check_tick()?;
    let (op, args) = match expr.view() {
        AstExprView::Identifier(id) => return p.text(name(id)?),
        AstExprView::Integer(val) => return p.write_val(val),
        AstExprView::Operation { op, arguments } => (op, arguments),
    };
    match op {
        AstOp::Call => {
            expr_c(p, &args[0])?;
            p.text("(")?;
            for (i, arg) in args[1..].iter().enumerate() {
                if i != 0 {
                    p.text(", ")?;
                }
                expr_c(p, arg)?;
            }
            p.text(")")
        }
        AstOp::Access => {
            expr_c(p, &args[0])?;
            for arg in &args[1..] {
                p.text("[")?;
                expr_c(p, arg)?;
                p.text("]")?;
            }
            Ok(())
        }
        AstOp::Min | AstOp::Max | AstOp::FloorDivQ if args.len() > 1 => {
            for _ in &args[1..] {
                p.op_text(op)?;
                p.text("(")?;
            }
            expr_c(p, &args[0])?;
            for arg in &args[1..] {
                p.text(", ")?;
                expr_c(p, arg)?;
                p.text(")")?;
            }
            Ok(())
        }
        AstOp::Conditional | AstOp::Select => {
            expr_c(p, &args[0])?;
            p.text(" ? ")?;
            expr_c(p, &args[1])?;
            p.text(" : ")?;
            expr_c(p, &args[2])
        }
        _ if args.len() == 1 => {
            p.op_text(op)?;
            sub_expr(p, op, &args[0], false)
        }
        _ => {
            sub_expr(p, op, &args[0], true)?;
            if op != AstOp::Member {
                p.text(" ")?;
            }
            p.op_text(op)?;
            if op != AstOp::Member {
                p.text(" ")?;
            }
            sub_expr(p, op, &args[1], false)
        }
    }
}

fn expr_yaml(p: &mut Printer<impl super::sealed::Sink>, expr: &AstExpr) -> IslResult<()> {
    p.ctx().check_tick()?;
    p.begin_mapping()?;
    match expr.view() {
        AstExprView::Integer(value) => {
            p.yaml_key("val")?;
            p.write_val(value)?;
        }
        AstExprView::Identifier(id) => {
            p.yaml_key("id")?;
            p.write_id(id)?;
        }
        AstExprView::Operation { op, arguments } => {
            p.yaml_key("op")?;
            p.text(op.yaml_name())?;
            p.next_yaml()?;
            p.yaml_key("args")?;
            p.begin_sequence()?;
            for arg in arguments {
                expr_yaml(p, arg)?;
                p.next_yaml()?;
            }
            p.finish_sequence()?;
        }
    }
    p.finish_mapping()
}

fn node_yaml(p: &mut Printer<impl super::sealed::Sink>, node: &AstNode) -> IslResult<()> {
    p.ctx().check_tick()?;
    if let AstNodeView::Block { children } = node.view() {
        p.begin_sequence()?;
        for child in children {
            node_yaml(p, child)?;
            p.next_yaml()?;
        }
        return p.finish_sequence();
    }
    p.begin_mapping()?;
    match node.view() {
        AstNodeView::For {
            iterator,
            init,
            condition,
            increment,
            body,
            is_degenerate,
        } => {
            p.yaml_key("iterator")?;
            p.begin_mapping()?;
            p.yaml_key("id")?;
            p.write_id(iterator)?;
            p.finish_mapping()?;
            p.next_yaml()?;
            p.yaml_key(if is_degenerate { "value" } else { "init" })?;
            expr_yaml(p, init)?;
            p.next_yaml()?;
            for (key, value) in [("cond", condition), ("inc", increment)] {
                if let Some(value) = value {
                    p.yaml_key(key)?;
                    expr_yaml(p, value)?;
                    p.next_yaml()?;
                }
            }
            p.yaml_key("body")?;
            node_yaml(p, body)?;
        }
        AstNodeView::If {
            guard,
            then_node,
            else_node,
        } => {
            p.yaml_key("guard")?;
            expr_yaml(p, guard)?;
            p.next_yaml()?;
            p.yaml_key("then")?;
            node_yaml(p, then_node)?;
            if let Some(node) = else_node {
                p.next_yaml()?;
                p.yaml_key("else")?;
                node_yaml(p, node)?;
            }
        }
        AstNodeView::User { expr } => {
            p.yaml_key("user")?;
            expr_yaml(p, expr)?;
        }
        AstNodeView::Mark { id, node } => {
            p.yaml_key("mark")?;
            p.write_id(id)?;
            p.next_yaml()?;
            p.yaml_key("node")?;
            node_yaml(p, node)?;
        }
        AstNodeView::Block { .. } => unreachable!(),
    }
    p.finish_mapping()
}

fn start_block(p: &mut Printer<impl super::sealed::Sink>) -> IslResult<()> {
    p.begin_line()?;
    p.text("{")?;
    p.finish_line()?;
    p.adjust_indent(2);
    Ok(())
}

fn end_block(p: &mut Printer<impl super::sealed::Sink>) -> IslResult<()> {
    p.adjust_indent(-2);
    p.begin_line()?;
    p.text("}")?;
    p.finish_line()
}

fn outer_c(
    p: &mut Printer<impl super::sealed::Sink>,
    node: &AstNode,
    opts: &AstPrintOptions,
) -> IslResult<()> {
    let in_block = node.kind() == AstNodeKind::Block && !node.ctx().ast_print_outermost_block();
    node_c(p, node, opts, in_block, false)
}

fn node_c(
    p: &mut Printer<impl super::sealed::Sink>,
    node: &AstNode,
    opts: &AstPrintOptions,
    in_block: bool,
    in_list: bool,
) -> IslResult<()> {
    p.ctx().check_tick()?;
    match node.view() {
        AstNodeView::For { .. } => {
            if let Some(callback) = &opts.for_loop {
                return opts.call(callback, p, node);
            }
            for_c(p, node, opts, !in_block || in_list)
        }
        AstNodeView::If { .. } => if_c(p, node, opts, true, false),
        AstNodeView::Block { children } => {
            if !in_block {
                start_block(p)?;
            }
            for child in children {
                node_c(p, child, opts, true, true)?;
            }
            if !in_block {
                end_block(p)?;
            }
            Ok(())
        }
        AstNodeView::Mark { id, node } => {
            p.begin_line()?;
            p.text("// ")?;
            p.text(name(id)?)?;
            p.finish_line()?;
            node_c(p, node, opts, false, in_list)
        }
        AstNodeView::User { expr } => {
            if let Some(callback) = &opts.user {
                return opts.call(callback, p, node);
            }
            p.begin_line()?;
            expr_c(p, expr)?;
            p.text(";")?;
            p.finish_line()?;
            Ok(())
        }
    }
}

fn body_c(
    p: &mut Printer<impl super::sealed::Sink>,
    node: &AstNode,
    else_node: Option<&AstNode>,
    opts: &AstPrintOptions,
    force_block: bool,
) -> IslResult<()> {
    let needs_block = matches!(
        node.view(),
        AstNodeView::Block { .. }
            | AstNodeView::Mark { .. }
            | AstNodeView::If {
                else_node: Some(_),
                ..
            }
            | AstNodeView::For {
                is_degenerate: true,
                ..
            }
    ) || node.ctx().ast_always_print_block();
    let block = force_block || else_node.is_some() || needs_block;
    if block {
        p.text(" {")?;
    }
    p.finish_line()?;
    p.adjust_indent(2);
    node_c(p, node, opts, block, false)?;
    p.adjust_indent(-2);
    if !block {
        return Ok(());
    }

    p.begin_line()?;
    p.text("}")?;
    if let Some(other) = else_node {
        if other.kind() == AstNodeKind::If {
            p.text(" else ")?;
            return if_c(p, other, opts, false, true);
        }
        p.text(" else")?;
        return body_c(p, other, None, opts, true);
    }
    p.finish_line()?;
    Ok(())
}

fn for_c(
    p: &mut Printer<impl super::sealed::Sink>,
    node: &AstNode,
    opts: &AstPrintOptions,
    wrap_degenerate: bool,
) -> IslResult<()> {
    let AstNodeView::For {
        iterator,
        init,
        condition,
        increment,
        body,
        ..
    } = node.view()
    else {
        return Err(IslError::__Bridge("expected a for node".into()));
    };
    let iterator = name(iterator)?;
    let ty = p.ctx().ast_iterator_type();
    if let (Some(condition), Some(increment)) = (condition, increment) {
        p.begin_line()?;
        p.text("for (")?;
        p.text(&ty)?;
        p.text(" ")?;
        p.text(iterator)?;
        p.text(" = ")?;
        expr_c(p, init)?;
        p.text("; ")?;
        expr_c(p, condition)?;
        p.text("; ")?;
        p.text(iterator)?;
        p.text(" += ")?;
        expr_c(p, increment)?;
        p.text(")")?;
        return body_c(p, body, None, opts, false);
    }
    if wrap_degenerate {
        start_block(p)?;
    }
    p.begin_line()?;
    p.text(&ty)?;
    p.text(" ")?;
    p.text(iterator)?;
    p.text(" = ")?;
    expr_c(p, init)?;
    p.text(";")?;
    p.finish_line()?;
    node_c(p, body, opts, true, false)?;
    if wrap_degenerate {
        end_block(p)?;
    }
    Ok(())
}

fn if_c(
    p: &mut Printer<impl super::sealed::Sink>,
    node: &AstNode,
    opts: &AstPrintOptions,
    new_line: bool,
    force_block: bool,
) -> IslResult<()> {
    let AstNodeView::If {
        guard,
        then_node,
        else_node,
    } = node.view()
    else {
        return Err(IslError::__Bridge("expected an if node".into()));
    };
    if new_line {
        p.begin_line()?;
    }
    p.text("if (")?;
    expr_c(p, guard)?;
    p.text(")")?;
    body_c(p, then_node, else_node, opts, force_block)
}

fn expr_macros(expr: &AstExpr, macros: &mut HashSet<AstOp>) -> IslResult<()> {
    expr.ctx().check_tick()?;
    if let AstExprView::Operation { op, arguments } = expr.view() {
        if matches!(op, AstOp::Min | AstOp::Max | AstOp::FloorDivQ) {
            macros.insert(op);
        }
        for arg in arguments {
            expr_macros(arg, macros)?;
        }
    }
    Ok(())
}

fn node_macros(node: &AstNode, macros: &mut HashSet<AstOp>) -> IslResult<()> {
    node.ctx().check_tick()?;
    match node.view() {
        AstNodeView::Block { children } => {
            for child in children {
                node_macros(child, macros)?;
            }
        }
        AstNodeView::For {
            init,
            condition,
            increment,
            body,
            ..
        } => {
            for expr in [Some(init), condition, increment].into_iter().flatten() {
                expr_macros(expr, macros)?;
            }
            node_macros(body, macros)?;
        }
        AstNodeView::If {
            guard,
            then_node,
            else_node,
        } => {
            expr_macros(guard, macros)?;
            node_macros(then_node, macros)?;
            if let Some(other) = else_node {
                node_macros(other, macros)?;
            }
        }
        AstNodeView::Mark { node, .. } => node_macros(node, macros)?,
        AstNodeView::User { expr } => expr_macros(expr, macros)?,
    }
    Ok(())
}
