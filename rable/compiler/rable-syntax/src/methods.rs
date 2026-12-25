//! Elaboration of the first, local copy-value method profile.
//!
//! Only explicit local types participate in lookup. The generated ordinary
//! calls still undergo the normal MIR type and contract checks.
use crate::{lexer::Token, *};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) struct Method {
    pub receiver: String,
    pub function: Function,
}

type P<T> = Result<T, Diagnostic>;
type Catalog = BTreeMap<(String, String), String>;

fn error(span: Span, message: impl Into<String>) -> Diagnostic {
    Diagnostic {
        span,
        message: message.into(),
    }
}

fn copy_value_type(ty: &Type, records: &BTreeSet<String>) -> bool {
    match ty {
        Type::Named(name, args) => args.is_empty() && records.contains(name),
        Type::I8
        | Type::I16
        | Type::I32
        | Type::I64
        | Type::U8
        | Type::U16
        | Type::U32
        | Type::U64
        | Type::Bool => true,
        _ => false,
    }
}

pub(crate) fn elaborate(
    file: &mut ModuleFile,
    methods: Vec<Method>,
    tokens: &[Token<'_>],
) -> P<()> {
    // Module-aware receiver identity and visibility are deferred. Do not
    // resolve an imported alias using a source-local record spelling.
    if let Some(span) = file
        .modules
        .first()
        .map(|m| m.span)
        .or_else(|| file.imports.first().map(|i| i.span))
    {
        return Err(error(
            span,
            "value methods currently require a file without mod/use",
        ));
    }
    if let Some(function) = file
        .program
        .functions
        .iter()
        .find(|f| !f.effects.is_empty())
    {
        return Err(error(
            function.span,
            "value methods require an effect-free source file",
        ));
    }
    let records = file
        .program
        .structs
        .iter()
        .filter(|s| s.generics.is_empty() && s.const_generics.is_empty())
        .map(|s| s.name.clone())
        .collect::<BTreeSet<_>>();
    let mut identifiers = BTreeMap::new();
    for token in tokens {
        if token.kind == crate::lexer::Kind::Word {
            identifiers.entry(token.text).or_insert(token.span);
        }
    }
    let mut catalog = Catalog::new();
    for Method {
        receiver,
        mut function,
    } in methods
    {
        let span = function.span;
        if !records.contains(&receiver) {
            return Err(error(span, "impl requires a local nongeneric record"));
        }
        let receiver_ty = Type::Named(receiver.clone(), vec![]);
        if !function
            .params
            .first()
            .is_some_and(|p| p.name == "self" && !p.mutable && p.ty == receiver_ty)
        {
            return Err(error(
                span,
                format!("method requires first parameter 'self: {receiver}'"),
            ));
        }
        if function.is_generic() || !function.effects.is_empty() || !function.total {
            return Err(error(
                span,
                "method must be nongeneric, effect-free and #[total]",
            ));
        }
        if function
            .params
            .iter()
            .any(|p| !copy_value_type(&p.ty, &records))
            || !(function.ret == Type::Unit || copy_value_type(&function.ret, &records))
        {
            return Err(error(
                span,
                "method parameters and result must be ordinary copy values",
            ));
        }
        let name = &function.name;
        if matches!(name.as_str(), "main" | "len" | "payload" | "is_variant") {
            return Err(error(span, "reserved method name"));
        }
        // Length framing makes distinct (record, method) pairs injective.
        // Generated names are ordinary identifiers, but may not appear in
        // source in this file. They are never public or importable.
        let symbol = format!(
            "__rable_value_method_{}_{receiver}_{}_{name}",
            receiver.len(),
            name.len()
        );
        if let Some(span) = identifiers.get(symbol.as_str()) {
            return Err(error(
                *span,
                "source identifier collides with generated method symbol",
            ));
        }
        if catalog
            .insert((receiver.clone(), name.clone()), symbol.clone())
            .is_some()
        {
            return Err(error(span, format!("duplicate method '{receiver}.{name}'")));
        }
        function.name = symbol;
        file.program.functions.push(function);
    }
    let mut pass = Elaborator {
        catalog: &catalog,
        scopes: Vec::new(),
        enabled: false,
    };
    for constant in &mut file.program.constants {
        pass.expr(&mut constant.value, false)?;
    }
    for f in &mut file.program.functions {
        pass.enabled = !f.is_generic()
            && f.effects.is_empty()
            && f.params.iter().all(|p| copy_value_type(&p.ty, &records))
            && (f.ret == Type::Unit || copy_value_type(&f.ret, &records));
        pass.scopes.clear();
        pass.scopes.push(
            f.params
                .iter()
                .map(|p| (p.name.clone(), Some(p.ty.clone())))
                .collect(),
        );
        for e in f
            .requires
            .iter_mut()
            .chain(&mut f.ensures)
            .chain(&mut f.decreases)
        {
            pass.expr(e, false)?;
        }
        pass.block(&mut f.body, std::iter::empty())?;
    }
    Ok(())
}

struct Elaborator<'a> {
    catalog: &'a Catalog,
    scopes: Vec<BTreeMap<String, Option<Type>>>,
    enabled: bool,
}

impl Elaborator<'_> {
    fn binding(&self, name: &str) -> Option<&Type> {
        self.scopes
            .iter()
            .rev()
            .find_map(|scope| scope.get(name))
            .and_then(Option::as_ref)
    }

    fn block(
        &mut self,
        body: &mut [Stmt],
        bindings: impl IntoIterator<Item = (String, Option<Type>)>,
    ) -> P<()> {
        self.scopes.push(bindings.into_iter().collect());
        let result = body.iter_mut().try_for_each(|s| self.stmt(s));
        self.scopes.pop();
        result
    }

    fn stmt(&mut self, stmt: &mut Stmt) -> P<()> {
        match &mut stmt.kind {
            StmtKind::Block(body) => self.block(body, std::iter::empty())?,
            StmtKind::Let {
                name, ty, value, ..
            } => {
                self.expr(value, true)?;
                // No type inference is performed here. Even an untyped
                // declaration shadows an outer typed binding.
                self.scopes
                    .last_mut()
                    .expect("statement scope")
                    .insert(name.clone(), ty.clone());
            }
            StmtKind::Assign { target, value } => {
                self.expr(target, false)?;
                self.expr(value, true)?;
            }
            StmtKind::If {
                condition,
                then_body,
                else_body,
            } => {
                self.expr(condition, true)?;
                self.block(then_body, std::iter::empty())?;
                self.block(else_body, std::iter::empty())?;
            }
            StmtKind::While {
                condition,
                invariants,
                decreases,
                body,
            } => {
                self.expr(condition, true)?;
                for e in invariants.iter_mut().chain(decreases) {
                    self.expr(e, false)?;
                }
                self.block(body, std::iter::empty())?;
            }
            StmtKind::ForRange {
                name,
                ty,
                start,
                end,
                invariants,
                body,
            } => {
                self.expr(start, true)?;
                self.expr(end, true)?;
                for e in invariants {
                    self.expr(e, false)?;
                }
                self.block(body, [(name.clone(), Some(ty.clone()))])?;
            }
            StmtKind::Match { scrutinee, arms } => {
                self.expr(scrutinee, true)?;
                for arm in arms {
                    self.block(
                        &mut arm.body,
                        arm.bindings.iter().cloned().map(|n| (n, None)),
                    )?;
                }
            }
            StmtKind::Return(e) => {
                if let Some(e) = e {
                    self.expr(e, true)?;
                }
            }
            StmtKind::Assert(e) => self.expr(e, false)?,
            StmtKind::Expr(e) => self.expr(e, true)?,
            StmtKind::Break | StmtKind::Continue => {}
        }
        Ok(())
    }

    fn expr(&mut self, e: &mut Expr, runtime: bool) -> P<()> {
        use ExprKind::*;
        match &mut e.kind {
            MethodCall {
                receiver,
                name,
                name_span,
                args,
            } => {
                if !runtime {
                    return Err(error(
                        *name_span,
                        "method calls are not supported in pure specifications or assignment places",
                    ));
                }
                if !self.enabled {
                    return Err(error(
                        *name_span,
                        "method calls require an ordinary nongeneric copy-value function",
                    ));
                }
                let Var(local) = &receiver.kind else {
                    return Err(error(
                        receiver.span,
                        "method receiver must be an explicitly typed local or parameter",
                    ));
                };
                let Some(Type::Named(record, type_args)) = self.binding(local) else {
                    return Err(error(
                        receiver.span,
                        "method receiver must have an explicit record type",
                    ));
                };
                if !type_args.is_empty() {
                    return Err(error(
                        receiver.span,
                        "generic record method receivers are not supported",
                    ));
                }
                let Some(symbol) = self.catalog.get(&(record.clone(), name.clone())).cloned()
                else {
                    return Err(error(
                        *name_span,
                        format!("unknown method '{record}.{name}'"),
                    ));
                };
                for arg in args.iter_mut() {
                    self.expr(arg, true)?;
                }
                let mut actuals = Vec::with_capacity(args.len() + 1);
                actuals.push((**receiver).clone());
                actuals.append(args);
                e.kind = Call(symbol, actuals);
            }
            Unary(_, a) | Len(a) | Field(a, _) | Deref(a) => self.expr(a, runtime)?,
            Borrow { expr, .. } | Cast { operand: expr, .. } => self.expr(expr, runtime)?,
            Old(a) => self.expr(a, false)?,
            Binary(_, a, b) | Index(a, b) => {
                self.expr(a, runtime)?;
                self.expr(b, runtime)?;
            }
            RangeIndex { base, start, end } => {
                self.expr(base, runtime)?;
                self.expr(start, runtime)?;
                self.expr(end, runtime)?;
            }
            Array(args) | Call(_, args) | GenericCall { args, .. } | EnumConstruct { args, .. } => {
                for arg in args {
                    self.expr(arg, runtime)?;
                }
            }
            Record { fields, .. } => {
                for (_, value) in fields {
                    self.expr(value, runtime)?;
                }
            }
            IsVariant { value, .. } | Payload { value, .. } => self.expr(value, runtime)?,
            Quantifier {
                lower, upper, body, ..
            } => {
                self.expr(lower, false)?;
                self.expr(upper, false)?;
                self.expr(body, false)?;
            }
            Int(_) | Bool(_) | ConstValue { .. } | Var(_) | Result | EnumVariant { .. } => {}
        }
        Ok(())
    }
}
