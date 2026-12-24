//! Deterministic specialization of explicit scalar generic records. This is
//! a source AST transformation only; every resulting nominal type and
//! executable operation is still checked by the existing concrete lowerer.
use super::*;
use ast::{ExprKind as E, StmtKind as S, Type};

const PREFIX: &str = "__rable_mono_";
const MAX_INSTANCES: usize = 256;
const MAX_NOMINALS: usize = 1024;
const MAX_DEPTH: usize = 128;
const MAX_NODES: usize = 200_000;

fn user_name(n: &str, span: Span) -> R<()> {
    if n.starts_with(PREFIX) {
        return Err(error(
            span,
            format!("identifier '{n}' uses reserved compiler prefix '{PREFIX}'"),
        ));
    }
    let mut bytes = n.bytes();
    if !bytes
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == b'_')
        || !bytes.all(|c| c.is_ascii_alphanumeric() || c == b'_')
    {
        return Err(error(span, format!("invalid source identifier '{n}'")));
    }
    Ok(())
}
fn path(n: &str, span: Span) -> R<()> {
    for component in n.split("::") {
        user_name(component, span)?;
    }
    Ok(())
}
fn scalar_token(t: &Type) -> Option<&'static str> {
    Some(match t {
        Type::I8 => "i8",
        Type::I16 => "i16",
        Type::I32 => "i32",
        Type::I64 => "i64",
        Type::U8 => "u8",
        Type::U16 => "u16",
        Type::U32 => "u32",
        Type::U64 => "u64",
        Type::Bool => "bool",
        _ => return None,
    })
}

struct Mono<'a> {
    templates: BTreeMap<&'a str, &'a ast::StructDecl>,
    names: BTreeSet<&'a str>,
    instances: BTreeMap<String, ast::StructDecl>,
    remaining: usize,
}
impl<'a> Mono<'a> {
    fn visit(&mut self, depth: usize, span: Span) -> R<()> {
        if depth > MAX_DEPTH {
            return Err(error(span, "generic preprocessing depth limit"));
        }
        self.remaining = self
            .remaining
            .checked_sub(1)
            .ok_or_else(|| error(span, "generic preprocessing node limit"))?;
        Ok(())
    }
    fn declare_name(&mut self, n: &'a str, span: Span) -> R<()> {
        self.visit(0, span)?;
        user_name(n, span)?;
        if !self.names.insert(n) {
            return Err(error(
                span,
                format!("duplicate or conflicting nominal name '{n}'"),
            ));
        }
        Ok(())
    }
    fn named(
        &mut self,
        name: &str,
        args: &[Type],
        span: Span,
        ctor: bool,
        depth: usize,
    ) -> R<String> {
        self.visit(depth, span)?;
        user_name(name, span)?;
        if let Some(template) = self.templates.get(name).copied() {
            if args.len() != template.generics.len() {
                return Err(error(
                    span,
                    format!(
                        "generic record '{name}' requires {} explicit scalar type arguments, found {}",
                        template.generics.len(),
                        args.len()
                    ),
                ));
            }
            let mut mangled = format!("{PREFIX}{}_{name}", name.len());
            for arg in args {
                self.visit(depth + 1, span)?;
                let token = scalar_token(arg).ok_or_else(|| {
                    error(
                        span,
                        "generic record arguments must be concrete scalar integer or bool types",
                    )
                })?;
                mangled.push('_');
                mangled.push_str(token);
            }
            if !self.instances.contains_key(&mangled) {
                if self.instances.len() >= MAX_INSTANCES {
                    return Err(error(
                        span,
                        format!("generic record monomorphization limit {MAX_INSTANCES} exceeded"),
                    ));
                }
                let mapping: BTreeMap<&str, &Type> = template
                    .generics
                    .iter()
                    .map(String::as_str)
                    .zip(args)
                    .collect();
                let mut fields = Vec::with_capacity(template.fields.len());
                for field in &template.fields {
                    self.visit(depth + 1, field.span)?;
                    let mut concrete = field.clone();
                    if let Type::Named(param, _) = &field.ty {
                        concrete.ty = (*mapping
                            .get(param.as_str())
                            .expect("validated bound parameter"))
                        .clone();
                    }
                    fields.push(concrete);
                }
                self.instances.insert(
                    mangled.clone(),
                    ast::StructDecl {
                        name: mangled.clone(),
                        generics: vec![],
                        fields,
                        span: template.span,
                    },
                );
            }
            Ok(mangled)
        } else {
            if !self.names.contains(name) {
                return Err(error(
                    span,
                    if ctor {
                        format!("unknown record '{name}'")
                    } else {
                        format!("unknown nominal type '{name}'")
                    },
                ));
            }
            if !args.is_empty() {
                return Err(error(
                    span,
                    format!("non-generic nominal type '{name}' does not accept type arguments"),
                ));
            }
            Ok(name.to_owned())
        }
    }
    fn ty(&mut self, t: &Type, span: Span, depth: usize) -> R<Type> {
        self.visit(depth, span)?;
        Ok(match t {
            Type::Named(n, args) => {
                Type::Named(self.named(n, args, span, false, depth + 1)?, vec![])
            }
            Type::Array(elem, n) => Type::Array(Box::new(self.ty(elem, span, depth + 1)?), *n),
            Type::Slice(elem) => Type::Slice(Box::new(self.ty(elem, span, depth + 1)?)),
            Type::Ref { mutable, inner } => Type::Ref {
                mutable: *mutable,
                inner: Box::new(self.ty(inner, span, depth + 1)?),
            },
            _ => t.clone(),
        })
    }
    fn param(&mut self, p: &ast::Param, depth: usize) -> R<ast::Param> {
        self.visit(depth, p.span)?;
        user_name(&p.name, p.span)?;
        Ok(ast::Param {
            name: p.name.clone(),
            ty: self.ty(&p.ty, p.span, depth + 1)?,
            mutable: p.mutable,
            span: p.span,
        })
    }
    fn expr(&mut self, e: &ast::Expr, depth: usize) -> R<ast::Expr> {
        self.visit(depth, e.span)?;
        let d = depth + 1;
        let span = e.span;
        let kind = match &e.kind {
            E::Int(n) => E::Int(*n),
            E::Bool(v) => E::Bool(*v),
            E::Result => E::Result,
            E::Var(n) => {
                user_name(n, span)?;
                E::Var(n.clone())
            }
            E::Old(x) => E::Old(Box::new(self.expr(x, d)?)),
            E::Unary(op, x) => E::Unary(*op, Box::new(self.expr(x, d)?)),
            E::Binary(op, l, r) => {
                E::Binary(*op, Box::new(self.expr(l, d)?), Box::new(self.expr(r, d)?))
            }
            E::Index(l, r) => E::Index(Box::new(self.expr(l, d)?), Box::new(self.expr(r, d)?)),
            E::Len(x) => E::Len(Box::new(self.expr(x, d)?)),
            E::Array(xs) => E::Array(self.exprs(xs, d)?),
            E::GenericCall { .. } => {
                return Err(error(
                    span,
                    "generic function instantiation not implemented",
                ));
            }
            E::Call(n, xs) => {
                path(n, span)?;
                E::Call(n.clone(), self.exprs(xs, d)?)
            }
            E::Cast { target, operand } => E::Cast {
                target: self.ty(target, span, d)?,
                operand: Box::new(self.expr(operand, d)?),
            },
            E::Record {
                name,
                type_args,
                fields,
            } => {
                let name = self.named(name, type_args, span, true, d)?;
                let mut out = vec![];
                for (n, x) in fields {
                    user_name(n, x.span)?;
                    out.push((n.clone(), self.expr(x, d)?));
                }
                E::Record {
                    name,
                    type_args: vec![],
                    fields: out,
                }
            }
            E::Field(base, n) => {
                user_name(n, span)?;
                E::Field(Box::new(self.expr(base, d)?), n.clone())
            }
            E::EnumVariant { name, variant } => {
                user_name(name, span)?;
                user_name(variant, span)?;
                E::EnumVariant {
                    name: name.clone(),
                    variant: variant.clone(),
                }
            }
            E::IsVariant {
                value,
                enum_name,
                variant,
            } => {
                user_name(enum_name, span)?;
                user_name(variant, span)?;
                E::IsVariant {
                    value: Box::new(self.expr(value, d)?),
                    enum_name: enum_name.clone(),
                    variant: variant.clone(),
                }
            }
            E::Payload {
                value,
                enum_name,
                variant,
                index,
            } => {
                user_name(enum_name, span)?;
                user_name(variant, span)?;
                E::Payload {
                    value: Box::new(self.expr(value, d)?),
                    enum_name: enum_name.clone(),
                    variant: variant.clone(),
                    index: *index,
                }
            }
            E::Borrow { mutable, expr } => E::Borrow {
                mutable: *mutable,
                expr: Box::new(self.expr(expr, d)?),
            },
            E::Deref(x) => E::Deref(Box::new(self.expr(x, d)?)),
            E::Quantifier {
                universal,
                name,
                ty,
                lower,
                upper,
                body,
            } => {
                user_name(name, span)?;
                E::Quantifier {
                    universal: *universal,
                    name: name.clone(),
                    ty: self.ty(ty, span, d)?,
                    lower: Box::new(self.expr(lower, d)?),
                    upper: Box::new(self.expr(upper, d)?),
                    body: Box::new(self.expr(body, d)?),
                }
            }
        };
        Ok(ast::Expr { kind, span })
    }
    fn exprs(&mut self, xs: &[ast::Expr], depth: usize) -> R<Vec<ast::Expr>> {
        xs.iter().map(|x| self.expr(x, depth)).collect()
    }
    fn optional(&mut self, x: &Option<ast::Expr>, depth: usize) -> R<Option<ast::Expr>> {
        x.as_ref().map(|x| self.expr(x, depth)).transpose()
    }
    fn body(&mut self, xs: &[ast::Stmt], depth: usize) -> R<Vec<ast::Stmt>> {
        xs.iter().map(|s| self.stmt(s, depth)).collect()
    }
    fn stmt(&mut self, s: &ast::Stmt, depth: usize) -> R<ast::Stmt> {
        self.visit(depth, s.span)?;
        let d = depth + 1;
        let span = s.span;
        let kind = match &s.kind {
            S::Let {
                name,
                ty,
                mutable,
                value,
            } => {
                user_name(name, span)?;
                S::Let {
                    name: name.clone(),
                    ty: ty.as_ref().map(|t| self.ty(t, span, d)).transpose()?,
                    mutable: *mutable,
                    value: self.expr(value, d)?,
                }
            }
            S::Assign { target, value } => S::Assign {
                target: self.expr(target, d)?,
                value: self.expr(value, d)?,
            },
            S::If {
                condition,
                then_body,
                else_body,
            } => S::If {
                condition: self.expr(condition, d)?,
                then_body: self.body(then_body, d)?,
                else_body: self.body(else_body, d)?,
            },
            S::While {
                condition,
                invariants,
                decreases,
                body,
            } => S::While {
                condition: self.expr(condition, d)?,
                invariants: self.exprs(invariants, d)?,
                decreases: self.optional(decreases, d)?,
                body: self.body(body, d)?,
            },
            S::Match { scrutinee, arms } => {
                let scrutinee = self.expr(scrutinee, d)?;
                let mut out = vec![];
                for arm in arms {
                    self.visit(d, arm.span)?;
                    user_name(&arm.enum_name, arm.span)?;
                    user_name(&arm.variant, arm.span)?;
                    for n in &arm.bindings {
                        self.visit(d + 1, arm.span)?;
                        user_name(n, arm.span)?;
                    }
                    out.push(ast::MatchArm {
                        enum_name: arm.enum_name.clone(),
                        variant: arm.variant.clone(),
                        bindings: arm.bindings.clone(),
                        body: self.body(&arm.body, d + 1)?,
                        span: arm.span,
                    });
                }
                S::Match {
                    scrutinee,
                    arms: out,
                }
            }
            S::Return(x) => S::Return(self.optional(x, d)?),
            S::Assert(x) => S::Assert(self.expr(x, d)?),
            S::Expr(x) => S::Expr(self.expr(x, d)?),
        };
        Ok(ast::Stmt { kind, span })
    }
    fn function(&mut self, f: &ast::Function) -> R<ast::Function> {
        self.visit(0, f.span)?;
        if !f.generics.is_empty() {
            return Err(error(
                f.span,
                "generic functions require monomorphization, which is not supported by this MIR",
            ));
        }
        Ok(ast::Function {
            name: f.name.clone(),
            generics: vec![],
            params: f
                .params
                .iter()
                .map(|p| self.param(p, 1))
                .collect::<R<_>>()?,
            ret: self.ty(&f.ret, f.span, 1)?,
            total: f.total,
            verified: f.verified,
            requires: self.exprs(&f.requires, 1)?,
            ensures: self.exprs(&f.ensures, 1)?,
            decreases: self.optional(&f.decreases, 1)?,
            body: self.body(&f.body, 1)?,
            span: f.span,
        })
    }
}

fn template_valid(item: &ast::StructDecl) -> R<()> {
    if !(1..=4).contains(&item.generics.len()) {
        return Err(error(
            item.span,
            "generic record requires 1..=4 type parameters",
        ));
    }
    if !(1..=16).contains(&item.fields.len()) {
        return Err(error(
            item.span,
            "generic record requires 1..=16 scalar fields",
        ));
    }
    let mut parameters = BTreeSet::new();
    for p in &item.generics {
        user_name(p, item.span)?;
        if !parameters.insert(p.as_str()) {
            return Err(error(
                item.span,
                format!("duplicate generic parameter '{p}'"),
            ));
        }
    }
    let mut fields = BTreeSet::new();
    for field in &item.fields {
        user_name(&field.name, field.span)?;
        if !fields.insert(&field.name) {
            return Err(error(
                field.span,
                format!("duplicate record field '{}'", field.name),
            ));
        }
        let scalar = scalar_token(&field.ty).is_some();
        let bound = if let Type::Named(n, args) = &field.ty {
            user_name(n, field.span)?;
            args.is_empty() && parameters.contains(n.as_str())
        } else {
            false
        };
        if field.mutable || !(scalar || bound) {
            return Err(error(
                field.span,
                "generic record field must be a scalar integer/bool or an exact bound type parameter",
            ));
        }
    }
    Ok(())
}

pub(super) fn preprocess(program: &ast::Program) -> R<ast::Program> {
    if program.structs.len().saturating_add(program.enums.len()) > MAX_NOMINALS {
        return Err(error(Span::default(), "nominal declaration limit exceeded"));
    }
    let mut m = Mono {
        templates: BTreeMap::new(),
        names: BTreeSet::new(),
        instances: BTreeMap::new(),
        remaining: MAX_NODES,
    };
    // Validate all source declarations, including unused templates, before
    // introducing compiler-owned names. Function names participate in the
    // collision set but are not usable as concrete type names.
    let mut function_names = BTreeSet::new();
    for f in &program.functions {
        m.visit(0, f.span)?;
        user_name(&f.name, f.span)?;
        if !function_names.insert(f.name.as_str()) {
            return Err(error(f.span, format!("duplicate function '{}'", f.name)));
        }
    }
    for item in &program.structs {
        if function_names.contains(item.name.as_str()) || m.names.contains(item.name.as_str()) {
            return Err(error(
                item.span,
                format!("duplicate or conflicting record name '{}'", item.name),
            ));
        }
        m.declare_name(&item.name, item.span)?;
        if !item.generics.is_empty() {
            template_valid(item)?;
            m.templates.insert(&item.name, item);
        }
    }
    for item in &program.enums {
        if !item.generics.is_empty() {
            return Err(error(item.span, "generic enums are not supported"));
        }
        if function_names.contains(item.name.as_str()) || m.names.contains(item.name.as_str()) {
            return Err(error(
                item.span,
                format!("duplicate or conflicting enum name '{}'", item.name),
            ));
        }
        m.declare_name(&item.name, item.span)?;
    }
    let mut out = ast::Program::default();
    for item in &program.structs {
        if item.generics.is_empty() {
            let fields = item
                .fields
                .iter()
                .map(|f| m.param(f, 1))
                .collect::<R<_>>()?;
            out.structs.push(ast::StructDecl {
                name: item.name.clone(),
                generics: vec![],
                fields,
                span: item.span,
            });
        }
    }
    for item in &program.enums {
        let mut variants = vec![];
        for (name, fields) in &item.variants {
            m.visit(1, item.span)?;
            user_name(name, item.span)?;
            let fields = fields
                .iter()
                .map(|t| m.ty(t, item.span, 2))
                .collect::<R<_>>()?;
            variants.push((name.clone(), fields));
        }
        out.enums.push(ast::EnumDecl {
            name: item.name.clone(),
            generics: vec![],
            variants,
            span: item.span,
        });
    }
    for f in &program.functions {
        out.functions.push(m.function(f)?);
    }
    out.structs.extend(m.instances.into_values());
    Ok(out)
}
