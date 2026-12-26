use crate::{
    lexer::{Kind, Token},
    *,
};

type P<T> = Result<T, Diagnostic>;
const KEYWORDS: &[&str] = &[
    "fn",
    "pub",
    "mod",
    "use",
    "crate",
    "as",
    "let",
    "const",
    "mut",
    "return",
    "break",
    "continue",
    "struct",
    "enum",
    "new",
    "while",
    "for",
    "match",
    "if",
    "else",
    "forall",
    "exists",
    "in",
    "requires",
    "ensures",
    "decreases",
    "invariant",
    "assert",
    "len",
    "cast",
    "is_variant",
    "payload",
    "old",
    "result",
    "true",
    "false",
];

/// Keep primitive type recognition and identifier reservation in sync.
fn primitive_type(text: &str) -> Option<Type> {
    Some(match text {
        "i8" => Type::I8,
        "i16" => Type::I16,
        "i32" => Type::I32,
        "i64" => Type::I64,
        "u8" => Type::U8,
        "u16" => Type::U16,
        "u32" => Type::U32,
        "u64" => Type::U64,
        "bool" => Type::Bool,
        _ => return None,
    })
}

fn reserved(text: &str) -> bool {
    KEYWORDS.contains(&text) || primitive_type(text).is_some()
}

// Explicit limits keep recursive descent and the recursively owned AST bounded.
const MAX_NESTING: usize = 48;
const MAX_EXPR_TOKENS: usize = 192;

pub(crate) fn module_file(tokens: &[Token<'_>], allow_modules: bool) -> P<RawProjectModule> {
    let mut p = Parser {
        tokens,
        i: 0,
        depth: 0,
        expr_start: None,
        pending_eq: false,
        saw_method_call: false,
        trait_call: None,
    };
    let mut methods = Vec::new();
    let mut traits = ProjectTraits::default();
    let mut file = ModuleFile::default();
    while p.peek().kind != Kind::End {
        let start = p.start();
        let (total, verified) = p.attributes()?;
        let public = p.eat("pub");
        let name = if p.eat("fn") {
            let (item, bounds) = p.func(start, total, verified)?;
            if !bounds.is_empty() {
                traits.function_bounds.insert(item.name.clone(), bounds);
            }
            let name = public.then(|| item.name.clone());
            file.program.functions.push(item);
            name
        } else if total || verified {
            return Err(p.err("function attribute must precede fn"));
        } else if p.eat("trait") {
            let item = p.trait_decl(start)?;
            let name = public.then(|| item.name.clone());
            traits.declarations.push(item);
            name
        } else if !public && p.eat("impl") {
            let (types, constants, impl_bounds) = p.generic_parameters(true)?;
            let receiver = p.ident()?;
            if p.eat("for") {
                if !types.is_empty() || !constants.is_empty() {
                    return Err(p.err("trait impl must be nongeneric"));
                }
                let implementer = p.ty()?;
                p.need("{")?;
                let mut functions = Vec::new();
                while !p.eat("}") {
                    let start = p.start();
                    let (total, verified) = p.attributes()?;
                    p.need("fn")?;
                    let (function, bounds) = p.func(start, total, verified)?;
                    if !bounds.is_empty() {
                        return Err(p.err("trait impl methods cannot declare bounds"));
                    }
                    functions.push(function);
                }
                traits.impls.push(TraitImpl {
                    interface: receiver,
                    implementer,
                    functions,
                    span: p.span(start),
                });
                continue;
            }
            if types.len() + constants.len() > 4 {
                return Err(p.err("impl supports at most four generic parameters"));
            }
            if types.iter().chain(&constants).any(|n| n == &receiver) {
                return Err(p.err("impl binder must not shadow its receiver record"));
            }
            let target_args = p.type_arguments()?;
            if target_args != methods::binder_arguments(&types, &constants) {
                return Err(p.err("impl target must repeat all type and const binders in order"));
            }
            p.need("{")?;
            if p.at("}") {
                return Err(p.err("impl requires at least one method"));
            }
            while !p.eat("}") {
                let start = p.start();
                let (total, verified) = p.attributes()?;
                let public = p.eat("pub");
                p.need("fn")?;
                let (mut function, bounds) = p.func(start, total, verified)?;
                if !bounds.is_empty() {
                    return Err(p.err("declare inherent method bounds on the impl header"));
                }
                if !function.const_generics.is_empty() {
                    return Err(p.err("method-local const parameters are not supported"));
                }
                if !function.generics.is_empty() && !impl_bounds.is_empty() {
                    return Err(p.err("method-local types with bounded impls are not supported"));
                }
                if types.len() + constants.len() + function.generics.len() > 4 {
                    return Err(
                        p.err("impl and method support at most four combined generic parameters")
                    );
                }
                if function.generics.iter().any(|name| {
                    name == &receiver || types.contains(name) || constants.contains(name)
                }) {
                    return Err(
                        p.err("method-local binder must not shadow the receiver or impl binders")
                    );
                }
                // The ordinary function template stores owner types, method
                // types, then owner consts. Keep the receiver arity separate.
                let owner_shape = (types.len(), constants.len());
                let mut generics = types.clone();
                generics.append(&mut function.generics);
                function.generics = generics;
                function.const_generics.clone_from(&constants);
                methods.push(ProjectMethod {
                    receiver: receiver.clone(),
                    bounds: impl_bounds.clone(),
                    owner_shape,
                    function,
                    public,
                });
            }
            None
        } else if p.eat("struct") {
            let item = p.structure(start)?;
            let name = public.then(|| item.name.clone());
            file.program.structs.push(item);
            name
        } else if p.eat("enum") {
            let item = p.enumeration(start)?;
            let name = public.then(|| item.name.clone());
            file.program.enums.push(item);
            name
        } else if p.eat("const") {
            let item = p.constant(start)?;
            let name = public.then(|| item.name.clone());
            file.program.constants.push(item);
            name
        } else if public {
            return Err(p.err("pub must precede fn, struct, enum, or const declaration"));
        } else if p.at("mod") || p.at("use") {
            if !allow_modules {
                return Err(p.err("module directives require parse_module and project resolution"));
            }
            if p.eat("mod") {
                let name = p.ident()?;
                p.need(";")?;
                file.modules.push(ModuleDecl {
                    name,
                    span: p.span(start),
                });
            } else {
                p.need("use")?;
                file.imports.push(p.import(start)?);
            }
            None
        } else {
            return Err(p.err("expected fn, struct, enum, const, mod, or use declaration"));
        };
        if let Some(name) = name {
            file.public.insert(name);
        }
    }
    traits.call_span = p.trait_call;
    Ok(RawProjectModule::new(
        file,
        methods,
        traits,
        p.saw_method_call,
        tokens,
    ))
}

struct Parser<'s, 't> {
    tokens: &'t [Token<'s>],
    i: usize,
    depth: usize,
    expr_start: Option<usize>,
    pending_eq: bool,
    saw_method_call: bool,
    trait_call: Option<Span>,
}

impl<'s> Parser<'s, '_> {
    fn peek(&self) -> Token<'s> {
        let t = self.tokens[self.i];
        if self.pending_eq {
            // A type-list closer consumed only the leading '>' of '>='.
            Token {
                kind: Kind::Symbol,
                text: "=",
                span: Span {
                    start: t.span.start + 1,
                    end: t.span.end,
                },
            }
        } else {
            t
        }
    }
    fn start(&self) -> usize {
        self.peek().span.start
    }
    fn span(&self, start: usize) -> Span {
        Span {
            start,
            end: if self.pending_eq {
                self.peek().span.start
            } else {
                self.tokens[self.i - 1].span.end
            },
        }
    }
    fn err(&self, s: &str) -> Diagnostic {
        Diagnostic {
            span: self.peek().span,
            message: s.into(),
        }
    }
    fn at(&self, s: &str) -> bool {
        self.peek().text == s
    }
    fn eat(&mut self, s: &str) -> bool {
        if self.at(s) {
            self.pending_eq = false;
            self.i += 1;
            true
        } else {
            false
        }
    }
    fn need(&mut self, s: &str) -> P<()> {
        if self.eat(s) {
            Ok(())
        } else {
            Err(self.err(&format!("expected `{s}`")))
        }
    }
    fn ident(&mut self) -> P<String> {
        let t = self.peek();
        if t.kind != Kind::Word || reserved(t.text) {
            return Err(self.err("expected an identifier"));
        }
        self.i += 1;
        Ok(t.text.into())
    }
    /// These two names were ordinary record fields before the sum accessor
    /// forms were introduced. They remain identifiers in unambiguous field
    /// positions only, while their expression-call syntax is still reserved.
    fn field_ident(&mut self) -> P<String> {
        let t = self.peek();
        if matches!(t.text, "payload" | "is_variant") {
            self.i += 1;
            return Ok(t.text.into());
        }
        self.ident()
    }
    fn import(&mut self, start: usize) -> P<ImportDecl> {
        self.need("crate")?;
        self.need("::")?;
        let mut path = vec![self.ident()?];
        while self.eat("::") {
            path.push(self.ident()?);
        }
        let alias = if self.eat("as") {
            Some(self.ident()?)
        } else {
            None
        };
        self.need(";")?;
        Ok(ImportDecl {
            path,
            alias,
            span: self.span(start),
        })
    }
    fn variant_path(&mut self) -> P<(String, Vec<Type>, String)> {
        let enum_name = self.ident()?;
        self.need("::")?;
        let type_args = if self.at("<") {
            let args = self.type_arguments()?;
            self.need("::")?;
            args
        } else {
            vec![]
        };
        let variant = self.ident()?;
        Ok((enum_name, type_args, variant))
    }
    fn nested<T>(&mut self, f: impl FnOnce(&mut Self) -> P<T>) -> P<T> {
        if self.depth >= MAX_NESTING {
            return Err(self.err("syntax nesting limit exceeded"));
        }
        self.depth += 1;
        let result = f(self);
        self.depth -= 1;
        result
    }
    // The lexer preserves >= for expressions. When a generic/type list
    // expects a closing >, consume just that character and expose '='.
    // In particular Result<String,Vec<u8>>=... closes both lists.
    fn eat_list_end(&mut self, end: &str) -> bool {
        if end == ">" && self.at(">=") {
            self.pending_eq = true;
            return true;
        }
        self.eat(end)
    }

    // Caller consumes opening delimiter; trailing commas are permitted.
    fn list<T>(&mut self, end: &str, mut element: impl FnMut(&mut Self) -> P<T>) -> P<Vec<T>> {
        let mut v = vec![];
        if !self.eat_list_end(end) {
            loop {
                v.push(element(self)?);
                if self.eat_list_end(end) {
                    break;
                }
                self.need(",")?;
                if self.eat_list_end(end) {
                    break;
                }
            }
        }
        Ok(v)
    }
    fn generics(&mut self) -> P<Vec<String>> {
        if !self.eat("<") {
            return Ok(vec![]);
        }
        if self.at(">") || self.at(">=") {
            return Err(self.err("empty generic parameter list"));
        }
        self.list(">", Self::ident)
    }
    fn bounded_generics(&mut self) -> P<(Vec<String>, Vec<String>)> {
        let (types, consts, _) = self.generic_parameters(false)?;
        Ok((types, consts))
    }
    fn generic_parameters(
        &mut self,
        allow_bounds: bool,
    ) -> P<(Vec<String>, Vec<String>, Vec<TypeBound>)> {
        if !self.eat("<") {
            return Ok((vec![], vec![], vec![]));
        }
        if self.at(">") || self.at(">=") {
            return Err(self.err("empty generic parameter list"));
        }
        let (mut types, mut constants, mut bounds) = (vec![], vec![], vec![]);
        self.list(">", |p| {
            let is_const = p.eat("const");
            if !is_const && !constants.is_empty() {
                return Err(p.err("type parameters must precede const parameters"));
            }
            let name = p.ident()?;
            if is_const {
                p.need(":")?;
                p.need("u64")?;
                constants.push(name);
            } else {
                if allow_bounds && p.eat(":") {
                    let start = p.start();
                    let interface = p.ident()?;
                    bounds.push(TypeBound {
                        parameter: name.clone(),
                        interface,
                        span: p.span(start),
                    });
                }
                types.push(name);
            }
            Ok(())
        })?;
        if !bounds.is_empty() && (bounds.len() != types.len() || !constants.is_empty()) {
            return Err(self.err("bounded templates require one trait bound per type parameter and no const parameters"));
        }
        Ok((types, constants, bounds))
    }
    fn generic_argument(&mut self) -> P<Type> {
        if !self.eat("const") {
            return self.ty();
        }
        let t = self.peek();
        let value = if t.kind == Kind::Int {
            let n = t
                .integer::<u64>()
                .ok_or_else(|| self.err("const argument must fit u64"))?;
            self.i += 1;
            ConstArgument::Literal(n)
        } else {
            ConstArgument::Name(self.ident()?)
        };
        Ok(Type::ConstArg(value))
    }
    fn type_arguments(&mut self) -> P<Vec<Type>> {
        if !self.eat("<") {
            return Ok(vec![]);
        }
        if self.at(">") || self.at(">=") {
            return Err(self.err("empty type argument list"));
        }
        self.list(">", Self::generic_argument)
    }
    fn ty(&mut self) -> P<Type> {
        self.nested(|p| {
            if p.eat("&") {
                return Ok(Type::Ref {
                    mutable: p.eat("mut"),
                    inner: Box::new(p.ty()?),
                });
            }
            if p.eat("[") {
                let inner = Box::new(p.ty()?);
                if p.eat(";") {
                    let t = p.peek();
                    let ty = match t.kind {
                        Kind::Int => {
                            let n = t
                .integer::<usize>()
                .ok_or_else(|| p.err("array length too large"))?;
                            p.i += 1;
                            Type::Array(inner, n)
                        }
                        Kind::Word if !reserved(t.text) => Type::ArrayConst(inner, p.ident()?),
                        _ => {
                            return Err(p.err(
                                "array length must be a nonnegative integer literal or constant name",
                            ));
                        }
                    };
                    p.need("]")?;
                    return Ok(ty);
                }
                p.need("]")?;
                return Ok(Type::Slice(inner));
            }
            if p.eat("(") {
                p.need(")")?;
                return Ok(Type::Unit);
            }
            if let Some(primitive) = primitive_type(p.peek().text) {
                p.i += 1;
                return Ok(primitive);
            }
            let mut name = p.ident()?;
            while p.eat("::") {
                name.push_str("::");
                name.push_str(&p.ident()?);
            }
            let args = p.type_arguments()?;
            Ok(Type::Named(name, args))
        })
    }
    fn param(&mut self, allow_mut: bool) -> P<Param> {
        let start = self.start();
        let mutable = allow_mut && self.eat("mut");
        let name = if allow_mut {
            self.ident()?
        } else {
            self.field_ident()?
        };
        self.need(":")?;
        let ty = self.ty()?;
        Ok(Param {
            name,
            ty,
            mutable,
            span: self.span(start),
        })
    }
    fn constant(&mut self, start: usize) -> P<ConstDecl> {
        let name = self.ident()?;
        self.need(":")?;
        let ty = self.ty()?;
        self.need("=")?;
        let value = self.expr()?;
        self.need(";")?;
        Ok(ConstDecl {
            name,
            ty,
            value,
            span: self.span(start),
        })
    }
    fn structure(&mut self, start: usize) -> P<StructDecl> {
        let name = self.ident()?;
        let (generics, const_generics) = self.bounded_generics()?;
        self.need("{")?;
        let fields = self.list("}", |p| p.param(false))?;
        Ok(StructDecl {
            name,
            generics,
            const_generics,
            fields,
            span: self.span(start),
        })
    }
    fn enumeration(&mut self, start: usize) -> P<EnumDecl> {
        let name = self.ident()?;
        let generics = self.generics()?;
        self.need("{")?;
        let variants = self.list("}", |p| {
            let v = p.ident()?;
            let args = if p.eat("(") {
                // An empty tuple payload must not silently become a unit
                // constructor in the AST, which stores only the payload types.
                if p.at(")") {
                    return Err(p.err("empty enum payload; omit parentheses for a unit variant"));
                }
                p.list(")", Self::ty)?
            } else {
                vec![]
            };
            Ok((v, args))
        })?;
        Ok(EnumDecl {
            name,
            generics,
            variants,
            span: self.span(start),
        })
    }
    fn attributes(&mut self) -> P<(bool, bool)> {
        let (mut total, mut verified) = (false, false);
        while self.eat("#") {
            self.need("[")?;
            let a = self.peek();
            match a.text {
                "total" if !total => total = true,
                "verified" if !verified => verified = true,
                _ => return Err(self.err("unknown or repeated function attribute")),
            }
            self.i += 1;
            self.need("]")?;
        }
        Ok((total, verified))
    }
    fn trait_decl(&mut self, start: usize) -> P<TraitDecl> {
        let name = self.ident()?;
        self.need("{")?;
        let mut methods = Vec::new();
        while !self.eat("}") {
            let start = self.start();
            self.need("fn")?;
            let name = self.ident()?;
            self.need("(")?;
            let params = self.list(")", |p| p.param(false))?;
            let ret = if self.eat("->") {
                self.ty()?
            } else {
                Type::Unit
            };
            // The raw signature grammar admits only leaf value types.
            // Check before module resolution, which treats Self specially.
            if params.iter().any(|p| !traits::signature_value(&p.ty))
                || !(ret == Type::Unit || traits::signature_value(&ret))
            {
                return Err(Diagnostic {
                    span: self.span(start),
                    message: "trait signature requires scalar or Self value types".into(),
                });
            }
            if !self.eat(";") {
                return Err(self.err("trait signature requires ';' (abstract contracts and bodies are not supported)"));
            }
            methods.push(TraitSignature {
                name,
                params,
                ret,
                span: self.span(start),
            });
        }
        Ok(TraitDecl {
            name,
            methods,
            span: self.span(start),
        })
    }

    fn func(&mut self, start: usize, total: bool, verified: bool) -> P<(Function, Vec<TypeBound>)> {
        let name = self.ident()?;
        let (generics, const_generics, bounds) = self.generic_parameters(true)?;
        self.need("(")?;
        let params = self.list(")", |p| p.param(true))?;
        let ret = if self.eat("->") {
            self.ty()?
        } else {
            Type::Unit
        };
        let (mut requires, mut ensures, mut decreases) = (vec![], vec![], None);
        let mut effects = None;
        loop {
            if self.eat("requires") {
                requires.push(self.braced_expr()?);
            } else if self.eat("ensures") {
                ensures.push(self.braced_expr()?);
            } else if self.eat("effects") {
                if effects.is_some() {
                    return Err(self.err("repeated effects clause"));
                }
                self.need("[")?;
                let names = self.list("]", |p| {
                    let effect = if p.eat("Alloc") {
                        Effect::Alloc
                    } else if p.eat("Io") {
                        Effect::Io
                    } else {
                        return Err(p.err("unknown effect (expected Alloc or Io)"));
                    };
                    Ok(effect)
                })?;
                let mut unique = Vec::new();
                for name in names {
                    if unique.contains(&name) {
                        return Err(self.err("duplicate effect"));
                    }
                    unique.push(name);
                }
                effects = Some(unique);
            } else if self.at("decreases") {
                if decreases.is_some() {
                    return Err(self.err("repeated decreases clause"));
                }
                self.i += 1;
                decreases = Some(self.braced_expr()?);
            } else {
                break;
            }
        }
        let body = self.block()?;
        Ok((
            Function {
                name,
                generics,
                const_generics,
                params,
                ret,
                total,
                verified,
                effects: effects.unwrap_or_default(),
                requires,
                ensures,
                decreases,
                body,
                span: self.span(start),
            },
            bounds,
        ))
    }
    fn braced_expr(&mut self) -> P<Expr> {
        self.need("{")?;
        let e = self.expr()?;
        self.need("}")?;
        Ok(e)
    }
    fn block(&mut self) -> P<Vec<Stmt>> {
        self.nested(|p| {
            p.need("{")?;
            let mut v = vec![];
            while !p.eat("}") {
                if p.peek().kind == Kind::End {
                    return Err(p.err("expected `}`"));
                }
                v.push(p.stmt()?);
            }
            Ok(v)
        })
    }
    fn stmt(&mut self) -> P<Stmt> {
        self.nested(|p| {
            let start = p.start();
            let kind = if p.at("{") {
                StmtKind::Block(p.block()?)
            } else if p.eat("let") {
                let mutable = p.eat("mut");
                let name = p.ident()?;
                let ty = if p.eat(":") { Some(p.ty()?) } else { None };
                p.need("=")?;
                let value = p.expr()?;
                p.need(";")?;
                StmtKind::Let {
                    name,
                    ty,
                    mutable,
                    value,
                }
            } else if p.at("const") {
                return Err(p.err("const declarations must be at module scope"));
            } else if p.eat("if") {
                let condition = p.expr()?;
                let then_body = p.block()?;
                let else_body = if !p.eat("else") {
                    vec![]
                } else if p.at("if") {
                    vec![p.stmt()?]
                } else {
                    p.block()?
                };
                StmtKind::If {
                    condition,
                    then_body,
                    else_body,
                }
            } else if p.eat("while") {
                let condition = p.expr()?;
                let mut invariants = Vec::new();
                let mut decreases = None;
                loop {
                    if p.eat("invariant") {
                        invariants.push(p.braced_expr()?);
                    } else if p.at("decreases") {
                        if decreases.is_some() {
                            return Err(p.err("repeated decreases clause"));
                        }
                        p.i += 1;
                        decreases = Some(p.braced_expr()?);
                    } else {
                        break;
                    }
                }
                let body = p.block()?;
                StmtKind::While {
                    condition,
                    invariants,
                    decreases,
                    body,
                }
            } else if p.eat("for") {
                let name = p.ident()?;
                p.need(":")?;
                let ty = p.ty()?;
                p.need("in")?;
                let start = p.expr()?;
                p.need("..")?;
                let end = p.expr()?;
                let mut invariants = vec![];
                while p.eat("invariant") {
                    invariants.push(p.braced_expr()?);
                }
                if p.at("decreases") {
                    return Err(p.err("range loops have an implicit decreasing measure"));
                }
                let body = p.block()?;
                StmtKind::ForRange {
                    name,
                    ty,
                    start,
                    end,
                    invariants,
                    body,
                }
            } else if p.eat("match") {
                let scrutinee = p.expr()?;
                p.need("{")?;
                let arms = p.list("}", |p| {
                    let start = p.start();
                    let (enum_name, type_args, variant) = p.variant_path()?;
                    let bindings = if p.eat("(") {
                        if p.at(")") {
                            return Err(p.err(
                                "empty match payload pattern; omit parentheses for a unit variant",
                            ));
                        }
                        p.list(")", |p| {
                            if p.at("_") {
                                return Err(
                                    p.err("wildcards are not supported in payload patterns")
                                );
                            }
                            p.ident()
                        })?
                    } else {
                        vec![]
                    };
                    p.need("=>")?;
                    let body = p.block()?;
                    Ok(MatchArm {
                        enum_name,
                        type_args,
                        variant,
                        bindings,
                        body,
                        span: p.span(start),
                    })
                })?;
                StmtKind::Match { scrutinee, arms }
            } else if p.eat("break") {
                p.need(";")?;
                StmtKind::Break
            } else if p.eat("continue") {
                p.need(";")?;
                StmtKind::Continue
            } else if p.eat("return") {
                let v = if p.at(";") { None } else { Some(p.expr()?) };
                p.need(";")?;
                StmtKind::Return(v)
            } else if p.eat("assert") {
                p.need("(")?;
                let e = p.expr()?;
                p.need(")")?;
                p.need(";")?;
                StmtKind::Assert(e)
            } else {
                let target = p.expr()?;
                let k = if p.eat("=") {
                    let value = p.expr()?;
                    StmtKind::Assign { target, value }
                } else {
                    StmtKind::Expr(target)
                };
                p.need(";")?;
                k
            };
            Ok(Stmt {
                kind,
                span: p.span(start),
            })
        })
    }
    fn expr(&mut self) -> P<Expr> {
        let saved = self.expr_start;
        let start = *self.expr_start.get_or_insert(self.i);
        let e = self.binary(0);
        // Flat chains otherwise build a recursive AST even without deeply nested source.
        let result = if self.i.saturating_sub(start) > MAX_EXPR_TOKENS {
            Err(self.err("expression token limit exceeded"))
        } else {
            e
        };
        self.expr_start = saved;
        result
    }
    fn consumed_expr_tokens(&self) -> usize {
        self.i.saturating_sub(self.expr_start.unwrap_or(self.i))
    }

    /// Check that at least one token remains in the current expression budget.
    fn budget(&self) -> P<()> {
        if self.consumed_expr_tokens() >= MAX_EXPR_TOKENS {
            return Err(self.err("expression token limit exceeded"));
        }
        Ok(())
    }

    /// Postfix operators may consume the last available token, so check the
    /// inclusive maximum after a complete postfix, not before a new operand.
    fn check_consumed_budget(&self) -> P<()> {
        if self.consumed_expr_tokens() > MAX_EXPR_TOKENS {
            return Err(self.err("expression token limit exceeded"));
        }
        Ok(())
    }
    fn binary(&mut self, min_prec: u8) -> P<Expr> {
        self.nested(|p| {
            p.budget()?;
            let start = p.start();
            let mut left = p.prefix()?;
            while let Some((prec, op, tokens)) = p.infix() {
                if prec < min_prec {
                    break;
                }
                p.i += tokens;
                let right = p.binary(prec + 1)?;
                left = Expr {
                    kind: ExprKind::Binary(op, Box::new(left), Box::new(right)),
                    span: p.span(start),
                };
            }
            Ok(left)
        })
    }
    // Keep individual angle tokens available to the type parser. A shift
    // consumes two adjacent angle tokens only in an infix expression slot.
    fn infix(&self) -> Option<(u8, BinOp, usize)> {
        let t = self.peek();
        if matches!(t.text, "<" | ">")
            && let Some(next) = self.tokens.get(self.i + 1)
            && next.text == t.text
            && t.span.end == next.span.start
        {
            return Some((
                8,
                if t.text == "<" {
                    BinOp::Shl
                } else {
                    BinOp::Shr
                },
                2,
            ));
        }
        infix(t.text).map(|(prec, op)| (prec, op, 1))
    }

    fn prefix(&mut self) -> P<Expr> {
        let start = self.start();
        let kind = if self.eat("!") {
            ExprKind::Unary(UnOp::Not, Box::new(self.nested(Self::prefix)?))
        } else if self.eat("~") {
            ExprKind::Unary(UnOp::BitNot, Box::new(self.nested(Self::prefix)?))
        } else if self.eat("-") {
            ExprKind::Unary(UnOp::Neg, Box::new(self.nested(Self::prefix)?))
        } else if self.eat("*") {
            ExprKind::Deref(Box::new(self.nested(Self::prefix)?))
        } else if self.eat("&") {
            let mutable = self.eat("mut");
            let expr = Box::new(self.nested(Self::prefix)?);
            ExprKind::Borrow { mutable, expr }
        } else {
            let mut e = self.atom()?;
            loop {
                if self.eat("[") {
                    if self.at("..") {
                        return Err(self.err("slice range requires a start expression"));
                    }
                    let sub = self.expr()?;
                    let kind = if self.eat("..") {
                        if self.at("=") {
                            return Err(self.err("inclusive slice ranges are not supported"));
                        }
                        if self.at("]") {
                            return Err(self.err("slice range requires an end expression"));
                        }
                        let end = Box::new(self.expr()?);
                        ExprKind::RangeIndex {
                            base: Box::new(e),
                            start: Box::new(sub),
                            end,
                        }
                    } else {
                        ExprKind::Index(Box::new(e), Box::new(sub))
                    };
                    self.need("]")?;
                    e = Expr {
                        kind,
                        span: self.span(start),
                    };
                } else if self.eat(".") {
                    let kind = if self.eat("len") {
                        self.need("(")?;
                        self.need(")")?;
                        ExprKind::Len(Box::new(e))
                    } else {
                        let name_span = self.peek().span;
                        let name = self.field_ident()?;
                        let type_args = if self.eat("::") {
                            if !self.at("<") {
                                return Err(self.err("expected explicit method type arguments"));
                            }
                            self.type_arguments()?
                        } else {
                            vec![]
                        };
                        if !type_args.is_empty() || self.at("(") {
                            self.need("(")?;
                            self.saw_method_call = true;
                            ExprKind::MethodCall {
                                receiver: Box::new(e),
                                name,
                                name_span,
                                type_args,
                                args: self.list(")", Self::expr)?,
                            }
                        } else {
                            ExprKind::Field(Box::new(e), name)
                        }
                    };
                    e = Expr {
                        kind,
                        span: self.span(start),
                    };
                } else {
                    break;
                }
                self.check_consumed_budget()?;
            }
            return Ok(e);
        };
        Ok(Expr {
            kind,
            span: self.span(start),
        })
    }
    fn atom(&mut self) -> P<Expr> {
        let t = self.peek();
        let kind = if self.eat("true") {
            ExprKind::Bool(true)
        } else if self.eat("false") {
            ExprKind::Bool(false)
        } else if self.eat("result") {
            ExprKind::Result
        } else if self.eat("old") {
            self.need("(")?;
            let e = self.expr()?;
            self.need(")")?;
            ExprKind::Old(Box::new(e))
        } else if self.eat("len") {
            self.need("(")?;
            let e = self.expr()?;
            self.need(")")?;
            ExprKind::Len(Box::new(e))
        } else if self.eat("cast") {
            self.need("::")?;
            self.need("<")?;
            let target = self.ty()?;
            self.need(">")?;
            self.need("(")?;
            let operand = Box::new(self.expr()?);
            self.need(")")?;
            ExprKind::Cast { target, operand }
        } else if self.eat("is_variant") {
            self.need("(")?;
            let value = Box::new(self.expr()?);
            self.need(",")?;
            let (enum_name, type_args, variant) = self.variant_path()?;
            self.need(")")?;
            ExprKind::IsVariant {
                value,
                enum_name,
                type_args,
                variant,
            }
        } else if self.eat("payload") {
            self.need("(")?;
            let value = Box::new(self.expr()?);
            self.need(",")?;
            let (enum_name, type_args, variant) = self.variant_path()?;
            self.need(",")?;
            let token = self.peek();
            if token.kind != Kind::Int {
                return Err(self.err("payload index must be a nonnegative integer literal"));
            }
            let index = token
                .integer::<usize>()
                .ok_or_else(|| self.err("payload index too large"))?;
            self.i += 1;
            self.need(")")?;
            ExprKind::Payload {
                value,
                enum_name,
                type_args,
                variant,
                index,
            }
        } else if self.eat("new") {
            let name = self.ident()?;
            let type_args = self.type_arguments()?;
            self.need("{")?;
            let fields = self.list("}", |p| {
                let span = p.peek().span;
                let name = p.field_ident()?;
                let value = if !reserved(&name) && (p.at(",") || p.at("}")) {
                    p.check_consumed_budget()?;
                    Expr {
                        kind: ExprKind::Var(name.clone()),
                        span,
                    }
                } else {
                    p.need(":")?;
                    p.expr()?
                };
                Ok((name, value))
            })?;
            ExprKind::Record {
                name,
                type_args,
                fields,
            }
        // Require the explicit qualifier prefix before consuming '<'.
        // A stray or separated shift angle retains its old error location.
        } else if self.at("<")
            && self
                .tokens
                .get(self.i + 1)
                .is_some_and(|t| t.kind == Kind::Word)
            && self.tokens.get(self.i + 2).is_some_and(|t| t.text == "as")
        {
            self.need("<")?;
            let implementer = self.ty()?;
            self.need("as")?;
            let interface = self.ident()?;
            self.need(">")?;
            self.need("::")?;
            let name = self.ident()?;
            let name_span = self.tokens[self.i - 1].span;
            self.need("(")?;
            let args = self.list(")", Self::expr)?;
            self.trait_call.get_or_insert(name_span);
            ExprKind::TraitCall {
                implementer,
                interface,
                name,
                name_span,
                args,
            }
        } else if t.kind == Kind::Int {
            let n = t
                .integer::<i128>()
                .ok_or_else(|| self.err("integer literal too large"))?;
            self.i += 1;
            ExprKind::Int(n)
        } else if self.eat("(") {
            let e = self.expr()?;
            self.need(")")?;
            e.kind
        } else if self.eat("[") {
            ExprKind::Array(self.list("]", Self::expr)?)
        } else if self.at("forall") || self.at("exists") {
            self.i += 1;
            let universal = t.text == "forall";
            let name = self.ident()?;
            self.need(":")?;
            let ty = self.ty()?;
            self.need("in")?;
            let lower = Box::new(self.expr()?);
            self.need("..")?;
            let upper = Box::new(self.expr()?);
            let body = Box::new(self.braced_expr()?);
            ExprKind::Quantifier {
                universal,
                name,
                ty,
                lower,
                upper,
                body,
            }
        } else if t.kind == Kind::Word && !reserved(t.text) {
            let mut components = vec![self.ident()?];
            let mut type_args = None;
            while self.eat("::") {
                if self.at("<") {
                    if components.len() != 1 {
                        return Err(self.err("generic call requires a direct function name"));
                    }
                    type_args = Some(self.type_arguments()?);
                    break;
                }
                components.push(self.ident()?);
                self.check_consumed_budget()?;
            }
            if let Some(type_args) = type_args {
                let name = components.remove(0);
                if self.eat("::") {
                    let variant = self.ident()?;
                    if self.eat("(") {
                        if self.at(")") {
                            return Err(
                                self.err("empty enum payload; omit parentheses for a unit variant")
                            );
                        }
                        let args = self.list(")", Self::expr)?;
                        ExprKind::EnumConstruct {
                            name,
                            type_args,
                            variant,
                            args,
                        }
                    } else {
                        ExprKind::EnumVariant {
                            name,
                            type_args,
                            variant,
                        }
                    }
                } else {
                    self.need("(")?;
                    let args = self.list(")", Self::expr)?;
                    ExprKind::GenericCall {
                        name,
                        type_args,
                        args,
                    }
                }
            } else if self.eat("(") {
                ExprKind::Call(components.join("::"), self.list(")", Self::expr)?)
            } else if components.len() == 2 {
                let variant = components
                    .pop()
                    .ok_or_else(|| self.err("expected enum variant"))?;
                let name = components
                    .pop()
                    .ok_or_else(|| self.err("expected enum name"))?;
                ExprKind::EnumVariant {
                    name,
                    type_args: vec![],
                    variant,
                }
            } else if components.len() == 1 {
                ExprKind::Var(components.remove(0))
            } else {
                return Err(self.err("expected Enum::Variant or qualified call"));
            }
        } else {
            return Err(self.err("expected an expression"));
        };
        Ok(Expr {
            kind,
            span: self.span(t.span.start),
        })
    }
}

fn infix(t: &str) -> Option<(u8, BinOp)> {
    use BinOp::*;
    Some(match t {
        "||" => (1, Or),
        "&&" => (2, And),
        "==" => (3, Eq),
        "!=" => (3, Ne),
        "<" => (4, Lt),
        "<=" => (4, Le),
        ">" => (4, Gt),
        ">=" => (4, Ge),
        "|" => (5, BitOr),
        "^" => (6, BitXor),
        "&" => (7, BitAnd),
        "+" => (9, Add),
        "-" => (9, Sub),
        "*" => (10, Mul),
        "/" => (10, Div),
        "%" => (10, Rem),
        _ => return None,
    })
}
