//! Elaboration of copy-value inherent methods into ordinary function calls.
//!
//! Only explicit local types participate in lookup. The generated ordinary
//! calls still undergo the normal MIR type and contract checks.
use crate::*;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug)]
pub struct ProjectMethod {
    pub receiver: String,
    pub bounds: Vec<TypeBound>,
    pub owner_shape: (usize, usize),
    pub function: Function,
    pub public: bool,
}

impl ProjectMethod {
    /// Local synthetic spelling. The module resolver frames this with the
    /// defining module identity, preserving existing local method symbols.
    pub fn local_symbol(&self) -> String {
        let receiver = &self.receiver;
        let name = &self.function.name;
        format!(
            "__rable_value_method_{}_{receiver}_{}_{name}",
            receiver.len(),
            name.len()
        )
    }
}

/// A method whose nominal receiver, signature, body and source location
/// have already been rewritten by ordinary module resolution.
pub struct ResolvedMethod {
    pub receiver: String,
    pub owner_shape: (usize, usize),
    pub function: Function,
    pub symbol: String,
    pub owner: Vec<String>,
    pub public: bool,
}

type P<T> = Result<T, Diagnostic>;

struct Entry {
    symbol: String,
    owner: Vec<String>,
    public: bool,
    shape: (usize, usize),
    method_types: usize,
    // Argument positions are relative to the source arguments (exclude self).
    // Only exact method-local type binders may contribute evidence.
    witnesses: Vec<Option<usize>>,
}
type Catalog = BTreeMap<(String, String), Entry>;

fn error(span: Span, message: impl Into<String>) -> Diagnostic {
    Diagnostic {
        span,
        message: message.into(),
    }
}

pub(crate) fn binder_arguments(types: &[String], constants: &[String]) -> Vec<Type> {
    types
        .iter()
        .map(|n| Type::Named(n.clone(), vec![]))
        .chain(
            constants
                .iter()
                .map(|n| Type::ConstArg(ConstArgument::Name(n.clone()))),
        )
        .collect()
}

fn scalar(ty: &Type) -> bool {
    matches!(
        ty,
        Type::I8
            | Type::I16
            | Type::I32
            | Type::I64
            | Type::U8
            | Type::U16
            | Type::U32
            | Type::U64
            | Type::Bool
    )
}

/// Exact syntactic scalar evidence, not expression typing or a default
/// integer-width rule. The caller supplies its lexical name lookup policy.
pub fn direct_scalar_evidence(
    expr: &Expr,
    lookup: impl FnOnce(&str) -> Option<Type>,
) -> Option<Type> {
    let ty = match &expr.kind {
        ExprKind::Bool(_) => Type::Bool,
        ExprKind::ConstValue { ty, .. } | ExprKind::Cast { target: ty, .. } => ty.clone(),
        ExprKind::Var(name) => lookup(name)?,
        _ => return None,
    };
    scalar(&ty).then_some(ty)
}

type NominalShapes = BTreeMap<String, (usize, usize)>;

fn scalar_or_binder(ty: &Type, binders: &[String]) -> bool {
    scalar(ty) || matches!(ty, Type::Named(name, args) if args.is_empty() && binders.contains(name))
}

fn scalar_arguments(args: &[Type], (types, consts): (usize, usize), binders: &[String]) -> bool {
    args.len() == types + consts
        && args[..types]
            .iter()
            .all(|arg| scalar_or_binder(arg, binders))
        && args[types..].iter().all(|t| matches!(t, Type::ConstArg(_)))
}

fn copy_value_type(ty: &Type, shapes: &NominalShapes, binders: &[String]) -> bool {
    match ty {
        Type::Named(name, args) if !binders.contains(name) => shapes
            .get(name)
            .is_some_and(|shape| scalar_arguments(args, *shape, binders)),
        _ => scalar_or_binder(ty, binders),
    }
}

pub(crate) fn elaborate(
    file: &mut ModuleFile,
    methods: Vec<ProjectMethod>,
    identifiers: &BTreeMap<String, Span>,
) -> P<()> {
    // Standalone and specialized source entry points retain the old closed,
    // file-local method profile. Only the ordinary project resolver can
    // canonicalize imports and public visibility.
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
    let origins = file
        .program
        .functions
        .iter()
        .map(|f| (f.name.clone(), vec![]))
        .collect();
    let mut resolved = Vec::new();
    for method in methods {
        if method.function.is_generic() {
            return Err(error(
                method.function.span,
                "generic methods require ordinary project resolution",
            ));
        }
        if method.public {
            return Err(error(
                method.function.span,
                "public methods require ordinary project resolution",
            ));
        }
        let symbol = method.local_symbol();
        if let Some(span) = identifiers.get(symbol.as_str()) {
            return Err(error(
                *span,
                "source identifier collides with generated method symbol",
            ));
        }
        resolved.push(ResolvedMethod {
            receiver: method.receiver,
            owner_shape: method.owner_shape,
            function: method.function,
            symbol,
            owner: vec![],
            public: false,
        });
    }
    file.program = elaborate_methods(
        std::mem::take(&mut file.program),
        resolved,
        origins,
        false,
        vec![],
        vec![],
        BTreeMap::new(),
    )?;
    Ok(())
}

/// Consume the canonicalized source declarations and method catalog. This
/// is elaboration only: generated functions and calls still undergo the
/// ordinary MIR type, call and verification checks. On failure no partial
/// Program is returned.
pub fn elaborate_resolved_methods(
    program: Program,
    methods: Vec<ResolvedMethod>,
    origins: BTreeMap<String, Vec<String>>,
    traits: Vec<TraitDecl>,
    impls: Vec<ResolvedTraitImpl>,
    bounds: BTreeMap<String, BTreeMap<String, String>>,
) -> P<Program> {
    elaborate_methods(program, methods, origins, true, traits, impls, bounds)
}

fn elaborate_methods(
    mut program: Program,
    methods: Vec<ResolvedMethod>,
    mut origins: BTreeMap<String, Vec<String>>,
    project: bool,
    traits: Vec<TraitDecl>,
    impls: Vec<ResolvedTraitImpl>,
    bounds: BTreeMap<String, BTreeMap<String, String>>,
) -> P<Program> {
    let mut trait_catalog = traits::register(&mut program, traits, impls, &mut origins, bounds)?;
    let records = program
        .structs
        .iter()
        // Standalone syntax and specialized entry points retain their
        // original concrete-record caller profile.
        .filter(|s| project || (s.generics.is_empty() && s.const_generics.is_empty()))
        .map(|s| (s.name.clone(), (s.generics.len(), s.const_generics.len())))
        .collect::<NominalShapes>();
    // Only ordinary source modules have canonical enum identities. Keep the
    // narrower record-only trait profile independent from inherent dispatch.
    let enums: NominalShapes = program
        .enums
        .iter()
        .filter(|_| project)
        .map(|e| (e.name.clone(), (e.generics.len(), 0)))
        .collect();
    let mut nominals = records.clone();
    nominals.extend(enums.clone());
    let mut names = program
        .functions
        .iter()
        .map(|f| f.name.clone())
        .chain(program.structs.iter().map(|s| s.name.clone()))
        .chain(program.enums.iter().map(|e| e.name.clone()))
        .chain(program.constants.iter().map(|c| c.name.clone()))
        .collect::<BTreeSet<_>>();
    let mut catalog = Catalog::new();
    for ResolvedMethod {
        receiver,
        owner_shape: shape,
        mut function,
        symbol,
        owner,
        public,
    } in methods
    {
        let span = function.span;
        if nominals.get(&receiver) != Some(&shape)
            || shape.0 > function.generics.len()
            || shape.1 != function.const_generics.len()
            || function.generics.len() + shape.1 > 4
        {
            return Err(error(
                span,
                "impl arity/kinds must match the locally declared record or enum",
            ));
        }
        let method_types = function.generics.len() - shape.0;
        let enum_method = enums.contains_key(&receiver);
        if enum_method && trait_catalog.has_bounds(&symbol) {
            return Err(error(span, "enum methods cannot declare bounds"));
        }
        if method_types != 0 && trait_catalog.has_bounds(&symbol) {
            return Err(error(
                span,
                "method-local types with bounded impls are not supported",
            ));
        }
        let receiver_ty = Type::Named(
            receiver.clone(),
            binder_arguments(&function.generics[..shape.0], &function.const_generics),
        );
        if !function
            .params
            .first()
            .is_some_and(|p| p.name == "self" && !p.mutable && p.ty == receiver_ty)
        {
            return Err(error(
                span,
                "method requires immutable first parameter 'self' with the exact impl receiver type",
            ));
        }
        if !function.effects.is_empty() || !function.total {
            return Err(error(span, "method must be effect-free and #[total]"));
        }
        let signature_value = |ty: &Type| match ty {
            ty if ty == &receiver_ty => true,
            Type::Named(name, args) if args.is_empty() => {
                function.generics.contains(name) || records.get(name) == Some(&(0, 0))
            }
            _ => scalar(ty),
        };
        // An enum conversion may change both its nominal constructor and its
        // scalar arguments. Do not widen record methods or input parameters.
        let enum_result = enum_method && copy_value_type(&function.ret, &enums, &function.generics);
        if function.params.iter().any(|p| !signature_value(&p.ty))
            || !(function.ret == Type::Unit || signature_value(&function.ret) || enum_result)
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
        if catalog
            .insert(
                (receiver.clone(), name.clone()),
                Entry {
                    symbol: symbol.clone(),
                    owner: owner.clone(),
                    public,
                    shape,
                    method_types,
                    witnesses: function
                        .params
                        .iter()
                        .skip(1)
                        .map(|p| {
                            if let Type::Named(name, args) = &p.ty
                                && args.is_empty()
                            {
                                function.generics[shape.0..]
                                    .iter()
                                    .position(|binder| binder == name)
                            } else {
                                None
                            }
                        })
                        .collect(),
                },
            )
            .is_some()
        {
            return Err(error(span, format!("duplicate method '{receiver}.{name}'")));
        }
        if !names.insert(symbol.clone()) || origins.insert(symbol.clone(), owner).is_some() {
            return Err(error(
                span,
                "source identifier collides with generated method symbol",
            ));
        }
        if function.is_generic() {
            program.scalar_only_generic_functions.insert(symbol.clone());
        }
        if trait_catalog.has_bounds(&symbol) {
            trait_catalog.set_method_receiver(&symbol, receiver_ty);
        }
        function.name = symbol;
        program.functions.push(function);
    }
    // All bounded templates, including synthesized methods, are now present.
    trait_catalog.validate(&program)?;
    let mut pass = Elaborator {
        catalog: &catalog,
        trait_catalog: &trait_catalog,
        trait_enabled: false,
        function: "",
        scopes: Vec::new(),
        enabled: false,
        infer_method_types: false,
        origin: &[],
        type_binders: &[],
    };
    for constant in &mut program.constants {
        pass.expr(&mut constant.value, false)?;
    }
    for f in &mut program.functions {
        pass.origin = origins
            .get(&f.name)
            .ok_or_else(|| error(f.span, "missing method resolution origin"))?;
        pass.type_binders = &f.generics;
        let copy_signature = |shapes: &NominalShapes| {
            f.params
                .iter()
                .all(|p| copy_value_type(&p.ty, shapes, &f.generics))
                && (f.ret == Type::Unit || copy_value_type(&f.ret, shapes, &f.generics))
        };
        pass.enabled =
            (project || !f.is_generic()) && f.effects.is_empty() && copy_signature(&nominals);
        pass.trait_enabled = project
            && f.effects.is_empty()
            && copy_signature(&records)
            && (!f.is_generic() || trait_catalog.has_bounds(&f.name));
        pass.function = &f.name;
        pass.infer_method_types = !f.is_generic();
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
    // Preserve the module resolver's declaration order, with a module's
    // methods following its ordinary functions as in local elaboration.
    program
        .functions
        .sort_by(|a, b| origins[&a.name].cmp(&origins[&b.name]));
    if !trait_catalog.is_empty() {
        program.trait_metadata = trait_catalog;
    }
    Ok(program)
}

struct Elaborator<'a> {
    catalog: &'a Catalog,
    trait_catalog: &'a TraitMetadata,
    trait_enabled: bool,
    function: &'a str,
    scopes: Vec<BTreeMap<String, Option<Type>>>,
    enabled: bool,
    infer_method_types: bool,
    origin: &'a [String],
    type_binders: &'a [String],
}

impl Elaborator<'_> {
    fn binding(&self, name: &str) -> Option<&Type> {
        self.scopes
            .iter()
            .rev()
            .find_map(|scope| scope.get(name))
            .and_then(Option::as_ref)
    }

    fn inferred_method_arguments(&self, entry: &Entry, args: &[Expr], span: Span) -> P<Vec<Type>> {
        if args.len() != entry.witnesses.len() {
            return Err(error(
                span,
                format!(
                    "method expects {} value arguments, found {}",
                    entry.witnesses.len(),
                    args.len()
                ),
            ));
        }
        let mut inferred = vec![None; entry.method_types];
        for (arg, witness) in args.iter().zip(&entry.witnesses) {
            if let Some(index) = *witness
                && let Some(ty) = direct_scalar_evidence(arg, |name| self.binding(name).cloned())
            {
                let slot = &mut inferred[index];
                if let Some(previous) = slot {
                    if *previous != ty {
                        return Err(error(
                            arg.span,
                            format!(
                                "conflicting scalar type evidence for method-local type argument {}; supply explicit method type arguments",
                                index + 1
                            ),
                        ));
                    }
                } else {
                    *slot = Some(ty);
                }
            }
        }
        let mut result = Vec::with_capacity(inferred.len());
        for (index, ty) in inferred.into_iter().enumerate() {
            result.push(ty.ok_or_else(|| {
                error(
                    span,
                    format!(
                        "method expects {} explicit method type arguments; cannot infer method-local type argument {}",
                        entry.method_types,
                        index + 1
                    ),
                )
            })?);
        }
        Ok(result)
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
            TraitCall {
                implementer,
                interface,
                name,
                name_span,
                args,
            } => {
                if !runtime || !self.trait_enabled {
                    return Err(error(
                        *name_span,
                        "qualified trait calls require ordinary nongeneric effect-free copy-value runtime code",
                    ));
                }
                if let Type::Named(binder, type_args) = implementer
                    && type_args.is_empty()
                    && self.type_binders.contains(binder)
                {
                    if self.trait_catalog.bound(self.function, binder) != Some(interface.as_str()) {
                        return Err(error(
                            *name_span,
                            "qualified call must use the exact declared trait bound",
                        ));
                    }
                    let arity = self
                        .trait_catalog
                        .member_arity(interface, name)
                        .ok_or_else(|| error(*name_span, "unknown trait member"))?;
                    if args.len() != arity {
                        return Err(error(
                            *name_span,
                            format!("trait member expects {arity} arguments"),
                        ));
                    }
                    for arg in args.iter_mut() {
                        self.expr(arg, true)?;
                    }
                    // Keep the symbolic qualifier until ordinary specialization.
                } else {
                    if self.trait_catalog.has_bounds(self.function) {
                        return Err(error(
                            *name_span,
                            "bounded generic trait call requires an explicit bound parameter",
                        ));
                    }
                    let symbol = self
                        .trait_catalog
                        .method(interface, implementer, name)
                        .ok_or_else(|| error(*name_span, "no matching concrete trait method"))?
                        .to_owned();
                    for arg in args.iter_mut() {
                        self.expr(arg, true)?;
                    }
                    e.kind = Call(symbol, std::mem::take(args));
                }
            }
            MethodCall {
                receiver,
                name,
                name_span,
                type_args: method_args,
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
                        "method calls require an ordinary effect-free copy-value function",
                    ));
                }
                let Var(local) = &receiver.kind else {
                    return Err(error(
                        receiver.span,
                        "method receiver must be an explicitly typed local or parameter",
                    ));
                };
                let Some(Type::Named(nominal, type_args)) = self.binding(local) else {
                    return Err(error(
                        receiver.span,
                        "method receiver must have an explicit record or enum type",
                    ));
                };
                if self.type_binders.contains(nominal) {
                    return Err(error(
                        receiver.span,
                        "method receiver must name a declared record or enum, not a type parameter",
                    ));
                }
                let Some(entry) = self.catalog.get(&(nominal.clone(), name.clone())) else {
                    return Err(error(
                        *name_span,
                        format!("unknown method '{nominal}.{name}'"),
                    ));
                };
                if !entry.public && entry.owner.as_slice() != self.origin {
                    return Err(error(
                        *name_span,
                        format!("method '{nominal}.{name}' is private"),
                    ));
                }
                if !scalar_arguments(type_args, entry.shape, self.type_binders) {
                    return Err(error(
                        receiver.span,
                        "method receiver requires explicit scalar and const arguments matching its template",
                    ));
                }
                if method_args.is_empty() && entry.method_types != 0 && self.infer_method_types {
                    *method_args = self.inferred_method_arguments(entry, args, *name_span)?;
                }
                if method_args.len() != entry.method_types {
                    return Err(error(
                        *name_span,
                        format!(
                            "method expects {} explicit method type arguments, found {}",
                            entry.method_types,
                            method_args.len()
                        ),
                    ));
                }
                if !method_args
                    .iter()
                    .all(|ty| scalar_or_binder(ty, self.type_binders))
                {
                    return Err(error(
                        *name_span,
                        "method-local type arguments require scalar types",
                    ));
                }
                // Ordinary monomorphization expects every type before any
                // const argument, even when the receiver has const binders.
                let mut combined = Vec::with_capacity(type_args.len() + method_args.len());
                combined.extend_from_slice(&type_args[..entry.shape.0]);
                combined.append(method_args);
                combined.extend_from_slice(&type_args[entry.shape.0..]);
                let type_args = combined;
                let symbol = entry.symbol.clone();
                for arg in args.iter_mut() {
                    self.expr(arg, true)?;
                }
                let mut actuals = Vec::with_capacity(args.len() + 1);
                actuals.push((**receiver).clone());
                actuals.append(args);
                e.kind = if type_args.is_empty() {
                    Call(symbol, actuals)
                } else {
                    GenericCall {
                        name: symbol,
                        type_args,
                        args: actuals,
                    }
                };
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
