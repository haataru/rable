//! Signature-only static trait declarations and concrete implementation catalog.
use crate::*;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Default)]
pub struct ProjectTraits {
    pub declarations: Vec<TraitDecl>,
    pub impls: Vec<TraitImpl>,
    pub call_span: Option<Span>,
    pub function_bounds: BTreeMap<String, Vec<TypeBound>>,
}
impl ProjectTraits {
    pub fn pending_span(&self) -> Option<Span> {
        self.declarations
            .first()
            .map(|d| d.span)
            .or_else(|| self.impls.first().map(|i| i.span))
            .or_else(|| {
                self.function_bounds
                    .values()
                    .flatten()
                    .next()
                    .map(|b| b.span)
            })
            .or(self.call_span)
    }
}
#[derive(Debug, Clone)]
pub struct TypeBound {
    pub parameter: String,
    pub interface: String,
    pub span: Span,
}

#[derive(Debug)]
pub struct TraitDecl {
    pub name: String,
    pub methods: Vec<TraitSignature>,
    pub span: Span,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TraitSignature {
    pub name: String,
    pub params: Vec<Param>,
    pub ret: Type,
    pub span: Span,
}
#[derive(Debug)]
pub struct TraitImpl {
    pub interface: String,
    pub implementer: Type,
    pub functions: Vec<Function>,
    pub span: Span,
}
pub struct ResolvedTraitImpl {
    pub interface: String,
    pub implementer: Type,
    pub functions: Vec<(Function, String)>,
    pub owner: Vec<String>,
    pub span: Span,
}

type P<T> = Result<T, Diagnostic>;

fn error(span: Span, message: impl Into<String>) -> Diagnostic {
    Diagnostic {
        span,
        message: message.into(),
    }
}

// Scalar tokens and length-framed record tokens occupy disjoint key spaces.
pub fn implementer_token(t: &Type) -> Option<String> {
    Some(match t {
        Type::I8 => "i8".into(),
        Type::I16 => "i16".into(),
        Type::I32 => "i32".into(),
        Type::I64 => "i64".into(),
        Type::U8 => "u8".into(),
        Type::U16 => "u16".into(),
        Type::U32 => "u32".into(),
        Type::U64 => "u64".into(),
        Type::Bool => "bool".into(),
        Type::Named(name, args) if args.is_empty() => format!("r{}_{}", name.len(), name),
        _ => return None,
    })
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct TraitMetadata {
    bounds: BTreeMap<String, BTreeMap<String, String>>,
    // Only canonical inherent methods may use their generic receiver record
    // in the bounded signature. Ordinary functions do not gain this ability.
    method_receivers: BTreeMap<String, Type>,
    interfaces: BTreeMap<String, BTreeMap<String, TraitSignature>>,
    impls: BTreeSet<(String, String)>,
    methods: BTreeMap<(String, String, String), String>,
}
impl TraitMetadata {
    pub(crate) fn set_method_receiver(&mut self, symbol: &str, ty: Type) {
        self.method_receivers.insert(symbol.to_owned(), ty);
    }
    pub fn bound(&self, function: &str, parameter: &str) -> Option<&str> {
        self.bounds
            .get(function)?
            .get(parameter)
            .map(String::as_str)
    }
    pub fn has_bounds(&self, function: &str) -> bool {
        self.bounds.contains_key(function)
    }
    pub fn has_implementation(&self, interface: &str, ty: &Type) -> bool {
        implementer_token(ty).is_some_and(|token| self.impls.contains(&(interface.into(), token)))
    }
    pub fn member_arity(&self, interface: &str, name: &str) -> Option<usize> {
        Some(self.interfaces.get(interface)?.get(name)?.params.len())
    }
    pub fn method(&self, interface: &str, ty: &Type, name: &str) -> Option<&str> {
        self.methods
            .get(&(interface.into(), implementer_token(ty)?, name.into()))
            .map(String::as_str)
    }
    pub fn is_empty(&self) -> bool {
        self.bounds.is_empty()
    }

    // Only the project elaborator constructs these tables, but the public
    // source Program is mutable. Check stale references before specialization.
    pub fn validate(&self, program: &Program) -> P<()> {
        if self.is_empty() {
            return Ok(());
        }
        let functions = program
            .functions
            .iter()
            .map(|f| (&f.name, f))
            .collect::<BTreeMap<_, _>>();
        let records = program
            .structs
            .iter()
            .filter(|s| s.generics.is_empty() && s.const_generics.is_empty())
            .map(|s| &s.name)
            .collect::<BTreeSet<_>>();
        for (name, bounds) in &self.bounds {
            let Some(f) = functions.get(name) else {
                return Err(error(Span::default(), "unknown bounded generic template"));
            };
            if !f.total
                || !f.effects.is_empty()
                || f.generics.is_empty()
                || !f.const_generics.is_empty()
                || f.generics.len() != bounds.len()
                || f.generics.len() > 4
                || f.generics.iter().any(|b| {
                    !bounds
                        .get(b)
                        .is_some_and(|i| self.interfaces.contains_key(i))
                })
            {
                return Err(error(
                    f.span,
                    "bounded generic function requires #[total], no effects and one trait per type parameter",
                ));
            }
            let receiver = self.method_receivers.get(name);
            if let Some(ty) = receiver
                && (!program.scalar_only_generic_functions.contains(name)
                    || !f
                        .params
                        .first()
                        .is_some_and(|p| p.name == "self" && !p.mutable && &p.ty == ty)
                    || !matches!(ty, Type::Named(_, args) if *args == crate::methods::binder_arguments(&f.generics, &[])))
            {
                return Err(error(f.span, "inconsistent bounded method receiver"));
            }
            let value = |ty: &Type| match ty {
                _ if Some(ty) == receiver => true,
                Type::Named(n, args) => {
                    args.is_empty() && (bounds.contains_key(n) || records.contains(n))
                }
                _ => implementer_token(ty).is_some(),
            };
            if f.params.iter().any(|p| !value(&p.ty)) || !(f.ret == Type::Unit || value(&f.ret)) {
                return Err(error(
                    f.span,
                    "bounded generic signature requires ordinary copied values",
                ));
            }
        }
        for ((interface, token, name), symbol) in &self.methods {
            let Some(f) = functions.get(symbol) else {
                return Err(error(
                    Span::default(),
                    "stale concrete trait implementation",
                ));
            };
            let signature = self
                .interfaces
                .get(interface)
                .and_then(|i| i.get(name))
                .ok_or_else(|| error(f.span, "stale trait member"))?;
            let receiver = f
                .params
                .first()
                .ok_or_else(|| error(f.span, "missing trait receiver"))?;
            let ty = &receiver.ty;
            if f.is_generic()
                || receiver.name != "self"
                || receiver.mutable
                || !f.total
                || !f.effects.is_empty()
                || implementer_token(ty).as_ref() != Some(token)
                || matches!(ty,Type::Named(n,_) if !records.contains(n))
                || !self.impls.contains(&(interface.clone(), token.clone()))
                || f.params.len() != signature.params.len()
                || f.params
                    .iter()
                    .zip(&signature.params)
                    .any(|(a, b)| a.ty != instantiate(&b.ty, ty))
                || f.ret != instantiate(&signature.ret, ty)
            {
                return Err(error(
                    f.span,
                    "stale concrete trait implementation signature",
                ));
            }
        }
        for (interface, token) in &self.impls {
            let signatures = self
                .interfaces
                .get(interface)
                .ok_or_else(|| error(Span::default(), "stale trait implementation"))?;
            if signatures.keys().any(|name| {
                !self
                    .methods
                    .contains_key(&(interface.clone(), token.clone(), name.clone()))
            }) {
                return Err(error(
                    Span::default(),
                    "incomplete concrete trait implementation",
                ));
            }
        }
        Ok(())
    }
}

fn is_self(ty: &Type) -> bool {
    matches!(ty, Type::Named(name,args) if name == "Self" && args.is_empty())
}
pub(crate) fn signature_value(ty: &Type) -> bool {
    is_self(ty) || (implementer_token(ty).is_some() && !matches!(ty, Type::Named(..)))
}
fn instantiate(ty: &Type, implementer: &Type) -> Type {
    if is_self(ty) {
        implementer.clone()
    } else {
        ty.clone()
    }
}

pub(crate) fn register(
    program: &mut Program,
    declarations: Vec<TraitDecl>,
    impls: Vec<ResolvedTraitImpl>,
    origins: &mut BTreeMap<String, Vec<String>>,
    bounds: BTreeMap<String, BTreeMap<String, String>>,
) -> P<TraitMetadata> {
    if declarations.is_empty() && impls.is_empty() && bounds.is_empty() {
        return Ok(TraitMetadata::default());
    }
    let mut signatures = BTreeMap::new();
    for decl in declarations {
        if decl.methods.is_empty() {
            return Err(error(decl.span, "trait requires at least one signature"));
        }
        let mut methods = BTreeMap::new();
        for method in decl.methods {
            let span = method.span;
            let name = method.name.clone();
            if !method
                .params
                .first()
                .is_some_and(|p| p.name == "self" && !p.mutable && is_self(&p.ty))
            {
                return Err(error(
                    span,
                    "trait signature requires first parameter 'self:Self'",
                ));
            }
            if method.params.iter().any(|p| !signature_value(&p.ty))
                || !(method.ret == Type::Unit || signature_value(&method.ret))
            {
                return Err(error(
                    span,
                    "trait signature requires scalar or Self value types",
                ));
            }
            let mut params = BTreeSet::new();
            if method.params.iter().any(|p| !params.insert(&p.name)) {
                return Err(error(span, "duplicate trait signature parameter"));
            }
            if methods.insert(name, method).is_some() {
                return Err(error(span, "duplicate trait signature"));
            }
        }
        if signatures.insert(decl.name, methods).is_some() {
            return Err(error(decl.span, "duplicate trait declaration"));
        }
    }
    let mut names = program
        .functions
        .iter()
        .map(|f| f.name.clone())
        .chain(program.structs.iter().map(|s| s.name.clone()))
        .chain(program.enums.iter().map(|e| e.name.clone()))
        .chain(program.constants.iter().map(|c| c.name.clone()))
        .collect::<BTreeSet<_>>();
    let records = program
        .structs
        .iter()
        .filter(|s| s.generics.is_empty() && s.const_generics.is_empty())
        .map(|s| s.name.clone())
        .collect::<BTreeSet<_>>();
    let mut seen = BTreeSet::new();
    let mut methods_by_key = BTreeMap::new();
    for imp in impls {
        let span = imp.span;
        let token = implementer_token(&imp.implementer).ok_or_else(|| {
            error(
                span,
                "trait implementer requires scalar or nongeneric record",
            )
        })?;
        if matches!(&imp.implementer, Type::Named(name,_) if !records.contains(name)) {
            return Err(error(span, "trait implementer requires nongeneric record"));
        }
        let methods = signatures
            .get(&imp.interface)
            .ok_or_else(|| error(span, "unknown trait"))?;
        if !seen.insert((imp.interface.clone(), token.clone())) {
            return Err(error(span, "duplicate trait implementation"));
        }
        let mut supplied = BTreeSet::new();
        for (mut f, symbol) in imp.functions {
            let name = f.name.clone();
            let signature = methods
                .get(&name)
                .ok_or_else(|| error(f.span, "extra trait implementation method"))?;
            if !supplied.insert(name.clone()) {
                return Err(error(f.span, "duplicate trait implementation method"));
            }
            if f.is_generic() || !f.total || !f.effects.is_empty() {
                return Err(error(
                    f.span,
                    "trait implementation method must be nongeneric, effect-free and #[total]",
                ));
            }
            if !f
                .params
                .first()
                .is_some_and(|p| p.name == "self" && !p.mutable)
                || f.params.len() != signature.params.len()
                || f.params
                    .iter()
                    .zip(&signature.params)
                    .any(|(a, b)| a.ty != instantiate(&b.ty, &imp.implementer))
                || f.ret != instantiate(&signature.ret, &imp.implementer)
            {
                return Err(error(
                    f.span,
                    "trait implementation method signature mismatch",
                ));
            }
            if !names.insert(symbol.clone())
                || origins.insert(symbol.clone(), imp.owner.clone()).is_some()
            {
                return Err(error(
                    f.span,
                    "source identifier collides with generated trait method symbol",
                ));
            }
            methods_by_key.insert((imp.interface.clone(), token.clone(), name), symbol.clone());
            f.name = symbol;
            program.functions.push(f);
        }
        if supplied.len() != methods.len() {
            return Err(error(span, "missing trait implementation method"));
        }
    }
    Ok(TraitMetadata {
        bounds,
        method_receivers: BTreeMap::new(),
        interfaces: signatures,
        impls: seen,
        methods: methods_by_key,
    })
}
