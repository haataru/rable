//! Signature-only static trait declarations and concrete implementation catalog.
use crate::*;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Default)]
pub struct ProjectTraits {
    pub declarations: Vec<TraitDecl>,
    pub impls: Vec<TraitImpl>,
    pub call_span: Option<Span>,
}
impl ProjectTraits {
    pub fn pending_span(&self) -> Option<Span> {
        self.declarations
            .first()
            .map(|d| d.span)
            .or_else(|| self.impls.first().map(|i| i.span))
            .or(self.call_span)
    }
}
#[derive(Debug)]
pub struct TraitDecl {
    pub name: String,
    pub methods: Vec<TraitSignature>,
    pub span: Span,
}
#[derive(Debug)]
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

pub(crate) type TraitCatalog = BTreeMap<(String, String, String), String>;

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
) -> P<TraitCatalog> {
    if declarations.is_empty() && impls.is_empty() {
        return Ok(TraitCatalog::new());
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
    let mut catalog = TraitCatalog::new();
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
            catalog.insert((imp.interface.clone(), token.clone(), name), symbol.clone());
            f.name = symbol;
            program.functions.push(f);
        }
        if supplied.len() != methods.len() {
            return Err(error(span, "missing trait implementation method"));
        }
    }
    Ok(catalog)
}
