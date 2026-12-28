//! First structural composition boundary for one exact source snapshot.
//! No profile trial/fallback, synthesized pure helper body, proof or native
//! authority. The ordinary pure MIR and typed resource CFGs retain their
//! existing semantics; global source identities bind the cross-domain calls.
use crate::{
    Diagnostic, Program, Span, Statement, Ty, lower,
    resource_program::{
        CanonicalResourceBodies, MAX_FUNCTIONS, ParamMode, ResourceFunction, ResourceOp,
        ResultMode, ScalarType, lower_canonical_resource_bodies,
    },
};
use rable_syntax::{self as ast, Effect, ExprKind, Type};
use std::collections::BTreeMap;

pub const MAX_SOURCE_BYTES: usize = 64 * 1024;

pub mod sequence;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BodyKind {
    Pure { mir_index: usize },
    Resource,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CanonicalFunction {
    id: usize,
    name: String,
    body: BodyKind,
    span: Span,
}
impl CanonicalFunction {
    pub fn id(&self) -> usize {
        self.id
    }
    pub fn name(&self) -> &str {
        &self.name
    }
    pub fn body(&self) -> BodyKind {
        self.body
    }
    pub fn span(&self) -> Span {
        self.span
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CallKind {
    PureToPure,
    ResourceToPure,
    ResourceToResource,
}
/// A site identifies one exact operation in the caller's stored representation,
/// not a source pattern or a caller-provided signature. All stored calls are
/// listed, including statically present calls in unreachable blocks.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CallSite {
    pub caller: usize,
    pub callee: usize,
    pub block: usize,
    pub operation: usize,
    pub kind: CallKind,
}

/// Private fields prevent construction from caller-supplied MIR or graph.
/// The resource body call IDs are **global source IDs**, never local resource
/// program indices. Read-only projections are not proof or build tokens.
#[derive(Debug)]
pub struct CanonicalProgram {
    source: String,
    parsed: ast::Program,
    functions: Vec<CanonicalFunction>,
    pure: Program,
    resource: CanonicalResourceBodies,
    entry: usize,
    calls: Vec<CallSite>,
}
impl CanonicalProgram {
    pub fn source(&self) -> &str {
        &self.source
    }
    pub fn functions(&self) -> &[CanonicalFunction] {
        &self.functions
    }
    pub fn entry_id(&self) -> usize {
        self.entry
    }
    pub fn pure_program(&self) -> &Program {
        &self.pure
    }
    pub fn pure_function_index(&self, id: usize) -> Option<usize> {
        match self.functions.get(id)?.body {
            BodyKind::Pure { mir_index } => Some(mir_index),
            BodyKind::Resource => None,
        }
    }
    pub fn resource_function(&self, id: usize) -> Option<&ResourceFunction> {
        if self.functions.get(id)?.body != BodyKind::Resource {
            return None;
        }
        self.resource.body(id)
    }
    pub fn calls(&self) -> &[CallSite] {
        &self.calls
    }
    /// Recovers the exact sealed graph from retained bytes and checks all
    /// declaration IDs, pure MIR and resource CFGs. This is reconstruction,
    /// not a logical equivalence proof or any publication admission.
    pub fn check_reconstruction(&self) -> Result<(), Vec<Diagnostic>> {
        let rebuilt = lower_source(&self.source)?;
        if rebuilt.parsed != self.parsed
            || rebuilt.functions != self.functions
            || rebuilt.pure != self.pure
            || rebuilt.entry != self.entry
            || rebuilt.calls != self.calls
            || rebuilt.resource != self.resource
        {
            return Err(error(
                Span::default(),
                "canonical graph differs from exact source reconstruction",
            ));
        }
        Ok(())
    }
}

fn error(span: Span, message: impl Into<String>) -> Vec<Diagnostic> {
    vec![Diagnostic {
        span,
        message: message.into(),
    }]
}
fn scalar(ty: &Type) -> Option<Ty> {
    Some(match ty {
        Type::U8 => Ty::U8,
        Type::U64 => Ty::U64,
        Type::Bool => Ty::Bool,
        _ => return None,
    })
}

/// First mixed source scope: standalone non-generic functions only, exact
/// declared Alloc or pure effects, parameterless Alloc main, scalar-only pure
/// call ABI. Declaration/entry choice is made once from the source AST, not
/// whichever independent profile happens to accept it.
pub fn lower_source(source: &str) -> Result<CanonicalProgram, Vec<Diagnostic>> {
    if source.len() > MAX_SOURCE_BYTES {
        return Err(error(Span::default(), "canonical source byte limit"));
    }
    let parsed = ast::parse(source)?;
    if parsed.functions.is_empty()
        || parsed.functions.len() > MAX_FUNCTIONS
        || !parsed.structs.is_empty()
        || !parsed.enums.is_empty()
        || !parsed.constants.is_empty()
        || !parsed.scalar_only_generic_functions.is_empty()
        || parsed.trait_metadata != Default::default()
    {
        return Err(error(
            Span::default(),
            "canonical mixed scope requires standalone non-generic functions without nominal declarations",
        ));
    }
    let mut ids = BTreeMap::new();
    let mut functions = Vec::new();
    let mut pure_ast = ast::Program::default();
    let mut entry = None;
    for (id, f) in parsed.functions.iter().enumerate() {
        if f.is_generic() || !f.verified || ids.insert(f.name.clone(), id).is_some() {
            return Err(error(
                f.span,
                "canonical function identity requires distinct verified non-generic declaration",
            ));
        }
        let body = match f.effects.as_slice() {
            [] => {
                if f.name == "main"
                    || !f.total
                    || f.params.len() > 8
                    || f.params
                        .iter()
                        .any(|p| p.mutable || scalar(&p.ty).is_none())
                    || scalar(&f.ret).is_none()
                    || f.requires.iter().any(|e| e.kind != ExprKind::Bool(true))
                    || f.ensures.is_empty()
                {
                    return Err(error(
                        f.span,
                        "canonical pure boundary requires total verified immutable scalar ABI, explicit ensures and empty/literal-true requires",
                    ));
                }
                let mir_index = pure_ast.functions.len();
                pure_ast.functions.push(f.clone());
                BodyKind::Pure { mir_index }
            }
            [Effect::Alloc] => {
                if f.name == "main" {
                    if !f.params.is_empty()
                        || !matches!(f.ret, Type::Unit | Type::U8 | Type::U64 | Type::Bool)
                        || f.requires.iter().any(|e| e.kind != ExprKind::Bool(true))
                    {
                        return Err(error(
                            f.span,
                            "canonical entry must be parameterless Alloc with scalar/unit result and empty/literal-true requires",
                        ));
                    }
                    entry = Some(id);
                }
                BodyKind::Resource
            }
            _ => {
                return Err(error(
                    f.span,
                    "canonical effect combination not admitted; Io composition remains separate",
                ));
            }
        };
        functions.push(CanonicalFunction {
            id,
            name: f.name.clone(),
            body,
            span: f.span,
        });
    }
    let entry = entry.ok_or_else(|| {
        error(
            Span::default(),
            "canonical mixed source requires Alloc main",
        )
    })?;
    if pure_ast.functions.is_empty() {
        return Err(error(
            parsed.functions[entry].span,
            "canonical mixed source requires ordinary pure helper",
        ));
    }
    let pure = lower(&pure_ast)?;
    if pure.functions.len() != pure_ast.functions.len() {
        return Err(error(
            Span::default(),
            "canonical pure MIR declaration count differs",
        ));
    }
    for (f, ordinary) in pure_ast.functions.iter().zip(&pure.functions) {
        if f.name != ordinary.name
            || !ordinary.total
            || !ordinary.verified
            || ordinary.params.len() != f.params.len()
            || scalar(&f.ret) != Some(ordinary.ret.clone())
            || ordinary.params.iter().zip(&f.params).any(|(&id, src)| {
                ordinary
                    .locals
                    .get(id)
                    .is_none_or(|l| l.mutable || Some(l.ty.clone()) != scalar(&src.ty))
            })
        {
            return Err(error(
                f.span,
                "canonical pure MIR signature differs from exact declaration",
            ));
        }
    }
    let resource = lower_canonical_resource_bodies(&parsed)?;
    if resource.entry() != entry || resource.len() != functions.len() {
        return Err(error(
            Span::default(),
            "canonical resource entry/catalog identity differs",
        ));
    }
    let mut calls = Vec::new();
    for f in &functions {
        match f.body {
            BodyKind::Pure { mir_index } => {
                if resource.body(f.id).is_some() {
                    return Err(error(
                        f.span,
                        "canonical pure declaration acquired a fake resource body",
                    ));
                }
                let ordinary = &pure.functions[mir_index];
                let signature = resource
                    .pure_signature(f.id)
                    .ok_or_else(|| error(f.span, "canonical pure resource signature absent"))?;
                let scalar_ty = |kind| match kind {
                    ScalarType::U8 => Ty::U8,
                    ScalarType::U64 => Ty::U64,
                    ScalarType::Bool => Ty::Bool,
                };
                if signature.name() != f.name || signature.params().len() != ordinary.params.len()
                    || !matches!(signature.result(), ResultMode::Scalar(t) if scalar_ty(t)==ordinary.ret)
                    || signature.params().iter().zip(&ordinary.params).enumerate().any(|(i,(param,&id))| param.local != i || !matches!(param.mode, ParamMode::Scalar(t) if ordinary.locals.get(id).is_some_and(|l|scalar_ty(t)==l.ty && !l.mutable))) {
                    return Err(error(f.span, "canonical resource/pure ABI signatures disagree"));
                }
                for (block, b) in ordinary.blocks.iter().enumerate() {
                    for (operation, s) in b.statements.iter().enumerate() {
                        if let Statement::Call { function, .. } = s {
                            let callee = *ids.get(function).ok_or_else(|| {
                                error(f.span, "canonical ordinary call target absent")
                            })?;
                            if !matches!(functions[callee].body, BodyKind::Pure { .. }) {
                                return Err(error(
                                    f.span,
                                    "pure helper cannot call resource function",
                                ));
                            }
                            calls.push(CallSite {
                                caller: f.id,
                                callee,
                                block,
                                operation,
                                kind: CallKind::PureToPure,
                            });
                        }
                    }
                }
            }
            BodyKind::Resource => {
                let body = resource
                    .body(f.id)
                    .ok_or_else(|| error(f.span, "canonical resource body absent"))?;
                if resource.pure_signature(f.id).is_some() || body.name != f.name {
                    return Err(error(f.span, "canonical resource function name differs"));
                }
                for (block, b) in body.blocks.iter().enumerate() {
                    for (operation, op) in b.ops.iter().enumerate() {
                        if let ResourceOp::Call { callee, .. } = op {
                            let target = functions.get(*callee).ok_or_else(|| {
                                error(f.span, "canonical resource call target absent")
                            })?;
                            if *callee == entry {
                                return Err(error(
                                    f.span,
                                    "canonical process entry is not callable",
                                ));
                            }
                            let kind = match target.body {
                                BodyKind::Pure { .. } => CallKind::ResourceToPure,
                                BodyKind::Resource => CallKind::ResourceToResource,
                            };
                            calls.push(CallSite {
                                caller: f.id,
                                callee: *callee,
                                block,
                                operation,
                                kind,
                            });
                        }
                    }
                }
            }
        }
    }
    // Merely placing two disconnected profile graphs in one struct is not
    // composition. The entry must reach at least one actual cross-domain call.
    let mut reachable = std::collections::BTreeSet::from([entry]);
    for _ in 0..functions.len() {
        let previous = reachable.len();
        for c in &calls {
            if reachable.contains(&c.caller) {
                reachable.insert(c.callee);
            }
        }
        if previous == reachable.len() {
            break;
        }
    }
    if !calls
        .iter()
        .any(|c| c.kind == CallKind::ResourceToPure && reachable.contains(&c.caller))
    {
        return Err(error(
            parsed.functions[entry].span,
            "canonical mixed entry must reach ordinary pure call",
        ));
    }
    Ok(CanonicalProgram {
        source: source.into(),
        parsed,
        functions,
        pure,
        resource,
        entry,
        calls,
    })
}
