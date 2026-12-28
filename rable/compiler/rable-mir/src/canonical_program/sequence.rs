//! Private, structural typed ownership composition. One exact source, global
//! declaration identities, ordinary scalar MIR and real typed sequence bodies.
//! No fallback from the byte-resource graph, synthetic helper frame, mixed
//! proof, legacy conversion or native/public admission.
use super::*;
use crate::owned_sequence as seq;

#[derive(Debug)]
pub struct CanonicalSequenceProgram {
    source: String,
    parsed: ast::Program,
    functions: Vec<CanonicalFunction>,
    pure: Program,
    sequence: seq::CanonicalSequenceBodies,
    bounds: seq::CheckedCanonicalSequenceBodies,
    calls: Vec<CallSite>,
}
impl CanonicalSequenceProgram {
    pub fn source(&self) -> &str {
        &self.source
    }
    pub fn functions(&self) -> &[CanonicalFunction] {
        &self.functions
    }
    pub fn entry_id(&self) -> usize {
        self.sequence.entry()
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
    pub fn sequence_bodies(&self) -> &seq::CanonicalSequenceBodies {
        &self.sequence
    }
    pub fn sequence_function(&self, id: usize) -> Option<&seq::SequenceFunction> {
        self.sequence.body(id)
    }
    pub fn sequence_bounds(&self) -> &seq::CheckedCanonicalSequenceBodies {
        &self.bounds
    }
    pub fn calls(&self) -> &[CallSite] {
        &self.calls
    }
    /// Resource-only structural bounds are not proof of total mixed cost.
    pub fn check_reconstruction(&self) -> Result<(), Vec<Diagnostic>> {
        let rebuilt = lower_typed_source(&self.source)?;
        if rebuilt.parsed != self.parsed
            || rebuilt.functions != self.functions
            || rebuilt.pure != self.pure
            || rebuilt.sequence != self.sequence
            || rebuilt.bounds != self.bounds
            || rebuilt.calls != self.calls
        {
            return Err(error(
                Span::default(),
                "canonical typed graph differs from exact source reconstruction",
            ));
        }
        Ok(())
    }
}

/// The representation is explicit and private; neither old public profile is
/// probed. Only declared Alloc and ordinary total scalar helpers are accepted.
/// Copy nominal declarations (including concrete generic instantiations) are
/// resolved by the existing sequence and ordinary lowerers, not by shape-width
/// guesses. Arbitrary owned aggregates, callbacks and IO stay unsupported.
pub fn lower_typed_source(source: &str) -> Result<CanonicalSequenceProgram, Vec<Diagnostic>> {
    if source.len() > MAX_SOURCE_BYTES {
        return Err(error(Span::default(), "canonical source byte limit"));
    }
    let parsed = ast::parse(source)?;
    if parsed.functions.is_empty()
        || parsed.functions.len() > seq::MAX_FUNCTIONS
        || !parsed.enums.is_empty()
        || !parsed.scalar_only_generic_functions.is_empty()
        || parsed.trait_metadata != Default::default()
    {
        return Err(error(
            Span::default(),
            "canonical typed scope requires standalone non-generic functions and Copy nominal declarations",
        ));
    }
    let mut ids = BTreeMap::new();
    let mut functions = Vec::new();
    let mut pure_ast = parsed.clone();
    pure_ast.functions.clear();
    let mut entry = None;
    for (id, f) in parsed.functions.iter().enumerate() {
        if f.is_generic() || !f.verified || ids.insert(f.name.clone(), id).is_some() {
            return Err(error(
                f.span,
                "canonical typed function identity requires distinct verified non-generic declaration",
            ));
        }
        let body = match f.effects.as_slice() {
            [] => {
                if f.name == "main"
                    || !f.total
                    || f.params.len() > seq::MAX_PARAMS
                    || f.params
                        .iter()
                        .any(|p| p.mutable || scalar(&p.ty).is_none())
                    || scalar(&f.ret).is_none()
                    || f.requires.iter().any(|e| e.kind != ExprKind::Bool(true))
                    || f.ensures.is_empty()
                {
                    return Err(error(
                        f.span,
                        "canonical ordinary boundary requires total verified immutable scalar ABI, explicit ensures and empty/literal-true requires",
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
                            "canonical typed main must be parameterless Alloc with scalar/unit result and empty/literal-true requires",
                        ));
                    }
                    entry = Some(id);
                }
                BodyKind::Resource
            }
            _ => {
                return Err(error(
                    f.span,
                    "canonical typed effect combination not admitted",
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
            "canonical typed source requires Alloc main",
        )
    })?;
    if pure_ast.functions.is_empty() {
        return Err(error(
            parsed.functions[entry].span,
            "canonical typed source requires ordinary pure helper",
        ));
    }
    let pure = lower(&pure_ast)?;
    if pure.functions.len() != pure_ast.functions.len() {
        return Err(error(
            Span::default(),
            "canonical typed ordinary MIR declaration count differs",
        ));
    }
    let (sequence, bounds) = seq::lower_canonical_bodies(&parsed)?;
    if sequence.entry() != entry || sequence.len() != functions.len() {
        return Err(error(
            Span::default(),
            "canonical typed entry/catalog identity differs",
        ));
    }
    let mut calls = Vec::new();
    for f in &functions {
        match f.body {
            BodyKind::Pure { mir_index } => {
                let ordinary = &pure.functions[mir_index];
                let declaration = &parsed.functions[f.id];
                let sig = sequence
                    .pure_signature(f.id)
                    .ok_or_else(|| error(f.span, "canonical typed pure signature absent"))?;
                if sequence.body(f.id).is_some()
                    || bounds.functions[f.id].is_some()
                    || sig.name() != f.name
                    || ordinary.name != f.name
                    || !ordinary.total
                    || !ordinary.verified
                    || sig.params().len() != ordinary.params.len()
                    || declaration.params.len() != ordinary.params.len()
                    || scalar(&declaration.ret) != Some(ordinary.ret.clone())
                    || sequence.shapes().get(sig.result()) != Some(&ordinary.ret)
                    || sig
                        .params()
                        .iter()
                        .zip(&ordinary.params)
                        .zip(&declaration.params)
                        .any(|((&shape, &id), src)| {
                            ordinary.locals.get(id).is_none_or(|l| {
                                l.mutable
                                    || sequence.shapes().get(shape) != Some(&l.ty)
                                    || scalar(&src.ty) != Some(l.ty.clone())
                            })
                        })
                {
                    return Err(error(
                        f.span,
                        "canonical typed ordinary/sequence signature differs from source",
                    ));
                }
                for (block, b) in ordinary.blocks.iter().enumerate() {
                    for (operation, s) in b.statements.iter().enumerate() {
                        if let Statement::Call { function, .. } = s {
                            let callee = *ids.get(function).ok_or_else(|| {
                                error(f.span, "canonical typed ordinary target absent")
                            })?;
                            if !matches!(functions[callee].body, BodyKind::Pure { .. }) {
                                return Err(error(
                                    f.span,
                                    "ordinary helper cannot call typed owner function",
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
                let body = sequence
                    .body(f.id)
                    .ok_or_else(|| error(f.span, "canonical typed body absent"))?;
                if sequence.pure_signature(f.id).is_some()
                    || bounds.functions[f.id].is_none()
                    || body.name != f.name
                {
                    return Err(error(f.span, "canonical typed function identity differs"));
                }
                for (block, b) in body.blocks.iter().enumerate() {
                    for (operation, op) in b.ops.iter().enumerate() {
                        if let seq::Op::Call { callee, .. } = op {
                            let target = functions
                                .get(*callee)
                                .ok_or_else(|| error(f.span, "canonical typed target absent"))?;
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
    let mut reachable = std::collections::BTreeSet::from([entry]);
    for _ in 0..functions.len() {
        let before = reachable.len();
        for site in &calls {
            if reachable.contains(&site.caller) {
                reachable.insert(site.callee);
            }
        }
        if before == reachable.len() {
            break;
        }
    }
    if !calls
        .iter()
        .any(|c| c.kind == CallKind::ResourceToPure && reachable.contains(&c.caller))
    {
        return Err(error(
            parsed.functions[entry].span,
            "canonical typed entry must reach ordinary pure call",
        ));
    }
    Ok(CanonicalSequenceProgram {
        source: source.into(),
        parsed,
        functions,
        pure,
        sequence,
        bounds,
        calls,
    })
}
