//! Actual source-bound own O0 checked companion ET_REL for the fixed mixed
//! score -> rate graph. Retains selected canonical global and original pure
//! MIR IDs, typed local relocations, guards and exact original wrapper bytes.
//! No external inputs, linker or generated execution. The existing mixed
//! linked-image binders/observer remain mandatory after caller emission.
use super::reloc_object::{
    CallSite as RelocSite, Definition, Flavor, RelocObject, RelocText, Signature,
};
use super::selected_companion::{CompanionEmission, emit_selected_companion};
use super::verified_link::word;
use super::word_width::WordKind;
use rable_logic::canonical_pure::VerifiedCanonicalPure;
use rable_mir::canonical_program::{CallKind, CallSite};
use std::collections::{BTreeMap, BTreeSet};

fn signature(f: &rable_mir::Function) -> Result<Signature, String> {
    let word_type = |ty: &rable_mir::Ty| {
        WordKind::from_ty(ty)
            .map(word)
            .map_err(|why| format!("own companion original scalar type: {why:?}"))
    };
    Ok(Signature {
        params: f
            .params
            .iter()
            .map(|&id| {
                f.locals
                    .get(id)
                    .ok_or("own companion original formal absent".to_owned())
                    .and_then(|l| word_type(&l.ty))
            })
            .collect::<Result<Vec<_>, _>>()?,
        result: word_type(&f.ret)?,
    })
}
#[derive(Debug, Eq, PartialEq)]
struct Projection {
    text: Vec<u8>,
    definitions: Vec<Definition>,
    calls: Vec<RelocSite>,
    expected: BTreeMap<String, Vec<String>>,
    selected: usize,
}
impl Projection {
    fn input(&self) -> RelocText<'_> {
        RelocText {
            text: &self.text,
            definitions: &self.definitions,
            imports: &[],
            calls: &self.calls,
            flavor: Flavor::CheckedScalarClosure {
                wrapper_id: super::object::SCALAR_WRAPPER_ID,
                source_id: self.selected,
            },
        }
    }
}
fn project(e: &CompanionEmission<'_, '_>) -> Result<Projection, String> {
    let graph = e.graph();
    let proof = e.verified().ordinary_proof();
    if graph.source() != crate::canonical_mixed_native::MIXED_SOURCE
        || proof.program() != graph.pure_program()
        || !std::ptr::eq(graph, e.verified().graph())
        || e.site().kind != CallKind::ResourceToPure
        || !graph.calls().contains(&e.site())
        || e.symbol() != crate::canonical_mixed_native::SYMBOL
        || e.canonical_ids().get(&e.selected()) != Some(&e.site().callee)
    {
        return Err("own mixed companion original fixed source/site differs".into());
    }
    let wrapper = e.wrapper();
    let wrapper_id = super::object::SCALAR_WRAPPER_ID;
    if wrapper.identity().index() != wrapper_id
        || e.functions()
            .first()
            .is_none_or(|f| f.identity().index() != e.selected())
        || e.functions().len() != e.metadata().len()
        || e.functions().len() != e.canonical_ids().len()
    {
        return Err("own mixed companion actual wrapper/body closure differs".into());
    }
    let selected = proof
        .program()
        .functions
        .get(e.selected())
        .ok_or("own mixed selected source absent")?;
    let wrapper_sig = signature(selected)?;
    if wrapper_sig.params != e.formals().iter().map(|p| word(p.kind)).collect::<Vec<_>>()
        || wrapper_sig.result != word(e.result())
        || selected.params
            != e.formals()
                .iter()
                .map(|p| p.source_local)
                .collect::<Vec<_>>()
    {
        return Err("own mixed wrapper formal/result ABI differs".into());
    }
    let mut p = Projection {
        text: wrapper.bytes().to_vec(),
        definitions: vec![Definition {
            id: wrapper_id,
            start: 0,
            end: wrapper.bytes().len(),
            signature: wrapper_sig.clone(),
            export: true,
        }],
        calls: vec![],
        expected: BTreeMap::new(),
        selected: e.selected(),
    };
    let [wrap] = wrapper.call_sites() else {
        return Err("own mixed exact wrapper call absent".into());
    };
    if wrap.target.index() != e.selected()
        || wrap.opcode_offset.checked_add(5) != Some(wrap.return_offset)
        || wrapper.bytes().get(wrap.opcode_offset..wrap.return_offset) != Some(&[0xe8, 0, 0, 0, 0])
        || wrapper
            .bytes()
            .get(wrap.return_offset..wrap.return_offset + 3)
            != Some(&[0x48, 0x89, 0xc2])
    {
        return Err("own mixed exact wrapper call/status-value bytes differ".into());
    }
    p.calls.push(RelocSite {
        caller: wrapper_id,
        block: 0,
        statement: 0,
        callee: e.selected(),
        opcode_offset: wrap.opcode_offset,
        next_offset: wrap.return_offset,
        signature: wrapper_sig,
    });
    p.expected.insert(
        e.symbol().into(),
        vec![format!("rable_fn_{}", e.selected())],
    );
    let mut known_functions = BTreeSet::new();
    let mut known_calls = BTreeSet::new();
    for f in e.functions() {
        let id = f.identity().index();
        let source = proof
            .program()
            .functions
            .get(id)
            .ok_or("own mixed original local function absent")?;
        let metadata = e
            .metadata()
            .get(&id)
            .ok_or("own mixed exact local frame metadata absent")?;
        let canonical_id = *e
            .canonical_ids()
            .get(&id)
            .ok_or("own mixed exact canonical function absent")?;
        if id >= wrapper_id
            || !known_functions.insert(id)
            || metadata.function != id
            || metadata.start != 0
            || metadata.end != f.bytes().len()
            || metadata.frame_bytes != f.frame().frame_bytes()
            || metadata.block_offsets.len() != source.blocks.len()
            || graph.pure_function_index(canonical_id) != Some(id)
        {
            return Err("own mixed local source/frame metadata differs".into());
        }
        let start = p.text.len();
        p.text.extend_from_slice(f.bytes());
        let end = p.text.len();
        p.definitions.push(Definition {
            id,
            start,
            end,
            signature: signature(source)?,
            export: false,
        });
        let mut calls = Vec::new();
        for c in f.call_sites() {
            let found = e
                .calls()
                .iter()
                .find(|r| r.caller == id && r.opcode_offset == c.opcode_offset)
                .ok_or("own mixed missing original canonical call metadata")?;
            let callee = c.target.index();
            if !known_calls.insert((id, c.opcode_offset))
                || found.callee != callee
                || found.return_offset != c.return_offset
                || found.source.caller != canonical_id
                || e.canonical_ids().get(&callee) != Some(&found.source.callee)
                || found.source.kind != CallKind::PureToPure
                || !graph.calls().contains(&found.source)
                || c.opcode_offset.checked_add(5) != Some(c.return_offset)
                || f.bytes().get(c.opcode_offset..c.return_offset) != Some(&[0xe8, 0, 0, 0, 0])
            {
                return Err("own mixed actual local call identity/placeholder differs".into());
            }
            let target = proof
                .program()
                .functions
                .get(callee)
                .ok_or("own mixed call source target absent")?;
            let Some(rable_mir::Statement::Call { function, .. }) = source
                .blocks
                .get(found.source.block)
                .and_then(|b| b.statements.get(found.source.operation))
            else {
                return Err("own mixed exact original MIR call absent".into());
            };
            if function != &target.name || proof.block_unreachable(&source.name, found.source.block)
            {
                return Err("own mixed emitted call not exact live original MIR".into());
            }
            p.calls.push(RelocSite {
                caller: id,
                block: found.source.block,
                statement: found.source.operation,
                callee,
                opcode_offset: start + c.opcode_offset,
                next_offset: start + c.return_offset,
                signature: signature(target)?,
            });
            calls.push(format!("rable_fn_{callee}"));
        }
        p.expected.insert(format!("rable_fn_{id}"), calls);
    }
    if known_calls.len() != e.calls().len() || known_functions.len() != e.metadata().len() {
        return Err("own mixed exact local closure coverage differs".into());
    }
    Ok(p)
}

/// Private companion has exact borrowed pure proof and its stored mixed call.
/// The consuming mixed resource emitter must still prove actual caller roles.
#[derive(Debug)]
pub(crate) struct Candidate<'v, 'g> {
    emission: CompanionEmission<'v, 'g>,
    projection: Projection,
    object: RelocObject,
}
impl<'v, 'g> Candidate<'v, 'g> {
    pub(crate) fn build(
        verified: &'v VerifiedCanonicalPure<'g>,
        site: CallSite,
    ) -> Result<Self, String> {
        let emission = emit_selected_companion(verified, site)?;
        let projection = project(&emission)?;
        let object = RelocObject::new(projection.input())?;
        let c = Self {
            emission,
            projection,
            object,
        };
        c.check(verified, site)?;
        Ok(c)
    }
    pub(crate) fn check(
        &self,
        verified: &VerifiedCanonicalPure<'_>,
        site: CallSite,
    ) -> Result<(), String> {
        if !std::ptr::eq(self.emission.verified(), verified) || self.emission.site() != site {
            return Err("own mixed companion different original borrowed proof/site".into());
        }
        let again = emit_selected_companion(self.emission.verified(), site)?;
        if project(&again)? != self.projection
            || project(&self.emission)? != self.projection
            || again.metadata() != self.emission.metadata()
            || again.canonical_ids() != self.emission.canonical_ids()
            || again.calls() != self.emission.calls()
            || again.formals() != self.emission.formals()
            || again.ingress() != self.emission.ingress()
            || again.invalid_offset() != self.emission.invalid_offset()
            || again.max_depth() != self.emission.max_depth()
            || again.max_chain_bytes() != self.emission.max_chain_bytes()
        {
            return Err("own mixed retained actual source/body/guard catalog differs".into());
        }
        self.object.check_binding(self.projection.input())?;
        crate::freestanding::validate_scalar(self.object.bytes())
    }
    pub(super) fn emission(&self) -> &CompanionEmission<'v, 'g> {
        &self.emission
    }
    pub(crate) fn object(&self) -> &[u8] {
        self.object.bytes()
    }
    /// Exact graph for existing `bind_ordinary_functions` and existing
    /// sole-export binder; local names retain pure MIR index, not global ID.
    pub(crate) fn expected(&self) -> &BTreeMap<String, Vec<String>> {
        &self.projection.expected
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::canonical_pure::verify_canonical_pure;
    use rable_mir::canonical_program::lower_source;
    #[test]
    fn original_score_rate_companion_actual_own_et_rel_and_exact_relocations() {
        let graph = lower_source(crate::canonical_mixed_native::MIXED_SOURCE).unwrap();
        let pure = verify_canonical_pure(&graph).unwrap();
        let site = graph
            .calls()
            .iter()
            .copied()
            .find(|s| s.kind == CallKind::ResourceToPure)
            .unwrap();
        let c = Candidate::build(&pure, site).unwrap();
        c.check(&pure, site).unwrap();
        assert_eq!(c.object(), Candidate::build(&pure, site).unwrap().object());
        assert_eq!(
            c.expected(),
            &[
                ("rable_entry_scalar".into(), vec!["rable_fn_1".into()]),
                ("rable_fn_1".into(), vec!["rable_fn_0".into()]),
                ("rable_fn_0".into(), vec![])
            ]
            .into()
        );
        assert_eq!(
            c.projection
                .definitions
                .iter()
                .map(|d| d.id)
                .collect::<Vec<_>>(),
            [63, 1, 0]
        );
        assert_eq!(c.projection.calls.len(), 2);
        let duplicate = verify_canonical_pure(&graph).unwrap();
        assert!(c.check(&duplicate, site).is_err());
        let mut wrong = c.projection.calls.clone();
        wrong[1].callee = 1;
        assert!(
            c.object
                .check_binding(RelocText {
                    calls: &wrong,
                    ..c.projection.input()
                })
                .is_err()
        );
        let mut wrong = c.projection.calls.clone();
        wrong[1].opcode_offset += 1;
        assert!(
            c.object
                .check_binding(RelocText {
                    calls: &wrong,
                    ..c.projection.input()
                })
                .is_err()
        );
        let mut wrong_site = site;
        wrong_site.callee = 0;
        assert!(c.check(&pure, wrong_site).is_err());
    }
}
