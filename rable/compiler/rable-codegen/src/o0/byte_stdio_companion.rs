//! Checked own-O0 byte-stdio companion from the original VerifiedPureByteIo
//! ordinary proof and exact stored effect call. Retains actual own scalar
//! text and direct rel32 records; no fabricated canonical graph, table
//! callback, fallback or host execution.
use super::{
    byte_stdio_lower::{EffectSite, OrdinarySite, plan_byte_stdio},
    object::SCALAR_WRAPPER_ID,
    reloc_object::{
        CallSite as RelocSite, Definition, Flavor, RelocObject, RelocText, Signature, Word,
    },
    selected_companion::{IngressGuard, byte_stdio_wrapper},
    verified_link::word,
    wide_direct::{RawWideEmission, WideFunction, emit_selected_wide},
    wide_validate::guard_function,
    word_width::WordKind,
};
use cranelift_object::object::{
    Object, ObjectSection, ObjectSymbol, SectionKind, SymbolKind, read::elf::ElfFile64,
};
use rable_logic::{ProofReadOutcome, VerifiedPureByteIo};
use rable_mir::{Function, Statement};
use rable_semantics::{
    O0WordKind, SelectedCompanionBody, SelectedCompanionCall, SelectedCompanionWrapper,
    check_selected_companion_body, check_selected_companion_wrapper,
};
use std::collections::{BTreeMap, BTreeSet};

type R<T> = Result<T, String>;
const SYMBOL: &str = "rable_entry_scalar";
fn err(why: &str) -> String {
    format!("private byte stdio O0 companion: {why}")
}
fn signature(f: &Function) -> R<Signature> {
    let w = |ty: &rable_mir::Ty| {
        WordKind::from_ty(ty)
            .map(word)
            .map_err(|why| format!("{why:?}"))
    };
    Ok(Signature {
        params: f
            .params
            .iter()
            .map(|&id| {
                f.locals
                    .get(id)
                    .ok_or_else(|| err("original formal absent"))
                    .and_then(|l| w(&l.ty))
            })
            .collect::<R<Vec<_>>>()?,
        result: w(&f.ret)?,
    })
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct LocalCall {
    source: OrdinarySite,
    opcode_offset: usize,
    return_offset: usize,
}
#[derive(Debug, Eq, PartialEq)]
struct Projection {
    selected: usize,
    effect: EffectSite,
    text: Vec<u8>,
    definitions: Vec<Definition>,
    calls: Vec<RelocSite>,
    local_calls: Vec<LocalCall>,
    metadata: BTreeMap<usize, WideFunction>,
    expected: BTreeMap<String, Vec<String>>,
    ingress: Vec<IngressGuard>,
    invalid_offset: usize,
    max_depth: usize,
    max_chain_bytes: usize,
}
impl Projection {
    fn input(&self) -> RelocText<'_> {
        RelocText {
            text: &self.text,
            definitions: &self.definitions,
            imports: &[],
            calls: &self.calls,
            flavor: Flavor::CheckedScalarClosure {
                wrapper_id: SCALAR_WRAPPER_ID,
                source_id: self.selected,
            },
        }
    }
    fn definition(&self, id: usize) -> R<&Definition> {
        self.definitions
            .iter()
            .find(|f| f.id == id)
            .ok_or_else(|| err("actual definition absent"))
    }
}
fn project(proof: &VerifiedPureByteIo) -> R<Projection> {
    let plan = plan_byte_stdio(proof)?;
    let callback = plan.callback();
    let selected = callback.selected();
    let ordinary = callback.proof();
    if !std::ptr::eq(ordinary, proof.ordinary_proof())
        || ordinary.program() != plan.body().ordinary()
        || selected >= SCALAR_WRAPPER_ID
    {
        return Err(err("original selected ordinary proof/ID differs"));
    }
    let effect = plan
        .effects()
        .iter()
        .find(|e| matches!(e,EffectSite::Callback{helper,..} if *helper==selected))
        .copied()
        .ok_or_else(|| err("exact stored effect callback absent"))?;
    let RawWideEmission {
        mut functions,
        metadata,
        calls: raw_calls,
        max_depth,
        max_chain_bytes,
    } = emit_selected_wide(ordinary, selected)?;
    if functions.len() != metadata.len()
        || metadata.keys().copied().collect::<BTreeSet<_>>() != *callback.closure()
        || metadata
            .get(&selected)
            .is_none_or(|m| word(m.result) != Word::U8)
    {
        return Err(err(
            "actual selected own bodies differ from original closure",
        ));
    }
    functions.sort_by_key(|f| (f.identity().index() != selected, f.identity().index()));
    let (wrapper, ingress, invalid_offset) = byte_stdio_wrapper(&plan)?;
    let wrapper_sig = signature(callback.function())?;
    if wrapper_sig.params != [Word::U8]
        || wrapper_sig.result != Word::U8
        || wrapper.identity().index() != SCALAR_WRAPPER_ID
        || ingress.len() != 1
        || ingress[0].position != 0
    {
        return Err(err("exact checked byte wrapper formal/result differs"));
    }
    let [wrap] = wrapper.call_sites() else {
        return Err(err("checked wrapper sole call absent"));
    };
    if wrap.target.index() != selected
        || wrap.return_offset != wrap.opcode_offset + 5
        || wrapper.bytes().get(wrap.opcode_offset..wrap.return_offset) != Some(&[0xe8, 0, 0, 0, 0])
        || wrapper
            .bytes()
            .get(wrap.return_offset..wrap.return_offset + 3)
            != Some(&[0x48, 0x89, 0xc2])
    {
        return Err(err("actual wrapper E8/result transport differs"));
    }
    let max_depth = max_depth
        .checked_add(1)
        .filter(|n| *n <= 8)
        .ok_or_else(|| err("wrapper depth budget"))?;
    let max_chain_bytes = max_chain_bytes
        .checked_add(wrapper.frame().frame_bytes() as usize + 16)
        .filter(|n| *n <= 32768)
        .ok_or_else(|| err("wrapper frame-chain budget"))?;
    let mut p = Projection {
        selected,
        effect,
        text: wrapper.bytes().to_vec(),
        definitions: vec![Definition {
            id: SCALAR_WRAPPER_ID,
            start: 0,
            end: wrapper.bytes().len(),
            signature: wrapper_sig.clone(),
            export: true,
        }],
        calls: vec![RelocSite {
            caller: SCALAR_WRAPPER_ID,
            block: 0,
            statement: 0,
            callee: selected,
            opcode_offset: wrap.opcode_offset,
            next_offset: wrap.return_offset,
            signature: wrapper_sig,
        }],
        local_calls: vec![],
        metadata,
        expected: BTreeMap::from([(SYMBOL.into(), vec![format!("rable_fn_{selected}")])]),
        ingress,
        invalid_offset,
        max_depth,
        max_chain_bytes,
    };
    let mut known_functions = BTreeSet::new();
    let mut consumed = BTreeSet::new();
    let mut original_live = callback
        .calls()
        .iter()
        .copied()
        .filter(|s| {
            !ordinary.block_unreachable(&ordinary.program().functions[s.caller].name, s.block)
        })
        .map(|s| ((s.caller, s.block, s.statement), s))
        .collect::<BTreeMap<_, _>>();
    for f in &functions {
        let id = f.identity().index();
        let original = ordinary
            .program()
            .functions
            .get(id)
            .ok_or_else(|| err("original MIR function absent"))?;
        let m = p
            .metadata
            .get(&id)
            .ok_or_else(|| err("actual original function metadata absent"))?;
        if id >= SCALAR_WRAPPER_ID
            || !known_functions.insert(id)
            || m.function != id
            || m.start != 0
            || m.end != f.bytes().len()
            || m.frame_bytes != f.frame().frame_bytes()
            || m.block_offsets.len() != original.blocks.len()
        {
            return Err(err("actual O0 original body geometry differs"));
        }
        let start = p.text.len();
        p.text.extend_from_slice(f.bytes());
        p.definitions.push(Definition {
            id,
            start,
            end: p.text.len(),
            signature: signature(original)?,
            export: false,
        });
        let mut targets = vec![];
        for call in f.call_sites() {
            let callee = call.target.index();
            let witness = raw_calls
                .get(&(id, call.opcode_offset))
                .ok_or_else(|| err("actual E8 source witness absent"))?;
            let source = original_live
                .remove(&(id, witness.block, witness.statement))
                .ok_or_else(|| err("actual E8 not original live MIR call"))?;
            let target = ordinary
                .program()
                .functions
                .get(callee)
                .ok_or_else(|| err("actual E8 original target absent"))?;
            let Some(Statement::Call { function, dest, .. }) = original
                .blocks
                .get(witness.block)
                .and_then(|b| b.statements.get(witness.statement))
            else {
                return Err(err("actual selected source statement absent"));
            };
            if witness.caller != id
                || witness.callee != callee
                || witness.offset != call.opcode_offset
                || source.callee != callee
                || source.destination != *dest
                || function != &target.name
                || !consumed.insert((id, call.opcode_offset))
                || call.return_offset != call.opcode_offset + 5
                || f.bytes().get(call.opcode_offset..call.return_offset)
                    != Some(&[0xe8, 0, 0, 0, 0])
            {
                return Err(err("actual E8 exact original local call differs"));
            }
            p.local_calls.push(LocalCall {
                source,
                opcode_offset: call.opcode_offset,
                return_offset: call.return_offset,
            });
            p.calls.push(RelocSite {
                caller: id,
                block: source.block,
                statement: source.statement,
                callee,
                opcode_offset: start + call.opcode_offset,
                next_offset: start + call.return_offset,
                signature: signature(target)?,
            });
            targets.push(format!("rable_fn_{callee}"));
        }
        p.expected.insert(format!("rable_fn_{id}"), targets);
    }
    if !original_live.is_empty()
        || known_functions != *callback.closure()
        || consumed.len() != raw_calls.len()
    {
        return Err(err("actual selected local call/closure coverage differs"));
    }
    Ok(p)
}
#[derive(Debug)]
pub(crate) struct Candidate<'p> {
    proof: &'p VerifiedPureByteIo,
    projection: Projection,
    object: RelocObject,
}
impl<'p> Candidate<'p> {
    pub(crate) fn build(proof: &'p VerifiedPureByteIo) -> R<Self> {
        let projection = project(proof)?;
        let object = RelocObject::new(projection.input())?;
        let c = Self {
            proof,
            projection,
            object,
        };
        c.check(proof)?;
        Ok(c)
    }
    pub(crate) fn check(&self, proof: &VerifiedPureByteIo) -> R<()> {
        if !std::ptr::eq(self.proof, proof) || project(proof)? != self.projection {
            return Err(err(
                "different retained source proof/own callback projection",
            ));
        }
        self.object.check_binding(self.projection.input())?;
        crate::freestanding::validate_scalar(self.object.bytes())
    }
    pub(super) fn selected(&self) -> usize {
        self.projection.selected
    }
    pub(super) fn site(&self) -> EffectSite {
        self.projection.effect
    }
    pub(crate) fn object(&self) -> &[u8] {
        self.object.bytes()
    }
    pub(crate) fn expected(&self) -> &BTreeMap<String, Vec<String>> {
        &self.projection.expected
    }
}
struct Body<'a> {
    address: u64,
    bytes: &'a [u8],
}
fn name(id: usize) -> String {
    if id == SCALAR_WRAPPER_ID {
        SYMBOL.into()
    } else {
        format!("rable_fn_{id}")
    }
}
fn audit_bodies(
    proof: &VerifiedPureByteIo,
    p: &Projection,
    bodies: &BTreeMap<usize, Body<'_>>,
) -> R<()> {
    if bodies.len() != p.definitions.len()
        || bodies.keys().copied().collect::<BTreeSet<_>>()
            != p.definitions.iter().map(|d| d.id).collect()
    {
        return Err(err("actual linked original body inventory differs"));
    }
    let body = |id| {
        bodies
            .get(&id)
            .ok_or_else(|| err("actual linked body absent"))
    };
    let wrapper = body(SCALAR_WRAPPER_ID)?;
    let wrap = p
        .calls
        .iter()
        .find(|c| c.caller == SCALAR_WRAPPER_ID)
        .ok_or_else(|| err("wrapper call witness absent"))?;
    if wrapper.bytes.len() != p.definition(SCALAR_WRAPPER_ID)?.end || wrap.callee != p.selected {
        return Err(err("actual checked wrapper extent/target differs"));
    }
    check_selected_companion_wrapper(
        wrapper.bytes,
        &SelectedCompanionWrapper {
            address: wrapper.address,
            target: body(p.selected)?.address,
            params: vec![O0WordKind::U8],
            call_offset: wrap.opcode_offset,
            invalid_offset: p.invalid_offset,
        },
    )?;
    let ordinary = proof.ordinary_proof();
    for (&id, m) in &p.metadata {
        let f = ordinary
            .program()
            .functions
            .get(id)
            .ok_or_else(|| err("original MIR function absent"))?;
        let actual = body(id)?;
        let source = guard_function(ordinary, f, m)?;
        let mut staging = 0;
        for b in &f.blocks {
            for s in &b.statements {
                if let Statement::Call { args, .. } = s {
                    staging = staging.max(args.len());
                }
            }
        }
        let mut calls = vec![];
        for c in p.local_calls.iter().filter(|c| c.source.caller == id) {
            let Some(Statement::Call { args, dest, .. }) = f
                .blocks
                .get(c.source.block)
                .and_then(|b| b.statements.get(c.source.statement))
            else {
                return Err(err("original selected call absent"));
            };
            if c.source.destination != *dest
                || ordinary.block_unreachable(&f.name, c.source.block)
                || c.return_offset != c.opcode_offset + 5
            {
                return Err(err("actual original selected live call differs"));
            }
            calls.push(SelectedCompanionCall {
                block: c.source.block,
                offset: c.opcode_offset,
                target: body(c.source.callee)?.address,
                destination: *dest,
                arity: args.len(),
            });
        }
        if actual.bytes.len() != m.end || staging != m.staging_words {
            return Err(err("actual selected frame extent differs"));
        }
        check_selected_companion_body(
            actual.bytes,
            &SelectedCompanionBody {
                address: actual.address,
                locals: f.locals.len(),
                scratch: m.scratch_words,
                staging,
                params: f.params.clone(),
                source,
                calls,
            },
        )?;
    }
    Ok(())
}
impl Candidate<'_> {
    /// Independent exact body/guard validation on the actual linked ELF,
    /// not the unlinked output or original metadata alone. The caller side
    /// will still need its own binding and all original I/O histories.
    pub(crate) fn audit_linked_image(&self, proof: &VerifiedPureByteIo, image: &[u8]) -> R<()> {
        self.check(proof)?;
        crate::closed_resource_fixture::bind_ordinary_functions(
            self.object(),
            image,
            self.expected(),
            &[SYMBOL.to_owned()].into(),
        )?;
        let elf = ElfFile64::<cranelift_object::object::Endianness>::parse(image)
            .map_err(|why| format!("{why:?}"))?;
        let mut bodies = BTreeMap::new();
        for d in &self.projection.definitions {
            let symbol_name = name(d.id);
            let mut symbols = elf
                .symbols()
                .filter(|s| s.name() == Ok(symbol_name.as_str()));
            let s = symbols
                .next()
                .ok_or_else(|| err("actual linked symbol absent"))?;
            if symbols.next().is_some()
                || !s.is_definition()
                || s.kind() != SymbolKind::Text
                || s.is_global() != d.export
                || s.size() as usize != d.end - d.start
            {
                return Err(err("actual linked symbol identity or extent differs"));
            }
            let section = elf
                .section_by_index(
                    s.section_index()
                        .ok_or_else(|| err("linked symbol has no section"))?,
                )
                .map_err(|why| format!("{why:?}"))?;
            if section.kind() != SectionKind::Text {
                return Err(err("actual linked symbol outside text"));
            }
            let bytes = section
                .data_range(s.address(), s.size())
                .map_err(|why| format!("{why:?}"))?
                .ok_or_else(|| err("actual linked body bytes absent"))?;
            bodies.insert(
                d.id,
                Body {
                    address: s.address(),
                    bytes,
                },
            );
        }
        audit_bodies(proof, &self.projection, &bodies)
    }
    /// Model-only local resolution from the actual checked ET_REL object's
    /// text. This is a separate isolated callback preflight, not a linked
    /// byte-stdio application or a native process.
    fn isolated_text(&self) -> R<Vec<u8>> {
        let p = &self.projection;
        self.object.check_binding(p.input())?;
        let elf = ElfFile64::<cranelift_object::object::Endianness>::parse(self.object())
            .map_err(|why| format!("{why:?}"))?;
        let mut text = elf
            .section_by_name(".text")
            .ok_or_else(|| err("actual ET_REL text absent"))?
            .data()
            .map_err(|why| format!("{why:?}"))?
            .to_vec();
        if text != p.text {
            return Err(err("actual ET_REL text differs from retained own O0"));
        }
        for c in &p.calls {
            let target = p.definition(c.callee)?.start;
            if text.get(c.opcode_offset..c.next_offset) != Some(&[0xe8, 0, 0, 0, 0]) {
                return Err(err("actual ET_REL call placeholder differs"));
            }
            let delta = i32::try_from(target as i128 - c.next_offset as i128)
                .map_err(|_| err("isolated local rel32 out of range"))?;
            text[c.opcode_offset + 1..c.next_offset].copy_from_slice(&delta.to_le_bytes());
        }
        let bodies = p
            .definitions
            .iter()
            .map(|d| {
                Ok((
                    d.id,
                    Body {
                        address: 0x401000 + d.start as u64,
                        bytes: text
                            .get(d.start..d.end)
                            .ok_or_else(|| err("actual isolated body extent differs"))?,
                    },
                ))
            })
            .collect::<R<BTreeMap<_, _>>>()?;
        audit_bodies(self.proof, p, &bodies)?;
        Ok(text)
    }
    /// Check all typed byte inputs of the retained source in the independent
    /// x86 model, plus invalid full-word ingress with a poisoned copy of the
    /// original callback body so rejection cannot silently execute it.
    fn compare_isolated(&self) -> R<Vec<u8>> {
        self.check(self.proof)?;
        let text = self.isolated_text()?;
        let mut values = vec![];
        for input in u8::MIN..=u8::MAX {
            let expected = self
                .proof
                .observations()
                .iter()
                .find(|o| {
                    o.read == Some(ProofReadOutcome::Byte(input))
                        && o.write.is_some_and(|w| w.success)
                })
                .and_then(|o| o.write)
                .ok_or_else(|| err("proof byte outcome absent"))?;
            let actual = rable_semantics::model_linux_elf(
                &super::scalar_object::model_image(&text, &[u64::from(input)], 0)?,
                100_000,
            )?;
            if actual.exit_arg != u64::from(expected.byte) || actual.exit != expected.byte {
                return Err(err(
                    "own isolated callback actual full returned byte differs",
                ));
            }
            values.push(actual.exit);
        }
        let mut poison = text.clone();
        let body = self.projection.definition(self.selected())?;
        poison
            .get_mut(body.start..body.start + 2)
            .ok_or_else(|| err("selected body poison extent"))?
            .copy_from_slice(&[0x0f, 0x0b]);
        for raw in [256, u64::MAX] {
            let actual = rable_semantics::model_linux_elf(
                &super::scalar_object::model_image(&poison, &[raw], 1)?,
                100_000,
            )?;
            if actual.exit_arg != 0 || actual.exit != 0 {
                return Err(err("invalid full byte reached selected body/result"));
            }
        }
        Ok(values)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::verify_pure_byte_io;
    use rable_mir::{
        RawModuleUnit,
        pure_byte_io::{lower_project, lower_source},
    };
    const SOURCE: &str = include_str!("../../../../examples/pure-byte-stdio/main.rb");
    const ROOT: &str = include_str!("../../../../library/uppercase_stdio_example.rb");
    #[test]
    fn actual_checked_original_byte_callback_object_and_isolated_256() {
        let body = lower_source(&rable_syntax::parse(SOURCE).unwrap()).unwrap();
        let proof = verify_pure_byte_io(&body).unwrap();
        let c = Candidate::build(&proof).unwrap();
        assert_eq!(c.selected(), proof.plan().helper_index());
        assert!(matches!(c.site(),EffectSite::Callback{helper,..} if helper==c.selected()));
        assert_eq!(c.expected().len(), 2);
        assert_eq!(c.object(), Candidate::build(&proof).unwrap().object());
        assert_eq!(
            c.compare_isolated().unwrap(),
            (u8::MIN..=u8::MAX)
                .map(|b| b.to_ascii_uppercase())
                .collect::<Vec<_>>()
        );
        assert!(c.audit_linked_image(&proof, c.object()).is_err());
        let again = verify_pure_byte_io(&body).unwrap();
        assert!(c.check(&again).is_err());
    }
    #[test]
    fn actual_modular_selected_closure_not_unrelated_same_name() {
        let root = ROOT.replace("mod ascii_case;", "mod ascii_case;\nmod other;");
        let helper = r#"#[verified] #[total] fn private_map(x:u8)->u8 ensures{result==255-x}{return 255-x;}
#[verified] #[total] pub fn uppercase_ascii(x:u8)->u8 ensures{result==255-x}{return private_map(x);}"#;
        let other =
            "#[verified] #[total] pub fn uppercase_ascii(x:u8)->u8 ensures{result==x}{return x;}";
        let unit = |path: Vec<String>, source: &str, offset| RawModuleUnit {
            path,
            file: rable_syntax::parse_project_module(source).unwrap(),
            offset,
        };
        let body = lower_project(vec![
            unit(vec![], &root, 0),
            unit(vec!["ascii_case".into()], helper, 10000),
            unit(vec!["other".into()], other, 20000),
        ])
        .unwrap();
        let proof = verify_pure_byte_io(&body).unwrap();
        let c = Candidate::build(&proof).unwrap();
        assert_eq!(c.expected().len(), 3);
        assert_eq!(c.projection.local_calls.len(), 1);
        assert_eq!(
            c.compare_isolated().unwrap(),
            (u8::MIN..=u8::MAX).map(|b| 255 - b).collect::<Vec<_>>()
        );
        let mut bad = c.projection.calls.clone();
        bad[1].callee = c.selected();
        assert!(
            c.object
                .check_binding(RelocText {
                    calls: &bad,
                    ..c.projection.input()
                })
                .is_err()
        );
    }
}
