//! Data-only bridge from proof-owned O0 object emission into the existing
//! closed resource/ordinary linker contract. No linking, process creation,
//! runtime replacement, public build route, or arbitrary symbol/path input.
//! A role-bound relocation object remains pending until the existing
//! linked-image binders and every independent resource history accept it.
use super::reloc_object::{
    CHECKED_COMPANION_IMPORT, CallSite, Definition, Flavor, Import, RelocObject, RelocText,
    RuntimeImport, Signature, Word,
};
use super::scalar_wide_object::{RelocationView, relocation_view};
use super::word_width::{Signedness, Width, WordKind};
use rable_logic::{VerifiedProgram, canonical_resource::VerifiedCanonicalResource};
use rable_mir::resource_execution::{
    self as ex, CanonicalFramePlan, CanonicalInstruction, lower_canonical,
};
use rable_mir::resource_program::{ResultMode, ScalarType};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

pub(super) fn word(kind: WordKind) -> Word {
    use Signedness::*;
    use Width::*;
    match kind {
        WordKind::Bool => Word::Bool,
        WordKind::Integer {
            width: W8,
            sign: Unsigned,
        } => Word::U8,
        WordKind::Integer {
            width: W16,
            sign: Unsigned,
        } => Word::U16,
        WordKind::Integer {
            width: W32,
            sign: Unsigned,
        } => Word::U32,
        WordKind::Integer {
            width: W64,
            sign: Unsigned,
        } => Word::U64,
        WordKind::Integer {
            width: W8,
            sign: Signed,
        } => Word::I8,
        WordKind::Integer {
            width: W16,
            sign: Signed,
        } => Word::I16,
        WordKind::Integer {
            width: W32,
            sign: Signed,
        } => Word::I32,
        WordKind::Integer {
            width: W64,
            sign: Signed,
        } => Word::I64,
    }
}
fn resource_word(t: ScalarType) -> Word {
    match t {
        ScalarType::U8 => Word::U8,
        ScalarType::U64 => Word::U64,
        ScalarType::Bool => Word::Bool,
    }
}

/// The exact same checked wrapper/body bytes, except the one proved local
/// E8 displacement is encoded as an actual PC32 RELA. Its export is the
/// existing fixed single companion name, or a separately bound canonical
/// global root ID (never an externally supplied name).
struct OrdinaryCompanion<'p> {
    proof: &'p VerifiedProgram,
    entry: String,
    object: RelocObject,
}
impl<'p> OrdinaryCompanion<'p> {
    fn prepare(proof: &'p VerifiedProgram, entry: &str) -> Result<Self, String> {
        let RelocationView {
            text,
            definitions,
            calls,
        } = relocation_view(proof, entry)?;
        let object = RelocObject::new(RelocText {
            text: &text,
            definitions: &definitions,
            imports: &[],
            calls: &calls,
            flavor: Flavor::CheckedScalar {
                wrapper_id: definitions[0].id,
                source_id: definitions[1].id,
                global_id: None,
            },
        })?;
        let companion = Self {
            proof,
            entry: entry.to_owned(),
            object,
        };
        companion.check(proof, entry)?;
        Ok(companion)
    }
    fn check(&self, proof: &VerifiedProgram, entry: &str) -> Result<(), String> {
        if !std::ptr::eq(self.proof, proof) || self.entry != entry {
            return Err("own ordinary companion exact borrowed proof differs".into());
        }
        let RelocationView {
            text,
            definitions,
            calls,
        } = relocation_view(proof, entry)?;
        self.object.check_binding(RelocText {
            text: &text,
            definitions: &definitions,
            imports: &[],
            calls: &calls,
            flavor: Flavor::CheckedScalar {
                wrapper_id: definitions[0].id,
                source_id: definitions[1].id,
                global_id: None,
            },
        })?;
        // Existing independent object parser and sole-export admission; do
        // not relax its import policy or old companion/linked-image checks.
        crate::freestanding::validate_scalar(self.object.bytes())
    }
    /// Expected graph for the existing bind_ordinary_functions seam. It must
    /// compare exact relocated functions in the *linked* image later.
    fn expected(&self) -> Result<BTreeMap<String, Vec<String>>, String> {
        self.check(self.proof, &self.entry)?;
        let RelocationView { definitions, .. } = relocation_view(self.proof, &self.entry)?;
        let local = format!("rable_fn_{}", definitions[1].id);
        Ok([
            (
                crate::canonical_mixed_native::SYMBOL.to_owned(),
                vec![local.clone()],
            ),
            (local, vec![]),
        ]
        .into())
    }
}

/// Source-global caller/block/operation/primitive identity. Reserve is two
/// distinct operations at one source site (Cap then conditional Grow); the
/// exact role and instruction chronology remains for the machine sidecar.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
struct Site {
    caller: usize,
    block: usize,
    operation: usize,
    import: usize,
}
#[derive(Debug)]
pub(super) struct RuntimeCatalog<'r, 'p, 's> {
    proof: &'r VerifiedCanonicalResource<'p, 's>,
    entry: usize,
    frame: CanonicalFramePlan,
    sites: BTreeSet<Site>,
    imports: Vec<Import>,
}
fn live_blocks(frame: &CanonicalFramePlan) -> Result<BTreeSet<usize>, String> {
    let mut live = BTreeSet::new();
    let mut queue = VecDeque::from([frame.entry]);
    while let Some(id) = queue.pop_front() {
        if !live.insert(id) {
            continue;
        }
        let b = frame
            .blocks
            .get(id)
            .ok_or("runtime link plan invalid edge")?;
        match &b.exit {
            ex::Exit::Goto(n) => queue.push_back(*n),
            ex::Exit::Branch {
                then_block,
                else_block,
                ..
            } => {
                queue.push_back(*then_block);
                queue.push_back(*else_block);
            }
            ex::Exit::Close(_) => {}
        }
    }
    Ok(live)
}
impl<'r, 'p, 's> RuntimeCatalog<'r, 'p, 's> {
    pub(super) fn prepare(proof: &'r VerifiedCanonicalResource<'p, 's>) -> Result<Self, String> {
        let source = proof.graph();
        if source.source() != crate::canonical_mixed_native::MIXED_SOURCE
            || !std::ptr::eq(source, proof.pure().graph())
            || proof.pure().ordinary_proof().program() != source.pure_program()
        {
            return Err(
                "own runtime link requires exact canonical mixed source and both proofs".into(),
            );
        }
        let plan =
            lower_canonical(source).map_err(|why| format!("own runtime role plan: {why:?}"))?;
        if !std::ptr::eq(plan.source(), source) || plan.frames().count() != 1 {
            return Err("own runtime exact one-frame source plan differs".into());
        }
        let frame = plan
            .frame(plan.entry())
            .ok_or("own runtime source entry absent")?;
        if frame.function != source.entry_id()
            || frame.function >= 48
            || !frame.params.is_empty()
            || frame.result != ResultMode::Scalar(ScalarType::U64)
        {
            return Err("own runtime original entry ABI differs".into());
        }
        let live = live_blocks(frame)?;
        let mut sites = BTreeSet::new();
        let mut imports = BTreeMap::new();
        let mut pure_count = 0;
        for (block, b) in frame.blocks.iter().enumerate() {
            // Fixed source has no unsupported stored resource operations,
            // including dead ones. Only its reachable operations get sites.
            for (operation, inst) in b.instructions.iter().enumerate() {
                let mut add = |id: usize, signature: Signature| -> Result<(), String> {
                    if live.contains(&block)
                        && (!sites.insert(Site {
                            caller: frame.function,
                            block,
                            operation,
                            import: id,
                        }) || imports
                            .insert(id, signature.clone())
                            .is_some_and(|s| s != signature))
                    {
                        return Err(
                            "own runtime duplicate/inconsistent exact source call role".into()
                        );
                    }
                    Ok(())
                };
                let mut runtime = |r: RuntimeImport| add(r.id(), r.signature());
                match inst {
                    CanonicalInstruction::PureCall(p) => {
                        if !live.contains(&block)
                            || p.site.caller != frame.function
                            || p.site.block != block
                            || p.site.operation != operation
                            || !source.calls().contains(&p.site)
                        {
                            return Err("own runtime exact ordinary source role differs".into());
                        }
                        pure_count += 1;
                        add(
                            CHECKED_COMPANION_IMPORT,
                            Signature {
                                params: p.params.iter().copied().map(resource_word).collect(),
                                result: resource_word(p.result),
                            },
                        )?;
                    }
                    CanonicalInstruction::Resource(op) => match op {
                        ex::Instruction::Create { .. } => runtime(RuntimeImport::New)?,
                        ex::Instruction::ReserveTo { capacity, .. } => {
                            runtime(RuntimeImport::Cap)?;
                            if *capacity != ex::ScalarOperand::U64(0) {
                                runtime(RuntimeImport::Grow)?;
                            }
                        }
                        ex::Instruction::Push { .. } => runtime(RuntimeImport::Push)?,
                        ex::Instruction::Len { .. } => runtime(RuntimeImport::Len)?,
                        ex::Instruction::At { .. } => runtime(RuntimeImport::Read)?,
                        ex::Instruction::Retire { .. } => runtime(RuntimeImport::Release)?,
                        ex::Instruction::Copy { .. }
                        | ex::Instruction::Binary { .. }
                        | ex::Instruction::Not { .. }
                        | ex::Instruction::Transfer { .. } => {}
                        ex::Instruction::Call(_) => {
                            return Err(
                                "own first resource caller does not admit resource calls".into()
                            );
                        }
                    },
                }
            }
            if matches!(&b.exit,ex::Exit::Close(close) if !matches!(close.result,ex::ReturnValue::Scalar(_))||!close.loans.is_empty())
            {
                return Err("own runtime close role differs".into());
            }
        }
        let expected = [
            RuntimeImport::New,
            RuntimeImport::Cap,
            RuntimeImport::Grow,
            RuntimeImport::Push,
            RuntimeImport::Len,
            RuntimeImport::Release,
        ]
        .into_iter()
        .map(RuntimeImport::id)
        .chain([CHECKED_COMPANION_IMPORT])
        .collect::<BTreeSet<_>>();
        if pure_count != 1 || imports.keys().copied().collect::<BTreeSet<_>>() != expected {
            return Err("own runtime fixed source import catalog differs".into());
        }
        Ok(Self {
            proof,
            entry: frame.function,
            frame: frame.clone(),
            sites,
            imports: imports
                .into_iter()
                .map(|(id, signature)| Import { id, signature })
                .collect(),
        })
    }
    fn check_calls(
        &self,
        proof: &VerifiedCanonicalResource<'_, '_>,
        calls: &[CallSite],
    ) -> Result<(), String> {
        if !std::ptr::eq(self.proof, proof) {
            return Err("own runtime different borrowed resource proof".into());
        }
        let fresh = Self::prepare(self.proof)?;
        if fresh.frame != self.frame || fresh.sites != self.sites || fresh.imports != self.imports {
            return Err("own runtime retained source role catalog differs".into());
        }
        let mut actual = BTreeSet::new();
        for c in calls {
            let site = Site {
                caller: c.caller,
                block: c.block,
                operation: c.statement,
                import: c.callee,
            };
            if !actual.insert(site)
                || !self.sites.contains(&site)
                || self
                    .imports
                    .iter()
                    .find(|i| i.id == c.callee)
                    .is_none_or(|i| i.signature != c.signature)
            {
                return Err("own runtime actual relocation not an exact source role".into());
            }
        }
        if actual != self.sites {
            return Err("own runtime missing relocation site".into());
        }
        Ok(())
    }
    fn import_names(&self) -> BTreeSet<&'static str> {
        self.imports
            .iter()
            .filter_map(|i| {
                if i.id == CHECKED_COMPANION_IMPORT {
                    Some(crate::canonical_mixed_native::SYMBOL)
                } else {
                    RuntimeImport::ALL
                        .into_iter()
                        .find(|r| r.id() == i.id)
                        .map(RuntimeImport::name)
                }
            })
            .collect()
    }
    /// Data-only format validation for later handoff from the resource-role
    /// emitter. A caller could supply the wrong instruction logic despite
    /// valid relocations, so this is not a native artifact/admission token.
    /// Existing role capture, runtime bytes and linked-image history observer
    /// remain mandatory and are deliberately not called from this method.
    pub(super) fn prepare_pending_object(
        &self,
        text: &[u8],
        calls: &[CallSite],
    ) -> Result<RelocObject, String> {
        self.check_calls(self.proof, calls)?;
        let definitions = [Definition {
            id: self.entry,
            start: 0,
            end: text.len(),
            signature: Signature {
                params: vec![],
                result: Word::U64,
            },
            export: true,
        }];
        let object = RelocObject::new(RelocText {
            text,
            definitions: &definitions,
            imports: &self.imports,
            calls,
            flavor: Flavor::RuntimeMain {
                entry_id: self.entry,
            },
        })?;
        crate::buffer_link::validate_object(
            object.bytes(),
            &self.import_names(),
            &["rable_main"].into(),
        )?;
        Ok(object)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn verified_source(src: &str) -> VerifiedProgram {
        let p = rable_mir::lower(&rable_syntax::parse(src).unwrap()).unwrap();
        let r = rable_logic::verify(&p);
        r.verified
            .unwrap_or_else(|| panic!("{src}: {:?}", r.findings))
    }
    #[test]
    fn actual_checked_body_relocation_preserves_original_source_and_known_export() {
        let src = "#[verified] #[total] fn a_unused()->u64 ensures{result==0}{return 0;} #[verified] #[total] fn selected(a:u8,b:i16,c:u32,d:bool,e:i64,f:u64,g:i8,h:i32)->i32 ensures{result==h}{return h;}";
        let p = verified_source(src);
        let c = OrdinaryCompanion::prepare(&p, "selected").unwrap();
        assert_eq!(
            c.expected().unwrap(),
            [
                ("rable_entry_scalar".into(), vec!["rable_fn_1".into()]),
                ("rable_fn_1".into(), vec![])
            ]
            .into()
        );
        assert_eq!(
            c.object.bytes(),
            OrdinaryCompanion::prepare(&p, "selected")
                .unwrap()
                .object
                .bytes()
        );
        let duplicate = verified_source(src);
        assert!(c.check(&duplicate, "selected").is_err());
        assert!(c.check(&p, "a_unused").is_err());
        let RelocationView {
            text,
            definitions: defs,
            mut calls,
        } = relocation_view(&p, "selected").unwrap();
        calls[0].signature.params[0] = Word::U64;
        assert!(
            c.object
                .check_binding(RelocText {
                    text: &text,
                    definitions: &defs,
                    imports: &[],
                    calls: &calls,
                    flavor: Flavor::CheckedScalar {
                        wrapper_id: 63,
                        source_id: 1,
                        global_id: None
                    }
                })
                .is_err()
        );
    }
    #[test]
    fn exact_existing_mixed_runtime_source_catalog_rejects_replaced_sites() {
        use rable_logic::{
            canonical_pure::verify_canonical_pure, canonical_resource::verify_canonical_resource,
        };
        let graph =
            rable_mir::canonical_program::lower_source(crate::canonical_mixed_native::MIXED_SOURCE)
                .unwrap();
        let pure = verify_canonical_pure(&graph).unwrap();
        let proof = verify_canonical_resource(&pure).unwrap();
        let c = RuntimeCatalog::prepare(&proof).unwrap();
        assert_eq!(
            c.import_names(),
            [
                "rable_buffer_new",
                "rable_buffer_cap",
                "rable_buffer_grow",
                "rable_buffer_push",
                "rable_buffer_len",
                "rable_buffer_release",
                "rable_entry_scalar"
            ]
            .into()
        );
        // Serialization scaffold only: placeholders are deliberately not an
        // executable or source compiler. No external link or model invocation.
        let mut text = vec![];
        let mut calls = vec![];
        for site in &c.sites {
            let offset = text.len();
            text.extend([0xe8, 0, 0, 0, 0]);
            calls.push(CallSite {
                caller: site.caller,
                block: site.block,
                statement: site.operation,
                callee: site.import,
                opcode_offset: offset,
                next_offset: offset + 5,
                signature: c
                    .imports
                    .iter()
                    .find(|i| i.id == site.import)
                    .unwrap()
                    .signature
                    .clone(),
            });
        }
        text.extend([0x0f, 0x0b]);
        let object = c.prepare_pending_object(&text, &calls).unwrap();
        assert_eq!(
            object.bytes(),
            c.prepare_pending_object(&text, &calls).unwrap().bytes()
        );
        let mut wrong = calls.clone();
        wrong[0].statement += 100;
        assert!(c.prepare_pending_object(&text, &wrong).is_err());
        let mut wrong = calls.clone();
        wrong.pop();
        assert!(c.prepare_pending_object(&text, &wrong).is_err());
        let mut wrong = calls.clone();
        wrong[0].callee = 57;
        assert!(c.prepare_pending_object(&text, &wrong).is_err());
        let duplicate = verify_canonical_resource(&pure).unwrap();
        assert!(c.check_calls(&duplicate, &calls).is_err());
    }
}
