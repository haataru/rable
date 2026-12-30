//! First specialized scalar selected line callback candidate. Exact original
//! LineExit/LineReport proof only, no fake MIR or fallback. Aggregate parity
//! must be implemented independently before it can enter this route.
use super::{
    asm::{FunctionId, FunctionRange, link_functions},
    checked_scalar_wrapper::{IngressGuard, line_scalar_wrapper},
    copy_contract_evidence::{ContractEmission, GuardKind},
    line_callback_plan::{ScalarLine, Source},
    object::SCALAR_WRAPPER_ID,
    reloc_object::word,
    reloc_object::{CallSite as ObjectCall, Definition, Flavor, RelocObject, RelocText, Signature},
    wide_direct::{RawWideEmission, WideFunction, WideLinkedSite, emit_line_scalar},
    word_width::{Signedness, Width, WordKind},
};
use std::collections::{BTreeMap, BTreeSet};
type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("private scalar line callback: {s}")
}
#[derive(Debug)]
pub(super) struct Candidate<'p> {
    line: ScalarLine<'p>,
    bytes: Vec<u8>,
    ranges: Vec<FunctionRange>,
    bodies: BTreeMap<usize, WideFunction>,
    contracts: BTreeMap<usize, ContractEmission>,
    calls: Vec<WideLinkedSite>,
    ingress: Vec<IngressGuard>,
    invalid_offset: usize,
    object: RelocObject,
    expected: BTreeMap<String, Vec<String>>,
}
impl<'p> Candidate<'p> {
    pub(super) fn build(source: Source<'p>) -> R<Self> {
        let line = ScalarLine::new(source)?;
        let plan = line.plan();
        let (
            RawWideEmission {
                mut functions,
                metadata,
                calls,
                max_depth,
                max_chain_bytes,
            },
            contracts,
        ) = emit_line_scalar(&line)?;
        if functions.len() != plan.frames.len()
            || contracts.keys().ne(plan.frames.keys())
            || metadata.keys().ne(plan.frames.keys())
            || plan.selected >= SCALAR_WRAPPER_ID
        {
            return Err(err("original selected closure machine inventory differs"));
        }
        let (wrapper, ingress, invalid_offset) = line_scalar_wrapper(&line)?;
        if max_depth + 1 > 8
            || max_chain_bytes + wrapper.frame().frame_bytes() as usize + 16 > 32768
        {
            return Err(err("checked line wrapper stack/depth exceeds bound"));
        }
        let [wrap] = wrapper.call_sites() else {
            return Err(err("single original wrapper call absent"));
        };
        if wrap.target.index() != plan.selected || wrap.return_offset != wrap.opcode_offset + 5 {
            return Err(err("original checked wrapper target differs"));
        }
        let wrap_offset = wrap.opcode_offset;
        // Serialize the same original unresolved functions before local link.
        // Wrapper first, selected body second, other exact original IDs sorted.
        let signature = |id: usize| -> R<Signature> {
            let id = if id == SCALAR_WRAPPER_ID {
                plan.selected
            } else {
                id
            };
            let f = plan
                .frames
                .get(&id)
                .ok_or_else(|| err("source object signature absent"))?
                .source;
            let typed = |t: &rable_mir::Ty| {
                WordKind::from_ty(t)
                    .map(word)
                    .map_err(|why| format!("{why:?}"))
            };
            Ok(Signature {
                params: f
                    .params
                    .iter()
                    .map(|&i| typed(&f.locals[i].ty))
                    .collect::<R<Vec<_>>>()?,
                result: typed(&f.ret)?,
            })
        };
        let mut object_text = vec![];
        let mut defs = vec![];
        let mut object_calls = vec![];
        let mut expected = BTreeMap::<String, Vec<String>>::new();
        let name = |id| {
            if id == SCALAR_WRAPPER_ID {
                "rable_entry_scalar".into()
            } else {
                format!("rable_fn_{id}")
            }
        };
        functions.sort_by_key(|f| (f.identity().index() != plan.selected, f.identity().index()));
        for f in std::iter::once(&wrapper).chain(functions.iter()) {
            let id = f.identity().index();
            let start = object_text.len();
            let mut targets = vec![];
            for call in f.call_sites() {
                let callee = call.target.index();
                let (block, statement) = if id == SCALAR_WRAPPER_ID {
                    (0, 0)
                } else {
                    let site = calls
                        .get(&(id, call.opcode_offset))
                        .ok_or_else(|| err("source object call site absent"))?;
                    if site.callee != callee {
                        return Err(err("source object callee differs"));
                    }
                    (site.block, site.statement)
                };
                object_calls.push(ObjectCall {
                    caller: id,
                    block,
                    statement,
                    callee,
                    opcode_offset: start + call.opcode_offset,
                    next_offset: start + call.return_offset,
                    signature: signature(callee)?,
                });
                targets.push(name(callee));
            }
            expected.insert(name(id), targets);
            object_text.extend(f.bytes());
            defs.push(Definition {
                id,
                start,
                end: object_text.len(),
                signature: signature(id)?,
                export: id == SCALAR_WRAPPER_ID,
            });
        }
        let object = RelocObject::new(RelocText {
            text: &object_text,
            definitions: &defs,
            imports: &[],
            calls: &object_calls,
            flavor: Flavor::CheckedScalarClosure {
                wrapper_id: SCALAR_WRAPPER_ID,
                source_id: plan.selected,
            },
        })?;
        crate::freestanding::validate_scalar(object.bytes())?;
        functions.push(wrapper);
        let (bytes, ranges, linked) = link_functions(functions, FunctionId::new(SCALAR_WRAPPER_ID))
            .map_err(|why| format!("{why:?}"))?
            .into_parts();
        let mut actual_calls = vec![];
        let mut sites = calls;
        let mut wrapper_seen = false;
        for c in linked {
            if c.caller.index() == SCALAR_WRAPPER_ID {
                if wrapper_seen
                    || c.target.index() != plan.selected
                    || c.local_opcode_offset != wrap_offset
                {
                    return Err(err("linked checked line wrapper target differs"));
                }
                wrapper_seen = true;
            } else {
                let mut s = sites
                    .remove(&(c.caller.index(), c.local_opcode_offset))
                    .ok_or_else(|| err("linked original line call absent"))?;
                if s.callee != c.target.index()
                    || !plan.calls.iter().any(|a| {
                        a.live
                            && a.caller == s.caller
                            && a.callee == s.callee
                            && a.block == s.block
                            && a.statement == s.statement
                    })
                {
                    return Err(err("linked original line source call differs"));
                }
                s.offset = c.opcode_offset;
                actual_calls.push(s);
            }
        }
        if !wrapper_seen
            || !sites.is_empty()
            || actual_calls.len() != plan.calls.iter().filter(|c| c.live).count()
        {
            return Err(err("incomplete exact selected line calls"));
        }
        let candidate = Self {
            line,
            bytes,
            ranges,
            bodies: metadata,
            contracts,
            calls: actual_calls,
            ingress,
            invalid_offset,
            object,
            expected,
        };
        candidate.check_layout()?;
        Ok(candidate)
    }
    #[cfg(test)]
    pub(super) fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    pub(super) fn object(&self) -> &[u8] {
        self.object.bytes()
    }
    pub(super) fn audit_linked_image(
        &self,
        proof: &rable_logic::LineExitProof,
        image: &[u8],
    ) -> R<()> {
        if !matches!(self.line.plan().source,Source::Exit(p) if std::ptr::eq(p,proof)) {
            return Err(err("original retained line exit proof differs"));
        }
        let fresh = Candidate::build(Source::Exit(proof))?;
        if fresh.bytes != self.bytes
            || fresh.object() != self.object()
            || fresh.ranges != self.ranges
            || fresh.contracts != self.contracts
            || fresh.expected != self.expected
            || fresh.calls != self.calls
            || fresh.bodies != self.bodies
            || fresh.ingress != self.ingress
            || fresh.invalid_offset != self.invalid_offset
        {
            return Err(err("original retained selected line object differs"));
        }
        self.check_layout()?;
        crate::ordinary_text_binding::bind_ordinary_functions(
            self.object(),
            image,
            &self.expected,
            &["rable_entry_scalar".to_owned()].into(),
        )
    }
    pub(super) fn selected(&self) -> usize {
        self.line.plan().selected
    }
    #[cfg(test)]
    pub(super) fn contracts(&self) -> &BTreeMap<usize, ContractEmission> {
        &self.contracts
    }
    #[cfg(test)]
    pub(super) fn ranges(&self) -> &[FunctionRange] {
        &self.ranges
    }
    fn range(&self, id: usize) -> R<&FunctionRange> {
        self.ranges
            .iter()
            .find(|r| r.function.index() == id)
            .ok_or_else(|| err("actual original function range absent"))
    }
    fn check_layout(&self) -> R<()> {
        let plan = self.line.plan();
        if self
            .ranges
            .first()
            .is_none_or(|r| r.function.index() != SCALAR_WRAPPER_ID || r.start != 0)
            || self.ranges.len() != plan.frames.len() + 1
        {
            return Err(err("actual checked wrapper partition differs"));
        }
        let wrapper = self.range(SCALAR_WRAPPER_ID)?;
        if self.invalid_offset >= wrapper.end
            || self
                .ingress
                .iter()
                .any(|g| g.branch_offset + 6 > wrapper.end || g.start >= g.branch_offset)
        {
            return Err(err("actual external ingress offsets differ"));
        }
        let mut ids = BTreeSet::new();
        for r in &self.ranges[1..] {
            let id = r.function.index();
            let frame = &plan.frames[&id];
            let body = &self.bodies[&id];
            let guard = &self.contracts[&id];
            if !ids.insert(id)
                || r.end - r.start != body.end
                || r.frame_bytes != body.frame_bytes
                || guard.function != id
                || guard.start > guard.end
                || guard.end + 5 != body.block_offsets[0]
            {
                return Err(err("actual guarded body extent differs"));
            }
            // Every formal with restricted canonical bits and every requires
            // appears exactly and in original order before the entry transfer.
            let mut expected = vec![];
            for (position, &local) in frame.source.params.iter().enumerate() {
                let k = WordKind::from_ty(&frame.source.locals[local].ty)
                    .map_err(|why| format!("{why:?}"))?;
                match k {
                    WordKind::Integer {
                        width: Width::W64, ..
                    } => {}
                    WordKind::Integer {
                        sign: Signedness::Signed,
                        ..
                    } => expected.extend([GuardKind::Canonical { position }; 2]),
                    _ => expected.push(GuardKind::Canonical { position }),
                }
            }
            expected.extend((0..frame.contracts.len()).map(|index| GuardKind::Requires { index }));
            if guard.guards.iter().map(|g| g.kind).ne(expected) {
                return Err(err(
                    "actual guarded original requires/formals inventory differs",
                ));
            }
            let mut cursor = guard.start;
            for g in &guard.guards {
                let trap = body
                    .trap_offset
                    .ok_or_else(|| err("actual ingress trap absent"))?;
                let start = r.start + g.failure;
                let b = self
                    .bytes
                    .get(start..start + 6)
                    .ok_or_else(|| err("guard final branch outside function"))?;
                if g.start != cursor
                    || g.failure < g.start
                    || g.end != g.failure + 6
                    || g.end > guard.end
                    || b[0] != 0x0f
                    || !(0x80..=0x8f).contains(&b[1])
                    || i64::try_from(g.end).unwrap()
                        + i64::from(i32::from_le_bytes(b[2..6].try_into().unwrap()))
                        != trap as i64
                    || self.bytes.get(r.start + trap..r.start + trap + 2) != Some(&[0x0f, 0x0b])
                {
                    return Err(err("actual ingress guard trap/extent differs"));
                }
                cursor = g.end;
            }
            if cursor != guard.end {
                return Err(err("actual ingress guard coverage differs"));
            }
            let jmp = self
                .bytes
                .get(r.start + guard.end..r.start + guard.end + 5)
                .ok_or_else(|| err("guarded original entry transfer absent"))?;
            if jmp[0] != 0xe9
                || i64::try_from(guard.end + 5).unwrap()
                    + i64::from(i32::from_le_bytes(jmp[1..5].try_into().unwrap()))
                    != body.block_offsets[frame.source.entry] as i64
            {
                return Err(err("actual guarded original entry target differs"));
            }
        }
        if ids != plan.frames.keys().copied().collect()
            || self.calls.len() != plan.calls.iter().filter(|c| c.live).count()
        {
            return Err(err("actual guarded closure/call inventory differs"));
        }
        Ok(())
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use rable_mir::RawModuleUnit;
    use rable_semantics::{execute_scalar_entry, model_linux_elf};
    const SOURCE: &str = r#"#[verified] fn main()->u64 effects[Io] ensures{result<=255}{let mut lo:u64=0;let mut hi:u64=0;let mut used:u64=0;let kind:u8=io_read_line16(&mut lo,&mut hi,&mut used);return used;}"#;
    fn unit(s: &str) -> Vec<RawModuleUnit> {
        vec![RawModuleUnit {
            path: vec![],
            offset: 0,
            file: rable_syntax::parse_project_module(s).unwrap(),
        }]
    }
    fn proof() -> rable_logic::LineExitProof {
        rable_logic::prove_line_exit(
            rable_logic::verify_pure_line_io(
                &rable_mir::pure_line_io::lower_project(unit(SOURCE)).unwrap(),
            )
            .unwrap(),
        )
        .unwrap()
    }
    fn model(candidate: &Candidate<'_>, words: &[u64], status: u64) -> Result<u64, String> {
        let m = model_linux_elf(
            &super::super::scalar_object::model_image(candidate.bytes(), words, status)?,
            100_000,
        )?;
        Ok(m.exit_arg)
    }
    #[test]
    fn original_scalar_line_callback_exact_ingress_query_and_value() {
        let p = proof();
        let c = Candidate::build(Source::Exit(&p)).unwrap();
        let ordinary = p.checked_ordinary().unwrap();
        assert_eq!(c.selected(), p.abi().plan().entry_index());
        assert_eq!(c.ranges().len(), 3);
        assert!(super::super::wide_direct::emit_selected_wide(ordinary, c.selected()).is_err());
        for (id, m) in c.contracts() {
            assert_eq!(m.function, *id);
            assert!(
                m.guards
                    .iter()
                    .any(|g| matches!(g.kind, GuardKind::Canonical { .. }))
            );
        }
        for kind in 0..=255 {
            for used in 0..=17 {
                for inspect in [0, 1] {
                    let words = [u64::MAX, 0, used, kind, inspect];
                    let expected =
                        execute_scalar_entry(ordinary.program(), "main", &words, 100_000).unwrap();
                    assert_eq!(
                        model(&c, &words, expected.status).unwrap(),
                        expected.value,
                        "{kind}:{used}:{inspect}"
                    );
                }
            }
        }
        for words in [[0, 0, 0, 256, 1], [0, 0, 0, 0, 2], [0, 0, 0, u64::MAX, 0]] {
            let expected =
                execute_scalar_entry(ordinary.program(), "main", &words, 100_000).unwrap();
            assert_eq!((expected.status, expected.value), (1, 0));
            let start = c.range(c.selected()).unwrap().start;
            let mut poisoned = c.bytes().to_vec();
            poisoned[start..start + 2].copy_from_slice(&[0x0f, 0x0b]);
            let m = model_linux_elf(
                &super::super::scalar_object::model_image(&poisoned, &words, 1).unwrap(),
                100_000,
            )
            .unwrap();
            assert_eq!(m.exit_arg, 0);
        }
        // Enter the exact internal guarded continuation directly in a
        // data-only probe: valid domain returns normally, invalid domain
        // reaches UD2 rather than assuming an unproved body path.
        let internal = c
            .ranges()
            .iter()
            .find(|r| r.function.index() != SCALAR_WRAPPER_ID && r.function.index() != c.selected())
            .unwrap();
        let body = &c.bytes()[internal.start..internal.end];
        let invoke = |used: u64, kind: u64| {
            let mut t = vec![];
            for (w, opcode) in [
                (0, [0x48, 0xbf]),
                (0, [0x48, 0xbe]),
                (used, [0x48, 0xba]),
                (kind, [0x48, 0xb9]),
            ] {
                t.extend(opcode);
                t.extend(w.to_le_bytes());
            }
            t.extend([
                0xe8, 10, 0, 0, 0, 0x48, 0x89, 0xc7, 0xb8, 60, 0, 0, 0, 0x0f, 0x05,
            ]);
            // CALL displacement spans exact 10-byte exit sequence.
            t.extend(body);
            model_linux_elf(&super::super::elf::encode(&t, 0).unwrap(), 100_000)
        };
        assert_eq!(invoke(16, 3).unwrap().exit_arg, 16);
        assert!(invoke(15, 3).is_err());
        assert!(invoke(0, 256).is_err());
    }
    #[test]
    fn aggregate_report_rejected_without_fallback() {
        let p = rable_logic::prove_line_report_status(
            rable_logic::verify_pure_line_output(
                &rable_mir::pure_line_output::lower_project(unit(include_str!(
                    "../../../../examples/line-report/raw_echo.rb"
                )))
                .unwrap(),
            )
            .unwrap(),
        )
        .unwrap();
        assert!(Candidate::build(Source::Report(&p)).is_err());
    }
}
