//! Selected ordinary scalar companion for an exact mixed source. Emits
//! original ordinary MIR (not a synthetic main or replacement proof),
//! and the checked two-register ABI wrapper. All calls are unlinked E8
//! relocations to the original typed local IDs; object/link/observer are
//! separate responsibilities. No Cranelift or subprocess.
use super::asm::{Assembler, Condition, FrameLayout, FunctionId, Register, RelocatableFunction};
use super::lower::asm_error;
use super::object::SCALAR_WRAPPER_ID;
use super::wide_direct::{RawWideEmission, WideFunction, emit_selected_wide};
use super::word_width::{Signedness, Width, WordKind};
use rable_logic::canonical_pure::VerifiedCanonicalPure;
use rable_mir::{
    Ty,
    canonical_program::{BodyKind, CallKind, CallSite, CanonicalProgram},
};
use std::collections::{BTreeMap, BTreeSet};

type R<T> = Result<T, String>;
fn err(why: &str) -> String {
    format!("private O0 selected companion: {why}")
}
const A: Register = Register::Rax;
const C: Register = Register::Rcx;
const D: Register = Register::Rdx;
pub(super) const SYMBOL: &str = crate::canonical_mixed_native::SYMBOL;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Formal {
    pub(super) position: usize,
    pub(super) source_local: usize,
    pub(super) kind: WordKind,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct IngressGuard {
    pub(super) position: usize,
    pub(super) start: usize,
    pub(super) branch_offset: usize,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct LocalCall {
    pub(super) source: CallSite,
    pub(super) caller: usize,
    pub(super) callee: usize,
    pub(super) opcode_offset: usize,
    pub(super) return_offset: usize,
}
#[derive(Debug)]
pub(super) struct CompanionEmission<'v, 'g> {
    verified: &'v VerifiedCanonicalPure<'g>,
    site: CallSite,
    selected: usize,
    formals: Vec<Formal>,
    result: WordKind,
    wrapper: RelocatableFunction,
    ingress: Vec<IngressGuard>,
    invalid_offset: usize,
    functions: Vec<RelocatableFunction>,
    metadata: BTreeMap<usize, WideFunction>,
    canonical_ids: BTreeMap<usize, usize>,
    calls: Vec<LocalCall>,
    max_depth: usize,
    max_chain_bytes: usize,
}
impl<'v, 'g> CompanionEmission<'v, 'g> {
    pub(super) fn verified(&self) -> &'v VerifiedCanonicalPure<'g> {
        self.verified
    }
    pub(super) fn graph(&self) -> &'g CanonicalProgram {
        self.verified.graph()
    }
    pub(super) fn site(&self) -> CallSite {
        self.site
    }
    pub(super) fn selected(&self) -> usize {
        self.selected
    }
    pub(super) fn symbol(&self) -> &'static str {
        SYMBOL
    }
    pub(super) fn formals(&self) -> &[Formal] {
        &self.formals
    }
    pub(super) fn result(&self) -> WordKind {
        self.result
    }
    pub(super) fn wrapper(&self) -> &RelocatableFunction {
        &self.wrapper
    }
    pub(super) fn ingress(&self) -> &[IngressGuard] {
        &self.ingress
    }
    pub(super) fn invalid_offset(&self) -> usize {
        self.invalid_offset
    }
    pub(super) fn functions(&self) -> &[RelocatableFunction] {
        &self.functions
    }
    pub(super) fn metadata(&self) -> &BTreeMap<usize, WideFunction> {
        &self.metadata
    }
    pub(super) fn canonical_ids(&self) -> &BTreeMap<usize, usize> {
        &self.canonical_ids
    }
    pub(super) fn calls(&self) -> &[LocalCall] {
        &self.calls
    }
    pub(super) fn max_depth(&self) -> usize {
        self.max_depth
    }
    pub(super) fn max_chain_bytes(&self) -> usize {
        self.max_chain_bytes
    }
}

// Resource-to-pure ABI deliberately remains the existing u8/u64/Bool
// boundary. The original pure closure may use all eight widths internally.
fn mixed_kind(ty: &Ty) -> R<WordKind> {
    match ty {
        Ty::U8 | Ty::U64 | Ty::Bool => {
            WordKind::from_ty(ty).map_err(|why| err(&format!("mixed word type: {why:?}")))
        }
        _ => Err(err("unsupported mixed boundary word type")),
    }
}

fn wrapper(
    selected: usize,
    formals: &[Formal],
) -> R<(RelocatableFunction, Vec<IngressGuard>, usize)> {
    wrapper_inner(selected, formals, 2)
}
fn wrapper_inner(
    selected: usize,
    formals: &[Formal],
    max_arity: usize,
) -> R<(RelocatableFunction, Vec<IngressGuard>, usize)> {
    if selected >= SCALAR_WRAPPER_ID || formals.len() > max_arity {
        return Err(err(
            "wrapper source ID or register arity outside exact mixed ABI",
        ));
    }
    let frame = FrameLayout::new(formals.len()).map_err(asm_error)?;
    let mut a = Assembler::new();
    a.prologue(frame).map_err(asm_error)?;
    for (i, formal) in formals.iter().enumerate() {
        if i != formal.position {
            return Err(err("wrapper argument source order differs"));
        }
        let register = Register::sysv_argument(i).map_err(asm_error)?;
        a.store(frame.slot(i).map_err(asm_error)?, register)
            .map_err(asm_error)?;
    }
    let invalid = a.new_label().map_err(asm_error)?;
    let mut guards = Vec::new();
    for formal in formals {
        let max = match formal.kind {
            WordKind::Bool => 1,
            WordKind::Integer {
                width: Width::W8,
                sign: Signedness::Unsigned,
            } => 255,
            WordKind::Integer {
                width: Width::W64,
                sign: Signedness::Unsigned,
            } => continue,
            _ => return Err(err("mixed ingress type differs")),
        };
        let start = a.position();
        a.load(A, frame.slot(formal.position).map_err(asm_error)?)
            .map_err(asm_error)?;
        a.mov_imm(C, max).map_err(asm_error)?;
        a.cmp(A, C).map_err(asm_error)?;
        let branch_offset = a.position();
        a.jcc(Condition::Above, invalid).map_err(asm_error)?;
        guards.push(IngressGuard {
            position: formal.position,
            start,
            branch_offset,
        });
    }
    for formal in formals {
        a.load(
            Register::sysv_argument(formal.position).map_err(asm_error)?,
            frame.slot(formal.position).map_err(asm_error)?,
        )
        .map_err(asm_error)?;
    }
    let call = a.call_local(FunctionId::new(selected)).map_err(asm_error)?;
    // Exact successful status/value pair; canonical result comes from
    // proof-bound ordinary body, never truncation of the returned word.
    a.mov_reg(D, A).map_err(asm_error)?;
    a.mov_imm(A, 0).map_err(asm_error)?;
    a.epilogue().map_err(asm_error)?;
    let invalid_offset = a.position();
    a.bind(invalid).map_err(asm_error)?;
    a.mov_imm(A, 0).map_err(asm_error)?;
    a.mov_reg(D, A).map_err(asm_error)?;
    a.mov_imm(A, 1).map_err(asm_error)?;
    a.epilogue().map_err(asm_error)?;
    let result = a
        .finish_relocatable(FunctionId::new(SCALAR_WRAPPER_ID))
        .map_err(asm_error)?;
    if result.call_sites() != [call]
        || result.bytes().get(call.opcode_offset..call.return_offset) != Some(&[0xe8, 0, 0, 0, 0])
        || call.return_offset != call.opcode_offset + 5
    {
        return Err(err("wrapper original E8 placeholder mismatch"));
    }
    Ok((result, guards, invalid_offset))
}

/// Original sealed parameterized line callback only. Resource mixed wrapper
/// retains its two-register constraint; wider public admission unchanged.
pub(super) fn line_scalar_wrapper(
    line: &super::line_callback_plan::ScalarLine<'_>,
) -> R<(RelocatableFunction, Vec<IngressGuard>, usize)> {
    let plan = line.plan();
    let f = line.frame(plan.selected)?.source;
    if !std::ptr::eq(f, &plan.ordinary.program().functions[plan.selected])
        || f.name != "main"
        || !f.requires.is_empty()
        || f.ret != Ty::U64
        || !(5..=6).contains(&f.params.len())
    {
        return Err(err("exact normalized line callback entry differs"));
    }
    let formals = f
        .params
        .iter()
        .enumerate()
        .map(|(position, &local)| {
            Ok(Formal {
                position,
                source_local: local,
                kind: mixed_kind(&f.locals[local].ty)?,
            })
        })
        .collect::<R<Vec<_>>>()?;
    wrapper_inner(plan.selected, &formals, 6)
}
/// Exact original selected Copy closure's scalar external entry. Internal
/// aggregate sret transport is not exposed as an external pointer ABI.
pub(super) fn selected_copy_wrapper(
    plan: &super::copy_lower::selected::SelectedBodyPlan<'_>,
) -> R<(RelocatableFunction, Vec<IngressGuard>, usize)> {
    let source = &plan.selected;
    let f = source.frames[&source.selected].source;
    if !matches!(source.source, super::line_callback_plan::Source::Report(_))
        || !std::ptr::eq(plan.abi.proof(), source.ordinary)
        || !std::ptr::eq(f, &source.ordinary.program().functions[source.selected])
        || f.name != "main"
        || !f.requires.is_empty()
        || f.ret != Ty::U64
        || f.params.len() != 6
        || plan.abi.entry() != source.selected
    {
        return Err(err("selected Copy original report wrapper entry differs"));
    }
    let formals = f
        .params
        .iter()
        .enumerate()
        .map(|(position, &local)| {
            Ok(Formal {
                position,
                source_local: local,
                kind: mixed_kind(&f.locals[local].ty)?,
            })
        })
        .collect::<R<Vec<_>>>()?;
    wrapper_inner(source.selected, &formals, 6)
}
/// Reuse the checked scalar ABI recipe only for the exact existing sealed
/// byte-stdio source callback. The mixed canonical edge gate below remains
/// unchanged; no fabricated canonical resource graph or new external root.
pub(super) fn byte_stdio_wrapper(
    plan: &super::byte_stdio_lower::ByteStdioPlan<'_>,
) -> R<(RelocatableFunction, Vec<IngressGuard>, usize)> {
    let callback = plan.callback();
    let proof = callback.proof();
    let selected = callback.selected();
    let source = callback.function();
    if !std::ptr::eq(proof, plan.proof().ordinary_proof())
        || proof.program() != plan.body().ordinary()
        || plan.body().helper_index() != selected
        || proof.program().functions.get(selected).is_none_or(|f| !std::ptr::eq(f, source))
        || plan.body().checked_helper()? != source
        || source.params.len() != 1 || source.ret != Ty::U8
        || source.locals[source.params[0]].ty != Ty::U8
        || plan.effects().iter().filter(|e| matches!(e, super::byte_stdio_lower::EffectSite::Callback { helper, .. } if *helper == selected)).count() != 1
    {
        return Err(err("byte-stdio original selected proof/entry ABI differs"));
    }
    wrapper(
        selected,
        &[Formal {
            position: 0,
            source_local: source.params[0],
            kind: mixed_kind(&Ty::U8)?,
        }],
    )
}
/// The selected entry MUST be the target of an exact stored resource-to-pure
/// edge in the original immutable verified canonical graph. External input
/// binding and resource proof are still separate from this ordinary proof.
pub(super) fn emit_selected_companion<'v, 'g>(
    verified: &'v VerifiedCanonicalPure<'g>,
    site: CallSite,
) -> R<CompanionEmission<'v, 'g>> {
    let graph = verified.graph();
    let proof = verified.ordinary_proof();
    if proof.program() != graph.pure_program()
        || site.kind != CallKind::ResourceToPure
        || !graph.calls().contains(&site)
        || graph.resource_function(site.caller).is_none()
    {
        return Err(err(
            "selected edge absent from original verified canonical graph",
        ));
    }
    let selected = graph
        .pure_function_index(site.callee)
        .ok_or_else(|| err("selected callee not ordinary MIR"))?;
    let identity = graph
        .functions()
        .get(site.callee)
        .ok_or_else(|| err("selected global ID absent"))?;
    if identity.id() != site.callee
        || identity.body()
            != (BodyKind::Pure {
                mir_index: selected,
            })
    {
        return Err(err("selected original identity mismatch"));
    }
    let source = rable_mir::freestanding_scalar_entry(proof.program(), identity.name())?;
    if !std::ptr::eq(
        source,
        proof
            .program()
            .functions
            .get(selected)
            .ok_or_else(|| err("original selected function absent"))?,
    ) || source.name == "main"
        || source.params.len() > 2
    {
        return Err(err("selected body/ABI differs"));
    }
    let formals = source
        .params
        .iter()
        .enumerate()
        .map(|(position, &local)| {
            let kind = mixed_kind(&source.locals[local].ty)?;
            Ok(Formal {
                position,
                source_local: local,
                kind,
            })
        })
        .collect::<R<Vec<_>>>()?;
    let result = mixed_kind(&source.ret)?;
    let RawWideEmission {
        mut functions,
        metadata,
        calls: raw_calls,
        max_depth,
        max_chain_bytes,
    } = emit_selected_wide(proof, selected)?;
    if metadata.get(&selected).is_none_or(|m| m.result != result) {
        return Err(err("selected body result mismatch"));
    }
    // Preserve original source IDs across the interleaved canonical
    // resource and pure projections; never infer global ID from pure index.
    let mut canonical_ids = BTreeMap::new();
    for id in graph.functions() {
        if let BodyKind::Pure { mir_index } = id.body()
            && metadata.contains_key(&mir_index)
            && canonical_ids.insert(mir_index, id.id()).is_some()
        {
            return Err(err("repeated canonical pure identity"));
        }
    }
    if canonical_ids.len() != metadata.len() || canonical_ids.get(&selected) != Some(&site.callee) {
        return Err(err("canonical pure identity coverage differs"));
    }
    functions.sort_by_key(|f| (f.identity().index() != selected, f.identity().index()));
    let mut calls = Vec::new();
    let mut consumed = BTreeSet::new();
    for f in &functions {
        let caller = f.identity().index();
        let m = metadata
            .get(&caller)
            .ok_or_else(|| err("body metadata absent"))?;
        if m.function != caller
            || m.start != 0
            || m.end != f.bytes().len()
            || m.frame_bytes != f.frame().frame_bytes()
        {
            return Err(err("body metadata extent differs"));
        }
        for call in f.call_sites() {
            let callee = call.target.index();
            let witness = raw_calls
                .get(&(caller, call.opcode_offset))
                .ok_or_else(|| err("source call witness absent"))?;
            let source = CallSite {
                caller: *canonical_ids
                    .get(&caller)
                    .ok_or_else(|| err("canonical caller absent"))?,
                callee: *canonical_ids
                    .get(&callee)
                    .ok_or_else(|| err("canonical callee absent"))?,
                block: witness.block,
                operation: witness.statement,
                kind: CallKind::PureToPure,
            };
            if witness.caller != caller
                || witness.callee != callee
                || witness.offset != call.opcode_offset
                || !graph.calls().contains(&source)
                || !consumed.insert((caller, call.opcode_offset))
                || call.return_offset != call.opcode_offset + 5
                || f.bytes().get(call.opcode_offset..call.return_offset)
                    != Some(&[0xe8, 0, 0, 0, 0])
            {
                return Err(err("original canonical pure call mismatch"));
            }
            calls.push(LocalCall {
                source,
                caller,
                callee,
                opcode_offset: call.opcode_offset,
                return_offset: call.return_offset,
            });
        }
    }
    if consumed.len() != raw_calls.len() || metadata.len() != functions.len() {
        return Err(err("local source call coverage differs"));
    }
    let (wrapper, ingress, invalid_offset) = wrapper(selected, &formals)?;
    let max_depth = max_depth
        .checked_add(1)
        .filter(|&n| n <= 8)
        .ok_or_else(|| err("wrapper call-depth budget"))?;
    let max_chain_bytes = max_chain_bytes
        .checked_add(wrapper.frame().frame_bytes() as usize + 16)
        .filter(|&n| n <= 32 * 1024)
        .ok_or_else(|| err("wrapper activation chain budget"))?;
    Ok(CompanionEmission {
        verified,
        site,
        selected,
        formals,
        result,
        wrapper,
        ingress,
        invalid_offset,
        functions,
        metadata,
        canonical_ids,
        calls,
        max_depth,
        max_chain_bytes,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::canonical_pure::verify_canonical_pure;
    use rable_mir::canonical_program::lower_source;

    #[test]
    fn exact_original_interleaved_score_rate_wrapper_and_unlinked_calls() {
        let graph = lower_source(crate::canonical_mixed_native::MIXED_SOURCE).unwrap();
        let verified = verify_canonical_pure(&graph).unwrap();
        let site = *graph
            .calls()
            .iter()
            .find(|s| s.kind == CallKind::ResourceToPure)
            .unwrap();
        let e = emit_selected_companion(&verified, site).unwrap();
        let repeated = emit_selected_companion(&verified, site).unwrap();
        assert!(std::ptr::eq(e.verified(), &verified));
        assert!(std::ptr::eq(e.graph(), &graph));
        assert_eq!(e.site(), site);
        assert_eq!(e.symbol(), "rable_entry_scalar");
        assert_eq!(e.selected(), 1);
        assert_eq!(e.canonical_ids(), &[(0, 0), (1, 2)].into_iter().collect());
        assert_eq!(site.callee, 2);
        assert_eq!(
            e.functions()
                .iter()
                .map(|f| f.identity().index())
                .collect::<Vec<_>>(),
            [1, 0]
        );
        assert_eq!(
            e.formals(),
            &[Formal {
                position: 0,
                source_local: 0,
                kind: mixed_kind(&Ty::U64).unwrap()
            }]
        );
        assert_eq!(e.result(), mixed_kind(&Ty::U64).unwrap());
        assert_eq!(e.max_depth(), 3);
        assert!(e.max_chain_bytes() > 0 && e.max_chain_bytes() <= 32 * 1024);
        assert!(e.ingress().is_empty());
        assert_eq!(e.wrapper().identity().index(), SCALAR_WRAPPER_ID);
        assert_eq!(e.wrapper().bytes(), repeated.wrapper().bytes());
        let [wrap] = e.wrapper().call_sites() else {
            panic!("wrapper must call selected body exactly once");
        };
        assert_eq!(wrap.target.index(), e.selected());
        assert_eq!(
            &e.wrapper().bytes()[wrap.opcode_offset..wrap.return_offset],
            &[0xe8, 0, 0, 0, 0]
        );
        assert_eq!(
            &e.wrapper().bytes()[wrap.return_offset..wrap.return_offset + 3],
            &[0x48, 0x89, 0xc2]
        );
        assert!(e.invalid_offset() > wrap.return_offset);
        let [call] = e.calls() else {
            panic!("original selected helper site absent");
        };
        assert_eq!((call.caller, call.callee), (1, 0));
        assert_eq!((call.source.caller, call.source.callee), (2, 0));
        assert!(graph.calls().contains(&call.source));
        assert_eq!(
            &e.functions()[0].bytes()[call.opcode_offset..call.return_offset],
            &[0xe8, 0, 0, 0, 0]
        );
        for (f, second) in e.functions().iter().zip(repeated.functions()) {
            assert_eq!(f.bytes(), second.bytes());
            assert_eq!(f.call_sites(), second.call_sites());
            let m = &e.metadata()[&f.identity().index()];
            assert_eq!(m.end, f.bytes().len());
            assert_eq!(m.frame_bytes, f.frame().frame_bytes());
        }
        let rate = &e.metadata()[&0];
        assert!(!rate.check_sites.is_empty());
        assert!(
            rate.check_sites
                .iter()
                .all(|c| verified.ordinary_proof().check_proved("rate", c.site.id))
        );
        // No fabricated source entry or wrapper ID in ordinary MIR.
        assert!(
            !verified
                .ordinary_proof()
                .program()
                .functions
                .iter()
                .any(|f| f.name == "main")
        );
        assert!(!e.metadata().contains_key(&SCALAR_WRAPPER_ID));
    }

    #[test]
    fn exact_checked_mixed_ingress_and_invalid_result_pair() {
        let formals = [
            Formal {
                position: 0,
                source_local: 2,
                kind: mixed_kind(&Ty::U8).unwrap(),
            },
            Formal {
                position: 1,
                source_local: 0,
                kind: WordKind::Bool,
            },
        ];
        let (w, guards, invalid) = wrapper(9, &formals).unwrap();
        assert_eq!(w.frame().frame_bytes(), 16);
        assert_eq!(guards.len(), 2);
        for guard in &guards {
            let at = guard.branch_offset;
            assert_eq!(&w.bytes()[at..at + 2], &[0x0f, 0x87]);
            let delta = i32::from_le_bytes(w.bytes()[at + 2..at + 6].try_into().unwrap());
            assert_eq!((at + 6).checked_add_signed(delta as isize), Some(invalid));
            assert!(guard.start < at);
        }
        let mut bad = vec![0x48, 0xb8];
        bad.extend(0u64.to_le_bytes());
        bad.extend([0x48, 0x89, 0xc2, 0x48, 0xb8]);
        bad.extend(1u64.to_le_bytes());
        bad.extend([0x48, 0x89, 0xec, 0x5d, 0xc3]);
        assert_eq!(&w.bytes()[invalid..], bad);
        assert!(wrapper(SCALAR_WRAPPER_ID, &formals).is_err());
        assert!(wrapper(9, &[formals[0], formals[0]]).is_err());
        assert!(
            wrapper(
                9,
                &[Formal {
                    position: 0,
                    source_local: 0,
                    kind: WordKind::from_ty(&Ty::I8).unwrap()
                }]
            )
            .is_err()
        );
    }

    #[test]
    fn forged_canonical_edge_and_unselected_pure_function_rejected() {
        let graph = lower_source(crate::canonical_mixed_native::MIXED_SOURCE).unwrap();
        let verified = verify_canonical_pure(&graph).unwrap();
        let site = *graph
            .calls()
            .iter()
            .find(|s| s.kind == CallKind::ResourceToPure)
            .unwrap();
        assert!(emit_selected_companion(&verified, CallSite { callee: 0, ..site }).is_err());
        assert!(
            emit_selected_companion(
                &verified,
                CallSite {
                    operation: site.operation + 1,
                    ..site
                }
            )
            .is_err()
        );
        let pure = *graph
            .calls()
            .iter()
            .find(|s| s.kind == CallKind::PureToPure)
            .unwrap();
        assert!(emit_selected_companion(&verified, pure).is_err());
    }

    #[test]
    fn selected_closure_never_reindexes_original_sparse_pure_ids() {
        let source = "#[verified] #[total] fn nested(x:u64)->u64 ensures{result==x}{return x;} #[verified] #[total] fn unrelated()->u64 ensures{result==7}{return 7;} #[verified] #[total] fn entry(x:u64)->u64 ensures{result==x}{return nested(x);}";
        let parsed = rable_syntax::parse(source).unwrap();
        let mir = rable_mir::lower(&parsed).unwrap();
        let proof = rable_logic::verify(&mir).verified.unwrap();
        let raw = emit_selected_wide(&proof, 2).unwrap();
        assert_eq!(raw.metadata.keys().copied().collect::<Vec<_>>(), [0, 2]);
        assert_eq!(
            raw.functions
                .iter()
                .map(|f| f.identity().index())
                .collect::<Vec<_>>(),
            [0, 2]
        );
        let call = raw.calls.values().next().unwrap();
        assert_eq!((call.caller, call.callee), (2, 0));
        assert!(super::super::wide_direct::emit_wide_direct(&proof).is_err());
    }
}
