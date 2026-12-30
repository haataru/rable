//! Private selected ordinary aggregate machine bodies. Complete source RHS
//! stages, exact flattened direct calls, and hidden-result capture precede
//! all publication. No external wrapper, public route, link or execution.
#[cfg(any(test, feature = "own-o0-experimental"))]
use super::asm::stack_copy::{OrdinaryStack32, StackIngressCapture, StackInstallCapture};
use super::{
    asm::{
        Assembler, Condition, FrameRegion, FunctionId, Register as G, RelocatableFunction,
        StackSlot,
        sret::{AddressCapture, StoreCapture},
    },
    copy_call_abi::{CallSite, CopyCallFrame, ReturnKind, SiteResult, WirePosition},
    copy_contract_evidence::ContractEmission,
    copy_emit::{RegionWitness, mark_lanes, scalar_guard},
    copy_lower::{
        Fill, Region,
        selected::{Body, Step, Tail, Value},
    },
    width_emit::{CheckSite, Emitter, GuardEmission},
    width_lower::GuardSite,
    word_width::{MathValue, Signedness, Width, WordKind},
};
#[cfg(any(test, feature = "own-o0-line-report-model"))]
use super::{
    copy_lower::selected::{self, SelectedBodyPlan},
    line_callback_plan as line,
    line_contract_emit::guard_selected_copy_entry,
};
use rable_logic::VerifiedProgram;
use rable_mir::{CheckKind, Ty};
type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("private selected Copy O0 body: {s}")
}
fn asm<T>(r: Result<T, super::asm::AsmError>) -> R<T> {
    r.map_err(|why| err(&why.to_string()))
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum StageSite {
    Assign { block: usize, statement: usize },
    Argument { ordinal: usize, argument: usize },
    Branch { block: usize },
    Return { block: usize },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum FillKind {
    Copy(RegionWitness),
    Immediate(WordKind, u64),
    Scalar(WordKind),
    ProjectedWiden {
        source: RegionWitness,
        from: WordKind,
        to: WordKind,
    },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct FillCapture {
    pub(super) to: usize,
    pub(super) words: usize,
    pub(super) start: usize,
    pub(super) end: usize,
    pub(super) kind: FillKind,
}
#[derive(Debug, Eq, PartialEq)]
pub(super) struct StageCapture {
    pub(super) site: StageSite,
    pub(super) ty: Ty,
    pub(super) first_word: usize,
    pub(super) words: usize,
    pub(super) start: usize,
    pub(super) end: usize,
    pub(super) fills: Vec<FillCapture>,
    pub(super) bounds: Vec<GuardSite>,
    pub(super) len_roots: Vec<usize>,
    pub(super) commit_start: usize,
    pub(super) commit_end: usize,
    pub(super) destination: Vec<StackSlot>,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct WireCapture {
    pub(super) ordinal: usize,
    pub(super) staged_in: StackSlot,
    pub(super) register: G,
    pub(super) start: usize,
    pub(super) end: usize,
}
#[derive(Debug, Eq, PartialEq)]
pub(super) struct CallCapture {
    pub(super) ordinal: usize,
    pub(super) callee: usize,
    pub(super) stage_complete: usize,
    pub(super) address: Option<AddressCapture>,
    pub(super) wires: Vec<WireCapture>,
    #[cfg(any(test, feature = "own-o0-experimental"))]
    pub(super) stack_install: Vec<StackInstallCapture>,
    pub(super) opcode: usize,
    pub(super) continuation: usize,
    pub(super) result_check_start: usize,
    pub(super) result_commit_start: usize,
    pub(super) result_commit_end: usize,
    pub(super) result_slots: Vec<StackSlot>,
}
#[derive(Debug, Eq, PartialEq)]
pub(super) struct ReturnCapture {
    pub(super) block: usize,
    pub(super) capture_start: usize,
    pub(super) capture_end: usize,
    pub(super) stores: Vec<StoreCapture>,
    pub(super) return_start: usize,
    pub(super) end: usize,
}
#[derive(Debug, Eq, PartialEq)]
pub(super) struct Ingress {
    pub(super) hidden: Option<usize>,
    pub(super) formal_stores: Vec<(usize, StackSlot, usize)>,
    #[cfg(any(test, feature = "own-o0-experimental"))]
    pub(super) stack_ingress: Vec<StackIngressCapture>,
    pub(super) end: usize,
}
#[derive(Debug)]
pub(super) struct BodyEmission {
    pub(super) id: usize,
    pub(super) function: RelocatableFunction,
    pub(super) result: Ty,
    pub(super) ingress: Ingress,
    pub(super) contracts: ContractEmission,
    pub(super) blocks: Vec<usize>,
    pub(super) checks: Vec<CheckSite>,
    pub(super) guards: Vec<GuardEmission>,
    pub(super) trap: Option<usize>,
    pub(super) stages: Vec<StageCapture>,
    pub(super) calls: Vec<CallCapture>,
    pub(super) returns: Vec<ReturnCapture>,
}
#[cfg(any(test, feature = "own-o0-line-report-model"))]
#[derive(Debug)]
pub(super) struct SelectedCopyEmission<'p> {
    pub(super) plan: SelectedBodyPlan<'p>,
    pub(super) frames: Vec<BodyEmission>,
}

pub(super) fn canonical_acc(e: &mut Emitter<'_, '_>, kind: WordKind) -> R<()> {
    if matches!(
        kind,
        WordKind::Integer {
            width: Width::W64,
            ..
        }
    ) {
        return Ok(());
    }
    let trap = e.guard_trap_label()?;
    if kind == WordKind::Bool {
        asm(e.a.mov_imm(G::Rcx, 1))?;
        asm(e.a.cmp(G::Rax, G::Rcx))?;
        return asm(e.a.jcc(Condition::Above, trap));
    }
    let (min, max) = kind
        .bounds()
        .map_err(|why| err(&format!("canonical bound: {why:?}")))?;
    let signed = matches!(
        kind,
        WordKind::Integer {
            sign: Signedness::Signed,
            ..
        }
    );
    if signed {
        let bits = kind
            .encode(MathValue::Integer(min))
            .map_err(|why| err(&format!("canonical min: {why:?}")))?;
        asm(e.a.mov_imm(G::Rcx, bits))?;
        asm(e.a.cmp(G::Rax, G::Rcx))?;
        asm(e.a.jcc(Condition::Less, trap))?;
    }
    let bits = kind
        .encode(MathValue::Integer(max))
        .map_err(|why| err(&format!("canonical max: {why:?}")))?;
    asm(e.a.mov_imm(G::Rcx, bits))?;
    asm(e.a.cmp(G::Rax, G::Rcx))?;
    asm(e.a.jcc(
        if signed {
            Condition::Greater
        } else {
            Condition::Above
        },
        trap,
    ))
}
pub(super) fn zero_sentinel(e: &mut Emitter<'_, '_>) -> R<()> {
    let trap = e.guard_trap_label()?;
    asm(e.a.test(G::Rax, G::Rax))?;
    asm(e.a.jcc(Condition::Ne, trap))
}
pub(super) fn source_region(
    frame: &CopyCallFrame<'_>,
    region: &Region<'_>,
) -> R<(FrameRegion, RegionWitness)> {
    let root = frame.local_shape(region.local)?;
    let bank = frame.local_bank(region.local)?;
    let mut shape = root.clone();
    let mut first = bank.first();
    for &step in &region.path {
        let p = match step {
            super::copy_lower::ProjectionStep::Field(i) => shape.field(i)?,
            super::copy_lower::ProjectionStep::Element(i) => shape.element(i)?,
        };
        first = first
            .checked_add(p.offset)
            .ok_or_else(|| err("selected nominal projection offset overflow"))?;
        shape = p.shape;
    }
    if first != region.first_word
        || shape.ty() != region.shape.ty()
        || shape.lanes() != region.shape.lanes()
        || region.whole != region.path.is_empty()
        || first
            .checked_add(shape.word_count())
            .is_none_or(|end| end > bank.first() + bank.count())
    {
        return Err(err(
            "selected physical region differs from exact nominal source",
        ));
    }
    Ok((
        asm(frame.layout().region(first, shape.word_count()))?,
        RegionWitness {
            local: region.local,
            first_word: first,
            word_count: shape.word_count(),
            ty: shape.ty().clone(),
            path: region.path.clone(),
            whole: region.whole,
        },
    ))
}
pub(super) fn lane_slots(region: FrameRegion) -> R<Vec<StackSlot>> {
    (0..region.word_count())
        .map(|i| asm(region.word(i)))
        .collect()
}
pub(super) fn copy_slots(a: &mut Assembler, from: &[StackSlot], to: &[StackSlot]) -> R<()> {
    if from.len() != to.len() || from.iter().any(|slot| to.contains(slot)) {
        return Err(err(
            "selected staged source/destination overlap or extent differs",
        ));
    }
    for (&src, &dst) in from.iter().zip(to) {
        asm(a.load(G::Rax, src))?;
        asm(a.store(dst, G::Rax))?;
    }
    Ok(())
}
struct Machine<'a, 'p> {
    scalar: Emitter<'a, 'p>,
    frame: &'a CopyCallFrame<'p>,
    body: &'a Body<'p>,
    #[cfg(any(test, feature = "own-o0-experimental"))]
    ordinary_stack: Option<&'a OrdinaryStack32<'a, 'p>>,
    stage: FrameRegion,
    stages: Vec<StageCapture>,
    calls: Vec<CallCapture>,
    returns: Vec<ReturnCapture>,
}
impl<'a, 'p> Machine<'a, 'p> {
    fn ingress(&mut self) -> R<Ingress> {
        asm(self.scalar.a.prologue(self.frame.layout()))?;
        let hidden = if matches!(self.frame.result_kind(), ReturnKind::Hidden(_)) {
            Some(self.scalar.a.spill_hidden_ingress(self.frame)?)
        } else {
            None
        };
        let mut formal_stores = Vec::new();
        #[cfg(any(test, feature = "own-o0-experimental"))]
        let mut stack_ingress = Vec::new();
        // First selected closure uses only register words. No stack ingress
        // guessed for unsupported future signatures.
        for param in self.frame.parameters() {
            for lane in &param.lanes {
                let WirePosition::Register(position) = lane.position else {
                    // Exact original layout enumerates all register ordinals
                    // before its ascending stack suffix. Only the sealed
                    // ordinary bounded proof route is allowed to transport that suffix.
                    #[cfg(any(test, feature = "own-o0-experimental"))]
                    if let Some(transport) = self.ordinary_stack {
                        let capture = transport.spill(
                            &mut self.scalar.a,
                            self.body.id,
                            self.frame,
                            lane.ordinal,
                        )?;
                        formal_stores.push((lane.ordinal, lane.received_in, capture.store));
                        stack_ingress.push(capture);
                        continue;
                    }
                    return Err(err("selected first body does not admit stack arguments"));
                };
                if position != lane.ordinal {
                    return Err(err("formal ordinal/register differs"));
                }
                let at = self.scalar.position();
                asm(self
                    .scalar
                    .a
                    .store(lane.received_in, asm(G::sysv_argument(position))?))?;
                formal_stores.push((lane.ordinal, lane.received_in, at));
            }
        }
        Ok(Ingress {
            hidden,
            formal_stores,
            #[cfg(any(test, feature = "own-o0-experimental"))]
            stack_ingress,
            end: self.scalar.position(),
        })
    }
    fn fill(
        &mut self,
        v: &Value<'_>,
        site: StageSite,
        adjacent: &mut Option<GuardSite>,
    ) -> R<(FrameRegion, StageCapture)> {
        let region = asm(self.stage.subregion(0, v.shape().word_count()))?;
        let start = self.scalar.position();
        let mut captures = vec![];
        let (bounds, len_roots) = match v {
            Value::Staged { stage, .. } => {
                let mut filled = vec![false; stage.shape.word_count()];
                for &bound in &stage.bounds {
                    self.scalar.guard(bound, CheckKind::Bounds, adjacent)?;
                }
                for fill in &stage.fills {
                    let at = self.scalar.position();
                    let (to, words, kind) = match fill {
                        Fill::Copy { to, from } => {
                            let (src, witness) = source_region(self.frame, from)?;
                            mark_lanes(stage, &mut filled, *to, from.shape.lanes())?;
                            let dst = asm(region.subregion(*to, witness.word_count))?;
                            asm(self.scalar.a.copy_words(dst, src))?;
                            (*to, witness.word_count, FillKind::Copy(witness))
                        }
                        Fill::Immediate { to, kind, bits } => {
                            if !kind.canonical(*bits) {
                                return Err(err("selected immediate not canonical"));
                            }
                            mark_lanes(stage, &mut filled, *to, &[*kind])?;
                            asm(self.scalar.a.mov_imm(G::Rax, *bits))?;
                            asm(self.scalar.a.store(asm(region.word(*to))?, G::Rax))?;
                            (*to, 1, FillKind::Immediate(*kind, *bits))
                        }
                        Fill::Scalar { to, kind, ops } => {
                            mark_lanes(stage, &mut filled, *to, &[*kind])?;
                            let guard = scalar_guard(ops)?;
                            let found = if guard.is_some() {
                                let found = adjacent.take();
                                if found != guard {
                                    return Err(err(
                                        "selected scalar fill lost original adjacent check",
                                    ));
                                }
                                found
                            } else {
                                None
                            };
                            self.scalar.actions(ops, found)?;
                            asm(self.scalar.a.store(asm(region.word(*to))?, G::Rax))?;
                            (*to, 1, FillKind::Scalar(*kind))
                        }
                    };
                    captures.push(FillCapture {
                        to,
                        words,
                        start: at,
                        end: self.scalar.position(),
                        kind,
                    });
                }
                if filled.iter().any(|b| !*b) {
                    return Err(err("selected complete RHS not initialized"));
                }
                for &bound in &stage.bounds {
                    self.scalar.record_guard(bound, start, false);
                }
                (stage.bounds.clone(), stage.len_roots.clone())
            }
            Value::WidenProjection {
                from,
                source_kind,
                target_kind,
                bounds,
                ..
            } => {
                for &bound in bounds {
                    self.scalar.guard(bound, CheckKind::Bounds, adjacent)?;
                }
                let (src, witness) = source_region(self.frame, from)?;
                if src.word_count() != 1 || region.word_count() != 1 {
                    return Err(err("selected projected widening not one lane"));
                }
                asm(self.scalar.a.load(G::Rax, asm(src.word(0))?))?;
                canonical_acc(&mut self.scalar, *source_kind)?;
                canonical_acc(&mut self.scalar, *target_kind)?;
                asm(self.scalar.a.store(asm(region.word(0))?, G::Rax))?;
                captures.push(FillCapture {
                    to: 0,
                    words: 1,
                    start,
                    end: self.scalar.position(),
                    kind: FillKind::ProjectedWiden {
                        source: witness,
                        from: *source_kind,
                        to: *target_kind,
                    },
                });
                for &bound in bounds {
                    self.scalar.record_guard(bound, start, false);
                }
                (bounds.clone(), vec![])
            }
        };
        let end = self.scalar.position();
        Ok((
            region,
            StageCapture {
                site,
                ty: v.shape().ty().clone(),
                first_word: region.first_word(),
                words: region.word_count(),
                start,
                end,
                fills: captures,
                bounds,
                len_roots,
                commit_start: end,
                commit_end: end,
                destination: vec![],
            },
        ))
    }
    fn commit(
        &mut self,
        src: FrameRegion,
        targets: Vec<StackSlot>,
        mut capture: StageCapture,
    ) -> R<()> {
        capture.commit_start = self.scalar.position();
        copy_slots(&mut self.scalar.a, &lane_slots(src)?, &targets)?;
        capture.commit_end = self.scalar.position();
        capture.destination = targets;
        self.stages.push(capture);
        Ok(())
    }
    fn assign(
        &mut self,
        block: usize,
        statement: usize,
        destination: &Region<'p>,
        value: &Value<'p>,
        bound: Option<GuardSite>,
        mut adjacent: Option<GuardSite>,
    ) -> R<()> {
        if let Some(b) = bound {
            let start = self.scalar.guard(b, CheckKind::Bounds, &mut adjacent)?;
            self.scalar.record_guard(b, start, false);
        }
        let (dst, _) = source_region(self.frame, destination)?;
        let (src, capture) =
            self.fill(value, StageSite::Assign { block, statement }, &mut adjacent)?;
        if destination.shape.ty() != value.shape().ty() {
            return Err(err("selected nominal assignment differs"));
        }
        self.commit(src, lane_slots(dst)?, capture)
    }
    fn call(
        &mut self,
        site: &CallSite<'p>,
        live: bool,
        ordinal: usize,
        callee: usize,
        destination: &Region<'p>,
        actuals: &[Value<'p>],
    ) -> R<()> {
        #[cfg(any(test, feature = "own-o0-experimental"))]
        let limit = if self.ordinary_stack.is_some() { 32 } else { 6 };
        #[cfg(not(any(test, feature = "own-o0-experimental")))]
        let limit = 6;
        if !live
            || site.caller != self.body.id
            || site.callee != callee
            || site.destination != destination.local
            || site.arguments.len() != actuals.len()
            || site.wire_words > limit
        {
            return Err(err(
                "selected actual call identity/first register envelope differs",
            ));
        }
        for (i, (v, arg)) in actuals.iter().zip(&site.arguments).enumerate() {
            if !std::ptr::eq(v.original(), arg.actual)
                || v.shape().ty() != arg.shape.ty()
                || v.shape().lanes() != arg.shape.lanes()
            {
                return Err(err("selected argument exact nominal source differs"));
            }
            let (src, capture) = self.fill(
                v,
                StageSite::Argument {
                    ordinal,
                    argument: i,
                },
                &mut None,
            )?;
            self.commit(
                src,
                arg.lanes.iter().map(|lane| lane.staged_in).collect(),
                capture,
            )?;
        }
        let address = if let SiteResult::Hidden(h) = &site.result {
            Some(self.scalar.a.stage_hidden_address(self.frame, h)?)
        } else {
            None
        };
        let stage_complete = self.scalar.position();
        let mut wire_slots = Vec::new();
        if let SiteResult::Hidden(h) = &site.result {
            wire_slots.push((0, h.pointer_stage));
        }
        for arg in &site.arguments {
            for lane in &arg.lanes {
                wire_slots.push((lane.ordinal, lane.staged_in));
            }
        }
        if !wire_slots.iter().map(|(i, _)| *i).eq(0..site.wire_words) {
            return Err(err(
                "selected exact contiguous wire ordinal inventory differs",
            ));
        }
        // Stage every source lane first, then install the ascending outgoing
        // stack suffix using RAX scratch, and only then load ABI registers.
        #[cfg(any(test, feature = "own-o0-experimental"))]
        let mut stack_install = Vec::new();
        #[cfg(any(test, feature = "own-o0-experimental"))]
        if let Some(transport) = self.ordinary_stack {
            let packet = transport.packet(ordinal)?;
            for i in packet.stack_install {
                stack_install.push(transport.install(
                    &mut self.scalar.a,
                    self.frame,
                    site,
                    ordinal,
                    i,
                )?);
            }
        }
        let mut wires = Vec::new();
        for (i, slot) in wire_slots.into_iter().take(6) {
            let reg = asm(G::sysv_argument(i))?;
            let start = self.scalar.position();
            asm(self.scalar.a.load(reg, slot))?;
            wires.push(WireCapture {
                ordinal: i,
                staged_in: slot,
                register: reg,
                start,
                end: self.scalar.position(),
            });
        }
        let c = asm(self.scalar.a.call_local(FunctionId::new(callee)))?;
        let result_check_start = self.scalar.position();
        let result_commit_start;
        let mut result_slots = vec![];
        match &site.result {
            SiteResult::Scalar {
                kind,
                destination: slot,
            } => {
                canonical_acc(&mut self.scalar, *kind)?;
                result_commit_start = self.scalar.position();
                asm(self.scalar.a.store(*slot, G::Rax))?;
                result_slots.push(*slot);
            }
            SiteResult::Hidden(h) => {
                zero_sentinel(&mut self.scalar)?;
                // No caller destination mutation until ALL original lanes
                // and the zero return sentinel have been checked.
                for (&slot, &kind) in h.buffer.iter().zip(h.shape.lanes()) {
                    asm(self.scalar.a.load(G::Rax, slot))?;
                    canonical_acc(&mut self.scalar, kind)?;
                }
                result_commit_start = self.scalar.position();
                copy_slots(&mut self.scalar.a, &h.buffer, &h.destination)?;
                result_slots.extend(&h.destination);
            }
        }
        let (dst, _) = source_region(self.frame, destination)?;
        if result_slots != lane_slots(dst)? {
            return Err(err(
                "selected actual call result publication differs from source destination",
            ));
        }
        self.calls.push(CallCapture {
            ordinal,
            callee,
            stage_complete,
            address,
            wires,
            #[cfg(any(test, feature = "own-o0-experimental"))]
            stack_install,
            opcode: c.opcode_offset,
            continuation: c.return_offset,
            result_check_start,
            result_commit_start,
            result_commit_end: self.scalar.position(),
            result_slots,
        });
        Ok(())
    }
    fn ret(&mut self, block: usize, v: &Value<'p>, mut adjacent: Option<GuardSite>) -> R<()> {
        let (src, mut capture) = self.fill(v, StageSite::Return { block }, &mut adjacent)?;
        let capture_start = self.scalar.position();
        let capture_end;
        let mut stores = vec![];
        match self.frame.result_kind() {
            ReturnKind::Scalar(kind) => {
                if v.shape().lanes() != [*kind] {
                    return Err(err("selected scalar return kind differs"));
                }
                asm(self.scalar.a.load(G::Rax, asm(src.word(0))?))?;
                canonical_acc(&mut self.scalar, *kind)?;
                capture_end = self.scalar.position();
            }
            ReturnKind::Hidden(shape) => {
                if shape.ty() != v.shape().ty() || shape.lanes() != v.shape().lanes() {
                    return Err(err("selected aggregate return exact nominal shape differs"));
                }
                let slots = (0..shape.word_count())
                    .map(|i| self.frame.result_capture(i))
                    .collect::<R<Vec<_>>>()?;
                copy_slots(&mut self.scalar.a, &lane_slots(src)?, &slots)?;
                capture_end = self.scalar.position();
                capture.destination = slots;
                for i in 0..shape.word_count() {
                    stores.push(self.scalar.a.write_hidden_result_lane(self.frame, i)?);
                }
                asm(self.scalar.a.mov_imm(G::Rax, 0))?;
            }
        }
        capture.commit_start = capture_start;
        capture.commit_end = capture_end;
        self.stages.push(capture);
        let return_start = self.scalar.position();
        asm(self.scalar.a.epilogue())?;
        self.returns.push(ReturnCapture {
            block,
            capture_start,
            capture_end,
            stores,
            return_start,
            end: self.scalar.position(),
        });
        Ok(())
    }
}
#[cfg(any(test, feature = "own-o0-line-report-model"))]
fn emit_body<'p>(plan: &SelectedBodyPlan<'p>, id: usize) -> R<BodyEmission> {
    let body = plan
        .bodies
        .get(&id)
        .ok_or_else(|| err("selected source body absent"))?;
    let frame = plan
        .abi
        .frame(id)
        .ok_or_else(|| err("selected original ABI frame absent"))?;
    emit_body_core(
        plan.abi.proof(),
        body,
        frame,
        plan.abi.sites(),
        #[cfg(any(test, feature = "own-o0-experimental"))]
        None,
        |site| plan.abi.live(site),
        |scalar| guard_selected_copy_entry(scalar, plan, id),
    )
}

// Neutral bounded machine body primitives. Source-owned callers separately
// supply the exact original ABI/site inventory and their own entry proof
// restrictions. Never fabricate a callback to use this emitter.
fn emit_body_core<'a, 'p>(
    proof: &'p VerifiedProgram,
    body: &'a Body<'p>,
    frame: &'a CopyCallFrame<'p>,
    sites: &[CallSite<'p>],
    #[cfg(any(test, feature = "own-o0-experimental"))] ordinary_stack: Option<
        &'a OrdinaryStack32<'a, 'p>,
    >,
    live: impl Fn(&CallSite<'p>) -> bool,
    entry_contracts: impl FnOnce(&mut Emitter<'a, 'p>) -> R<ContractEmission>,
) -> R<BodyEmission> {
    let id = body.id;
    let stage = asm(frame.layout().region(body.locals.words(), body.stage_words))?;
    let scalar = Emitter::for_selected_copy(proof, frame, body.stage_words, body.scalar_words)?;
    let mut m = Machine {
        scalar,
        frame,
        body,
        #[cfg(any(test, feature = "own-o0-experimental"))]
        ordinary_stack,
        stage,
        stages: vec![],
        calls: vec![],
        returns: vec![],
    };
    let ingress = m.ingress()?;
    let contracts = entry_contracts(&mut m.scalar)?;
    let labels = (0..body.blocks.len())
        .map(|_| asm(m.scalar.a.new_label()))
        .collect::<R<Vec<_>>>()?;
    asm(m.scalar.a.jmp(labels[body.source.entry]))?;
    let mut blocks = Vec::new();
    for (bid, b) in body.blocks.iter().enumerate() {
        asm(m.scalar.a.bind(labels[bid]))?;
        blocks.push(m.scalar.position());
        let mut adjacent = None;
        for (index, step) in b.steps.iter().enumerate() {
            match step {
                Step::Check { site, .. } => {
                    m.scalar.check_site(*site)?;
                    adjacent = Some(*site);
                }
                Step::Assign {
                    destination,
                    value,
                    destination_bound,
                } => m.assign(
                    bid,
                    index,
                    destination,
                    value,
                    *destination_bound,
                    adjacent.take(),
                )?,
                Step::Call {
                    ordinal,
                    callee,
                    destination,
                    actuals,
                } => {
                    adjacent.take();
                    let site = sites
                        .get(*ordinal)
                        .ok_or_else(|| err("selected original call site absent"))?;
                    m.call(site, live(site), *ordinal, *callee, destination, actuals)?;
                }
            }
        }
        match &b.tail {
            Tail::Jump(to) => asm(m.scalar.a.jmp(labels[*to]))?,
            Tail::Branch { condition, yes, no } => {
                let (src, mut capture) =
                    m.fill(condition, StageSite::Branch { block: bid }, &mut adjacent)?;
                capture.commit_start = m.scalar.position();
                asm(m.scalar.a.load(G::Rax, asm(src.word(0))?))?;
                capture.commit_end = m.scalar.position();
                m.stages.push(capture);
                asm(m.scalar.a.test(G::Rax, G::Rax))?;
                asm(m.scalar.a.jcc(Condition::Ne, labels[*yes]))?;
                asm(m.scalar.a.jmp(labels[*no]))?;
            }
            Tail::Return(v) => m.ret(bid, v, adjacent.take())?,
            Tail::Trap => asm(m.scalar.a.trap())?,
        }
    }
    let trap = if let Some(label) = m.scalar.trap {
        let at = m.scalar.position();
        asm(m.scalar.a.bind(label))?;
        asm(m.scalar.a.trap())?;
        Some(at)
    } else {
        None
    };
    let function = asm(m.scalar.a.finish_relocatable(FunctionId::new(id)))?;
    if function.call_sites().len() != m.calls.len()
        || function.call_sites().iter().zip(&m.calls).any(|(a, b)| {
            a.target.index() != b.callee
                || a.opcode_offset != b.opcode
                || a.return_offset != b.continuation
        })
    {
        return Err(err(
            "selected source call capture differs from actual E8 relocation",
        ));
    }
    Ok(BodyEmission {
        id,
        function,
        result: body.source.ret.clone(),
        ingress,
        contracts,
        blocks,
        checks: m.scalar.check_sites,
        guards: m.scalar.guards,
        trap,
        stages: m.stages,
        calls: m.calls,
        returns: m.returns,
    })
}
#[cfg(any(test, feature = "own-o0-line-report-model"))]
pub(super) fn emit_selected_copy(source: line::Source<'_>) -> R<SelectedCopyEmission<'_>> {
    let plan = selected::plan_selected(source)?;
    let entry = plan.selected.selected;
    let frames = std::iter::once(entry)
        .chain(plan.bodies.keys().copied().filter(|id| *id != entry))
        .map(|id| emit_body(&plan, id))
        .collect::<R<Vec<_>>>()?;
    Ok(SelectedCopyEmission { plan, frames })
}

#[cfg(any(test, feature = "own-o0-experimental"))]
pub(super) mod ordinary;

#[cfg(test)]
mod tests {
    use super::*;
    use rable_mir::RawModuleUnit;
    fn original() -> rable_logic::LineReportStatusProof {
        let source = include_str!("../../../../examples/line-report/raw_echo.rb");
        let units = vec![RawModuleUnit {
            path: vec![],
            offset: 0,
            file: rable_syntax::parse_project_module(source).unwrap(),
        }];
        rable_logic::prove_line_report_status(
            rable_logic::verify_pure_line_output(
                &rable_mir::pure_line_output::lower_project(units).unwrap(),
            )
            .unwrap(),
        )
        .unwrap()
    }
    fn memory_word(prefix: [u8; 3], disp: i32) -> Vec<u8> {
        let mut a = prefix.to_vec();
        a.extend(disp.to_le_bytes());
        a
    }
    #[test]
    fn original_report_sret_exact_actual_byte_stages_and_return_slots() {
        let proof = original();
        let emission = emit_selected_copy(line::Source::Report(&proof)).unwrap();
        assert!(std::ptr::eq(
            emission.plan.abi.proof(),
            proof.checked_ordinary().unwrap()
        ));
        assert_eq!(emission.frames[0].id, emission.plan.abi.entry());
        let (ordinal, site) = emission
            .plan
            .abi
            .sites()
            .iter()
            .enumerate()
            .find(|(_, s)| matches!(s.result, SiteResult::Hidden(_)))
            .unwrap();
        let SiteResult::Hidden(hidden) = &site.result else {
            panic!("actual hidden result")
        };
        let caller = emission
            .frames
            .iter()
            .find(|f| f.id == site.caller)
            .unwrap();
        let callee = emission
            .frames
            .iter()
            .find(|f| f.id == site.callee)
            .unwrap();
        let call = caller.calls.iter().find(|c| c.ordinal == ordinal).unwrap();
        let address = call.address.unwrap();
        let bytes = caller.function.bytes();
        assert_eq!(
            &bytes[address.lea..address.store],
            memory_word([0x48, 0x8d, 0x85], hidden.base.displacement())
        );
        assert_eq!(
            &bytes[address.store..address.end],
            memory_word([0x48, 0x89, 0x85], hidden.pointer_stage.displacement())
        );
        assert!(
            caller
                .stages
                .iter()
                .filter(|s| matches!(s.site,StageSite::Argument{ordinal:o,..} if o==ordinal))
                .all(|s| s.commit_end <= address.lea)
        );
        assert_eq!(address.end, call.stage_complete);
        assert_eq!(&bytes[call.opcode..call.continuation], &[0xe8, 0, 0, 0, 0]);
        assert_eq!(call.wires.len(), site.wire_words);
        assert!(
            call.wires
                .iter()
                .all(|w| w.start >= call.stage_complete && w.end <= call.opcode)
        );
        assert_eq!(call.wires[0].register, G::Rdi);
        assert_eq!(
            &bytes[call.wires[0].start..call.wires[0].end],
            memory_word([0x48, 0x8b, 0xbd], hidden.pointer_stage.displacement())
        );
        assert_eq!(call.result_check_start, call.continuation);
        assert!(call.result_commit_start > call.result_check_start);
        assert_eq!(call.result_slots, hidden.destination);
        for (i, (&buffer, &dest)) in hidden.buffer.iter().zip(&hidden.destination).enumerate() {
            let at = call.result_commit_start + 14 * i;
            assert_eq!(
                &bytes[at..at + 7],
                memory_word([0x48, 0x8b, 0x85], buffer.displacement())
            );
            assert_eq!(
                &bytes[at + 7..at + 14],
                memory_word([0x48, 0x89, 0x85], dest.displacement())
            );
        }
        assert_eq!(
            call.result_commit_end - call.result_commit_start,
            14 * hidden.shape.word_count()
        );
        let bytes = callee.function.bytes();
        let ingress = callee.ingress.hidden.unwrap();
        assert_eq!(
            &bytes[ingress..ingress + 7],
            memory_word([0x48, 0x89, 0xbd], hidden.pointer_spill.displacement())
        );
        assert!(
            callee
                .ingress
                .formal_stores
                .iter()
                .all(|(_, _, at)| *at >= ingress + 7)
        );
        assert!(callee.ingress.end <= callee.contracts.start);
        for ret in &callee.returns {
            assert_eq!(ret.stores.len(), 4);
            assert!(ret.capture_start < ret.capture_end);
            for (i, store) in ret.stores.iter().enumerate() {
                assert_eq!(store.lane, i);
                assert!(store.start >= ret.capture_end);
                assert_eq!(
                    &bytes[store.start..store.start + 7],
                    memory_word([0x48, 0x8b, 0x95], hidden.pointer_spill.displacement())
                );
                assert_eq!(
                    &bytes[store.start + 7..store.store],
                    memory_word([0x48, 0x8b, 0x85], hidden.capture[i].displacement())
                );
                assert_eq!(
                    &bytes[store.store..store.end],
                    memory_word([0x48, 0x89, 0x82], 8 * i as i32)
                );
            }
            assert_eq!(
                &bytes[ret.return_start - 10..ret.return_start],
                &[0x48, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0]
            );
        }
        assert!(caller.stages.iter().any(|s| {
            s.fills
                .iter()
                .any(|f| matches!(f.kind, FillKind::ProjectedWiden { .. }))
        }));
        for frame in &emission.frames {
            let source = emission.plan.bodies[&frame.id].source;
            assert_eq!(frame.result, source.ret);
            assert_eq!(frame.blocks.len(), source.blocks.len());
            assert!(frame.contracts.end <= frame.blocks.iter().copied().min().unwrap());
            for check in &frame.checks {
                assert!(
                    emission
                        .plan
                        .abi
                        .proof()
                        .check_proved(&source.name, check.site.id)
                );
                assert!(check.offset < frame.function.bytes().len());
            }
            for guard in &frame.guards {
                assert!(
                    emission
                        .plan
                        .abi
                        .proof()
                        .check_proved(&source.name, guard.site.id)
                );
                assert!(guard.start <= guard.end && guard.end <= frame.function.bytes().len());
            }
            if let Some(at) = frame.trap {
                assert_eq!(&frame.function.bytes()[at..at + 2], &[0x0f, 0x0b]);
            }
            for capture in &frame.stages {
                assert!(
                    capture.start <= capture.end
                        && capture.end <= capture.commit_start
                        && capture.commit_start <= capture.commit_end
                );
                assert_eq!(
                    capture.first_word,
                    emission.plan.bodies[&frame.id].locals.words()
                );
                assert_eq!(
                    capture.words,
                    super::super::copy_abi::CopyShape::new(&capture.ty)
                        .unwrap()
                        .word_count()
                );
                for g in &capture.bounds {
                    assert!(emission.plan.abi.proof().check_proved(&source.name, g.id));
                }
                for &root in &capture.len_roots {
                    assert!(root < source.locals.len());
                }
                for f in &capture.fills {
                    assert!(
                        f.to + f.words <= capture.words && f.start <= f.end && f.end <= capture.end
                    );
                    match &f.kind {
                        FillKind::Copy(region) => assert_eq!(f.words, region.word_count),
                        FillKind::Immediate(k, b) => assert!(k.canonical(*b)),
                        FillKind::Scalar(_) => assert_eq!(f.words, 1),
                        FillKind::ProjectedWiden { source, .. } => assert_eq!(source.word_count, 1),
                    }
                }
            }
        }
    }
    #[test]
    fn hidden_address_overlap_and_outside_lane_refused_before_machine_write() {
        let proof = original();
        let plan = selected::plan_selected(line::Source::Report(&proof)).unwrap();
        let site = plan
            .abi
            .sites()
            .iter()
            .find(|s| matches!(s.result, SiteResult::Hidden(_)))
            .unwrap();
        let SiteResult::Hidden(hidden) = &site.result else {
            panic!("actual hidden result")
        };
        let frame = plan.abi.frame(site.caller).unwrap();
        let mut a = Assembler::new();
        asm(a.prologue(frame.layout())).unwrap();
        let before = a.position();
        let mut bad = hidden.clone();
        bad.base = hidden.destination[0];
        assert!(a.stage_hidden_address(frame, &bad).is_err());
        assert_eq!(a.position(), before);
        let frame = plan.abi.frame(site.callee).unwrap();
        let mut a = Assembler::new();
        asm(a.prologue(frame.layout())).unwrap();
        let before = a.position();
        assert!(a.write_hidden_result_lane(frame, 4).is_err());
        assert_eq!(a.position(), before);
    }
}
