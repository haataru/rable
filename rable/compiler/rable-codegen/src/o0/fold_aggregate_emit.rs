//! Own O0 conditional FileFold body emitter, separate from ordinary proof
//! authority. Emits original named fold and formatter bodies only; caller,
//! object linkage, independent model and native execution are separate gates.
#[cfg(test)]
use super::file_fold_contract_emit::GuardKind as ContractKind;
use super::{
    asm::{
        Condition, FrameRegion, FunctionId, Register as G, RelocatableFunction, StackSlot,
        stack_copy::{StackIngressCapture, StackInstallCapture},
    },
    copy_call_abi::{
        CallSite, CopyCallFrame, ReturnKind, SiteResult, WirePosition,
        stack_packet::{Ingress as PacketIngress, Packet},
    },
    copy_emit::{mark_lanes, scalar_guard},
    copy_lower::{
        Fill, Region,
        selected::{
            Value,
            fold::{FoldBody, FoldStep, FoldTail, FoldValue, Rank, Scalar, ScalarNode},
            stream,
        },
    },
    file_fold_contract_emit::{FoldContractEmission, guard_stream_entry},
    selected_copy_emit::{
        CallCapture, FillCapture, FillKind, Ingress, ReturnCapture, StageCapture, StageSite,
        WireCapture, canonical_acc, copy_slots, lane_slots, source_region, zero_sentinel,
    },
    stream_callback_plan as sc,
    width_emit::{CheckSite, Emitter, GuardEmission, LoopEdge, LoopEdgeKind},
    width_lower::{Action, GuardSite},
};
#[cfg(any(test, feature = "own-o0-file-fold-model"))]
use super::{
    copy_lower::selected::fold::{self, Plan},
    file_fold_callback_plan as fc,
    file_fold_contract_emit::guard_fold_entry,
};
use rable_mir::{BinOp, CheckKind, Ty, UnOp};
type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("private conditional FileFold O0 emission: {s}")
}
fn asm<T>(r: Result<T, super::asm::AsmError>) -> R<T> {
    r.map_err(|why| err(&why.to_string()))
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Mode {
    #[cfg(any(test, feature = "own-o0-file-fold-model"))]
    Registers,
    #[cfg(test)]
    Stack12,
    Stream13,
}
impl Mode {
    fn wire_limit(self) -> usize {
        match self {
            #[cfg(any(test, feature = "own-o0-file-fold-model"))]
            Self::Registers => 6,
            #[cfg(test)]
            Self::Stack12 => 12,
            Self::Stream13 => 13,
        }
    }
    fn stacked(self) -> bool {
        match self {
            #[cfg(any(test, feature = "own-o0-file-fold-model"))]
            Self::Registers => false,
            #[cfg(test)]
            Self::Stack12 => true,
            Self::Stream13 => true,
        }
    }
}
#[derive(Debug, Eq, PartialEq)]
pub(super) struct StackCallCapture {
    pub(super) ordinal: usize,
    pub(super) stack_start: usize,
    pub(super) registers_start: usize,
    pub(super) installs: Vec<StackInstallCapture>,
}
#[derive(Debug)]
pub(super) struct FrameEmission<I> {
    pub(super) identity: I,
    pub(super) function: RelocatableFunction,
    pub(super) result: Ty,
    pub(super) ingress: Ingress,
    pub(super) contracts: FoldContractEmission<I>,
    pub(super) blocks: Vec<usize>,
    pub(super) checks: Vec<CheckSite>,
    pub(super) guards: Vec<GuardEmission>,
    pub(super) trap: Option<usize>,
    pub(super) stages: Vec<StageCapture>,
    pub(super) calls: Vec<CallCapture>,
    pub(super) returns: Vec<ReturnCapture>,
    pub(super) edges: Vec<LoopEdge>,
    pub(super) stack_ingress: Vec<StackIngressCapture>,
    pub(super) stack_calls: Vec<StackCallCapture>,
}
#[derive(Debug)]
#[cfg(any(test, feature = "own-o0-file-fold-model"))]
pub(super) struct FoldEmission<'p> {
    pub(super) plan: Plan<'p>,
    pub(super) fold: Vec<FrameEmission<fc::Identity>>,
    pub(super) formatter: Vec<FrameEmission<fc::Identity>>,
}
fn projected(
    e: &mut Emitter<'_, '_>,
    frame: &CopyCallFrame<'_>,
    s: &Scalar<'_>,
    scratch: usize,
    adjacent: Option<GuardSite>,
) -> R<()> {
    let act = match &s.node {
        ScalarNode::Projection(r) => {
            let (src, _) = source_region(frame, r)?;
            if src.word_count() != 1 || r.shape.lanes() != [s.kind] || s.guard.is_some() {
                return Err(err("scoped exact projected scalar lane differs"));
            }
            return asm(e.a.load(G::Rax, asm(src.word(0))?));
        }
        ScalarNode::Constant(bits) => Action::Immediate {
            kind: s.kind,
            bits: *bits,
        },
        ScalarNode::Unary { op, operand } => {
            projected(e, frame, operand, scratch, None)?;
            match op {
                UnOp::Not => Action::BoolNot,
                UnOp::BitNot => Action::FiniteNot { kind: s.kind },
                UnOp::Neg => Action::CheckedNeg {
                    kind: s.kind,
                    guard: s.guard.ok_or_else(|| err("scoped projected neg guard"))?,
                },
            }
        }
        ScalarNode::Cast(a) => {
            projected(e, frame, a, scratch, None)?;
            Action::CheckedCast {
                from: a.kind,
                to: s.kind,
                guard: s.guard.ok_or_else(|| err("scoped projected cast guard"))?,
            }
        }
        ScalarNode::Binary { op, left, right } => {
            projected(e, frame, left, scratch, None)?;
            e.actions(
                &[Action::Spill {
                    scratch,
                    kind: left.kind,
                }],
                None,
            )?;
            projected(e, frame, right, scratch + 1, None)?;
            match op {
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
                    Action::Arithmetic {
                        op: *op,
                        kind: s.kind,
                        lhs: scratch,
                        guard: s
                            .guard
                            .ok_or_else(|| err("scoped projected arithmetic exact guard"))?,
                    }
                }
                BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => Action::Finite {
                    op: *op,
                    kind: s.kind,
                    lhs: scratch,
                    shift_guard: None,
                },
                BinOp::Shl | BinOp::Shr => Action::Finite {
                    op: *op,
                    kind: s.kind,
                    lhs: scratch,
                    shift_guard: Some(s.guard.ok_or_else(|| err("scoped projected shift guard"))?),
                },
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                    Action::Compare {
                        op: *op,
                        kind: left.kind,
                        lhs: scratch,
                    }
                }
                _ => return Err(err("scoped projected scalar opcode unsupported")),
            }
        }
    };
    e.actions(&[act], adjacent)
}
struct Machine<'a, 'p, I> {
    scalar: Emitter<'a, 'p>,
    frame: &'a CopyCallFrame<'p>,
    body: &'a FoldBody<'p, I>,
    source_id: usize,
    stage: FrameRegion,
    mode: Mode,
    stack_ingress: Vec<StackIngressCapture>,
    stack_calls: Vec<StackCallCapture>,
    stages: Vec<StageCapture>,
    calls: Vec<CallCapture>,
    returns: Vec<ReturnCapture>,
}
impl<'a, 'p, I> Machine<'a, 'p, I> {
    fn ingress(&mut self) -> R<Ingress> {
        asm(self.scalar.a.prologue(self.frame.layout()))?;
        let hidden = if matches!(self.frame.result_kind(), ReturnKind::Hidden(_)) {
            Some(self.scalar.a.spill_hidden_ingress(self.frame)?)
        } else {
            None
        };
        let mut formal_stores = Vec::new();
        // Preserve actual incoming register packet first, including the
        // separately spilled hidden result pointer, before using scratch.
        let packet = PacketIngress::from_frame(self.frame)?;
        if !self.mode.stacked() && !packet.stack_ordinals.is_empty() {
            return Err(err("stack formal outside register-only fold emitter"));
        }
        for p in self.frame.parameters() {
            for lane in &p.lanes {
                if let WirePosition::Register(position) = lane.position {
                    if position != lane.ordinal {
                        return Err(err("formal register ordinal differs"));
                    }
                    let at = self.scalar.position();
                    asm(self
                        .scalar
                        .a
                        .store(lane.received_in, asm(G::sysv_argument(position))?))?;
                    formal_stores.push((lane.ordinal, lane.received_in, at));
                }
            }
        }
        if self.mode.stacked() {
            for &ordinal in &packet.stack_ordinals {
                let lane = packet.lane(ordinal)?;
                let cap = self.scalar.a.spill_stack_formal(
                    self.frame,
                    lane.formal,
                    lane.projection,
                    ordinal,
                )?;
                formal_stores.push((ordinal, lane.home, cap.store));
                self.stack_ingress.push(cap);
            }
        }
        Ok(Ingress {
            hidden,
            formal_stores,
            // Legacy Fold/Stream retains its separate cap13 stack catalogue.
            #[cfg(any(test, feature = "own-o0-experimental"))]
            stack_ingress: vec![],
            end: self.scalar.position(),
        })
    }
    fn fill(
        &mut self,
        v: &FoldValue<'_>,
        site: StageSite,
        adjacent: &mut Option<GuardSite>,
    ) -> R<(FrameRegion, StageCapture)> {
        let region = asm(self.stage.subregion(0, v.shape().word_count()))?;
        self.fill_at(v, site, adjacent, region)
    }
    fn fill_at(
        &mut self,
        v: &FoldValue<'_>,
        site: StageSite,
        adjacent: &mut Option<GuardSite>,
        region: FrameRegion,
    ) -> R<(FrameRegion, StageCapture)> {
        if region.word_count() != v.shape().word_count() {
            return Err(err("scoped exact aggregate stage region differs"));
        }

        let start = self.scalar.position();
        let mut captures = vec![];
        let (bounds, len_roots) = match v {
            FoldValue::Ordinary(Value::Staged { stage, .. }) => {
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
            FoldValue::Ordinary(Value::WidenProjection {
                from,
                source_kind,
                target_kind,
                bounds,
                ..
            }) => {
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
            FoldValue::Construct { shape, parts, .. } => {
                let mut cursor = 0;
                let mut all_bounds = vec![];
                let mut all_len = vec![];
                for (offset, part) in parts {
                    if *offset != cursor {
                        return Err(err("scoped constructor stage field order"));
                    }
                    let dst = asm(region.subregion(*offset, part.shape().word_count()))?;
                    let (_, sub) = self.fill_at(part, site, &mut None, dst)?;
                    if sub.words != part.shape().word_count()
                        || sub.first_word != dst.first_word()
                        || !sub.destination.is_empty()
                    {
                        return Err(err("scoped constructor stage subregion differs"));
                    }
                    for mut f in sub.fills {
                        f.to += *offset;
                        captures.push(f);
                    }
                    all_bounds.extend(sub.bounds);
                    all_len.extend(sub.len_roots);
                    cursor += part.shape().word_count();
                }
                if cursor != shape.word_count() {
                    return Err(err("scoped constructor full value not staged"));
                }
                (all_bounds, all_len)
            }
            FoldValue::Projected { scalar, shape } => {
                if shape.word_count() != 1 || shape.lanes() != [scalar.kind] {
                    return Err(err("scoped projected stage result kind"));
                }
                let at = self.scalar.position();
                let guard = if scalar.guard.is_some() {
                    let found = adjacent.take();
                    if found != scalar.guard {
                        return Err(err("scoped projection scalar detached guard"));
                    }
                    found
                } else {
                    None
                };
                projected(&mut self.scalar, self.frame, scalar, 0, guard)?;
                asm(self.scalar.a.store(asm(region.word(0))?, G::Rax))?;
                captures.push(FillCapture {
                    to: 0,
                    words: 1,
                    start: at,
                    end: self.scalar.position(),
                    kind: FillKind::Scalar(scalar.kind),
                });
                (vec![], vec![])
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
        value: &FoldValue<'p>,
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
        callee_frame: &CopyCallFrame<'p>,
        ordinal: usize,
        destination: &Region<'p>,
        actuals: &[FoldValue<'p>],
    ) -> R<()> {
        if site.caller != self.source_id
            || site.destination != destination.local
            || site.arguments.len() != actuals.len()
            || site.wire_words > self.mode.wire_limit()
            || !matches!(self.body.source.blocks.get(site.block).and_then(|b|b.statements.get(site.statement)),Some(rable_mir::Statement::Call{function,dest,..}) if *function==callee_frame.source().name&&*dest==site.destination)
        {
            return Err(err("scoped exact original call/frame envelope differs"));
        }
        let callee = site.callee;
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
        let stack_start = self.scalar.position();
        let mut installs = vec![];
        if self.mode.stacked() {
            let packet = Packet::from_site(self.frame, callee_frame, site)?;
            if packet.wire_words != site.wire_words
                || !std::ptr::eq(
                    packet.source,
                    &self.body.source.blocks[site.block].statements[site.statement],
                )
                || packet
                    .register_install
                    .iter()
                    .copied()
                    .ne(0..site.wire_words.min(6))
                || packet.transfers.iter().any(|t| {
                    wire_slots
                        .get(t.incoming.ordinal)
                        .is_none_or(|(_, slot)| *slot != t.stage)
                })
            {
                return Err(err("scoped exact original stack call packet differs"));
            }
            match (&site.result, &packet.hidden, packet.scalar) {
                (SiteResult::Hidden(h), Some(r), None)
                    if h.base == r.base
                        && h.buffer == r.buffer
                        && h.destination == r.destination
                        && h.capture == r.capture => {}
                (SiteResult::Scalar { kind, destination }, None, Some((k, d)))
                    if *kind == k && *destination == d => {}
                _ => return Err(err("scoped exact stack result packet differs")),
            }
            for ordinal in packet.stack_install {
                installs.push(self.scalar.a.install_copy_stack_word(
                    self.frame,
                    callee_frame,
                    site,
                    ordinal,
                )?);
            }
        }
        let registers_start = self.scalar.position();
        if !installs.is_empty() {
            self.stack_calls.push(StackCallCapture {
                ordinal,
                stack_start,
                registers_start,
                installs,
            });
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
            // Ordinary-only capture; legacy stack_calls is unchanged.
            #[cfg(any(test, feature = "own-o0-experimental"))]
            stack_install: vec![],
            opcode: c.opcode_offset,
            continuation: c.return_offset,
            result_check_start,
            result_commit_start,
            result_commit_end: self.scalar.position(),
            result_slots,
        });
        Ok(())
    }
    fn ret(&mut self, block: usize, v: &FoldValue<'p>, mut adjacent: Option<GuardSite>) -> R<()> {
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
#[cfg(any(test, feature = "own-o0-file-fold-model"))]
fn emit_body<'p>(
    plan: &Plan<'p>,
    identity: fc::Identity,
    mode: Mode,
) -> R<FrameEmission<fc::Identity>> {
    let (source_graph, graph) = match identity.namespace {
        fc::Namespace::Fold => (&plan.original.fold, &plan.fold),
        fc::Namespace::Formatter => (
            plan.original
                .formatter
                .as_ref()
                .ok_or_else(|| err("scoped formatter source absent"))?,
            plan.formatter
                .as_ref()
                .ok_or_else(|| err("scoped formatter body absent"))?,
        ),
    };
    if mode == Mode::Registers && !graph.abi.stack_arguments.is_empty() {
        return Err(err(
            "scoped stack argument encoding not admitted in first FileFold machine subset",
        ));
    }
    #[cfg(test)]
    if mode == Mode::Stack12
        && (source_graph.frames.values().any(|f| f.wire_words > 12)
            || source_graph.calls.iter().any(|c| c.wire_words > 12))
    {
        return Err(err(
            "scoped FileFold stack tier exceeds exact 12-wire bound",
        ));
    }
    let body = &graph.bodies[&identity.source];
    let frame = &graph.abi.frames[&identity.source];
    let original = &source_graph.frames[&identity.source];
    if body.identity != identity
        || original.identity != identity
        || !std::ptr::eq(body.source, frame.source())
        || !std::ptr::eq(body.source, original.source)
        || graph.abi.namespace != identity.namespace
        || body.initialized.len() != body.blocks.len()
    {
        return Err(err("scoped exact body geometry differs"));
    }
    let stage = asm(frame.layout().region(body.locals.words(), body.stage_words))?;
    let scalar = Emitter::for_scoped_fold(plan, identity)?;
    let m = Machine {
        scalar,
        frame,
        body,
        stage,
        source_id: identity.source,
        mode,
        stack_ingress: vec![],
        stack_calls: vec![],
        stages: vec![],
        calls: vec![],
        returns: vec![],
    };
    emit_machine(
        m,
        |scalar, trap| guard_fold_entry(&mut scalar.a, plan, identity, trap),
        |ordinal, callee, bid, index| {
            if callee.namespace != identity.namespace
                || source_graph.calls.get(ordinal).is_none_or(|c| {
                    c.caller != identity
                        || c.callee != callee
                        || c.block != bid
                        || c.statement != index
                        || !c.live
                })
            {
                return Err(err("scoped exact original Fold call identity"));
            }
            let site = graph
                .abi
                .sites
                .get(ordinal)
                .ok_or_else(|| err("scoped Fold original site absent"))?;
            let frame = graph
                .abi
                .frames
                .get(&callee.source)
                .ok_or_else(|| err("scoped Fold callee frame absent"))?;
            if site.callee != callee.source || site.block != bid || site.statement != index {
                return Err(err("scoped Fold ABI source site differs"));
            }
            Ok((site, frame))
        },
        |rank| {
            let cut = original
                .loop_cuts
                .iter()
                .find(|c| c.block == rank.block)
                .ok_or_else(|| err("scoped exact original Fold rank absent"))?;
            if !std::ptr::eq(cut.decreases, rank.decreases)
                || !std::ptr::eq(cut.invariants, rank.invariants)
            {
                return Err(err("scoped Fold rank source differs"));
            }
            Ok(())
        },
    )
}
/// One machine body core; each caller must bind its own original scoped
/// proof (constructor, exact live call references, guards and rank cuts).
/// No generic source authority is constructed by this helper.
fn emit_machine<'a, 'p, I: Copy + Eq>(
    mut m: Machine<'a, 'p, I>,
    guard: impl FnOnce(&mut Emitter<'a, 'p>, super::asm::Label) -> R<FoldContractEmission<I>>,
    call: impl Fn(usize, I, usize, usize) -> R<(&'a CallSite<'p>, &'a CopyCallFrame<'p>)>,
    original_rank: impl Fn(&Rank<'p>) -> R<()>,
) -> R<FrameEmission<I>> {
    let body = m.body;
    let identity = body.identity;
    let ingress = m.ingress()?;
    let trap = m.scalar.guard_trap_label()?;
    let contracts = guard(&mut m.scalar, trap)?;
    let labels = (0..body.blocks.len())
        .map(|_| asm(m.scalar.a.new_label()))
        .collect::<R<Vec<_>>>()?;
    asm(m.scalar.a.jmp(labels[body.source.entry]))?;
    let mut blocks = vec![];
    let mut edges = vec![];
    for (bid, b) in body.blocks.iter().enumerate() {
        asm(m.scalar.a.bind(labels[bid]))?;
        blocks.push(m.scalar.position());
        if matches!(b.tail, FoldTail::Trap) != body.initialized[bid].is_none() {
            return Err(err("scoped exact live/dead CFG differs"));
        }
        let mut adjacent = None;
        for (index, step) in b.steps.iter().enumerate() {
            match step {
                FoldStep::Check { site, .. } => {
                    m.scalar.check_site(*site)?;
                    adjacent = Some(*site);
                }
                FoldStep::Assign {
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
                FoldStep::Call {
                    ordinal,
                    callee,
                    destination,
                    actuals,
                } => {
                    adjacent.take();
                    let (site, callee_frame) = call(*ordinal, *callee, bid, index)?;
                    m.call(site, callee_frame, *ordinal, destination, actuals)?;
                }
            }
        }
        match &b.tail {
            FoldTail::Jump(to) => {
                edges.push(LoopEdge {
                    from: bid,
                    to: *to,
                    offset: m.scalar.position(),
                    kind: LoopEdgeKind::Jump,
                });
                asm(m.scalar.a.jmp(labels[*to]))?;
            }
            FoldTail::Branch { condition, yes, no } => {
                let (src, mut capture) =
                    m.fill(condition, StageSite::Branch { block: bid }, &mut adjacent)?;
                capture.commit_start = m.scalar.position();
                asm(m.scalar.a.load(G::Rax, asm(src.word(0))?))?;
                capture.commit_end = m.scalar.position();
                m.stages.push(capture);
                asm(m.scalar.a.test(G::Rax, G::Rax))?;
                edges.push(LoopEdge {
                    from: bid,
                    to: *yes,
                    offset: m.scalar.position(),
                    kind: LoopEdgeKind::BranchTrue,
                });
                asm(m.scalar.a.jcc(Condition::Ne, labels[*yes]))?;
                edges.push(LoopEdge {
                    from: bid,
                    to: *no,
                    offset: m.scalar.position(),
                    kind: LoopEdgeKind::BranchFalse,
                });
                asm(m.scalar.a.jmp(labels[*no]))?;
            }
            FoldTail::Return(v) => m.ret(bid, v, adjacent.take())?,
            FoldTail::Trap => asm(m.scalar.a.trap())?,
        }
    }
    for rank in &body.ranks {
        original_rank(rank)?;
        if rank
            .backedges
            .iter()
            .any(|from| !edges.iter().any(|e| e.from == *from && e.to == rank.block))
        {
            return Err(err("scoped original rank/backedge emission differs"));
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
    let function = asm(m.scalar.a.finish_relocatable(FunctionId::new(m.source_id)))?;
    if function.call_sites().len() != m.calls.len()
        || function.call_sites().iter().zip(&m.calls).any(|(a, b)| {
            a.target.index() != b.callee
                || a.opcode_offset != b.opcode
                || a.return_offset != b.continuation
        })
    {
        return Err(err("scoped E8/continuation original call capture differs"));
    }
    Ok(FrameEmission {
        identity,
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
        edges,
        stack_ingress: m.stack_ingress,
        stack_calls: m.stack_calls,
    })
}
/// Dedicated original FileFold bounded stack route. Never relax the
/// existing register-only entry; no general scalar/external pointer route.
#[cfg(test)]
pub(super) fn emit_stacked_fold(source: fc::Source<'_>) -> R<FoldEmission<'_>> {
    emit_mode(source, Mode::Stack12)
}
#[cfg(any(test, feature = "own-o0-file-fold-model"))]
pub(super) fn emit(source: fc::Source<'_>) -> R<FoldEmission<'_>> {
    emit_mode(source, Mode::Registers)
}
#[cfg(any(test, feature = "own-o0-file-fold-model"))]
fn emit_mode(source: fc::Source<'_>, mode: Mode) -> R<FoldEmission<'_>> {
    if mode == Mode::Stream13 {
        return Err(err("Stream13 requires original Stream proof"));
    }
    let plan = fold::prepare(source)?;
    #[cfg(test)]
    if mode == Mode::Stack12
        && plan.fold.abi.stack_arguments.is_empty()
        && plan
            .formatter
            .as_ref()
            .is_none_or(|f| f.abi.stack_arguments.is_empty())
    {
        return Err(err("no original stacked FileFold callback in exact source"));
    }
    let fold = plan
        .original
        .fold
        .frames
        .values()
        .map(|f| emit_body(&plan, f.identity, mode))
        .collect::<R<Vec<_>>>()?;
    let formatter = if let Some(g) = &plan.original.formatter {
        g.frames
            .values()
            .map(|f| emit_body(&plan, f.identity, mode))
            .collect::<R<Vec<_>>>()?
    } else {
        vec![]
    };
    Ok(FoldEmission {
        plan,
        fold,
        formatter,
    })
}
/// Exact original bounded 1..8-state repeated-stream callback closure. Separate
/// Stream13 policy: no wider Fold route, no ordinary proof token, no
/// external arbitrary pointer or dynamic stack/indirect call.
#[derive(Debug)]
pub(super) struct StreamEmission<'p> {
    pub(super) plan: stream::Plan<'p>,
    pub(super) frames: Vec<FrameEmission<sc::Identity>>,
}
fn emit_stream_body<'p>(
    plan: &stream::Plan<'p>,
    identity: sc::Identity,
) -> R<FrameEmission<sc::Identity>> {
    let original = plan
        .original
        .frames
        .get(&identity.source)
        .ok_or_else(|| err("original stream source frame absent"))?;
    let body = plan
        .bodies
        .get(&identity.source)
        .ok_or_else(|| err("original stream body absent"))?;
    let frame = plan
        .abi
        .frames
        .get(&identity.source)
        .ok_or_else(|| err("original stream ABI absent"))?;
    let ingress = plan
        .abi
        .ingress
        .get(&identity.source)
        .ok_or_else(|| err("original stream ingress absent"))?;
    if identity != original.identity
        || body.identity != identity
        || !std::ptr::eq(original.source, body.source)
        || !std::ptr::eq(frame.source(), body.source)
        || !std::ptr::eq(ingress.source, body.source)
        || original.wire_words > 13
        || ingress.register_ordinals.len() + ingress.stack_ordinals.len() != original.wire_words
        || body.initialized.len() != body.blocks.len()
    {
        return Err(err("original Stream13 body/frame/ingress geometry differs"));
    }
    let stage = asm(frame.layout().region(body.locals.words(), body.stage_words))?;
    let scalar = Emitter::for_scoped_stream(plan, identity)?;
    let m = Machine {
        scalar,
        frame,
        body,
        stage,
        source_id: identity.source,
        mode: Mode::Stream13,
        stack_ingress: vec![],
        stack_calls: vec![],
        stages: vec![],
        calls: vec![],
        returns: vec![],
    };
    emit_machine(
        m,
        |scalar, trap| guard_stream_entry(&mut scalar.a, plan, identity, trap),
        |ordinal, callee, bid, index| {
            let c = plan
                .original
                .calls
                .get(ordinal)
                .ok_or_else(|| err("original stream source call absent"))?;
            let s = plan
                .abi
                .sites
                .get(ordinal)
                .ok_or_else(|| err("original stream ABI call absent"))?;
            let original_packet = plan
                .abi
                .packets
                .get(ordinal)
                .ok_or_else(|| err("original stream call packet absent"))?;
            let target = plan
                .abi
                .frames
                .get(&callee.source)
                .ok_or_else(|| err("original stream callee frame absent"))?;
            if !c.live
                || c.caller != identity
                || c.callee != callee
                || c.block != bid
                || c.statement != index
                || s.caller != identity.source
                || s.callee != callee.source
                || s.block != bid
                || s.statement != index
                || s.wire_words > 13
                || !std::ptr::eq(c.source, original_packet.source)
                || !std::ptr::eq(original_packet.caller, body.source)
                || !std::ptr::eq(original_packet.callee, target.source())
                || original_packet.wire_words != s.wire_words
            {
                return Err(err("exact original Stream13 live call/packet differs"));
            }
            let rebound = Packet::from_site(frame, target, s)?;
            if rebound.transfers != original_packet.transfers
                || rebound.stack_install != original_packet.stack_install
                || rebound.register_install != original_packet.register_install
                || rebound.scalar != original_packet.scalar
            {
                return Err(err("exact original Stream13 transport packet differs"));
            }
            match (&rebound.hidden, &original_packet.hidden) {
                (None, None) => {}
                (Some(a), Some(b))
                    if a.shape.ty() == b.shape.ty()
                        && a.shape.lanes() == b.shape.lanes()
                        && a.pointer_stage == b.pointer_stage
                        && a.pointer_spill == b.pointer_spill
                        && a.base == b.base
                        && a.buffer == b.buffer
                        && a.capture == b.capture
                        && a.destination == b.destination => {}
                _ => return Err(err("exact original Stream13 hidden packet differs")),
            }
            Ok((s, target))
        },
        |rank| {
            let cut = original
                .blocks
                .get(rank.block)
                .ok_or_else(|| err("original stream rank block absent"))?;
            if cut.id != rank.block
                || !std::ptr::eq(cut.source, &body.source.blocks[rank.block])
                || !cut
                    .source
                    .decreases
                    .as_ref()
                    .is_some_and(|e| std::ptr::eq(e, rank.decreases))
                || !std::ptr::eq(cut.source.invariants.as_slice(), rank.invariants)
            {
                return Err(err("original Stream13 rank cut differs"));
            }
            Ok(())
        },
    )
}
pub(super) fn emit_stream13(
    proof: &rable_logic::VerifiedStreamTransition,
) -> R<StreamEmission<'_>> {
    let plan = stream::prepare(proof)?;
    let original = &plan.original;
    // Original flat Copy state shape (one through eight lanes). Both
    // result banks derive solely from this exact verified source ABI.
    // The historic 13-word maximum includes the hidden result pointer;
    // width one still has a hidden aggregate initializer and 6 step wires.
    let n = original.caller.abi.state_words();
    let step_words = n + 5;
    if !(1..=8).contains(&n)
        || original.caller.state.len() != n
        || !std::ptr::eq(original.caller.proof, proof)
        || original
            .pending
            .iter()
            .any(|p| matches!(p, sc::Pending::UnsupportedRequires(..)))
        || original.caller.abi.step_argument_words() != step_words
        || original.caller.abi.step_result_words() != step_words
        || original.roots[0].observer != 0
        || original.roots[1].observer != 1
        || original.frames.values().any(|f| f.wire_words > 13)
        || plan.abi.sites.iter().any(|s| s.wire_words > 13)
        || plan.abi.depth > 8
        || plan.abi.chain_bytes > 32768
    {
        return Err(err(
            "original Stream13 scoped root/closure envelope differs",
        ));
    }
    for (i, p) in plan.abi.roots.iter().enumerate() {
        let id = original.roots[i];
        let f = &original.frames[&id.source];
        let result_words = if i == 0 { n } else { step_words };
        if p.identity != id
            || !std::ptr::eq(p.source, f.source)
            || p.shape.ty() != &f.source.ret
            || p.shape.word_count() != result_words
            || p.result_words.len() != result_words
            || p.capture.len() != result_words
            || p.wire_words != if i == 0 { 1 } else { step_words }
            || p.source_transfers.len() + 1 != p.wire_words
            || p.stack_install.iter().copied().ne(6..p.wire_words)
            || p.register_install
                .iter()
                .copied()
                .ne(0..p.wire_words.min(6))
        {
            return Err(err("original Stream13 root packet/result identity differs"));
        }
        for (i, &slot) in p.result_words.iter().enumerate() {
            if slot.displacement() != p.result_base.displacement() + 8 * i as i32 {
                return Err(err("original Stream13 root result ascending lane differs"));
            }
        }
    }
    let frames = original
        .frames
        .values()
        .map(|f| emit_stream_body(&plan, f.identity))
        .collect::<R<Vec<_>>>()?;
    Ok(StreamEmission { plan, frames })
}
#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::file_fold::{verify_fixed_file_fold, verify_fixed_file_fold_report};
    use rable_mir::pure_file_fold::{lower_report_standalone, lower_standalone};
    const SOURCE: &str = include_str!("../../../../examples/bounded-file-fold/main.rb");
    const REPORT: &str = r#"struct Report{lo:u64,hi:u64,used:u64}
#[verified] #[total] fn report_digit(check:u64)->u64 ensures{result<=9}{return check%10;}
#[verified] #[total] fn fold_report(s:State)->Report {let lo:u64=2322221545502373235;let hi:u64=729628681037160496+report_digit(s.check);if s.count==0{return new Report{lo:lo,hi:hi,used:0};}if s.count>256{return new Report{lo:lo,hi:hi,used:9};}return new Report{lo:lo,hi:hi,used:16};}"#;
    #[test]
    fn exact_original_fold_unlinked_conditional_bodies_and_rank() {
        let pure = lower_standalone(&rable_syntax::parse(SOURCE).unwrap()).unwrap();
        let p = verify_fixed_file_fold(&pure, 4096).unwrap();
        let e = emit(fc::Source::Fold(&p)).unwrap();
        assert!(e.formatter.is_empty());
        assert_eq!(e.fold.len(), e.plan.original.fold.frames.len());
        let roots = e.plan.original.fold_abi().roots();
        let init = e
            .fold
            .iter()
            .find(|f| f.identity.source == roots.init)
            .unwrap();
        let step = e
            .fold
            .iter()
            .find(|f| f.identity.source == roots.step)
            .unwrap();
        let finish = e
            .fold
            .iter()
            .find(|f| f.identity.source == roots.finish)
            .unwrap();
        assert_eq!(init.identity.symbol(), "rable_fn_0");
        assert_eq!(step.identity.symbol(), "rable_fn_1");
        assert_eq!(finish.identity.symbol(), "rable_fn_2");
        assert_eq!(init.returns[0].stores.len(), 2);
        assert_eq!(step.returns[0].stores.len(), 2);
        assert!(finish.returns[0].stores.is_empty());
        assert!(
            step.contracts
                .guards
                .iter()
                .any(|g| matches!(g.kind, ContractKind::Requires { .. }))
        );
        let mut ranked = false;
        for frame in &e.fold {
            let original = &e.plan.fold.bodies[&frame.identity.source];
            assert_eq!(frame.blocks.len(), original.blocks.len());
            assert_eq!(frame.function.identity().index(), frame.identity.source);
            assert_eq!(frame.ingress.end, frame.contracts.start);
            assert_eq!(frame.contracts.identity, frame.identity);
            assert_eq!(frame.contracts.end + 5, frame.blocks[0]);
            let at = frame.contracts.end;
            let jump = &frame.function.bytes()[at..at + 5];
            assert_eq!(jump[0], 0xe9);
            assert_eq!(
                (at + 5) as i64 + i64::from(i32::from_le_bytes(jump[1..5].try_into().unwrap())),
                frame.blocks[original.source.entry] as i64
            );
            let mut cursor = frame.contracts.start;
            for g in &frame.contracts.guards {
                assert_eq!(g.start, cursor);
                assert!(g.end > g.start);
                assert_eq!(g.end, g.failure + 6);
                let branch = &frame.function.bytes()[g.failure..g.end];
                assert_eq!(branch[0], 0x0f);
                assert!((0x80..=0x8f).contains(&branch[1]));
                assert_eq!(
                    g.end as i64 + i64::from(i32::from_le_bytes(branch[2..6].try_into().unwrap())),
                    frame.trap.unwrap() as i64
                );
                cursor = g.end;
            }
            assert_eq!(cursor, frame.contracts.end);
            assert_eq!(frame.result, original.source.ret);
            assert!(
                frame
                    .stages
                    .iter()
                    .all(|s| s.start <= s.end && s.commit_start <= s.commit_end)
            );
            for check in &frame.checks {
                assert!(
                    original.source.blocks[check.site.block]
                        .statements
                        .get(check.site.statement)
                        .is_some()
                );
            }
            for guard in &frame.guards {
                assert!(guard.start <= guard.end);
            }
            if let Some(trap) = frame.trap {
                assert_eq!(
                    frame.function.bytes().get(trap..trap + 2),
                    Some(&[0x0f, 0x0b][..])
                );
            }
            for c in &frame.calls {
                assert_eq!(
                    frame.function.bytes().get(c.opcode..c.continuation),
                    Some(&[0xe8, 0, 0, 0, 0][..])
                );
            }
            for rank in &original.ranks {
                for from in &rank.backedges {
                    assert!(
                        frame
                            .edges
                            .iter()
                            .any(|edge| edge.from == *from && edge.to == rank.block)
                    );
                    ranked = true;
                }
            }
        }
        assert!(ranked);
    }
    #[test]
    fn exact_original_report_formatter_separate_namespace_and_hidden_lanes() {
        let pure =
            lower_report_standalone(&rable_syntax::parse(&format!("{SOURCE}\n{REPORT}")).unwrap())
                .unwrap();
        let p = verify_fixed_file_fold_report(&pure, 4096).unwrap();
        let e = emit(fc::Source::Report(&p)).unwrap();
        let original = e.plan.original.formatter.as_ref().unwrap();
        assert_eq!(e.formatter.len(), original.frames.len());
        let root = e
            .formatter
            .iter()
            .find(|f| f.identity == original.roots[0].1)
            .unwrap();
        assert_eq!(root.identity.symbol(), "rable_format_fn_0");
        assert!(root.returns.iter().all(|r| r.stores.len() == 3));
        assert!(
            root.contracts
                .guards
                .iter()
                .any(|g| matches!(g.kind, ContractKind::Requires { .. }))
        );
        for ret in &root.returns {
            assert!(
                ret.stores
                    .iter()
                    .all(|s| s.store >= ret.capture_end && s.end <= ret.return_start)
            );
        }
    }
    // Use the exact pre-existing eight-state FileFold model fixture, not a
    // newly fabricated source program. Fixture is intentionally private.
    fn eight_source() -> &'static str {
        include_str!("../byte_buffer/file_fold_model_cases.rs")
            .split_once("pub(super) const SOURCE: &str = r#\"")
            .unwrap()
            .1
            .split_once("\"#;")
            .unwrap()
            .0
    }
    #[test]
    fn exact_original_eight_state_fold_stack12_full_word_bytes() {
        let pure = lower_standalone(&rable_syntax::parse(eight_source()).unwrap()).unwrap();
        let p = verify_fixed_file_fold(&pure, 4096).unwrap();
        assert!(emit(fc::Source::Fold(&p)).is_err());
        let e = emit_stacked_fold(fc::Source::Fold(&p)).unwrap();
        let roots = e.plan.original.fold_abi().roots();
        let step = e
            .fold
            .iter()
            .find(|f| f.identity.source == roots.step)
            .unwrap();
        let finish = e
            .fold
            .iter()
            .find(|f| f.identity.source == roots.finish)
            .unwrap();
        assert_eq!(
            step.stack_ingress
                .iter()
                .map(|l| l.ordinal)
                .collect::<Vec<_>>(),
            (6..12).collect::<Vec<_>>()
        );
        assert_eq!(
            finish
                .stack_ingress
                .iter()
                .map(|l| l.ordinal)
                .collect::<Vec<_>>(),
            [6, 7]
        );
        assert!(step.returns.iter().all(|r| r.stores.len() == 8));
        let mut installed = 0;
        for f in &e.fold {
            let frame = &e.plan.fold.abi.frames[&f.identity.source];
            let ingress = PacketIngress::from_frame(frame).unwrap();
            let text = f.function.bytes();
            for c in &f.stack_ingress {
                let lane = ingress.lane(c.ordinal).unwrap();
                assert_eq!(
                    (c.formal, c.projection, c.kind, c.home),
                    (lane.formal, lane.projection, lane.kind, lane.home)
                );
                assert_eq!(c.incoming_offset, 16 + 8 * (c.ordinal - 6));
                assert_eq!(c.store, c.load + 7);
                assert_eq!(c.end, c.store + 7);
                assert_eq!(&text[c.load..c.load + 3], &[0x48, 0x8b, 0x85]);
                assert_eq!(
                    &text[c.load + 3..c.store],
                    &(c.incoming_offset as i32).to_le_bytes()
                );
                assert_eq!(&text[c.store..c.store + 3], &[0x48, 0x89, 0x85]);
                assert_eq!(
                    &text[c.store + 3..c.end],
                    &c.home.displacement().to_le_bytes()
                );
                assert!(c.end <= f.contracts.start);
            }
            for c in &f.stack_calls {
                let site = &e.plan.fold.abi.sites[c.ordinal];
                let call = f.calls.iter().find(|a| a.ordinal == c.ordinal).unwrap();
                assert_eq!(c.stack_start, call.stage_complete);
                assert_eq!(c.installs.len(), site.wire_words - 6);
                assert_eq!(call.wires.len(), 6);
                let mut cursor = c.stack_start;
                for (i, w) in c.installs.iter().enumerate() {
                    assert_eq!(w.ordinal, 6 + i);
                    let packet =
                        Packet::from_site(frame, &e.plan.fold.abi.frames[&site.callee], site)
                            .unwrap();
                    assert_eq!(
                        w.kind,
                        packet
                            .transfers
                            .iter()
                            .find(|t| t.incoming.ordinal == w.ordinal)
                            .unwrap()
                            .incoming
                            .kind
                    );
                    assert_eq!(w.load, cursor);
                    assert_eq!(w.store, w.load + 7);
                    assert_eq!(w.end, w.store + 7);
                    assert_eq!(w.stage, frame.staging(w.ordinal).unwrap());
                    assert_eq!(w.outgoing, frame.outgoing_word(w.ordinal).unwrap());
                    assert_eq!(w.caller_rsp_offset, 8 * i);
                    assert_eq!(&text[w.load..w.load + 3], &[0x48, 0x8b, 0x85]);
                    assert_eq!(
                        &text[w.load + 3..w.store],
                        &w.stage.displacement().to_le_bytes()
                    );
                    assert_eq!(&text[w.store..w.store + 3], &[0x48, 0x89, 0x85]);
                    assert_eq!(
                        &text[w.store + 3..w.end],
                        &w.outgoing.displacement().to_le_bytes()
                    );
                    cursor = w.end;
                    installed += 1;
                }
                assert_eq!(cursor, c.registers_start);
                assert_eq!(call.wires[0].start, c.registers_start);
                assert_eq!(call.wires.last().unwrap().end, call.opcode);
            }
        }
        assert!(
            installed >= 6,
            "original stored stacked internal call exercised"
        );
        let frame = &e.plan.fold.abi.frames[&roots.step];
        let lane = PacketIngress::from_frame(frame).unwrap().lane(11).unwrap();
        let mut a = super::super::asm::Assembler::new();
        a.prologue(frame.layout()).unwrap();
        let at = a.position();
        assert!(
            a.spill_stack_formal(frame, lane.formal, lane.projection + 1, 11)
                .is_err()
        );
        assert!(
            a.spill_stack_formal(frame, lane.formal, lane.projection, 13)
                .is_err()
        );
        assert_eq!(a.position(), at);
    }
    fn original_stream_fixture(eight: bool) -> &'static str {
        let text = include_str!("../private_stream_candidate_cases.rs");
        text.split_once(if eight {
            "const EIGHT: &str = r#\""
        } else {
            "const ONE: &str = r#\""
        })
        .unwrap()
        .1
        .split_once("\"#;")
        .unwrap()
        .0
    }
    fn stream_proof(source: &str) -> rable_logic::VerifiedStreamTransition {
        use rable_mir::{RawModuleUnit, pure_stream_transition};
        let units = vec![RawModuleUnit {
            path: vec![],
            offset: 0,
            file: rable_syntax::parse_project_module(source).unwrap(),
        }];
        rable_logic::verify_pure_stream_transition(
            &pure_stream_transition::lower_project(units).unwrap(),
        )
        .unwrap()
    }
    fn assert_stream_transport(p: &rable_logic::VerifiedStreamTransition, ranked: bool) {
        let e = emit_stream13(p).unwrap();
        assert_eq!(e.frames.len(), e.plan.original.frames.len());
        let roots = e.plan.original.roots;
        let init = e.frames.iter().find(|f| f.identity == roots[0]).unwrap();
        let step = e.frames.iter().find(|f| f.identity == roots[1]).unwrap();
        assert_eq!(init.identity.symbol(), "rable_fn_0");
        assert_eq!(step.identity.symbol(), "rable_fn_1");
        assert!(init.stack_ingress.is_empty());
        assert_eq!(
            step.stack_ingress
                .iter()
                .map(|s| s.ordinal)
                .collect::<Vec<_>>(),
            (6..13).collect::<Vec<_>>()
        );
        assert!(init.returns.iter().all(|r| r.stores.len() == 8));
        assert!(step.returns.iter().all(|r| r.stores.len() == 13));
        let root = &e.plan.abi.roots[1];
        assert_eq!(root.wire_words, 13);
        assert_eq!(root.result_words.len(), 13);
        assert_eq!(root.stack_install, (6..13).collect::<Vec<_>>());
        let mut installed = 0;
        let mut ranks = 0;
        for f in &e.frames {
            let original = &e.plan.bodies[&f.identity.source];
            let frame = &e.plan.abi.frames[&f.identity.source];
            assert_eq!(f.function.identity().index(), f.identity.source);
            assert_eq!(f.blocks.len(), original.blocks.len());
            assert_eq!(f.contracts.identity, f.identity);
            assert_eq!(f.contracts.start, f.ingress.end);
            assert_eq!(f.contracts.end + 5, f.blocks[0]);
            let text = f.function.bytes();
            let at = f.contracts.end;
            let j = &text[at..at + 5];
            assert_eq!(j[0], 0xe9);
            assert_eq!(
                at as i64 + 5 + i64::from(i32::from_le_bytes(j[1..5].try_into().unwrap())),
                f.blocks[original.source.entry] as i64
            );
            for g in &f.contracts.guards {
                let b = &text[g.failure..g.end];
                assert_eq!(b.len(), 6);
                assert_eq!(b[0], 0x0f);
                assert!((0x80..=0x8f).contains(&b[1]));
                assert_eq!(
                    g.end as i64 + i64::from(i32::from_le_bytes(b[2..6].try_into().unwrap())),
                    f.trap.unwrap() as i64
                );
            }
            for c in &f.stack_ingress {
                let lane = e.plan.abi.ingress[&f.identity.source]
                    .lane(c.ordinal)
                    .unwrap();
                assert_eq!(
                    (c.formal, c.projection, c.kind, c.home),
                    (lane.formal, lane.projection, lane.kind, lane.home)
                );
                assert_eq!(c.incoming_offset, 16 + 8 * (c.ordinal - 6));
                assert_eq!(c.store, c.load + 7);
                assert_eq!(c.end, c.store + 7);
                assert_eq!(&text[c.load..c.load + 3], &[0x48, 0x8b, 0x85]);
                assert_eq!(
                    &text[c.load + 3..c.store],
                    &(c.incoming_offset as i32).to_le_bytes()
                );
                assert_eq!(&text[c.store..c.store + 3], &[0x48, 0x89, 0x85]);
                assert_eq!(
                    &text[c.store + 3..c.end],
                    &c.home.displacement().to_le_bytes()
                );
                assert!(c.end <= f.contracts.start);
            }
            for cap in &f.stack_calls {
                let site = &e.plan.abi.sites[cap.ordinal];
                let packet = &e.plan.abi.packets[cap.ordinal];
                let call = f.calls.iter().find(|c| c.ordinal == cap.ordinal).unwrap();
                assert_eq!(site.wire_words, packet.wire_words);
                assert_eq!(cap.stack_start, call.stage_complete);
                assert_eq!(call.wires.len(), 6);
                assert_eq!(cap.installs.len(), site.wire_words - 6);
                let mut cursor = cap.stack_start;
                for (i, c) in cap.installs.iter().enumerate() {
                    let lane = &packet
                        .transfers
                        .iter()
                        .find(|l| l.incoming.ordinal == c.ordinal)
                        .unwrap();
                    assert_eq!(c.ordinal, 6 + i);
                    assert_eq!(c.kind, lane.incoming.kind);
                    assert_eq!(c.stage, frame.staging(c.ordinal).unwrap());
                    assert_eq!(c.outgoing, frame.outgoing_word(c.ordinal).unwrap());
                    assert_eq!(c.caller_rsp_offset, 8 * i);
                    assert_eq!(c.load, cursor);
                    assert_eq!(c.store, c.load + 7);
                    assert_eq!(c.end, c.store + 7);
                    assert_eq!(&text[c.load..c.load + 3], &[0x48, 0x8b, 0x85]);
                    assert_eq!(
                        &text[c.load + 3..c.store],
                        &c.stage.displacement().to_le_bytes()
                    );
                    assert_eq!(&text[c.store..c.store + 3], &[0x48, 0x89, 0x85]);
                    assert_eq!(
                        &text[c.store + 3..c.end],
                        &c.outgoing.displacement().to_le_bytes()
                    );
                    cursor = c.end;
                    installed += 1;
                }
                assert_eq!(cursor, cap.registers_start);
                assert_eq!(call.wires[0].start, cap.registers_start);
                assert_eq!(call.wires.last().unwrap().end, call.opcode);
                assert_eq!(&text[call.opcode..call.continuation], &[0xe8, 0, 0, 0, 0]);
            }
            for rank in &original.ranks {
                for from in &rank.backedges {
                    assert!(
                        f.edges
                            .iter()
                            .any(|e| e.from == *from && e.to == rank.block)
                    );
                    ranks += 1;
                }
            }
            for ret in &f.returns {
                for (i, lane) in ret.stores.iter().enumerate() {
                    assert_eq!(lane.lane, i);
                    assert!(lane.start >= ret.capture_end && lane.end <= ret.return_start);
                }
            }
        }
        assert!(installed >= 7);
        if ranked {
            assert!(ranks > 0);
        }
        let frame = &e.plan.abi.frames[&step.identity.source];
        let lane = e.plan.abi.ingress[&step.identity.source].lane(12).unwrap();
        let mut a = super::super::asm::Assembler::new();
        a.prologue(frame.layout()).unwrap();
        let at = a.position();
        assert!(
            a.spill_stack_formal(frame, lane.formal, lane.projection, 13)
                .is_err()
        );
        assert!(
            a.spill_stack_formal(frame, lane.formal, lane.projection + 1, 12)
                .is_err()
        );
        assert_eq!(a.position(), at);
        let c = a
            .spill_stack_formal(frame, lane.formal, lane.projection, 12)
            .unwrap();
        assert_eq!(c.incoming_offset, 64);
        assert_eq!(c.end - at, 14);
    }
    #[test]
    fn exact_original_repeated_stream_eight_state_stack13_and_hidden_return() {
        let proof = stream_proof(original_stream_fixture(true));
        assert_stream_transport(&proof, false);
        let one = stream_proof(original_stream_fixture(false));
        let e = emit_stream13(&one).unwrap();
        assert_eq!(e.plan.abi.roots[0].wire_words, 1);
        assert_eq!(e.plan.abi.roots[0].result_words.len(), 1);
        assert_eq!(e.plan.abi.roots[1].wire_words, 6);
        assert_eq!(e.plan.abi.roots[1].result_words.len(), 6);
        assert!(e.plan.abi.roots[1].stack_install.is_empty());
        assert_eq!(
            e.plan.abi.roots[1].register_install,
            (0..6).collect::<Vec<_>>()
        );
        let init = e
            .frames
            .iter()
            .find(|f| f.identity == e.plan.original.roots[0])
            .unwrap();
        let step = e
            .frames
            .iter()
            .find(|f| f.identity == e.plan.original.roots[1])
            .unwrap();
        assert!(init.returns.iter().all(|r| r.stores.len() == 1));
        assert!(step.returns.iter().all(|r| r.stores.len() == 6));
        assert!(step.stack_ingress.is_empty());
    }
    #[test]
    fn exact_stream_ranked_conditional_closure_array_and_hidden_transport() {
        let body = include_str!("copy_lower/selected/stream.rs");
        let body = body
            .split_once("const SOURCE: &str = r#\"")
            .unwrap()
            .1
            .split_once("\"#;")
            .unwrap()
            .0;
        let proof = stream_proof(body);
        assert_stream_transport(&proof, true);
    }
}
