//! Own O0 conditional FileFold body emitter, separate from ordinary proof
//! authority. Emits original named fold and formatter bodies only; caller,
//! object linkage, independent model and native execution are separate gates.
use super::{
    asm::{Condition, FrameRegion, FunctionId, Register as G, RelocatableFunction, StackSlot},
    copy_call_abi::{CopyCallFrame, ReturnKind, SiteResult, WirePosition},
    copy_emit::{mark_lanes, scalar_guard},
    copy_lower::{
        Fill, Region,
        selected::{
            Value,
            fold::{
                self, FoldBody, FoldStep, FoldTail, FoldValue, GraphBody, Plan, Scalar, ScalarNode,
            },
        },
    },
    file_fold_callback_plan as fc,
    selected_copy_emit::{
        CallCapture, FillCapture, FillKind, Ingress, ReturnCapture, StageCapture, StageSite,
        WireCapture, canonical_acc, copy_slots, lane_slots, source_region, zero_sentinel,
    },
    width_emit::{CheckSite, Emitter, GuardEmission, LoopEdge, LoopEdgeKind},
    width_lower::{Action, GuardSite},
    word_width::{Width, WordKind},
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
pub(super) enum ContractKind {
    Canonical { source_word: usize },
    Requires { index: usize },
}
#[derive(Debug, Eq, PartialEq)]
pub(super) struct ContractGuard {
    pub(super) kind: ContractKind,
    pub(super) start: usize,
    pub(super) end: usize,
}
#[derive(Debug, Eq, PartialEq)]
pub(super) struct Contract {
    pub(super) identity: fc::Identity,
    pub(super) start: usize,
    pub(super) end: usize,
    pub(super) guards: Vec<ContractGuard>,
}
#[derive(Debug)]
pub(super) struct FrameEmission {
    pub(super) identity: fc::Identity,
    pub(super) function: RelocatableFunction,
    pub(super) result: Ty,
    pub(super) ingress: Ingress,
    pub(super) contracts: Contract,
    pub(super) blocks: Vec<usize>,
    pub(super) checks: Vec<CheckSite>,
    pub(super) guards: Vec<GuardEmission>,
    pub(super) trap: Option<usize>,
    pub(super) stages: Vec<StageCapture>,
    pub(super) calls: Vec<CallCapture>,
    pub(super) returns: Vec<ReturnCapture>,
    pub(super) edges: Vec<LoopEdge>,
}
#[derive(Debug)]
pub(super) struct FoldEmission<'p> {
    pub(super) plan: Plan<'p>,
    pub(super) fold: Vec<FrameEmission>,
    pub(super) formatter: Vec<FrameEmission>,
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
fn predicate(
    e: &mut Emitter<'_, '_>,
    p: &fc::Predicate,
    homes: &[(StackSlot, WordKind)],
    scratch: &[StackSlot],
    depth: usize,
) -> R<()> {
    match p {
        fc::Predicate::Lane {
            source_word, kind, ..
        } => {
            let (s, k) = homes
                .get(*source_word)
                .ok_or_else(|| err("scoped formal predicate lane absent"))?;
            if kind != k {
                return Err(err("scoped formal predicate lane kind differs"));
            }
            asm(e.a.load(G::Rax, *s))?;
        }
        fc::Predicate::Constant { kind, bits } => e.actions(
            &[Action::Immediate {
                kind: *kind,
                bits: *bits,
            }],
            None,
        )?,
        fc::Predicate::Compare { op, kind, lhs, rhs } => {
            predicate(e, lhs, homes, scratch, depth)?;
            // Shared scalar machine scratch index is contract depth, in
            // exact bank after complete aggregate RHS stage.
            if scratch.get(depth).is_none() {
                return Err(err("scoped contract scratch extent"));
            }
            e.actions(
                &[Action::Spill {
                    scratch: depth,
                    kind: *kind,
                }],
                None,
            )?;
            predicate(e, rhs, homes, scratch, depth + 1)?;
            e.actions(
                &[Action::Compare {
                    op: *op,
                    kind: *kind,
                    lhs: depth,
                }],
                None,
            )?;
        }
        fc::Predicate::And(a, b) | fc::Predicate::Or(a, b) => {
            predicate(e, a, homes, scratch, depth)?;
            let done = asm(e.a.new_label())?;
            asm(e.a.test(G::Rax, G::Rax))?;
            asm(e.a.jcc(
                if matches!(p, fc::Predicate::And(..)) {
                    Condition::Eq
                } else {
                    Condition::Ne
                },
                done,
            ))?;
            predicate(e, b, homes, scratch, depth)?;
            asm(e.a.bind(done))?;
        }
        fc::Predicate::Not(a) => {
            predicate(e, a, homes, scratch, depth)?;
            e.actions(&[Action::BoolNot], None)?;
        }
    }
    Ok(())
}
fn contract(
    e: &mut Emitter<'_, '_>,
    body: &FoldBody<'_>,
    source: &fc::Frame<'_>,
    frame: &CopyCallFrame<'_>,
) -> R<Contract> {
    if body.identity != source.identity
        || !std::ptr::eq(body.source, source.source)
        || !std::ptr::eq(frame.source(), source.source)
        || source.contracts.len() != source.source.requires.len()
        || frame.parameters().len() != source.formals.len()
    {
        return Err(err("scoped contract/frame exact source differs"));
    }
    let mut homes = vec![];
    let mut guards = vec![];
    let start = e.position();
    let mut seen = std::collections::BTreeSet::new();
    for (p, g) in frame.parameters().iter().zip(&source.formals) {
        if p.formal != g.local
            || p.shape.ty() != g.shape.ty()
            || p.shape.lanes() != g.shape.lanes()
            || p.lanes.len() != g.lanes.len()
        {
            return Err(err("scoped contract exact nominal formal differs"));
        }
        for (i, (lane, original)) in p.lanes.iter().zip(&g.lanes).enumerate() {
            if original.source_word != homes.len()
                || lane.kind != original.kind
                || lane.ordinal != original.ordinal
                || lane.received_in != frame.local_word(p.formal, i)?
                || lane.position != WirePosition::Register(lane.ordinal)
                || !seen.insert(lane.received_in.displacement())
            {
                return Err(err("scoped formal canonical home differs"));
            }
            homes.push((lane.received_in, lane.kind));
            if !matches!(
                lane.kind,
                WordKind::Integer {
                    width: Width::W64,
                    ..
                }
            ) {
                let at = e.position();
                asm(e.a.load(G::Rax, lane.received_in))?;
                canonical_acc(e, lane.kind)?;
                guards.push(ContractGuard {
                    kind: ContractKind::Canonical {
                        source_word: original.source_word,
                    },
                    start: at,
                    end: e.position(),
                });
            }
        }
    }
    let scratch = (0..body.scalar_words)
        .map(|d| frame.scratch(body.stage_words + d))
        .collect::<R<Vec<_>>>()?;
    for s in &scratch {
        if !seen.insert(s.displacement()) {
            return Err(err("scoped contract scratch aliases formal"));
        }
    }
    for (index, c) in source.contracts.iter().enumerate() {
        if !std::ptr::eq(c.source, &source.source.requires[index]) {
            return Err(err("scoped original requires reference differs"));
        }
        let p = c
            .predicate
            .as_ref()
            .ok_or_else(|| err("unsupported scoped original requires"))?;
        let at = e.position();
        predicate(e, p, &homes, &scratch, 0)?;
        let trap = e.guard_trap_label()?;
        asm(e.a.test(G::Rax, G::Rax))?;
        asm(e.a.jcc(Condition::Eq, trap))?;
        guards.push(ContractGuard {
            kind: ContractKind::Requires { index },
            start: at,
            end: e.position(),
        });
    }
    Ok(Contract {
        identity: body.identity,
        start,
        end: e.position(),
        guards,
    })
}
struct Machine<'a, 'p> {
    scalar: Emitter<'a, 'p>,
    frame: &'a CopyCallFrame<'p>,
    body: &'a FoldBody<'p>,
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
        // First selected closure uses only register words. No stack ingress
        // guessed for unsupported future signatures.
        for param in self.frame.parameters() {
            for lane in &param.lanes {
                let WirePosition::Register(position) = lane.position else {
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
        plan: &GraphBody<'p>,
        source_graph: &fc::Graph<'p>,
        ordinal: usize,
        callee: usize,
        destination: &Region<'p>,
        actuals: &[FoldValue<'p>],
    ) -> R<()> {
        let site = plan
            .abi
            .sites
            .get(ordinal)
            .ok_or_else(|| err("selected original call site absent"))?;
        if !source_graph.calls.get(ordinal).is_some_and(|c| c.live)
            || site.caller != self.body.identity.source
            || site.callee != callee
            || site.destination != destination.local
            || site.arguments.len() != actuals.len()
            || site.wire_words > 6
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
        let mut wires = Vec::new();
        for (i, slot) in wire_slots {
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
fn emit_body<'p>(plan: &Plan<'p>, identity: fc::Identity) -> R<FrameEmission> {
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
    if !graph.abi.stack_arguments.is_empty() {
        return Err(err(
            "scoped stack argument encoding not admitted in first FileFold machine subset",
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
    let mut m = Machine {
        scalar,
        frame,
        body,
        stage,
        stages: vec![],
        calls: vec![],
        returns: vec![],
    };
    let ingress = m.ingress()?;
    let contracts = contract(&mut m.scalar, body, original, frame)?;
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
                    if callee.namespace != identity.namespace
                        || source_graph.calls.get(*ordinal).is_none_or(|c| {
                            c.caller != identity
                                || c.callee != *callee
                                || c.block != bid
                                || c.statement != index
                                || !c.live
                        })
                    {
                        return Err(err("scoped exact original call identity"));
                    }
                    m.call(
                        graph,
                        source_graph,
                        *ordinal,
                        callee.source,
                        destination,
                        actuals,
                    )?;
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
        let cut = original
            .loop_cuts
            .iter()
            .find(|c| c.block == rank.block)
            .ok_or_else(|| err("scoped exact original rank absent"))?;
        if !std::ptr::eq(cut.decreases, rank.decreases)
            || !std::ptr::eq(cut.invariants, rank.invariants)
            || rank
                .backedges
                .iter()
                .any(|from| !edges.iter().any(|e| e.from == *from && e.to == rank.block))
        {
            return Err(err("scoped exact rank/backedge emission differs"));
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
    let function = asm(m
        .scalar
        .a
        .finish_relocatable(FunctionId::new(identity.source)))?;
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
    })
}
pub(super) fn emit(source: fc::Source<'_>) -> R<FoldEmission<'_>> {
    let plan = fold::prepare(source)?;
    let fold = plan
        .original
        .fold
        .frames
        .values()
        .map(|f| emit_body(&plan, f.identity))
        .collect::<R<Vec<_>>>()?;
    let formatter = if let Some(g) = &plan.original.formatter {
        g.frames
            .values()
            .map(|f| emit_body(&plan, f.identity))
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
}
