//! Private direct-call nominal body emitter over actual source expressions.
//! No native/normal route or publication. First packet envelope is <=13 words;
//! scalar and direct nominal locals only. Independent CPU source probes below.
use super::*;
use crate::o0::{
    Text,
    asm::{FunctionId, FunctionRange, RelocatableFunction, StackSlot, link_functions},
    copy_call_abi::{
        CallSite, CopyCallFrame, ReturnKind, SiteResult,
        nominal_abi_catalog::NominalCatalog,
        stack_packet::{Ingress, Packet},
    },
    image,
    word_width::{Signedness, Width},
};
use rable_semantics::{
    O0WordKind, OrdinaryCopyEvent as Actual, OrdinaryCopyFrame, OrdinaryCopyPlan,
    OrdinaryCopyProbe, OrdinaryCopyResult, OrdinaryCopySite, OrdinaryStackWord,
    SelectedCopySourceEvent as Event, model_ordinary_stack32_copy_elf,
};

struct ValuePlan<'p> {
    source: &'p Expr,
    fills: Vec<Fill>,
    words: usize,
}
impl ValuePlan<'_> {
    fn roots(&self) -> BTreeSet<usize> {
        let mut roots = BTreeSet::new();
        for fill in &self.fills {
            match fill {
                Fill::Word(s) => s.roots(&mut roots),
                Fill::Whole { root, .. } => {
                    roots.insert(*root);
                }
            }
        }
        roots
    }
    fn scratch(&self) -> usize {
        self.fills
            .iter()
            .filter_map(|f| match f {
                Fill::Word(s) => Some(s.scratch()),
                _ => None,
            })
            .max()
            .unwrap_or(0)
    }
}
fn value<'p>(p: &mut Planner<'p>, e: &'p Expr) -> Result<ValuePlan<'p>, String> {
    let (fills, words) = p.value_fills(e)?;
    Ok(ValuePlan {
        source: e,
        fills,
        words,
    })
}
enum Step<'p> {
    Check,
    Assign(usize, ValuePlan<'p>),
    Call {
        callee: &'p str,
        dest: usize,
        arguments: Vec<ValuePlan<'p>>,
    },
}
enum Tail<'p> {
    Jump(usize),
    Branch(ValuePlan<'p>, usize, usize),
    Return(ValuePlan<'p>),
    Dead,
}
struct BodyBlock<'p> {
    steps: Vec<(usize, Step<'p>)>,
    tail: Tail<'p>,
}
struct BodyPlan<'p> {
    source: &'p Function,
    local_words: usize,
    stage_words: usize,
    scalar_words: usize,
    blocks: Vec<BodyBlock<'p>>,
}
fn successors(t: &Tail<'_>) -> Vec<usize> {
    match t {
        Tail::Jump(x) => vec![*x],
        Tail::Branch(_, x, y) => vec![*x, *y],
        _ => vec![],
    }
}
fn plan_body<'p>(
    proof: &'p VerifiedProgram,
    f: &'p Function,
    local_mode: LocalMode,
) -> Result<BodyPlan<'p>, String> {
    if f.requires
        .iter()
        .any(|e| e.ty != Ty::Bool || e.kind != ExprKind::Bool(true))
    {
        return Err(err("nominal call body requires literal true"));
    }
    let mut locals = vec![];
    let mut local_words = 0usize;
    for l in &f.locals {
        let shape = local_mode.shape(&l.ty)?;
        let first = local_words;
        local_words = local_words
            .checked_add(shape.words)
            .filter(|n| *n <= LIMIT)
            .ok_or_else(|| err("nominal body local bound"))?;
        locals.push(Local { first, shape });
    }
    let mut p = Planner {
        locals,
        nodes: 0,
        saw_enum: false,
        mode: local_mode,
        #[cfg(any(
            all(test, feature = "own-o0-nominal-copy-locals-private"),
            feature = "own-o0-nominal-copy-locals-model"
        ))]
        adjacent: None,
    };
    let mut blocks = vec![];
    let mut stage_words = 0;
    let mut scalar_words = 0;
    let mut expr = |p: &mut Planner<'p>, e: &'p Expr| -> Result<ValuePlan<'p>, String> {
        let v = value(p, e)?;
        stage_words = stage_words.max(v.words);
        scalar_words = scalar_words.max(v.scratch());
        Ok(v)
    };
    for (block, b) in f.blocks.iter().enumerate() {
        let dead = proof.block_unreachable(&f.name, block);
        let mut steps = vec![];
        #[cfg(any(
            all(test, feature = "own-o0-nominal-copy-locals-private"),
            feature = "own-o0-nominal-copy-locals-model"
        ))]
        {
            p.adjacent = None;
        }
        for (i, s) in b.statements.iter().enumerate() {
            let op = match s {
                Statement::Check { id, .. } if dead || proof.check_proved(&f.name, *id) => {
                    #[cfg(any(
                        all(test, feature = "own-o0-nominal-copy-locals-private"),
                        feature = "own-o0-nominal-copy-locals-model"
                    ))]
                    if local_mode == LocalMode::CopyLocals {
                        let Statement::Check {
                            kind, predicate, ..
                        } = s
                        else {
                            unreachable!()
                        };
                        if predicate.ty != Ty::Bool {
                            return Err(err("nominal local Copy original Bool guard"));
                        }
                        p.adjacent = Some(crate::o0::copy_lower::Adjacent {
                            site: crate::o0::width_lower::GuardSite {
                                block,
                                statement: i,
                                id: *id,
                                kind: *kind,
                            },
                            predicate,
                        });
                    }
                    Step::Check
                }
                Statement::Assign {
                    place: Place::Local(dest),
                    value: v,
                } => {
                    p.local(*dest, &v.ty)?;
                    Step::Assign(*dest, expr(&mut p, v)?)
                }
                Statement::Call {
                    function,
                    args,
                    dest,
                } => Step::Call {
                    callee: function,
                    dest: *dest,
                    arguments: args
                        .iter()
                        .map(|e| expr(&mut p, e))
                        .collect::<Result<Vec<_>, _>>()?,
                },
                _ => return Err(err("unsupported nominal call body statement")),
            };
            #[cfg(any(
                all(test, feature = "own-o0-nominal-copy-locals-private"),
                feature = "own-o0-nominal-copy-locals-model"
            ))]
            if !matches!(s, Statement::Check { .. }) {
                p.adjacent = None;
            }
            steps.push((i, op));
        }
        let tail = match &b.terminator {
            Terminator::Goto(to) if *to < f.blocks.len() => Tail::Jump(*to),
            Terminator::Branch {
                condition,
                then_block,
                else_block,
            } if condition.ty == Ty::Bool
                && *then_block < f.blocks.len()
                && *else_block < f.blocks.len() =>
            {
                Tail::Branch(expr(&mut p, condition)?, *then_block, *else_block)
            }
            Terminator::Return(e) if e.ty == f.ret => Tail::Return(expr(&mut p, e)?),
            Terminator::Unreachable if dead => Tail::Dead,
            _ => return Err(err("unsupported nominal call terminator")),
        };
        blocks.push(if dead {
            BodyBlock {
                steps: vec![],
                tail: Tail::Dead,
            }
        } else {
            BodyBlock { steps, tail }
        });
    }
    let mut incoming = vec![0usize; blocks.len()];
    for b in &blocks {
        for to in successors(&b.tail) {
            if !matches!(blocks[to].tail, Tail::Dead) {
                incoming[to] += 1;
            }
        }
    }
    if incoming[f.entry] != 0 || matches!(blocks[f.entry].tail, Tail::Dead) {
        return Err(err("nominal body root chronology"));
    }
    let mut queue = VecDeque::from([f.entry]);
    let mut states = vec![None; blocks.len()];
    states[f.entry] = Some(f.params.iter().copied().collect::<BTreeSet<_>>());
    let mut visits = 0;
    while let Some(i) = queue.pop_front() {
        let mut init = states[i]
            .take()
            .ok_or_else(|| err("nominal body init absent"))?;
        visits += 1;
        for (_, s) in &blocks[i].steps {
            match s {
                Step::Check => {}
                Step::Assign(d, v) => {
                    if !v.roots().is_subset(&init) {
                        return Err(err("nominal uninitialized expression"));
                    }
                    init.insert(*d);
                }
                Step::Call {
                    dest, arguments, ..
                } => {
                    if arguments.iter().any(|v| !v.roots().is_subset(&init)) {
                        return Err(err("nominal uninitialized actual"));
                    }
                    init.insert(*dest);
                }
            }
        }
        if matches!(&blocks[i].tail,Tail::Return(v)|Tail::Branch(v,..) if !v.roots().is_subset(&init))
        {
            return Err(err("nominal uninitialized tail"));
        }
        for to in successors(&blocks[i].tail) {
            if matches!(blocks[to].tail, Tail::Dead) {
                continue;
            }
            if let Some(prev) = states[to].as_mut() {
                prev.retain(|d| init.contains(d));
            } else {
                states[to] = Some(init.clone());
            }
            incoming[to] -= 1;
            if incoming[to] == 0 {
                queue.push_back(to);
            }
        }
    }
    if visits
        != blocks
            .iter()
            .filter(|b| !matches!(b.tail, Tail::Dead))
            .count()
    {
        return Err(err("nominal body disconnected/cyclic"));
    }
    Ok(BodyPlan {
        source: f,
        local_words,
        stage_words,
        scalar_words,
        blocks,
    })
}
#[derive(Clone, Debug)]
struct StageFact {
    start: usize,
    end: usize,
    commit_end: usize,
    slots: Vec<StackSlot>,
}
#[derive(Clone, Debug)]
struct CallFact {
    ordinal: usize,
    arguments: Vec<StageFact>,
    opcode: usize,
    continuation: usize,
    commit_start: usize,
    commit_end: usize,
}
#[derive(Clone, Debug)]
struct ReturnFact {
    stage: StageFact,
    capture_end: usize,
    return_start: usize,
}
struct FrameEmission {
    function: RelocatableFunction,
    ingress_end: usize,
    blocks: Vec<usize>,
    local_writes: BTreeMap<usize, i32>,
    hidden_stores: BTreeMap<usize, usize>,
    assigns: BTreeMap<(usize, usize), StageFact>,
    checks: BTreeMap<(usize, usize), usize>,
    calls: BTreeMap<(usize, usize), CallFact>,
    branches: BTreeMap<usize, StageFact>,
    returns: BTreeMap<usize, ReturnFact>,
}
#[derive(Clone, Copy, Eq, PartialEq)]
enum PacketMode {
    #[cfg(any(
        all(test, feature = "own-o0-nominal-register-private"),
        feature = "own-o0-nominal-copy-locals-model",
        feature = "own-o0-nominal-register-model"
    ))]
    Register,
    Narrow,
    #[cfg(any(
        all(test, feature = "own-o0-nominal-call-wide-private"),
        feature = "own-o0-nominal-call-wide-model"
    ))]
    Wide,
}
impl PacketMode {
    fn cap(self) -> usize {
        match self {
            #[cfg(any(
                all(test, feature = "own-o0-nominal-register-private"),
                feature = "own-o0-nominal-copy-locals-model",
                feature = "own-o0-nominal-register-model"
            ))]
            Self::Register => 6,
            Self::Narrow => 13,
            #[cfg(any(
                all(test, feature = "own-o0-nominal-call-wide-private"),
                feature = "own-o0-nominal-call-wide-model"
            ))]
            Self::Wide => 32,
        }
    }
}

/// Source-only separate register capability; no stack encoder or arbitrary
/// displacement authority. Every stored source signature and call packet
/// must fit the original six-register ABI, including hidden result pointer.
#[cfg(any(
    all(test, feature = "own-o0-nominal-register-private"),
    feature = "own-o0-nominal-copy-locals-model",
    feature = "own-o0-nominal-register-model"
))]
fn check_register_source(
    catalog: &NominalCatalog<'_>,
    proof: &VerifiedProgram,
) -> Result<(), String> {
    catalog.check(proof)?;
    for (id, original) in proof.program().functions.iter().enumerate() {
        let f = catalog.frame(id);
        let ingress = Ingress::from_frame(f)?;
        let words = crate::o0::asm::stack_copy::nominal_direct_signature_words(original)?;
        if !std::ptr::eq(original, f.source())
            || words > 6
            || !ingress.stack_ordinals.is_empty()
            || !ingress.register_ordinals.iter().copied().eq(0..words)
        {
            return Err(err("nominal register exact original ingress/source width"));
        }
    }
    for s in catalog.sites() {
        let caller = catalog.frame(s.caller);
        let callee = catalog.frame(s.callee);
        let packet = Packet::from_site(caller, callee, s)?;
        let original = caller
            .source()
            .blocks
            .get(s.block)
            .and_then(|b| b.statements.get(s.statement))
            .ok_or_else(|| err("nominal register original call absent"))?;
        if !std::ptr::eq(packet.source, original)
            || packet.wire_words > 6
            || packet.wire_words
                != crate::o0::asm::stack_copy::nominal_direct_signature_words(callee.source())?
            || !packet.stack_install.is_empty()
            || packet.transfers.iter().any(|t| t.outgoing.is_some())
            || !packet
                .register_install
                .iter()
                .copied()
                .eq(0..packet.wire_words)
        {
            return Err(err(
                "nominal register exact original packet/absence of stack",
            ));
        }
    }
    // Require actually reached original nominal boundary, not a dead
    // declaration or a scalar-only graph.
    if !catalog.source_model().calls().iter().any(|call| {
        call.arguments
            .iter()
            .any(|a| matches!(a.ty, Ty::Enum { .. } | Ty::Sum { .. }))
            || matches!(call.result.ty, Ty::Enum { .. } | Ty::Sum { .. })
    }) {
        return Err(err("nominal register route lacks live nominal boundary"));
    }
    Ok(())
}

struct Transport<'a, 'p> {
    catalog: &'a NominalCatalog<'p>,
    mode: PacketMode,
    #[cfg(any(
        all(test, feature = "own-o0-nominal-call-wide-private"),
        feature = "own-o0-nominal-call-wide-model"
    ))]
    wide: Option<crate::o0::asm::stack_copy::NominalStack32<'a, 'p>>,
    #[cfg(any(
        all(test, feature = "own-o0-nominal-mixed-stack32-private"),
        feature = "own-o0-nominal-mixed-unified-model"
    ))]
    mixed_wide: Option<crate::o0::asm::stack_copy::MixedStack32<'a, 'p>>,
}
impl<'a, 'p> Transport<'a, 'p> {
    fn new(
        catalog: &'a NominalCatalog<'p>,
        proof: &VerifiedProgram,
        mode: PacketMode,
        _boundary: CopyBoundary,
    ) -> Result<Self, String> {
        catalog.check(proof)?;
        #[cfg(any(
            all(test, feature = "own-o0-nominal-register-private"),
            feature = "own-o0-nominal-copy-locals-model",
            feature = "own-o0-nominal-register-model"
        ))]
        if mode == PacketMode::Register {
            let _direct_register = {
                #[cfg(any(
                    all(test, feature = "own-o0-nominal-mixed-register-private"),
                    feature = "own-o0-nominal-mixed-unified-model"
                ))]
                {
                    _boundary != CopyBoundary::MixedByValueRegister
                }
                #[cfg(not(any(
                    all(test, feature = "own-o0-nominal-mixed-register-private"),
                    feature = "own-o0-nominal-mixed-unified-model"
                )))]
                {
                    true
                }
            };
            if _direct_register {
                check_register_source(catalog, proof)?;
            } else {
                #[cfg(any(
                    all(test, feature = "own-o0-nominal-mixed-register-private"),
                    feature = "own-o0-nominal-mixed-unified-model"
                ))]
                mixed_byvalue::validate_register(catalog, proof)?;
            }
        }
        #[cfg(any(
            all(test, feature = "own-o0-nominal-mixed-stack32-private"),
            feature = "own-o0-nominal-mixed-unified-model"
        ))]
        let mixed_wide = if _boundary == CopyBoundary::MixedByValueWide {
            if mode != PacketMode::Wide {
                return Err(err("mixed Stack32 transport mode differs"));
            }
            Some(crate::o0::asm::stack_copy::MixedStack32::new(
                catalog, proof,
            )?)
        } else {
            None
        };
        let _direct_wide = {
            #[cfg(any(
                all(test, feature = "own-o0-nominal-mixed-stack32-private"),
                feature = "own-o0-nominal-mixed-unified-model"
            ))]
            {
                mixed_wide.is_none()
            }
            #[cfg(not(any(
                all(test, feature = "own-o0-nominal-mixed-stack32-private"),
                feature = "own-o0-nominal-mixed-unified-model"
            )))]
            {
                true
            }
        };
        Ok(Self {
            catalog,
            mode,
            #[cfg(any(
                all(test, feature = "own-o0-nominal-mixed-stack32-private"),
                feature = "own-o0-nominal-mixed-unified-model"
            ))]
            mixed_wide,
            #[cfg(any(
                all(test, feature = "own-o0-nominal-call-wide-private"),
                feature = "own-o0-nominal-call-wide-model"
            ))]
            wide: if _direct_wide {
                match mode {
                    #[cfg(any(
                        all(test, feature = "own-o0-nominal-register-private"),
                        feature = "own-o0-nominal-copy-locals-model",
                        feature = "own-o0-nominal-register-model"
                    ))]
                    PacketMode::Register => None,
                    PacketMode::Narrow => None,
                    PacketMode::Wide => Some(crate::o0::asm::stack_copy::NominalStack32::new(
                        catalog, proof,
                    )?),
                }
            } else {
                None
            },
        })
    }

    fn spill(
        &self,
        a: &mut Assembler,
        id: usize,
        n: usize,
    ) -> Result<crate::o0::asm::stack_copy::StackIngressCapture, String> {
        #[cfg(any(
            all(test, feature = "own-o0-nominal-register-private"),
            feature = "own-o0-nominal-copy-locals-model",
            feature = "own-o0-nominal-register-model"
        ))]
        if self.mode == PacketMode::Register {
            return Err(err("nominal register cannot spill stack formal"));
        }
        let f = self.catalog.frame(id);
        #[cfg(any(
            all(test, feature = "own-o0-nominal-mixed-stack32-private"),
            feature = "own-o0-nominal-mixed-unified-model"
        ))]
        if let Some(wide) = &self.mixed_wide {
            return wide.spill(a, id, f, n);
        }
        #[cfg(any(
            all(test, feature = "own-o0-nominal-call-wide-private"),
            feature = "own-o0-nominal-call-wide-model"
        ))]
        if let Some(wide) = &self.wide {
            return wide.spill(a, id, f, n);
        }
        let l = Ingress::from_frame(f)?.lane(n)?;
        a.spill_stack_formal(f, l.formal, l.projection, n)
    }

    fn install(
        &self,
        a: &mut Assembler,
        frame: &CopyCallFrame<'p>,
        callee_frame: &CopyCallFrame<'p>,
        actual: &CallSite<'p>,
        ordinal: usize,
        n: usize,
    ) -> Result<(), String> {
        #[cfg(any(
            all(test, feature = "own-o0-nominal-register-private"),
            feature = "own-o0-nominal-copy-locals-model",
            feature = "own-o0-nominal-register-model"
        ))]
        if self.mode == PacketMode::Register {
            return Err(err("nominal register cannot install stack word"));
        }
        let site = self
            .catalog
            .sites()
            .get(ordinal)
            .ok_or_else(|| err("nominal transport exact site"))?;
        let caller = self.catalog.frame(site.caller);
        let callee = self.catalog.frame(site.callee);
        if !std::ptr::eq(frame, caller)
            || !std::ptr::eq(callee_frame, callee)
            || !std::ptr::eq(actual, site)
        {
            return Err(err("nominal transport detached original frame/site"));
        }
        #[cfg(any(
            all(test, feature = "own-o0-nominal-mixed-stack32-private"),
            feature = "own-o0-nominal-mixed-unified-model"
        ))]
        if let Some(wide) = &self.mixed_wide {
            wide.install(a, caller, callee, site, ordinal, n)?;
            return Ok(());
        }
        #[cfg(any(
            all(test, feature = "own-o0-nominal-call-wide-private"),
            feature = "own-o0-nominal-call-wide-model"
        ))]
        if let Some(wide) = &self.wide {
            wide.install(a, caller, callee, site, ordinal, n)?;
            return Ok(());
        }
        a.install_copy_stack_word(caller, callee, site, n)?;
        Ok(())
    }
}

struct EmitBody<'a, 'p> {
    a: Assembler,
    b: &'a BodyPlan<'p>,
    f: &'a CopyCallFrame<'p>,
    trap: Option<Label>,
    local_writes: BTreeMap<usize, i32>,
}
impl<'p> EmitBody<'_, 'p> {
    fn trap_label(&mut self) -> Result<Label, String> {
        if let Some(l) = self.trap {
            Ok(l)
        } else {
            let l = self.a.new_label().map_err(ae)?;
            self.trap = Some(l);
            Ok(l)
        }
    }
    fn load_local(&mut self, r: Register, slot: usize) -> Result<(), String> {
        if slot >= self.b.local_words {
            return Err(err("nominal body local load beyond original bank"));
        }
        self.a
            .load(r, self.f.layout().slot(slot).map_err(ae)?)
            .map_err(ae)
    }
    fn scalar(&mut self, s: &Scalar, depth: usize) -> Result<(), String> {
        use Register::{Rax, Rcx};
        match s {
            Scalar::Imm(v) => self.a.mov_imm(Rax, *v).map_err(ae),
            Scalar::Load { slot, .. } => self.load_local(Rax, *slot),
            Scalar::Field {
                tag,
                variant,
                payload,
                ..
            } => {
                self.load_local(Rax, *tag)?;
                self.a.mov_imm(Rcx, *variant as u64).map_err(ae)?;
                self.a.cmp(Rax, Rcx).map_err(ae)?;
                let trap = self.trap_label()?;
                self.a.jcc(Condition::Ne, trap).map_err(ae)?;
                self.load_local(Rax, *payload)
            }
            Scalar::Equal { equal, left, right } => {
                if depth >= self.b.scalar_words {
                    return Err(err("nominal scalar scratch"));
                }
                let slot = self.f.scratch(self.b.stage_words + depth)?;
                self.scalar(left, depth)?;
                self.a.store(slot, Rax).map_err(ae)?;
                self.scalar(right, depth + 1)?;
                self.a.load(Rcx, slot).map_err(ae)?;
                self.a.cmp(Rcx, Rax).map_err(ae)?;
                self.a
                    .setcc(Rax, if *equal { Condition::Eq } else { Condition::Ne })
                    .map_err(ae)
            }
        }
    }
    fn fill(&mut self, v: &ValuePlan<'_>) -> Result<StageFact, String> {
        let start = self.a.position();
        let mut slots = vec![];
        for fill in &v.fills {
            match fill {
                Fill::Whole { from, words, .. } => {
                    for i in 0..*words {
                        self.load_local(Register::Rax, from + i)?;
                        let dst = self.f.scratch(slots.len())?;
                        self.a.store(dst, Register::Rax).map_err(ae)?;
                        slots.push(dst);
                    }
                }
                Fill::Word(s) => {
                    self.scalar(s, 0)?;
                    let dst = self.f.scratch(slots.len())?;
                    self.a.store(dst, Register::Rax).map_err(ae)?;
                    slots.push(dst);
                }
            }
        }
        if slots.len() != v.words {
            return Err(err("nominal emitted stage extent"));
        }
        let end = self.a.position();
        Ok(StageFact {
            start,
            end,
            commit_end: end,
            slots,
        })
    }
    fn commit(&mut self, src: &[StackSlot], dst: &[StackSlot], local: bool) -> Result<(), String> {
        if src.len() != dst.len() {
            return Err(err("nominal commit shape"));
        }
        for (&s, &d) in src.iter().zip(dst) {
            self.a.load(Register::Rax, s).map_err(ae)?;
            if local
                && self
                    .local_writes
                    .insert(self.a.position(), d.displacement())
                    .is_some()
            {
                return Err(err("duplicate nominal local write"));
            }
            self.a.store(d, Register::Rax).map_err(ae)?;
        }
        Ok(())
    }
    fn assign(&mut self, dest: usize, v: &ValuePlan<'_>) -> Result<StageFact, String> {
        if self.f.local_shape(dest)?.ty() != &v.source.ty {
            return Err(err("nominal assignment type"));
        }
        let mut s = self.fill(v)?;
        let dst = (0..v.words)
            .map(|i| self.f.local_word(dest, i))
            .collect::<Result<Vec<_>, _>>()?;
        self.commit(&s.slots, &dst, true)?;
        s.commit_end = self.a.position();
        Ok(s)
    }
    fn call(
        &mut self,
        ordinal: usize,
        site: &CallSite<'p>,
        callee: &CopyCallFrame<'p>,
        values: &[ValuePlan<'p>],
        transport: &Transport<'_, 'p>,
    ) -> Result<CallFact, String> {
        let packet = Packet::from_site(self.f, callee, site)?;
        if packet.wire_words > transport.mode.cap() || site.arguments.len() != values.len() {
            return Err(err("nominal exact direct call envelope"));
        }
        let mut arguments = vec![];
        for (v, arg) in values.iter().zip(&site.arguments) {
            if !std::ptr::eq(v.source, arg.actual) || v.words != arg.shape.word_count() {
                return Err(err("nominal actual source expression detached"));
            }
            let mut s = self.fill(v)?;
            let dst = arg.lanes.iter().map(|l| l.staged_in).collect::<Vec<_>>();
            self.commit(&s.slots, &dst, false)?;
            s.commit_end = self.a.position();
            arguments.push(s);
        }
        if let SiteResult::Hidden(h) = &site.result {
            self.a.stage_hidden_address(self.f, h)?;
        }
        for n in &packet.stack_install {
            transport.install(&mut self.a, self.f, callee, site, ordinal, *n)?;
        }
        for n in &packet.register_install {
            self.a
                .load(
                    Register::sysv_argument(*n).map_err(ae)?,
                    self.f.staging(*n)?,
                )
                .map_err(ae)?;
        }
        let call = self
            .a
            .call_local(FunctionId::new(site.callee))
            .map_err(ae)?;
        let commit_start;
        match &site.result {
            SiteResult::Scalar { destination, .. } => {
                commit_start = self.a.position();
                self.local_writes
                    .insert(commit_start, destination.displacement());
                self.a.store(*destination, Register::Rax).map_err(ae)?;
            }
            SiteResult::Hidden(h) => {
                self.a.test(Register::Rax, Register::Rax).map_err(ae)?;
                let trap = self.trap_label()?;
                self.a.jcc(Condition::Ne, trap).map_err(ae)?;
                commit_start = self.a.position();
                self.commit(&h.buffer, &h.destination, true)?;
            }
        }
        Ok(CallFact {
            ordinal,
            arguments,
            opcode: call.opcode_offset,
            continuation: call.return_offset,
            commit_start,
            commit_end: self.a.position(),
        })
    }
}
fn emit_body<'p>(
    id: usize,
    b: &BodyPlan<'p>,
    transport: &Transport<'_, 'p>,
) -> Result<FrameEmission, String> {
    let catalog = transport.catalog;
    let f = catalog.frame(id);
    if !std::ptr::eq(b.source, f.source()) {
        return Err(err("nominal body original source"));
    }
    let ingress = Ingress::from_frame(f)?;
    if ingress.register_ordinals.len() + ingress.stack_ordinals.len() > transport.mode.cap() {
        return Err(err("nominal exact ingress envelope"));
    }
    let mut a = Assembler::new();
    let labels = (0..b.blocks.len())
        .map(|_| a.new_label().map_err(ae))
        .collect::<Result<Vec<_>, _>>()?;
    a.prologue(f.layout()).map_err(ae)?;
    let mut local_writes = BTreeMap::new();
    if ingress.hidden_home.is_some() {
        a.spill_hidden_ingress(f)?;
    }
    for lane in ingress.lanes.iter().filter(|l| l.ordinal < 6) {
        local_writes.insert(a.position(), lane.home.displacement());
        a.store(
            lane.home,
            Register::sysv_argument(lane.ordinal).map_err(ae)?,
        )
        .map_err(ae)?;
    }
    for &n in &ingress.stack_ordinals {
        let l = ingress.lane(n)?;
        let c = transport.spill(&mut a, id, n)?;
        local_writes.insert(c.store, l.home.displacement());
    }
    let ingress_end = a.position();
    a.jmp(labels[b.source.entry]).map_err(ae)?;
    let mut e = EmitBody {
        a,
        b,
        f,
        trap: None,
        local_writes,
    };
    let mut blocks = vec![];
    let mut hidden_stores = BTreeMap::new();
    let mut assigns = BTreeMap::new();
    let mut checks = BTreeMap::new();
    let mut calls = BTreeMap::new();
    let mut branches = BTreeMap::new();
    let mut returns = BTreeMap::new();
    for (block, code) in b.blocks.iter().enumerate() {
        e.a.bind(labels[block]).map_err(ae)?;
        blocks.push(e.a.position());
        for (i, step) in &code.steps {
            match step {
                Step::Check => {
                    checks.insert((block, *i), e.a.position());
                }
                Step::Assign(d, v) => {
                    assigns.insert((block, *i), e.assign(*d, v)?);
                }
                Step::Call {
                    callee,
                    dest,
                    arguments,
                } => {
                    let (ordinal, site) = catalog
                        .sites()
                        .iter()
                        .enumerate()
                        .find(|(_, s)| s.caller == id && s.block == block && s.statement == *i)
                        .ok_or_else(|| err("nominal original call site"))?;
                    if catalog.frame(site.callee).source().name != *callee
                        || site.destination != *dest
                    {
                        return Err(err("nominal call source target"));
                    }
                    calls.insert(
                        (block, *i),
                        e.call(
                            ordinal,
                            site,
                            catalog.frame(site.callee),
                            arguments,
                            transport,
                        )?,
                    );
                }
            }
        }
        match &code.tail {
            Tail::Jump(to) => e.a.jmp(labels[*to]).map_err(ae)?,
            Tail::Branch(v, y, n) => {
                let mut s = e.fill(v)?;
                e.a.load(Register::Rax, s.slots[0]).map_err(ae)?;
                s.commit_end = e.a.position();
                branches.insert(block, s);
                e.a.test(Register::Rax, Register::Rax).map_err(ae)?;
                e.a.jcc(Condition::Ne, labels[*y]).map_err(ae)?;
                e.a.jmp(labels[*n]).map_err(ae)?;
            }
            Tail::Return(v) => {
                let stage = e.fill(v)?;
                let capture_end;
                match f.result_kind() {
                    ReturnKind::Scalar(_) => {
                        if v.words != 1 {
                            return Err(err("nominal scalar return extent"));
                        }
                        e.a.load(Register::Rax, stage.slots[0]).map_err(ae)?;
                        capture_end = e.a.position();
                    }
                    ReturnKind::Hidden(shape) => {
                        if shape.ty() != &v.source.ty {
                            return Err(err("nominal hidden source return"));
                        }
                        let capture = (0..v.words)
                            .map(|i| f.result_capture(i))
                            .collect::<Result<Vec<_>, _>>()?;
                        e.commit(&stage.slots, &capture, false)?;
                        capture_end = e.a.position();
                        for i in 0..v.words {
                            let c = e.a.write_hidden_result_lane(f, i)?;
                            hidden_stores.insert(c.store, i);
                        }
                        e.a.mov_imm(Register::Rax, 0).map_err(ae)?;
                    }
                }
                let return_start = e.a.position();
                e.a.epilogue().map_err(ae)?;
                returns.insert(
                    block,
                    ReturnFact {
                        stage,
                        capture_end,
                        return_start,
                    },
                );
            }
            Tail::Dead => e.a.trap().map_err(ae)?,
        }
    }
    if let Some(trap) = e.trap {
        e.a.bind(trap).map_err(ae)?;
        e.a.trap().map_err(ae)?;
    }
    Ok(FrameEmission {
        function: e.a.finish_relocatable(FunctionId::new(id)).map_err(ae)?,
        ingress_end,
        blocks,
        local_writes: e.local_writes,
        hidden_stores,
        assigns,
        checks,
        calls,
        branches,
        returns,
    })
}

fn kind(k: WordKind) -> O0WordKind {
    use Signedness::*;
    use Width::*;
    match k {
        WordKind::Bool => O0WordKind::Bool,
        WordKind::Integer {
            width: W8,
            sign: Unsigned,
        } => O0WordKind::U8,
        WordKind::Integer {
            width: W16,
            sign: Unsigned,
        } => O0WordKind::U16,
        WordKind::Integer {
            width: W32,
            sign: Unsigned,
        } => O0WordKind::U32,
        WordKind::Integer {
            width: W64,
            sign: Unsigned,
        } => O0WordKind::U64,
        WordKind::Integer {
            width: W8,
            sign: Signed,
        } => O0WordKind::I8,
        WordKind::Integer {
            width: W16,
            sign: Signed,
        } => O0WordKind::I16,
        WordKind::Integer {
            width: W32,
            sign: Signed,
        } => O0WordKind::I32,
        WordKind::Integer {
            width: W64,
            sign: Signed,
        } => O0WordKind::I64,
    }
}
#[derive(Clone, Copy, Eq, PartialEq)]
enum CopyBoundary {
    LocalsOnly,
    #[cfg(any(
        all(test, feature = "own-o0-nominal-mixed-byvalue-private"),
        feature = "own-o0-nominal-mixed-byvalue-model"
    ))]
    MixedByValue,
    #[cfg(any(
        all(test, feature = "own-o0-nominal-mixed-register-private"),
        feature = "own-o0-nominal-mixed-unified-model"
    ))]
    MixedByValueRegister,
    #[cfg(any(
        all(test, feature = "own-o0-nominal-mixed-stack32-private"),
        feature = "own-o0-nominal-mixed-unified-model"
    ))]
    MixedByValueWide,
}
struct Candidate<'p> {
    proof: &'p VerifiedProgram,
    copy_boundary: CopyBoundary,
    mode: PacketMode,
    local_mode: LocalMode,
    catalog: NominalCatalog<'p>,
    bodies: Vec<BodyPlan<'p>>,
    frames: Vec<FrameEmission>,
    ranges: Vec<FunctionRange>,
    text: Text,
    image: Vec<u8>,
}
impl<'p> Candidate<'p> {
    fn new(proof: &'p VerifiedProgram) -> Result<Self, String> {
        Self::new_mode(proof, PacketMode::Narrow)
    }
    fn new_mode(proof: &'p VerifiedProgram, mode: PacketMode) -> Result<Self, String> {
        Self::new_modes(proof, mode, LocalMode::Nominal)
    }

    fn new_modes(
        proof: &'p VerifiedProgram,
        mode: PacketMode,
        local_mode: LocalMode,
    ) -> Result<Self, String> {
        Self::new_modes_with_boundary(proof, mode, local_mode, CopyBoundary::LocalsOnly)
    }
    fn new_modes_with_boundary(
        proof: &'p VerifiedProgram,
        mode: PacketMode,
        local_mode: LocalMode,
        copy_boundary: CopyBoundary,
    ) -> Result<Self, String> {
        match copy_boundary {
            CopyBoundary::LocalsOnly => {}
            #[cfg(any(
                all(test, feature = "own-o0-nominal-mixed-byvalue-private"),
                feature = "own-o0-nominal-mixed-byvalue-model"
            ))]
            CopyBoundary::MixedByValue => {
                if mode != PacketMode::Narrow {
                    return Err(err("mixed by-value boundary requires original Stack13"));
                }
                if local_mode != LocalMode::CopyLocals {
                    return Err(err(
                        "mixed by-value boundary requires exact Copy-local shape",
                    ));
                }
            }
            #[cfg(any(
                all(test, feature = "own-o0-nominal-mixed-register-private"),
                feature = "own-o0-nominal-mixed-unified-model"
            ))]
            CopyBoundary::MixedByValueRegister => {
                if mode != PacketMode::Register || local_mode != LocalMode::CopyLocals {
                    return Err(err(
                        "mixed by-value boundary requires original Register6 Copy-local shape",
                    ));
                }
            }
            #[cfg(any(
                all(test, feature = "own-o0-nominal-mixed-stack32-private"),
                feature = "own-o0-nominal-mixed-unified-model"
            ))]
            CopyBoundary::MixedByValueWide => {
                if mode != PacketMode::Wide || local_mode != LocalMode::CopyLocals {
                    return Err(err(
                        "mixed by-value boundary requires original Stack32 Copy-local shape",
                    ));
                }
            }
        }
        let bodies = proof
            .program()
            .functions
            .iter()
            .map(|f| plan_body(proof, f, local_mode))
            .collect::<Result<Vec<_>, _>>()?;
        let scratch = bodies
            .iter()
            .map(|b| {
                b.stage_words
                    .checked_add(b.scalar_words)
                    .ok_or_else(|| err("nominal body scratch extent"))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let catalog = NominalCatalog::new_with_scratch(proof, &scratch)?;
        let transport = Transport::new(&catalog, proof, mode, copy_boundary)?;
        #[cfg(any(
            all(test, feature = "own-o0-nominal-copy-locals-private"),
            feature = "own-o0-nominal-copy-locals-model"
        ))]
        if local_mode == LocalMode::CopyLocals {
            check_copy_local_source(&catalog, proof, copy_boundary)?;
        }
        let frames = (0..bodies.len())
            .map(|id| emit_body(id, &bodies[id], &transport))
            .collect::<Result<Vec<_>, _>>()?;
        let (raw, ranges, _) = link_functions(
            frames.iter().map(|f| f.function.clone()).collect(),
            FunctionId::new(catalog.entry()),
        )
        .map_err(ae)?
        .into_parts();
        let text = Text::new(raw, 0)?;
        let image = image(&text)?;
        Ok(Self {
            proof,
            copy_boundary,
            mode,
            local_mode,
            catalog,
            bodies,
            frames,
            ranges,
            text,
            image,
        })
    }
    fn geometry(&self, proof: &VerifiedProgram) -> Result<OrdinaryCopyPlan, String> {
        self.geometry_with_boundary(proof, CopyBoundary::LocalsOnly)
    }
    fn geometry_with_boundary(
        &self,
        proof: &VerifiedProgram,
        copy_boundary: CopyBoundary,
    ) -> Result<OrdinaryCopyPlan, String> {
        if self.copy_boundary != copy_boundary
            || !std::ptr::eq(proof, self.proof)
            || image(&self.text)? != self.image
        {
            return Err(err("nominal detached proof/image"));
        }
        let _transport = Transport::new(&self.catalog, proof, self.mode, copy_boundary)?;
        #[cfg(any(
            all(test, feature = "own-o0-nominal-copy-locals-private"),
            feature = "own-o0-nominal-copy-locals-model"
        ))]
        if self.local_mode == LocalMode::CopyLocals {
            check_copy_local_source(&self.catalog, proof, copy_boundary)?;
        }
        let mut frames = vec![];
        let mut sites = vec![];
        for r in &self.ranges {
            let id = r.function.index();
            let b = &self.frames[id];
            let f = self.catalog.frame(id);
            if b.function.identity() != r.function || b.function.frame() != f.layout() {
                return Err(err("nominal exact linked frame"));
            }
            let result = match f.result_kind() {
                ReturnKind::Scalar(k) => OrdinaryCopyResult::Scalar(kind(*k)),
                ReturnKind::Hidden(shape) => OrdinaryCopyResult::Hidden {
                    pointer: f.returned_pointer()?.displacement(),
                    words: shape.lanes().iter().map(|k| kind(*k)).collect(),
                },
            };
            let params = f
                .parameters()
                .iter()
                .flat_map(|p| &p.lanes)
                .map(|l| (l.received_in.displacement(), kind(l.kind)))
                .collect();
            for call in b.calls.values() {
                let s = &self.catalog.sites()[call.ordinal];
                let packet = Packet::from_site(f, self.catalog.frame(s.callee), s)?;
                if s.caller != id || packet.wire_words > self.mode.cap() {
                    return Err(err("nominal exact linked site source"));
                }
                let mut stage = vec![];
                let (hidden_base, destinations) = match &s.result {
                    SiteResult::Hidden(h) => {
                        stage.push(h.pointer_stage.displacement());
                        (Some(h.base.displacement()), h.destination.clone())
                    }
                    SiteResult::Scalar { destination, .. } => (None, vec![*destination]),
                };
                stage.extend(packet.transfers.iter().map(|t| t.stage.displacement()));
                sites.push(OrdinaryCopySite {
                    ordinal: call.ordinal,
                    caller: id,
                    callee: s.callee,
                    offset: call.opcode,
                    stage,
                    hidden_base,
                    destinations: destinations.iter().map(|s| s.displacement()).collect(),
                    commit_end: call.commit_end,
                });
            }
            frames.push(OrdinaryCopyFrame {
                id,
                start: r.start,
                end: r.end,
                frame_bytes: r.frame_bytes as usize,
                local_words: self.bodies[id].local_words,
                params,
                result,
                ingress_end: b.ingress_end,
                blocks: b.blocks.clone(),
                local_writes: b.local_writes.clone(),
                hidden_stores: b.hidden_stores.clone(),
                returns: b.returns.values().map(|r| r.return_start).collect(),
            });
        }
        Ok(OrdinaryCopyPlan {
            root: self.catalog.entry(),
            frames,
            sites,
            probes: vec![],
        })
    }
}
#[cfg(any(
    all(test, feature = "own-o0-nominal-copy-locals-private"),
    feature = "own-o0-nominal-copy-locals-model"
))]
fn check_copy_local_source(
    catalog: &NominalCatalog<'_>,
    proof: &VerifiedProgram,
    copy_boundary: CopyBoundary,
) -> Result<(), String> {
    catalog.check(proof)?;
    #[cfg(any(
        all(test, feature = "own-o0-nominal-mixed-byvalue-private"),
        feature = "own-o0-nominal-mixed-byvalue-model"
    ))]
    if copy_boundary == CopyBoundary::MixedByValue {
        mixed_byvalue::validate(catalog, proof)?;
    }
    #[cfg(any(
        all(test, feature = "own-o0-nominal-mixed-register-private"),
        feature = "own-o0-nominal-mixed-unified-model"
    ))]
    if copy_boundary == CopyBoundary::MixedByValueRegister {
        mixed_byvalue::validate_register(catalog, proof)?;
    }
    #[cfg(any(
        all(test, feature = "own-o0-nominal-mixed-stack32-private"),
        feature = "own-o0-nominal-mixed-unified-model"
    ))]
    if copy_boundary == CopyBoundary::MixedByValueWide {
        mixed_byvalue::validate_wide(catalog, proof)?;
    }
    for (id, f) in proof.program().functions.iter().enumerate() {
        let frame = catalog.frame(id);
        if !std::ptr::eq(frame.source(), f)
            || (copy_boundary == CopyBoundary::LocalsOnly
                && (is_copy_aggregate(&f.ret)
                    || f.params.iter().any(|&p| is_copy_aggregate(&f.locals[p].ty))))
        {
            return Err(err("nominal Copy-local route excludes aggregate call ABI"));
        }
        let mut first = 0;
        for (i, l) in f.locals.iter().enumerate() {
            let shape = LocalMode::CopyLocals.shape(&l.ty)?;
            let bank = frame.local_bank(i)?;
            if frame.local_shape(i)?.ty() != &l.ty
                || bank.first() != first
                || bank.count() != shape.words
            {
                return Err(err("nominal Copy-local original physical bank/type"));
            }
            for j in 0..shape.words {
                if i64::from(frame.local_word(i, j)?.displacement()) != -8 * (first + j + 1) as i64
                {
                    return Err(err(
                        "nominal Copy-local actual slot differs from original bank",
                    ));
                }
            }
            first += shape.words;
        }
    }
    // A dead or unused local does not select this profile. Require actual
    // original value assignment in independently executed source chronology.
    if !catalog.source_model().source_trace().iter().any(|e| {
        matches!(
            e,
            Event::Assign {
                value: Value::Record { .. } | Value::Array(..),
                ..
            }
        )
    }) {
        return Err(err(
            "nominal Copy-local route requires live original aggregate value",
        ));
    }
    Ok(())
}

#[cfg(any(
    all(test, feature = "own-o0-nominal-mixed-byvalue-private"),
    feature = "own-o0-nominal-mixed-byvalue-model"
))]
pub(in crate::o0) mod mixed_byvalue {
    include!("nominal_mixed_byvalue.rs");
}
#[cfg(feature = "own-o0-nominal-mixed-unified-model")]
pub use mixed_byvalue::{
    MixedNominalByValueRoute, OwnO0UnifiedMixedByValueModel, OwnO0UnifiedMixedByValueModelReport,
    model_experimental_own_o0_unified_mixed_byvalue,
};
#[cfg(feature = "own-o0-nominal-mixed-build-admission-model")]
pub use mixed_byvalue::{
    OwnO0MixedBuildAdmissionModel, OwnO0MixedBuildAdmissionReport,
    model_experimental_own_o0_mixed_build_admission,
};
#[cfg(feature = "own-o0-nominal-mixed-byvalue-model")]
pub use mixed_byvalue::{
    OwnO0MixedNominalByValueModel, model_experimental_own_o0_mixed_nominal_byvalue,
};

fn bits(mode: LocalMode, ty: &Ty, v: &Value) -> Result<Vec<u64>, String> {
    let shape = mode.shape(ty)?;
    #[cfg(any(
        all(test, feature = "own-o0-nominal-copy-locals-private"),
        feature = "own-o0-nominal-copy-locals-model"
    ))]
    if mode == LocalMode::CopyLocals && is_copy_aggregate(ty) {
        let words = crate::o0::copy_source_facts::flat(ty, v)?;
        if words.len() != shape.words {
            return Err(err("nominal independent Copy source word count"));
        }
        copy_local_shape(ty)?.require_canonical_words(&words)?;
        return Ok(words);
    }
    let words = flatten(v, ty)?;
    if words.len() != shape.words {
        return Err(err("nominal independent source word count"));
    }
    crate::o0::copy_abi::CopyShape::new_nominal_boundary(ty)?.require_nominal_words(&words)?;
    Ok(words)
}
fn slots(s: &[StackSlot], words: &[u64]) -> Result<Vec<(i32, u64)>, String> {
    if s.len() != words.len() {
        return Err(err("nominal source probe extent"));
    }
    Ok(s.iter()
        .zip(words)
        .map(|(s, w)| (s.displacement(), *w))
        .collect())
}
fn snapshot(
    mode: LocalMode,
    f: &CopyCallFrame<'_>,
    locals: &[Option<Value>],
) -> Result<Vec<(i32, u64)>, String> {
    if locals.len() != f.source().locals.len() {
        return Err(err("nominal source snapshot extent"));
    }
    let mut result = vec![];
    for (i, (l, v)) in f.source().locals.iter().zip(locals).enumerate() {
        if let Some(v) = v {
            for (j, w) in bits(mode, &l.ty, v)?.into_iter().enumerate() {
                result.push((f.local_word(i, j)?.displacement(), w));
            }
        }
    }
    Ok(result)
}
fn probe(
    plan: &mut OrdinaryCopyPlan,
    expected: &mut Vec<Actual>,
    id: usize,
    f: usize,
    at: usize,
    slots: Vec<(i32, u64)>,
    rax: Option<u64>,
) {
    let ordinal = plan.probes.len();
    let (slots, words) = slots.into_iter().unzip();
    plan.probes.push(OrdinaryCopyProbe {
        activation: id,
        function: f,
        offset: at,
        slots,
        rax: rax.is_some(),
    });
    expected.push(Actual::Probe {
        ordinal,
        words,
        rax,
    });
}
fn required(
    c: &Candidate<'_>,
    plan: &mut OrdinaryCopyPlan,
) -> Result<(u64, Vec<Actual>, Vec<OrdinaryStackWord>), String> {
    let trace = c.catalog.source_model().source_trace();
    let result = c.catalog.source_model().source_result();
    let [full] = result.words.as_slice() else {
        return Err(err("nominal source root scalar"));
    };
    let mut expected = vec![];
    let mut ids = BTreeMap::new();
    let mut pending = BTreeMap::new();
    for (index, event) in trace.iter().enumerate() {
        let id = match event {
            Event::Enter { id, .. }
            | Event::Requires { id, .. }
            | Event::Block { id, .. }
            | Event::Check { id, .. }
            | Event::Assign { id, .. }
            | Event::Call { id, .. }
            | Event::Destination { id, .. }
            | Event::Branch { id, .. }
            | Event::Return { id, .. } => *id,
        };
        if let Event::Enter { function, .. } = event
            && ids.insert(id, *function).is_some()
        {
            return Err(err("nominal duplicate source activation"));
        }
        let f = *ids
            .get(&id)
            .ok_or_else(|| err("nominal original activation absent"))?;
        let frame = c.catalog.frame(f);
        let b = &c.frames[f];
        let add = |p: &mut OrdinaryCopyPlan, x: &mut Vec<Actual>, at, s, rax| {
            probe(p, x, id, f, at, s, rax)
        };
        match event {
            Event::Enter { args, .. } => {
                let mut words = vec![];
                let mut locals = vec![None; frame.source().locals.len()];
                if args.len() != frame.parameters().len() {
                    return Err(err("nominal original arity"));
                }
                for (p, v) in frame.parameters().iter().zip(args) {
                    words.extend(bits(c.local_mode, p.shape.ty(), v)?);
                    locals[p.formal] = Some(v.clone());
                }
                expected.push(Actual::Enter {
                    id,
                    function: f,
                    words,
                });
                add(
                    plan,
                    &mut expected,
                    b.ingress_end,
                    snapshot(c.local_mode, frame, &locals)?,
                    None,
                );
            }
            Event::Requires { index, .. } => {
                let e = &frame.source().requires[*index];
                if e.ty != Ty::Bool || e.kind != ExprKind::Bool(true) {
                    return Err(err("nominal nonliteral requirement"));
                }
            }
            Event::Block { block, locals, .. } => {
                expected.push(Actual::Block { id, block: *block });
                add(
                    plan,
                    &mut expected,
                    b.blocks[*block],
                    snapshot(c.local_mode, frame, locals)?,
                    None,
                );
            }
            Event::Check {
                block, statement, ..
            } => add(
                plan,
                &mut expected,
                b.checks[&(*block, *statement)],
                vec![],
                None,
            ),
            Event::Assign {
                block,
                statement,
                value,
                before,
                after,
                ..
            } => {
                let s = &b.assigns[&(*block, *statement)];
                let Statement::Assign {
                    value: original, ..
                } = &frame.source().blocks[*block].statements[*statement]
                else {
                    return Err(err("nominal original assign absent"));
                };
                let w = bits(c.local_mode, &original.ty, value)?;
                add(
                    plan,
                    &mut expected,
                    s.start,
                    snapshot(c.local_mode, frame, before)?,
                    None,
                );
                add(plan, &mut expected, s.end, slots(&s.slots, &w)?, None);
                add(
                    plan,
                    &mut expected,
                    s.commit_end,
                    snapshot(c.local_mode, frame, after)?,
                    None,
                );
            }
            Event::Call {
                block,
                statement,
                callee,
                args,
                before,
                ..
            } => {
                let call = &b.calls[&(*block, *statement)];
                let s = &c.catalog.sites()[call.ordinal];
                let Some(Event::Enter {
                    id: child,
                    function,
                    args: entered,
                }) = trace.get(index + 1)
                else {
                    return Err(err("nominal original child enter"));
                };
                if *function != *callee
                    || s.callee != *callee
                    || entered != args
                    || args.len() != s.arguments.len()
                {
                    return Err(err("nominal original child packet"));
                }
                let mut words = vec![];
                for (i, (arg, v)) in s.arguments.iter().zip(args).enumerate() {
                    let stage = &call.arguments[i];
                    let w = bits(c.local_mode, arg.shape.ty(), v)?;
                    let bank = arg.lanes.iter().map(|l| l.staged_in).collect::<Vec<_>>();
                    add(
                        plan,
                        &mut expected,
                        stage.start,
                        snapshot(c.local_mode, frame, before)?,
                        None,
                    );
                    add(
                        plan,
                        &mut expected,
                        stage.end,
                        slots(&stage.slots, &w)?,
                        None,
                    );
                    add(
                        plan,
                        &mut expected,
                        stage.commit_end,
                        slots(&bank, &w)?,
                        None,
                    );
                    words.extend(w);
                }
                add(
                    plan,
                    &mut expected,
                    call.opcode,
                    snapshot(c.local_mode, frame, before)?,
                    None,
                );
                expected.push(Actual::Call {
                    id,
                    ordinal: call.ordinal,
                    child: *child,
                    words,
                });
                if pending.insert(id, (call.ordinal, before)).is_some() {
                    return Err(err("nominal pending overlap"));
                }
            }
            Event::Destination {
                block,
                statement,
                value,
                after,
                ..
            } => {
                let (ordinal, before) = pending
                    .remove(&id)
                    .ok_or_else(|| err("nominal original pending destination"))?;
                let s = &c.catalog.sites()[ordinal];
                let call = &b.calls[&(*block, *statement)];
                if (s.block, s.statement) != (*block, *statement) || call.ordinal != ordinal {
                    return Err(err("nominal original destination chronology"));
                }
                let w = bits(
                    c.local_mode,
                    &frame.source().locals[s.destination].ty,
                    value,
                )?;
                let mut before_words = snapshot(c.local_mode, frame, before)?;
                let rax = match &s.result {
                    SiteResult::Hidden(h) => {
                        before_words.extend(slots(&h.buffer, &w)?);
                        0
                    }
                    SiteResult::Scalar { .. } => w[0],
                };
                add(
                    plan,
                    &mut expected,
                    call.continuation,
                    before_words,
                    Some(rax),
                );
                add(
                    plan,
                    &mut expected,
                    call.commit_start,
                    snapshot(c.local_mode, frame, before)?,
                    None,
                );
                expected.push(Actual::Destination {
                    id,
                    ordinal,
                    words: w,
                });
                add(
                    plan,
                    &mut expected,
                    call.commit_end,
                    snapshot(c.local_mode, frame, after)?,
                    None,
                );
            }
            Event::Branch { block, value, .. } => {
                let s = &b.branches[block];
                let bit = u64::from(*value);
                add(plan, &mut expected, s.end, slots(&s.slots, &[bit])?, None);
                add(plan, &mut expected, s.commit_end, vec![], Some(bit));
            }
            Event::Return {
                block,
                value,
                locals,
                ..
            } => {
                let r = &b.returns[block];
                let w = bits(c.local_mode, &frame.source().ret, value)?;
                add(
                    plan,
                    &mut expected,
                    r.stage.start,
                    snapshot(c.local_mode, frame, locals)?,
                    None,
                );
                add(
                    plan,
                    &mut expected,
                    r.stage.end,
                    slots(&r.stage.slots, &w)?,
                    None,
                );
                let rax = match frame.result_kind() {
                    ReturnKind::Scalar(_) => w[0],
                    ReturnKind::Hidden(shape) => {
                        let capture = (0..shape.word_count())
                            .map(|i| frame.result_capture(i))
                            .collect::<Result<Vec<_>, _>>()?;
                        add(
                            plan,
                            &mut expected,
                            r.capture_end,
                            slots(&capture, &w)?,
                            None,
                        );
                        for (lane, &word) in w.iter().enumerate() {
                            expected.push(Actual::HiddenStore { id, lane, word });
                        }
                        0
                    }
                };
                add(
                    plan,
                    &mut expected,
                    r.return_start,
                    snapshot(c.local_mode, frame, locals)?,
                    Some(rax),
                );
                expected.push(Actual::Return { id, words: w, rax });
            }
        }
    }
    if !pending.is_empty() {
        return Err(err("nominal incomplete original calls"));
    }
    let mut children = BTreeMap::new();
    let mut traffic = vec![];
    for (event_index, event) in expected.iter().enumerate() {
        match event {
            Actual::Call {
                id,
                ordinal,
                child,
                words,
            } => {
                let s = &c.catalog.sites()[*ordinal];
                let p = Packet::from_site(c.catalog.frame(s.caller), c.catalog.frame(s.callee), s)?;
                let first = usize::from(p.hidden.is_some());
                if p.wire_words != words.len() + first
                    || children.insert(*child, (*ordinal, words)).is_some()
                    || !matches!(
                        expected.get(
                            event_index
                                .checked_sub(1)
                                .ok_or_else(|| err("nominal call probe absent"))?
                        ),
                        Some(Actual::Probe { .. })
                    )
                {
                    return Err(err("nominal source stack calls chronology"));
                }
                for n in p.stack_install {
                    traffic.push(OrdinaryStackWord {
                        event_index: event_index - 1,
                        activation: *id,
                        site: *ordinal,
                        ordinal: n,
                        word: words[n - first],
                        ingress: false,
                    });
                }
            }
            Actual::Enter {
                id,
                function,
                words,
            } if *id != 0 => {
                let (site, packet) = children
                    .remove(id)
                    .ok_or_else(|| err("nominal source ingress child"))?;
                let i = Ingress::from_frame(c.catalog.frame(*function))?;
                if packet != words || c.catalog.sites()[site].callee != *function {
                    return Err(err("nominal source stack ingress packet"));
                }
                let first = usize::from(i.hidden_home.is_some());
                for n in i.stack_ordinals {
                    traffic.push(OrdinaryStackWord {
                        event_index,
                        activation: *id,
                        site,
                        ordinal: n,
                        word: words[n - first],
                        ingress: true,
                    });
                }
            }
            _ => {}
        }
    }
    if !children.is_empty() {
        return Err(err("nominal stack children incomplete"));
    }
    Ok((*full, expected, traffic))
}
fn compare(
    image: &[u8],
    plan: &OrdinaryCopyPlan,
    result: u64,
    expected: &[Actual],
    traffic: &[OrdinaryStackWord],
) -> Result<rable_semantics::OrdinaryStackCopyObservation, String> {
    let actual = model_ordinary_stack32_copy_elf(image, FUEL, plan)?;
    if actual.ordinary.elf.exit_arg != result
        || actual.ordinary.events != expected
        || actual.stack_words != traffic
    {
        let i = actual
            .ordinary
            .events
            .iter()
            .zip(expected)
            .position(|(a, b)| a != b)
            .unwrap_or(actual.ordinary.events.len().min(expected.len()));
        return Err(err(&format!(
            "nominal independent source/actual chronology differs at {i}: {:?} vs {:?}",
            actual.ordinary.events.get(i),
            expected.get(i)
        )));
    }
    Ok(actual)
}

#[cfg(any(
    all(test, feature = "own-o0-nominal-register-private"),
    feature = "own-o0-nominal-copy-locals-model",
    feature = "own-o0-nominal-register-model"
))]
fn compare_register(
    image: &[u8],
    plan: &OrdinaryCopyPlan,
    result: u64,
    expected: &[Actual],
    traffic: &[OrdinaryStackWord],
) -> Result<rable_semantics::OrdinaryCopyObservation, String> {
    if !traffic.is_empty() || plan.sites.iter().any(|s| s.stage.len() > 6) {
        return Err(err("nominal register requires zero original stack words"));
    }
    // Use the independently implemented ordinary register watcher directly,
    // not Stack32 or a fabricated empty stack report.
    let actual = rable_semantics::model_ordinary_register_copy_elf(image, FUEL, plan)?;
    if actual.elf.exit_arg != result || actual.events != expected {
        let i = actual
            .events
            .iter()
            .zip(expected)
            .position(|(a, b)| a != b)
            .unwrap_or(actual.events.len().min(expected.len()));
        return Err(err(&format!(
            "nominal register independent source/actual chronology differs at {i}: {:?} vs {:?}",
            actual.events.get(i),
            expected.get(i)
        )));
    }
    Ok(actual)
}

#[cfg(feature = "own-o0-nominal-register-model")]
mod register_model {
    use super::normal_model::OwnO0NominalCallModelReport;
    use super::*;
    use crate::o0::experimental::OwnO0Error;

    fn observe(
        c: &Candidate<'_>,
        proof: &VerifiedProgram,
    ) -> Result<OwnO0NominalCallModelReport, String> {
        let mut plan = c.geometry(proof)?;
        if c.mode != PacketMode::Register || c.local_mode != LocalMode::Nominal {
            return Err(err("nominal pure register held profile differs"));
        }
        let (v, expected, traffic) = required(c, &mut plan)?;
        let actual = compare_register(&c.image, &plan, v, &expected, &traffic)?;
        let source = c.catalog.source_model();
        Ok(OwnO0NominalCallModelReport {
            result: source.source_result().clone(),
            calls: source.calls().to_vec(),
            machine_events: actual.events.len(),
            stack_word_events: 0,
            hidden_store_events: actual
                .events
                .iter()
                .filter(|e| matches!(e, Actual::HiddenStore { .. }))
                .count(),
        })
    }

    /// Explicit pure nominal register model data, not an executable artifact.
    /// No implicit stack route, generated bytes, path or native authority.
    ///
    /// ```compile_fail
    /// use rable_codegen::{OwnO0RegisterNominalCallModel, OwnO0Route, publish_experimental_own_o0};
    /// fn cannot_publish(model: &OwnO0RegisterNominalCallModel<'_>, proof: &rable_logic::VerifiedProgram) {
    ///     let _ = publish_experimental_own_o0(model, proof, OwnO0Route::NominalSumCopy, std::path::Path::new(""));
    /// }
    /// ```
    pub struct OwnO0RegisterNominalCallModel<'p> {
        candidate: Candidate<'p>,
        report: OwnO0NominalCallModelReport,
    }
    impl std::fmt::Debug for OwnO0RegisterNominalCallModel<'_> {
        fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            out.debug_struct("OwnO0RegisterNominalCallModel")
                .field("report", &self.report)
                .finish_non_exhaustive()
        }
    }
    impl OwnO0RegisterNominalCallModel<'_> {
        pub fn report(&self) -> &OwnO0NominalCallModelReport {
            &self.report
        }
        pub fn check_binding(&self, proof: &VerifiedProgram) -> Result<(), OwnO0Error> {
            let fresh = observe(&self.candidate, proof).map_err(OwnO0Error::BindingRejected)?;
            if fresh != self.report {
                return Err(OwnO0Error::BindingRejected(err(
                    "nominal pure register sealed report differs",
                )));
            }
            Ok(())
        }
    }
    pub fn model_experimental_own_o0_register_nominal_call(
        proof: &VerifiedProgram,
    ) -> Result<OwnO0RegisterNominalCallModel<'_>, OwnO0Error> {
        let candidate = Candidate::new_modes(proof, PacketMode::Register, LocalMode::Nominal)
            .map_err(OwnO0Error::RouteRejected)?;
        let report = observe(&candidate, proof).map_err(OwnO0Error::ModelRejected)?;
        Ok(OwnO0RegisterNominalCallModel { candidate, report })
    }

    #[cfg(all(test, feature = "own-o0-nominal-register-private"))]
    #[test]
    fn exact_normal_pure_register_nominal_model_rejects_same_result_paired_image_and_report() {
        let p = proof(register_tests::NOMINAL);
        let mut m = model_experimental_own_o0_register_nominal_call(&p).unwrap();
        m.report.hidden_store_events += 1;
        assert!(m.check_binding(&p).is_err());
        m.report.hidden_store_events -= 1;
        assert!(m.check_binding(&p).is_ok());
        let c = &mut m.candidate;
        let s = c
            .catalog
            .sites()
            .iter()
            .find(|s| s.wire_words == 6)
            .unwrap();
        let call = &c.frames[s.caller].calls[&(s.block, s.statement)];
        let range = c
            .ranges
            .iter()
            .find(|r| r.function.index() == s.caller)
            .unwrap();
        let at = range.start + call.opcode - 7;
        let f = c.catalog.frame(s.caller);
        let mut raw = c.text.bytes.clone();
        assert_eq!(&raw[at..at + 3], &[0x4c, 0x8b, 0x8d]);
        assert_eq!(
            &raw[at + 3..at + 7],
            &f.staging(5).unwrap().displacement().to_le_bytes()
        );
        raw[at + 3..at + 7].copy_from_slice(&f.staging(4).unwrap().displacement().to_le_bytes());
        c.text = Text::new(raw, 0).unwrap();
        c.image = image(&c.text).unwrap();
        assert_eq!(
            rable_semantics::model_linux_elf(&c.image, FUEL)
                .unwrap()
                .exit_arg,
            (-12345i64) as u64
        );
        assert!(m.check_binding(&p).is_err());
    }
}
#[cfg(feature = "own-o0-nominal-register-model")]
pub use register_model::{
    OwnO0RegisterNominalCallModel, model_experimental_own_o0_register_nominal_call,
};

#[cfg(feature = "own-o0-nominal-copy-locals-model")]
mod combined_model {
    use super::normal_model::OwnO0NominalCallModelReport;
    use super::*;
    use crate::o0::{
        asm::stack_copy::nominal_direct_signature_words,
        experimental::OwnO0Error,
        ordinary_nominal_source_model::{
            NominalSourceWords, model_experimental_own_o0_nominal_call_source,
        },
    };

    /// Source-selected ABI envelope, never a retry/fallback decision.
    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    pub enum NominalCopyPacketProfile {
        Register6,
        Stack13,
        Stack32,
    }
    impl NominalCopyPacketProfile {
        fn mode(self) -> PacketMode {
            match self {
                Self::Register6 => PacketMode::Register,
                Self::Stack13 => PacketMode::Narrow,
                Self::Stack32 => PacketMode::Wide,
            }
        }
    }

    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    struct Selection {
        profile: NominalCopyPacketProfile,
        largest_stored_signature_words: usize,
        largest_live_nominal_packet_words: usize,
    }
    fn select(proof: &VerifiedProgram) -> Result<Selection, String> {
        select_mode(proof, LocalMode::CopyLocals)
    }
    fn select_mode(proof: &VerifiedProgram, local_mode: LocalMode) -> Result<Selection, String> {
        // Original source signatures independently determine the one
        // admitted ABI envelope before any body emitter/linker is called.
        let mut largest_stored_signature_words = 0;
        for f in &proof.program().functions {
            largest_stored_signature_words =
                largest_stored_signature_words.max(nominal_direct_signature_words(f)?);
            for local in &f.locals {
                local_mode.shape(&local.ty)?;
            }
        }
        let source = model_experimental_own_o0_nominal_call_source(proof)
            .map_err(|why| format!("{why:?}"))?;
        let live_copy = source.source_trace().iter().any(|e| {
            matches!(
                e,
                Event::Assign {
                    value: Value::Record { .. } | Value::Array(..),
                    ..
                }
            )
        });
        if (local_mode == LocalMode::CopyLocals) != live_copy {
            return Err(err(
                "nominal model live original aggregate value/local mode differs",
            ));
        }
        let mut largest_live_nominal_packet_words = 0;
        let mut live_nominal = false;
        for call in source.calls() {
            let callee = proof
                .program()
                .functions
                .get(call.callee)
                .ok_or_else(|| err("nominal Copy-local source callee absent"))?;
            let words = usize::from(matches!(call.result.ty, Ty::Sum { .. }))
                + call.arguments.iter().map(|a| a.words.len()).sum::<usize>();
            if words != nominal_direct_signature_words(callee)? {
                return Err(err("nominal Copy-local live/source signature differs"));
            }
            if call
                .arguments
                .iter()
                .any(|a| matches!(a.ty, Ty::Sum { .. } | Ty::Enum { .. }))
                || matches!(call.result.ty, Ty::Sum { .. } | Ty::Enum { .. })
            {
                live_nominal = true;
                largest_live_nominal_packet_words = largest_live_nominal_packet_words.max(words);
            }
        }
        if !live_nominal {
            return Err(err("nominal Copy-local source lacks live nominal boundary"));
        }
        // A dead-only larger signature does not select a wider machine
        // route. No lower route is tried if this check rejects.
        let profile = match (
            largest_stored_signature_words,
            largest_live_nominal_packet_words,
        ) {
            (0..=6, 0..=6) => NominalCopyPacketProfile::Register6,
            (7..=13, 7..=13) => NominalCopyPacketProfile::Stack13,
            (14..=32, 14..=32) => NominalCopyPacketProfile::Stack32,
            _ => {
                return Err(err(
                    "nominal Copy-local stored/live packet envelope differs",
                ));
            }
        };
        Ok(Selection {
            profile,
            largest_stored_signature_words,
            largest_live_nominal_packet_words,
        })
    }

    /// Original interpreted aggregate-local value assignment after the
    /// independent CPU has matched its entire before/stage/after chronology.
    /// No physical memory addresses or executable data.
    #[derive(Clone, Debug, Eq, PartialEq)]
    pub struct NominalCopyLocalAssignment {
        pub activation: usize,
        pub function: usize,
        pub block: usize,
        pub statement: usize,
        pub destination: usize,
        pub source_value: NominalSourceWords,
    }
    fn aggregate_assignments(c: &Candidate<'_>) -> Result<Vec<NominalCopyLocalAssignment>, String> {
        let mut entries = BTreeMap::new();
        let mut assignments = vec![];
        for e in c.catalog.source_model().source_trace() {
            match e {
                Event::Enter { id, function, .. } => {
                    if entries.insert(*id, *function).is_some() {
                        return Err(err("nominal Copy-local duplicate source activation"));
                    }
                }
                Event::Assign {
                    id,
                    block,
                    statement,
                    value: value @ (Value::Record { .. } | Value::Array(..)),
                    ..
                } => {
                    let function = *entries
                        .get(id)
                        .ok_or_else(|| err("nominal Copy-local assignment activation absent"))?;
                    let f = c.catalog.frame(function).source();
                    let Some(Statement::Assign {
                        place: Place::Local(dest),
                        value: original,
                    }) = f
                        .blocks
                        .get(*block)
                        .and_then(|b| b.statements.get(*statement))
                    else {
                        return Err(err("nominal Copy-local original whole assignment absent"));
                    };
                    if !is_copy_aggregate(&original.ty)
                        || f.locals.get(*dest).is_none_or(|l| l.ty != original.ty)
                    {
                        return Err(err("nominal Copy-local assignment exact original type"));
                    }
                    assignments.push(NominalCopyLocalAssignment {
                        activation: *id,
                        function,
                        block: *block,
                        statement: *statement,
                        destination: *dest,
                        source_value: NominalSourceWords {
                            ty: original.ty.clone(),
                            words: bits(LocalMode::CopyLocals, &original.ty, value)?,
                        },
                    });
                }
                _ => {}
            }
        }
        if assignments.is_empty() {
            return Err(err(
                "nominal Copy-local no observed original aggregate assignment",
            ));
        }
        Ok(assignments)
    }

    #[derive(Clone, Debug, Eq, PartialEq)]
    pub struct OwnO0NominalCopyLocalModelReport {
        pub profile: NominalCopyPacketProfile,
        pub largest_stored_signature_words: usize,
        pub largest_live_nominal_packet_words: usize,
        pub matched: OwnO0NominalCallModelReport,
        pub local_assignments: Vec<NominalCopyLocalAssignment>,
    }
    fn observe(
        c: &Candidate<'_>,
        proof: &VerifiedProgram,
    ) -> Result<OwnO0NominalCopyLocalModelReport, String> {
        let plan = c.geometry(proof)?;
        let selection = select(proof)?;
        if c.mode != selection.profile.mode() || c.local_mode != LocalMode::CopyLocals {
            return Err(err(
                "nominal Copy-local held source-selected profile differs",
            ));
        }
        Ok(OwnO0NominalCopyLocalModelReport {
            profile: selection.profile,
            largest_stored_signature_words: selection.largest_stored_signature_words,
            largest_live_nominal_packet_words: selection.largest_live_nominal_packet_words,
            matched: match_profile(c, plan, selection.profile)?,
            local_assignments: aggregate_assignments(c)?,
        })
    }

    fn match_profile(
        c: &Candidate<'_>,
        mut plan: OrdinaryCopyPlan,
        profile: NominalCopyPacketProfile,
    ) -> Result<OwnO0NominalCallModelReport, String> {
        let (v, expected, traffic) = required(c, &mut plan)?;
        let (actual, stack_word_events) = match profile {
            NominalCopyPacketProfile::Register6 => (
                compare_register(&c.image, &plan, v, &expected, &traffic)?,
                0,
            ),
            NominalCopyPacketProfile::Stack13 | NominalCopyPacketProfile::Stack32 => {
                let actual = compare(&c.image, &plan, v, &expected, &traffic)?;
                (actual.ordinary, actual.stack_words.len())
            }
        };
        Ok(matched_summary(c, &actual, stack_word_events))
    }
    fn matched_summary(
        c: &Candidate<'_>,
        actual: &rable_semantics::OrdinaryCopyObservation,
        stack_word_events: usize,
    ) -> OwnO0NominalCallModelReport {
        let source = c.catalog.source_model();
        OwnO0NominalCallModelReport {
            result: source.source_result().clone(),
            calls: source.calls().to_vec(),
            machine_events: actual.events.len(),
            stack_word_events,
            hidden_store_events: actual
                .events
                .iter()
                .filter(|e| matches!(e, Actual::HiddenStore { .. }))
                .count(),
        }
    }

    /// Explicit opt-in model data only. It retains private machine bytes and
    /// original verification token for same-image replay, without exposing
    /// those bytes or providing publication/native/output authority.
    ///
    /// ```compile_fail
    /// use rable_codegen::{OwnO0NominalCopyLocalModel, OwnO0Route, publish_experimental_own_o0};
    /// fn cannot_publish(model: &OwnO0NominalCopyLocalModel<'_>, proof: &rable_logic::VerifiedProgram) {
    ///     let _ = publish_experimental_own_o0(model, proof, OwnO0Route::NominalSumCopy, std::path::Path::new(""));
    /// }
    /// ```
    pub struct OwnO0NominalCopyLocalModel<'p> {
        candidate: Candidate<'p>,
        report: OwnO0NominalCopyLocalModelReport,
    }
    impl std::fmt::Debug for OwnO0NominalCopyLocalModel<'_> {
        fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            out.debug_struct("OwnO0NominalCopyLocalModel")
                .field("report", &self.report)
                .finish_non_exhaustive()
        }
    }
    impl OwnO0NominalCopyLocalModel<'_> {
        pub fn report(&self) -> &OwnO0NominalCopyLocalModelReport {
            &self.report
        }
        pub fn check_binding(&self, proof: &VerifiedProgram) -> Result<(), OwnO0Error> {
            let fresh = observe(&self.candidate, proof).map_err(OwnO0Error::BindingRejected)?;
            if fresh != self.report {
                return Err(OwnO0Error::BindingRejected(err(
                    "nominal Copy-local sealed report differs",
                )));
            }
            Ok(())
        }
    }
    pub fn model_experimental_own_o0_nominal_copy_locals(
        proof: &VerifiedProgram,
    ) -> Result<OwnO0NominalCopyLocalModel<'_>, OwnO0Error> {
        let selection = select(proof).map_err(OwnO0Error::RouteRejected)?;
        let candidate =
            Candidate::new_modes(proof, selection.profile.mode(), LocalMode::CopyLocals)
                .map_err(OwnO0Error::RouteRejected)?;
        let report = observe(&candidate, proof).map_err(OwnO0Error::ModelRejected)?;
        Ok(OwnO0NominalCopyLocalModel { candidate, report })
    }

    #[cfg(feature = "own-o0-nominal-unified-model")]
    mod unified {
        use super::*;

        /// One original source-selected local and ABI capability. These
        /// variants cannot select a producer by failure or retry afterwards.
        #[derive(Clone, Copy, Debug, Eq, PartialEq)]
        pub enum UnifiedNominalModelRoute {
            PureRegister6,
            PureStack13,
            PureStack32,
            CopyLocalRegister6,
            CopyLocalStack13,
            CopyLocalStack32,
        }
        impl UnifiedNominalModelRoute {
            fn from_selection(local_mode: LocalMode, profile: NominalCopyPacketProfile) -> Self {
                match (local_mode, profile) {
                    (LocalMode::Nominal, NominalCopyPacketProfile::Register6) => {
                        Self::PureRegister6
                    }
                    (LocalMode::Nominal, NominalCopyPacketProfile::Stack13) => Self::PureStack13,
                    (LocalMode::Nominal, NominalCopyPacketProfile::Stack32) => Self::PureStack32,
                    (LocalMode::CopyLocals, NominalCopyPacketProfile::Register6) => {
                        Self::CopyLocalRegister6
                    }
                    (LocalMode::CopyLocals, NominalCopyPacketProfile::Stack13) => {
                        Self::CopyLocalStack13
                    }
                    (LocalMode::CopyLocals, NominalCopyPacketProfile::Stack32) => {
                        Self::CopyLocalStack32
                    }
                }
            }
        }

        fn classify(proof: &VerifiedProgram) -> Result<(LocalMode, Selection), String> {
            // Inspect *all* stored local declarations before trying any
            // model/candidate. A dead-only unsupported local rejects rather
            // than falling back to the pure route.
            let local_mode = if proof
                .program()
                .functions
                .iter()
                .flat_map(|f| &f.locals)
                .any(|l| is_copy_aggregate(&l.ty))
            {
                LocalMode::CopyLocals
            } else {
                LocalMode::Nominal
            };
            Ok((local_mode, select_mode(proof, local_mode)?))
        }

        #[derive(Clone, Debug, Eq, PartialEq)]
        pub struct OwnO0UnifiedNominalCallModelReport {
            pub route: UnifiedNominalModelRoute,
            pub largest_stored_signature_words: usize,
            pub largest_live_nominal_packet_words: usize,
            pub matched: OwnO0NominalCallModelReport,
            pub local_assignments: Vec<NominalCopyLocalAssignment>,
        }
        fn observe_unified(
            c: &Candidate<'_>,
            proof: &VerifiedProgram,
        ) -> Result<OwnO0UnifiedNominalCallModelReport, String> {
            let plan = c.geometry(proof)?;
            let (local_mode, selection) = classify(proof)?;
            if c.local_mode != local_mode || c.mode != selection.profile.mode() {
                return Err(err("nominal unified held source-selected profile differs"));
            }
            let matched = match_profile(c, plan, selection.profile)?;
            let local_assignments = match local_mode {
                LocalMode::Nominal => vec![],
                LocalMode::CopyLocals => aggregate_assignments(c)?,
            };
            Ok(OwnO0UnifiedNominalCallModelReport {
                route: UnifiedNominalModelRoute::from_selection(local_mode, selection.profile),
                largest_stored_signature_words: selection.largest_stored_signature_words,
                largest_live_nominal_packet_words: selection.largest_live_nominal_packet_words,
                matched,
                local_assignments,
            })
        }

        /// One original proof/source-selected private image and complete
        /// independent register/stack observation. Typed summary only.
        ///
        /// ```compile_fail
        /// use rable_codegen::{OwnO0UnifiedNominalCallModel, OwnO0Route, publish_experimental_own_o0};
        /// fn cannot_publish(model: &OwnO0UnifiedNominalCallModel<'_>, proof: &rable_logic::VerifiedProgram) {
        ///     let _ = publish_experimental_own_o0(model, proof, OwnO0Route::NominalSumCopy, std::path::Path::new(""));
        /// }
        /// ```
        pub struct OwnO0UnifiedNominalCallModel<'p> {
            candidate: Candidate<'p>,
            report: OwnO0UnifiedNominalCallModelReport,
        }
        impl std::fmt::Debug for OwnO0UnifiedNominalCallModel<'_> {
            fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                out.debug_struct("OwnO0UnifiedNominalCallModel")
                    .field("report", &self.report)
                    .finish_non_exhaustive()
            }
        }
        impl OwnO0UnifiedNominalCallModel<'_> {
            pub fn report(&self) -> &OwnO0UnifiedNominalCallModelReport {
                &self.report
            }
            pub fn check_binding(&self, proof: &VerifiedProgram) -> Result<(), OwnO0Error> {
                let fresh =
                    observe_unified(&self.candidate, proof).map_err(OwnO0Error::BindingRejected)?;
                if fresh != self.report {
                    return Err(OwnO0Error::BindingRejected(err(
                        "nominal unified sealed report differs",
                    )));
                }
                Ok(())
            }
        }
        pub fn model_experimental_own_o0_unified_nominal_call(
            proof: &VerifiedProgram,
        ) -> Result<OwnO0UnifiedNominalCallModel<'_>, OwnO0Error> {
            let (local_mode, selection) = classify(proof).map_err(OwnO0Error::RouteRejected)?;
            let candidate = Candidate::new_modes(proof, selection.profile.mode(), local_mode)
                .map_err(OwnO0Error::RouteRejected)?;
            let report = observe_unified(&candidate, proof).map_err(OwnO0Error::ModelRejected)?;
            Ok(OwnO0UnifiedNominalCallModel { candidate, report })
        }

        #[cfg(any(
            all(test, feature = "own-o0-nominal-unified-held-private"),
            feature = "own-o0-nominal-unified-held-model"
        ))]
        mod held {
            use super::*;

            /// Exact structural geometry/probe identity without deriving
            /// expected values from observed machine data, or altering the
            /// independent CPU's existing public geometry structures.
            fn same_result(a: &OrdinaryCopyResult, b: &OrdinaryCopyResult) -> bool {
                match (a, b) {
                    (OrdinaryCopyResult::Scalar(x), OrdinaryCopyResult::Scalar(y)) => x == y,
                    (
                        OrdinaryCopyResult::Hidden {
                            pointer: p,
                            words: x,
                        },
                        OrdinaryCopyResult::Hidden {
                            pointer: q,
                            words: y,
                        },
                    ) => p == q && x == y,
                    _ => false,
                }
            }
            fn same_plan(a: &OrdinaryCopyPlan, b: &OrdinaryCopyPlan) -> bool {
                a.root == b.root
                    && a.frames.len() == b.frames.len()
                    && a.frames.iter().zip(&b.frames).all(|(a, b)| {
                        a.id == b.id
                            && a.start == b.start
                            && a.end == b.end
                            && a.frame_bytes == b.frame_bytes
                            && a.local_words == b.local_words
                            && a.params == b.params
                            && same_result(&a.result, &b.result)
                            && a.ingress_end == b.ingress_end
                            && a.blocks == b.blocks
                            && a.local_writes == b.local_writes
                            && a.hidden_stores == b.hidden_stores
                            && a.returns == b.returns
                    })
                    && a.sites.len() == b.sites.len()
                    && a.sites.iter().zip(&b.sites).all(|(a, b)| {
                        a.ordinal == b.ordinal
                            && a.caller == b.caller
                            && a.callee == b.callee
                            && a.offset == b.offset
                            && a.stage == b.stage
                            && a.hidden_base == b.hidden_base
                            && a.destinations == b.destinations
                            && a.commit_end == b.commit_end
                    })
                    && a.probes.len() == b.probes.len()
                    && a.probes.iter().zip(&b.probes).all(|(a, b)| {
                        a.activation == b.activation
                            && a.function == b.function
                            && a.offset == b.offset
                            && a.slots == b.slots
                            && a.rax == b.rax
                    })
            }

            // Preserve full independently observed metadata and chronology,
            // never flatten a register result into a synthetic Stack32 one.
            #[derive(Debug, Eq, PartialEq)]
            enum Observed {
                Register(rable_semantics::OrdinaryCopyObservation),
                Stack(rable_semantics::OrdinaryStackCopyObservation),
            }
            impl Observed {
                fn ordinary(&self) -> &rable_semantics::OrdinaryCopyObservation {
                    match self {
                        Self::Register(o) => o,
                        Self::Stack(o) => &o.ordinary,
                    }
                }
                fn stack_count(&self) -> usize {
                    match self {
                        Self::Register(_) => 0,
                        Self::Stack(o) => o.stack_words.len(),
                    }
                }
            }
            struct Evidence {
                plan: OrdinaryCopyPlan,
                full: u64,
                source_trace: Vec<Event>,
                expected: Vec<Actual>,
                expected_stack: Vec<OrdinaryStackWord>,
                observed: Observed,
                report: OwnO0UnifiedNominalCallModelReport,
            }
            impl Evidence {
                fn same(&self, fresh: &Self) -> bool {
                    same_plan(&self.plan, &fresh.plan)
                        && self.full == fresh.full
                        && self.source_trace == fresh.source_trace
                        && self.expected == fresh.expected
                        && self.expected_stack == fresh.expected_stack
                        && self.observed == fresh.observed
                        && self.report == fresh.report
                }
            }

            fn evaluate(
                c: &Candidate<'_>,
                proof: &VerifiedProgram,
                held_image: &[u8],
            ) -> Result<Evidence, String> {
                if c.image != held_image {
                    return Err(err("nominal held candidate/image differs"));
                }
                // Existing exact geometry verifies the retained emitted
                // text/ELF readback and original proof; only the held image
                // below is supplied to the independent CPU. No body
                // emitter, fresh candidate or linker is called.
                let mut plan = c.geometry(proof)?;
                let (local_mode, selection) = classify(proof)?;
                if c.local_mode != local_mode || c.mode != selection.profile.mode() {
                    return Err(err("nominal held selected original profile differs"));
                }
                let (full, expected, expected_stack) = required(c, &mut plan)?;
                let observed =
                    match selection.profile {
                        NominalCopyPacketProfile::Register6 => Observed::Register(
                            compare_register(held_image, &plan, full, &expected, &expected_stack)?,
                        ),
                        NominalCopyPacketProfile::Stack13 | NominalCopyPacketProfile::Stack32 => {
                            Observed::Stack(compare(
                                held_image,
                                &plan,
                                full,
                                &expected,
                                &expected_stack,
                            )?)
                        }
                    };
                let report = OwnO0UnifiedNominalCallModelReport {
                    route: UnifiedNominalModelRoute::from_selection(local_mode, selection.profile),
                    largest_stored_signature_words: selection.largest_stored_signature_words,
                    largest_live_nominal_packet_words: selection.largest_live_nominal_packet_words,
                    matched: matched_summary(c, observed.ordinary(), observed.stack_count()),
                    local_assignments: match local_mode {
                        LocalMode::Nominal => vec![],
                        LocalMode::CopyLocals => aggregate_assignments(c)?,
                    },
                };
                Ok(Evidence {
                    plan,
                    full,
                    source_trace: c.catalog.source_model().source_trace().to_vec(),
                    expected,
                    expected_stack,
                    observed,
                    report,
                })
            }

            /// Private exact held artifact, deliberately no byte/path
            /// accessors or publication interfaces. Initial image and all
            /// evidence are captured once against the original proof.
            struct Held<'p> {
                proof: &'p VerifiedProgram,
                candidate: Candidate<'p>,
                sealed_image: Vec<u8>,
                evidence: Evidence,
            }
            impl<'p> Held<'p> {
                fn capture(proof: &'p VerifiedProgram) -> Result<Self, OwnO0Error> {
                    let (local_mode, selection) =
                        classify(proof).map_err(OwnO0Error::RouteRejected)?;
                    let candidate =
                        Candidate::new_modes(proof, selection.profile.mode(), local_mode)
                            .map_err(OwnO0Error::RouteRejected)?;
                    let sealed_image = candidate.image.clone();
                    let evidence = evaluate(&candidate, proof, &sealed_image)
                        .map_err(OwnO0Error::ModelRejected)?;
                    Ok(Self {
                        proof,
                        candidate,
                        sealed_image,
                        evidence,
                    })
                }
                fn replay(&self, proof: &VerifiedProgram) -> Result<(), String> {
                    if !std::ptr::eq(self.proof, proof) || self.candidate.image != self.sealed_image
                    {
                        return Err(err("nominal held original proof/image seal differs"));
                    }
                    let fresh = evaluate(&self.candidate, proof, &self.sealed_image)?;
                    if !self.evidence.same(&fresh) {
                        return Err(err(
                            "nominal held exact source/CPU/geometry/report evidence differs",
                        ));
                    }
                    Ok(())
                }
            }

            #[cfg(feature = "own-o0-nominal-nonexec-publication")]
            mod nonexec_publication {
                include!("nominal_nonexecuting.rs");
            }
            #[cfg(feature = "own-o0-nominal-mixed-build-output")]
            pub use nonexec_publication::{
                OwnO0MixedBuildArtifact, prepare_experimental_own_o0_mixed_build,
            };
            #[cfg(feature = "own-o0-nominal-build-output")]
            pub use nonexec_publication::{
                OwnO0NominalBuildArtifact, prepare_experimental_own_o0_nominal_build,
            };
            #[cfg(feature = "own-o0-nominal-nonexec-publication")]
            pub use nonexec_publication::{
                OwnO0NominalNonexecutingArtifact, OwnO0NominalOutputDirectory,
                prepare_experimental_own_o0_nominal_nonexecuting,
            };

            // The original ordinary Build checks entry and emits an executable
            // (rable-cli/main.rs, check_entry/build). Native run is separate.
            // This test-only gate is deliberately NOT that Build contract:
            // it can install only non-executable 0600 data in an owned fixture.
            #[cfg(all(test, feature = "own-o0-nominal-publication-metadata"))]
            mod publication_metadata {
                use super::*;
                use std::{
                    fs::{self, File, Metadata, OpenOptions},
                    io::Write,
                    os::unix::fs::{FileExt, MetadataExt, OpenOptionsExt, PermissionsExt},
                    path::{Component, Path, PathBuf},
                };

                type Check = Result<(), String>;
                fn io(e: std::io::Error) -> String {
                    e.to_string()
                }
                fn same_inode(a: &Metadata, b: &Metadata) -> bool {
                    a.dev() == b.dev() && a.ino() == b.ino()
                }
                fn exact_directory(held: &File, name: &Path) -> Check {
                    let a = held.metadata().map_err(io)?;
                    let b = fs::symlink_metadata(name).map_err(io)?;
                    if !a.is_dir()
                        || !b.is_dir()
                        || !same_inode(&a, &b)
                        || a.mode() & 0o7777 != 0o700
                        || b.mode() != a.mode()
                    {
                        return Err("fixture directory identity or mode differs".into());
                    }
                    Ok(())
                }
                fn exact_file(
                    held: &File,
                    name: &Path,
                    expected: &[u8],
                    mode: Option<u32>,
                ) -> Check {
                    let check = || -> Check {
                        let a = held.metadata().map_err(io)?;
                        let b = fs::symlink_metadata(name).map_err(io)?;
                        if !a.is_file()
                            || !b.is_file()
                            || !same_inode(&a, &b)
                            || a.nlink() != 1
                            || b.nlink() != 1
                            || a.len() != expected.len() as u64
                            || b.len() != a.len()
                            || b.mode() != a.mode()
                            || mode.is_some_and(|m| a.mode() & 0o7777 != m)
                        {
                            return Err("fixture file identity, extent or mode differs".into());
                        }
                        Ok(())
                    };
                    check()?;
                    let mut readback = vec![0; expected.len()];
                    held.read_exact_at(&mut readback, 0).map_err(io)?;
                    if readback != expected {
                        return Err("fixture file bytes differ".into());
                    }
                    check()
                }
                struct SourceSeal {
                    path: PathBuf,
                    file: File,
                    bytes: Vec<u8>,
                }
                impl SourceSeal {
                    fn capture(
                        dir: &tempfile::TempDir,
                        proof: &VerifiedProgram,
                    ) -> Result<Self, String> {
                        let path = dir.path().join("source.rb");
                        let file = File::open(&path).map_err(io)?;
                        let bytes = fs::read(&path).map_err(io)?;
                        let seal = Self { path, file, bytes };
                        seal.check(proof)?;
                        Ok(seal)
                    }
                    fn check(&self, proof: &VerifiedProgram) -> Check {
                        exact_file(&self.file, &self.path, &self.bytes, None)?;
                        let text = std::str::from_utf8(&self.bytes).map_err(|e| e.to_string())?;
                        let syntax = rable_syntax::parse(text)
                            .map_err(|e| format!("fixture source syntax: {e:?}"))?;
                        let lower = rable_mir::lower(&syntax)
                            .map_err(|e| format!("fixture source MIR: {e:?}"))?;
                        if &lower != proof.program() {
                            return Err("fixture source/proof differs".into());
                        }
                        Ok(())
                    }
                }
                fn original_entry(proof: &VerifiedProgram) -> Check {
                    let f = proof
                        .program()
                        .functions
                        .iter()
                        .find(|f| f.name == "main")
                        .ok_or("native entry requires fn main()")?;
                    if !f.params.is_empty() {
                        return Err("native main must have no parameters".into());
                    }
                    if !f.ret.is_integer() && !matches!(f.ret, Ty::Bool | Ty::Unit) {
                        return Err(
                            "native main must return a fixed-width integer, bool, or ()".into()
                        );
                    }
                    if !f
                        .requires
                        .iter()
                        .all(|e| matches!(e.kind, ExprKind::Bool(true)))
                    {
                        return Err(
                            "native main has no caller: omit requires or use literal true".into(),
                        );
                    }
                    Ok(())
                }
                fn absent(name: &Path) -> Check {
                    match fs::symlink_metadata(name) {
                        Ok(_) => Err("fixture destination already exists".into()),
                        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
                        Err(e) => Err(io(e)),
                    }
                }
                // No general publisher: all paths are under the supplied test
                // TempDir; the controlled hook is used only for prelink negatives.
                // Same-parent link is atomic/no-clobber. The owned fixture has no
                // concurrent untrusted filesystem actors; this is not a general
                // race-free arbitrary-path publication claim.
                fn install(
                    dir: &tempfile::TempDir,
                    source: &SourceSeal,
                    held: &Held<'_>,
                    proof: &VerifiedProgram,
                    route: UnifiedNominalModelRoute,
                    name: &Path,
                    before_final_check: impl FnOnce(&Path, &Path),
                ) -> Check {
                    original_entry(proof)?;
                    held.replay(proof)?;
                    if route != held.evidence.report.route {
                        return Err("fixture route differs".into());
                    }
                    let parent = File::open(dir.path()).map_err(io)?;
                    exact_directory(&parent, dir.path())?;
                    if source.path != dir.path().join("source.rb") {
                        return Err("foreign fixture source".into());
                    }
                    source.check(proof)?;
                    if !matches!(
                        name.components().collect::<Vec<_>>().as_slice(),
                        [Component::Normal(_)]
                    ) {
                        return Err("fixture destination must be one filename".into());
                    }
                    let output = dir.path().join(name);
                    absent(&output)?;
                    let stage = tempfile::Builder::new()
                        .prefix(".nominal-model-0600-")
                        .permissions(fs::Permissions::from_mode(0o700))
                        .tempdir_in(dir.path())
                        .map_err(io)?;
                    fs::set_permissions(stage.path(), fs::Permissions::from_mode(0o700))
                        .map_err(io)?;
                    let stage_dir = File::open(stage.path()).map_err(io)?;
                    let path = stage.path().join("image");
                    let mut file = OpenOptions::new()
                        .read(true)
                        .write(true)
                        .create_new(true)
                        .mode(0o600)
                        .open(&path)
                        .map_err(io)?;
                    file.set_permissions(fs::Permissions::from_mode(0o600))
                        .map_err(io)?;
                    file.write_all(&held.sealed_image)
                        .and_then(|_| file.flush())
                        .map_err(io)?;
                    let stage_check = || -> Check {
                        exact_directory(&parent, dir.path())?;
                        exact_directory(&stage_dir, stage.path())?;
                        exact_file(&file, &path, &held.sealed_image, Some(0o600))
                    };
                    stage_check()?;
                    before_final_check(&path, &output);
                    source.check(proof)?;
                    held.replay(proof)?;
                    stage_check()?;
                    // No chmod to executable, run, re-emit or fallback. Do
                    // not remove/replace a late occupant; only the private
                    // staging name is cleaned up by TempDir on return.
                    fs::hard_link(&path, &output).map_err(|e| format!("fixture link: {e}"))?;
                    Ok(())
                }
                fn fixture(src: &str, p: &VerifiedProgram) -> (tempfile::TempDir, SourceSeal) {
                    let dir = tempfile::tempdir().unwrap();
                    fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o700)).unwrap();
                    fs::write(dir.path().join("source.rb"), src).unwrap();
                    let seal = SourceSeal::capture(&dir, p).unwrap();
                    (dir, seal)
                }
                #[test]
                fn exact_six_original_held_nominal_nonexecuting_fixture_metadata() {
                    for (src, route, full, stack) in [
                        (
                            register_tests::NOMINAL.to_owned(),
                            UnifiedNominalModelRoute::PureRegister6,
                            (-12345i64) as u64,
                            0,
                        ),
                        (
                            SOURCE.to_owned(),
                            UnifiedNominalModelRoute::PureStack13,
                            42,
                            6,
                        ),
                        (
                            wide_tests::source(32, -12345),
                            UnifiedNominalModelRoute::PureStack32,
                            (-12345i64) as u64,
                            52,
                        ),
                        (
                            register_tests::mixed(),
                            UnifiedNominalModelRoute::CopyLocalRegister6,
                            (-32768i64) as u64,
                            0,
                        ),
                        (
                            copy_local_tests::MIXED.to_owned(),
                            UnifiedNominalModelRoute::CopyLocalStack13,
                            (-32768i64) as u64,
                            6,
                        ),
                        (
                            copy_local_tests::wide_source(),
                            UnifiedNominalModelRoute::CopyLocalStack32,
                            (-12345i64) as u64,
                            52,
                        ),
                    ] {
                        let p = proof(&src);
                        let h = Held::capture(&p).unwrap();
                        let (dir, seal) = fixture(&src, &p);
                        let source_meta = seal.file.metadata().unwrap();
                        let original_stage = std::cell::Cell::new(None);
                        install(
                            &dir,
                            &seal,
                            &h,
                            &p,
                            route,
                            Path::new("image.data"),
                            |stage, output| {
                                assert!(!output.exists());
                                let meta = fs::symlink_metadata(stage).unwrap();
                                assert_eq!(meta.mode() & 0o7777, 0o600);
                                assert_eq!(meta.nlink(), 1);
                                assert_eq!(
                                    fs::symlink_metadata(stage.parent().unwrap())
                                        .unwrap()
                                        .mode()
                                        & 0o7777,
                                    0o700
                                );
                                assert_eq!(stage.parent().unwrap().parent().unwrap(), dir.path());
                                original_stage.set(Some((meta.dev(), meta.ino())));
                            },
                        )
                        .unwrap();
                        let out = dir.path().join("image.data");
                        let meta = fs::symlink_metadata(&out).unwrap();
                        assert_eq!(Some((meta.dev(), meta.ino())), original_stage.get());
                        assert_eq!(meta.nlink(), 1);
                        assert_eq!(meta.mode() & 0o7777, 0o600);
                        assert_eq!(fs::read(&out).unwrap(), h.sealed_image);
                        assert_eq!(h.evidence.full, full);
                        assert_eq!(h.evidence.observed.stack_count(), stack);
                        assert!(same_inode(
                            &source_meta,
                            &fs::symlink_metadata(&seal.path).unwrap()
                        ));
                        assert_eq!(fs::read(&seal.path).unwrap(), seal.bytes);
                        assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 2);
                    }
                }
                #[test]
                fn exact_nominal_fixture_refuses_detached_source_route_alias_and_occupants() {
                    let src = register_tests::NOMINAL;
                    let p = proof(src);
                    let h = Held::capture(&p).unwrap();
                    let (dir, seal) = fixture(src, &p);
                    let route = h.evidence.report.route;
                    let no_hook = |_: &Path, _: &Path| panic!("rejected before staging");
                    assert!(
                        install(
                            &dir,
                            &seal,
                            &h,
                            &proof(src),
                            route,
                            Path::new("out"),
                            no_hook
                        )
                        .is_err()
                    );
                    assert!(
                        install(
                            &dir,
                            &seal,
                            &h,
                            &p,
                            UnifiedNominalModelRoute::PureStack13,
                            Path::new("out"),
                            no_hook
                        )
                        .is_err()
                    );
                    assert!(seal.check(&proof(SOURCE)).is_err());
                    for name in ["source.rb", "./source.rb", "../out", "sub/out", "."] {
                        assert!(
                            install(&dir, &seal, &h, &p, route, Path::new(name), no_hook).is_err()
                        );
                    }
                    let existing = dir.path().join("existing");
                    fs::write(&existing, b"original").unwrap();
                    let symlink = dir.path().join("dangling");
                    std::os::unix::fs::symlink("missing", &symlink).unwrap();
                    fs::create_dir(dir.path().join("directory")).unwrap();
                    for name in ["existing", "dangling", "directory"] {
                        assert!(
                            install(&dir, &seal, &h, &p, route, Path::new(name), no_hook).is_err()
                        );
                    }
                    assert_eq!(fs::read(&existing).unwrap(), b"original");
                    assert_eq!(fs::read_link(&symlink).unwrap(), Path::new("missing"));
                    assert!(dir.path().join("directory").is_dir());
                    let out = dir.path().join("late");
                    assert!(
                        install(&dir, &seal, &h, &p, route, Path::new("late"), |_, dest| {
                            fs::write(dest, b"late").unwrap()
                        })
                        .unwrap_err()
                        .contains("fixture link")
                    );
                    assert_eq!(fs::read(&out).unwrap(), b"late");
                    let alias = dir.path().join("alias");
                    fs::hard_link(&seal.path, &alias).unwrap();
                    assert!(
                        install(&dir, &seal, &h, &p, route, Path::new("alias"), no_hook).is_err()
                    );
                    assert_eq!(fs::read(&alias).unwrap(), seal.bytes);
                    assert_eq!(fs::read(&seal.path).unwrap(), seal.bytes);
                    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 6);
                }
                #[test]
                fn exact_nominal_fixture_refuses_stage_bytes_identity_mode_and_source_changes() {
                    let src = register_tests::NOMINAL;
                    let p = proof(src);
                    let mut h = Held::capture(&p).unwrap();
                    let (dir, seal) = fixture(src, &p);
                    h.sealed_image[0] ^= 1;
                    let bad = install(
                        &dir,
                        &seal,
                        &h,
                        &p,
                        h.evidence.report.route,
                        Path::new("out"),
                        |_, _| panic!("corrupt held image reached staging"),
                    );
                    assert!(
                        bad.unwrap_err()
                            .contains("original proof/image seal differs")
                    );
                    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 1);
                    h.sealed_image[0] ^= 1;
                    let route = h.evidence.report.route;
                    for case in 0..8 {
                        let (dir, seal) = fixture(src, &p);
                        let reached = std::cell::Cell::new(false);
                        let result =
                            install(&dir, &seal, &h, &p, route, Path::new("out"), |stage, _| {
                                reached.set(true);
                                match case {
                                    0 => {
                                        let mut bytes = fs::read(stage).unwrap();
                                        bytes[0] ^= 1;
                                        fs::write(stage, bytes).unwrap();
                                    }
                                    1 => {
                                        let bytes = fs::read(stage).unwrap();
                                        fs::remove_file(stage).unwrap();
                                        fs::write(stage, bytes).unwrap();
                                        fs::set_permissions(
                                            stage,
                                            fs::Permissions::from_mode(0o600),
                                        )
                                        .unwrap();
                                    }
                                    2 => {
                                        fs::remove_file(stage).unwrap();
                                        std::os::unix::fs::symlink(&seal.path, stage).unwrap();
                                    }
                                    3 => {
                                        fs::set_permissions(
                                            stage,
                                            fs::Permissions::from_mode(0o400),
                                        )
                                        .unwrap();
                                    }
                                    4 => {
                                        fs::hard_link(stage, stage.with_file_name("alias"))
                                            .unwrap();
                                    }
                                    5 => {
                                        fs::write(&seal.path, b"different source").unwrap();
                                    }
                                    6 => {
                                        fs::remove_file(&seal.path).unwrap();
                                        fs::write(&seal.path, &seal.bytes).unwrap();
                                    }
                                    7 => {
                                        fs::set_permissions(
                                            stage.parent().unwrap(),
                                            fs::Permissions::from_mode(0o750),
                                        )
                                        .unwrap();
                                    }
                                    _ => unreachable!(),
                                }
                            });
                        assert!(reached.get(), "prelink hook not reached: case {case}");
                        let expected = match case {
                            0 => "fixture file bytes differ",
                            7 => "fixture directory identity or mode differs",
                            _ => "fixture file identity, extent or mode differs",
                        };
                        assert!(
                            result.unwrap_err().contains(expected),
                            "case {case}: {expected}"
                        );
                        assert!(!dir.path().join("out").exists());
                        assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 1);
                    }
                }
            }

            /// A sealed, model-only nominal call observation over one retained image.
            /// Replay uses the original proof and independent source/CPU evidence;
            /// it never emits another candidate. The report is the only public data.
            ///
            /// ```compile_fail
            /// use rable_codegen::{OwnO0UnifiedNominalHeldModel, OwnO0Route, publish_experimental_own_o0};
            /// fn cannot_publish(model: &OwnO0UnifiedNominalHeldModel<'_>, proof: &rable_logic::VerifiedProgram) {
            ///     let _ = publish_experimental_own_o0(model, proof, OwnO0Route::NominalSumCopy, std::path::Path::new(""));
            /// }
            /// ```
            #[cfg(feature = "own-o0-nominal-unified-held-model")]
            pub struct OwnO0UnifiedNominalHeldModel<'p> {
                held: Held<'p>,
            }
            #[cfg(feature = "own-o0-nominal-unified-held-model")]
            impl std::fmt::Debug for OwnO0UnifiedNominalHeldModel<'_> {
                fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                    out.debug_struct("OwnO0UnifiedNominalHeldModel")
                        .field("report", self.report())
                        .finish_non_exhaustive()
                }
            }
            #[cfg(feature = "own-o0-nominal-unified-held-model")]
            impl OwnO0UnifiedNominalHeldModel<'_> {
                pub fn report(&self) -> &OwnO0UnifiedNominalCallModelReport {
                    &self.held.evidence.report
                }
                pub fn check_binding(&self, proof: &VerifiedProgram) -> Result<(), OwnO0Error> {
                    self.held.replay(proof).map_err(OwnO0Error::BindingRejected)
                }
            }
            #[cfg(feature = "own-o0-nominal-unified-held-model")]
            pub fn model_experimental_own_o0_unified_nominal_held(
                proof: &VerifiedProgram,
            ) -> Result<OwnO0UnifiedNominalHeldModel<'_>, OwnO0Error> {
                Ok(OwnO0UnifiedNominalHeldModel {
                    held: Held::capture(proof)?,
                })
            }

            #[cfg(feature = "own-o0-nominal-unified-held-private")]
            #[test]
            fn exact_original_unified_six_profiles_capture_and_replay_held_cpu_source_and_geometry()
            {
                for (src, route, full, stack) in [
                    (
                        register_tests::NOMINAL.to_owned(),
                        UnifiedNominalModelRoute::PureRegister6,
                        (-12345i64) as u64,
                        0,
                    ),
                    (
                        SOURCE.to_owned(),
                        UnifiedNominalModelRoute::PureStack13,
                        42,
                        6,
                    ),
                    (
                        wide_tests::source(32, -12345),
                        UnifiedNominalModelRoute::PureStack32,
                        (-12345i64) as u64,
                        52,
                    ),
                    (
                        register_tests::mixed(),
                        UnifiedNominalModelRoute::CopyLocalRegister6,
                        (-32768i64) as u64,
                        0,
                    ),
                    (
                        copy_local_tests::MIXED.to_owned(),
                        UnifiedNominalModelRoute::CopyLocalStack13,
                        (-32768i64) as u64,
                        6,
                    ),
                    (
                        copy_local_tests::wide_source(),
                        UnifiedNominalModelRoute::CopyLocalStack32,
                        (-12345i64) as u64,
                        52,
                    ),
                ] {
                    let p = proof(&src);
                    let h = Held::capture(&p).unwrap();
                    assert_eq!(h.evidence.report.route, route);
                    assert_eq!(h.evidence.full, full);
                    assert_eq!(h.evidence.observed.ordinary().elf.exit_arg, full);
                    assert_eq!(h.evidence.observed.stack_count(), stack);
                    assert_eq!(h.evidence.observed.ordinary().events, h.evidence.expected);
                    assert_eq!(
                        h.evidence.source_trace,
                        h.candidate.catalog.source_model().source_trace()
                    );
                    assert_eq!(h.sealed_image, h.candidate.image);
                    // Existing normal summary over *that same candidate*,
                    // not a separately linked equivalent image.
                    assert_eq!(
                        h.evidence.report,
                        observe_unified(&h.candidate, &p).unwrap()
                    );
                    h.replay(&p).unwrap();
                    assert!(h.replay(&proof(&src)).is_err());
                }
            }

            #[cfg(feature = "own-o0-nominal-unified-held-private")]
            #[test]
            fn exact_unified_held_replay_rejects_byte_source_geometry_report_and_cpu_history_changes()
             {
                let p = proof(copy_local_tests::MIXED);
                let mut h = Held::capture(&p).unwrap();
                h.sealed_image[0] ^= 1;
                assert!(h.replay(&p).is_err());
                h.sealed_image[0] ^= 1;
                let event = h.evidence.source_trace.pop().unwrap();
                assert!(h.replay(&p).is_err());
                h.evidence.source_trace.push(event);
                let event = h.evidence.expected.pop().unwrap();
                assert!(h.replay(&p).is_err());
                h.evidence.expected.push(event);
                let stack = h.evidence.expected_stack.pop().unwrap();
                assert!(h.replay(&p).is_err());
                h.evidence.expected_stack.push(stack);
                h.evidence.plan.probes[0].offset += 1;
                assert!(h.replay(&p).is_err());
                h.evidence.plan.probes[0].offset -= 1;
                h.evidence.plan.frames[0].local_words += 1;
                assert!(h.replay(&p).is_err());
                h.evidence.plan.frames[0].local_words -= 1;
                h.evidence.plan.sites[0].offset += 1;
                assert!(h.replay(&p).is_err());
                h.evidence.plan.sites[0].offset -= 1;
                h.evidence.report.local_assignments[0].source_value.words[0] ^= 1;
                assert!(h.replay(&p).is_err());
                h.evidence.report.local_assignments[0].source_value.words[0] ^= 1;
                h.evidence.report.route = UnifiedNominalModelRoute::CopyLocalRegister6;
                assert!(h.replay(&p).is_err());
                h.evidence.report.route = UnifiedNominalModelRoute::CopyLocalStack13;
                let Observed::Stack(o) = &mut h.evidence.observed else {
                    panic!("expected stack actual evidence")
                };
                o.ordinary.elf.instructions += 1;
                assert!(h.replay(&p).is_err());
                let Observed::Stack(o) = &mut h.evidence.observed else {
                    unreachable!()
                };
                o.ordinary.elf.instructions -= 1;
                let event = o.ordinary.events.pop().unwrap();
                assert!(h.replay(&p).is_err());
                let Observed::Stack(o) = &mut h.evidence.observed else {
                    unreachable!()
                };
                o.ordinary.events.push(event);
                let stack = o.stack_words.pop().unwrap();
                assert!(h.replay(&p).is_err());
                let Observed::Stack(o) = &mut h.evidence.observed else {
                    unreachable!()
                };
                o.stack_words.push(stack);
                h.replay(&p).unwrap();

                // Different original source with same full result produces
                // a different actual emitted body; replacing candidate text
                // and image together does not replace the original seal.
                let other = proof(&copy_local_tests::MIXED.replace("peer:19", "peer:23"));
                let alien = Held::capture(&other).unwrap();
                assert_eq!(alien.evidence.full, h.evidence.full);
                assert_ne!(alien.sealed_image, h.sealed_image);
                let original_text = h.candidate.text.bytes.clone();
                h.candidate.text = Text::new(alien.candidate.text.bytes.clone(), 0).unwrap();
                h.candidate.image = alien.sealed_image.clone();
                assert!(h.replay(&p).is_err());
                h.candidate.text = Text::new(original_text, 0).unwrap();
                h.candidate.image = h.sealed_image.clone();
                h.replay(&p).unwrap();
            }

            #[cfg(feature = "own-o0-nominal-unified-held-private")]
            #[test]
            fn exact_unified_held_paired_register_and_peer_machine_mutations_same_full_result_reject()
             {
                let p = proof(register_tests::NOMINAL);
                let mut h = Held::capture(&p).unwrap();
                let c = &mut h.candidate;
                let s = c
                    .catalog
                    .sites()
                    .iter()
                    .find(|s| s.wire_words == 6)
                    .unwrap();
                let call = &c.frames[s.caller].calls[&(s.block, s.statement)];
                let range = c
                    .ranges
                    .iter()
                    .find(|r| r.function.index() == s.caller)
                    .unwrap();
                let at = range.start + call.opcode - 7;
                let f = c.catalog.frame(s.caller);
                let mut raw = c.text.bytes.clone();
                assert_eq!(&raw[at..at + 3], &[0x4c, 0x8b, 0x8d]);
                assert_eq!(
                    &raw[at + 3..at + 7],
                    &f.staging(5).unwrap().displacement().to_le_bytes()
                );
                raw[at + 3..at + 7]
                    .copy_from_slice(&f.staging(4).unwrap().displacement().to_le_bytes());
                c.text = Text::new(raw, 0).unwrap();
                c.image = image(&c.text).unwrap();
                // Deliberately change both image and seal: independent
                // exact source/CPU chronology must still reject.
                h.sealed_image = c.image.clone();
                assert_eq!(
                    rable_semantics::model_linux_elf(&h.sealed_image, FUEL)
                        .unwrap()
                        .exit_arg,
                    h.evidence.full
                );
                assert_eq!(h.candidate.image, h.sealed_image);
                assert!(h.candidate.geometry(&p).is_ok());
                assert!(evaluate(&h.candidate, &p, &h.sealed_image).is_err());
                assert!(h.replay(&p).is_err());

                let p = proof(copy_local_tests::MIXED);
                let mut h = Held::capture(&p).unwrap();
                let c = &mut h.candidate;
                let (id, block, statement) = p
                    .program()
                    .functions
                    .iter()
                    .enumerate()
                    .find_map(|(id, f)| {
                        f.blocks.iter().enumerate().find_map(|(block, b)| {
                            b.statements.iter().enumerate().find_map(|(i, s)| {
                                matches!(
                                    s,
                                    Statement::Assign {
                                        value: Expr {
                                            kind: ExprKind::Local(_),
                                            ty: Ty::Record { .. }
                                        },
                                        ..
                                    }
                                )
                                .then_some((id, block, i))
                            })
                        })
                    })
                    .unwrap();
                let stage = &c.frames[id].assigns[&(block, statement)];
                assert_eq!(stage.slots.len(), 2);
                let range = c.ranges.iter().find(|r| r.function.index() == id).unwrap();
                let at = range.start + stage.end + 14;
                let mut raw = c.text.bytes.clone();
                assert_eq!(&raw[at..at + 3], &[0x48, 0x8b, 0x85]);
                assert_eq!(
                    &raw[at + 3..at + 7],
                    &stage.slots[1].displacement().to_le_bytes()
                );
                raw[at + 3..at + 7].copy_from_slice(&stage.slots[0].displacement().to_le_bytes());
                c.text = Text::new(raw, 0).unwrap();
                c.image = image(&c.text).unwrap();
                h.sealed_image = c.image.clone();
                assert_eq!(
                    rable_semantics::model_linux_elf(&h.sealed_image, FUEL)
                        .unwrap()
                        .exit_arg,
                    h.evidence.full
                );
                assert_eq!(h.candidate.image, h.sealed_image);
                assert!(h.candidate.geometry(&p).is_ok());
                assert!(evaluate(&h.candidate, &p, &h.sealed_image).is_err());
                assert!(h.replay(&p).is_err());
            }
        }

        #[cfg(feature = "own-o0-nominal-mixed-build-output")]
        pub use held::{OwnO0MixedBuildArtifact, prepare_experimental_own_o0_mixed_build};
        #[cfg(feature = "own-o0-nominal-build-output")]
        pub use held::{OwnO0NominalBuildArtifact, prepare_experimental_own_o0_nominal_build};
        #[cfg(feature = "own-o0-nominal-nonexec-publication")]
        pub use held::{
            OwnO0NominalNonexecutingArtifact, OwnO0NominalOutputDirectory,
            prepare_experimental_own_o0_nominal_nonexecuting,
        };
        #[cfg(feature = "own-o0-nominal-unified-held-model")]
        pub use held::{
            OwnO0UnifiedNominalHeldModel, model_experimental_own_o0_unified_nominal_held,
        };

        #[cfg(test)]
        #[test]
        fn exact_unified_nominal_model_rejects_changed_route_and_same_result_paired_register_image()
        {
            let p = proof(register_tests::NOMINAL);
            let mut m = model_experimental_own_o0_unified_nominal_call(&p).unwrap();
            m.report.route = UnifiedNominalModelRoute::PureStack13;
            assert!(m.check_binding(&p).is_err());
            m.report.route = UnifiedNominalModelRoute::PureRegister6;
            assert!(m.check_binding(&p).is_ok());
            let c = &mut m.candidate;
            let s = c
                .catalog
                .sites()
                .iter()
                .find(|s| s.wire_words == 6)
                .unwrap();
            let call = &c.frames[s.caller].calls[&(s.block, s.statement)];
            let range = c
                .ranges
                .iter()
                .find(|r| r.function.index() == s.caller)
                .unwrap();
            let at = range.start + call.opcode - 7;
            let f = c.catalog.frame(s.caller);
            let mut raw = c.text.bytes.clone();
            assert_eq!(&raw[at..at + 3], &[0x4c, 0x8b, 0x8d]);
            assert_eq!(
                &raw[at + 3..at + 7],
                &f.staging(5).unwrap().displacement().to_le_bytes()
            );
            raw[at + 3..at + 7]
                .copy_from_slice(&f.staging(4).unwrap().displacement().to_le_bytes());
            c.text = Text::new(raw, 0).unwrap();
            c.image = image(&c.text).unwrap();
            assert_eq!(
                rable_semantics::model_linux_elf(&c.image, FUEL)
                    .unwrap()
                    .exit_arg,
                (-12345i64) as u64
            );
            assert!(m.check_binding(&p).is_err());
        }
    }

    #[cfg(feature = "own-o0-nominal-mixed-build-output")]
    pub use unified::{OwnO0MixedBuildArtifact, prepare_experimental_own_o0_mixed_build};
    #[cfg(feature = "own-o0-nominal-build-output")]
    pub use unified::{OwnO0NominalBuildArtifact, prepare_experimental_own_o0_nominal_build};
    #[cfg(feature = "own-o0-nominal-nonexec-publication")]
    pub use unified::{
        OwnO0NominalNonexecutingArtifact, OwnO0NominalOutputDirectory,
        prepare_experimental_own_o0_nominal_nonexecuting,
    };
    #[cfg(feature = "own-o0-nominal-unified-held-model")]
    pub use unified::{
        OwnO0UnifiedNominalHeldModel, model_experimental_own_o0_unified_nominal_held,
    };

    #[cfg(feature = "own-o0-nominal-unified-model")]
    pub use unified::{
        OwnO0UnifiedNominalCallModel, OwnO0UnifiedNominalCallModelReport, UnifiedNominalModelRoute,
        model_experimental_own_o0_unified_nominal_call,
    };

    #[cfg(test)]
    #[test]
    fn exact_normal_nominal_copy_local_replay_rejects_paired_image_and_local_report_mutation() {
        let p = proof(copy_local_tests::MIXED);
        let mut m = model_experimental_own_o0_nominal_copy_locals(&p).unwrap();
        m.report.local_assignments[0].source_value.words[0] ^= 1;
        assert!(m.check_binding(&p).is_err());
        m.report.local_assignments[0].source_value.words[0] ^= 1;
        assert!(m.check_binding(&p).is_ok());
        let c = &mut m.candidate;
        let (id, block, statement) = p
            .program()
            .functions
            .iter()
            .enumerate()
            .find_map(|(id, f)| {
                f.blocks.iter().enumerate().find_map(|(block, b)| {
                    b.statements.iter().enumerate().find_map(|(i, s)| {
                        matches!(
                            s,
                            Statement::Assign {
                                value: Expr {
                                    kind: ExprKind::Local(_),
                                    ty: Ty::Record { .. }
                                },
                                ..
                            }
                        )
                        .then_some((id, block, i))
                    })
                })
            })
            .unwrap();
        let stage = &c.frames[id].assigns[&(block, statement)];
        assert_eq!(stage.slots.len(), 2);
        let range = c.ranges.iter().find(|r| r.function.index() == id).unwrap();
        let at = range.start + stage.end + 14;
        let mut raw = c.text.bytes.clone();
        assert_eq!(&raw[at..at + 3], &[0x48, 0x8b, 0x85]);
        assert_eq!(
            &raw[at + 3..at + 7],
            &stage.slots[1].displacement().to_le_bytes()
        );
        raw[at + 3..at + 7].copy_from_slice(&stage.slots[0].displacement().to_le_bytes());
        c.text = Text::new(raw, 0).unwrap();
        c.image = image(&c.text).unwrap();
        assert_eq!(
            rable_semantics::model_linux_elf(&c.image, FUEL)
                .unwrap()
                .exit_arg,
            (-32768i64) as u64
        );
        assert!(m.check_binding(&p).is_err());
    }
}

#[cfg(feature = "own-o0-nominal-copy-locals-model")]
pub use combined_model::{
    NominalCopyLocalAssignment, NominalCopyPacketProfile, OwnO0NominalCopyLocalModel,
    OwnO0NominalCopyLocalModelReport, model_experimental_own_o0_nominal_copy_locals,
};

#[cfg(feature = "own-o0-nominal-mixed-build-output")]
pub use combined_model::{OwnO0MixedBuildArtifact, prepare_experimental_own_o0_mixed_build};
#[cfg(feature = "own-o0-nominal-build-output")]
pub use combined_model::{OwnO0NominalBuildArtifact, prepare_experimental_own_o0_nominal_build};
#[cfg(feature = "own-o0-nominal-nonexec-publication")]
pub use combined_model::{
    OwnO0NominalNonexecutingArtifact, OwnO0NominalOutputDirectory,
    prepare_experimental_own_o0_nominal_nonexecuting,
};
#[cfg(feature = "own-o0-nominal-unified-held-model")]
pub use combined_model::{
    OwnO0UnifiedNominalHeldModel, model_experimental_own_o0_unified_nominal_held,
};

#[cfg(feature = "own-o0-nominal-unified-model")]
pub use combined_model::{
    OwnO0UnifiedNominalCallModel, OwnO0UnifiedNominalCallModelReport, UnifiedNominalModelRoute,
    model_experimental_own_o0_unified_nominal_call,
};

#[cfg(feature = "own-o0-nominal-call-model")]
mod normal_model {
    use super::*;
    use crate::o0::{
        experimental::OwnO0Error,
        ordinary_nominal_source_model::{NominalSourceCall, NominalSourceWords},
    };

    /// Closed original nominal-call source values and counts from a matching
    /// independent CPU chronology. No executable image or host authority.
    #[derive(Clone, Debug, Eq, PartialEq)]
    pub struct OwnO0NominalCallModelReport {
        pub result: NominalSourceWords,
        pub calls: Vec<NominalSourceCall>,
        pub machine_events: usize,
        pub stack_word_events: usize,
        pub hidden_store_events: usize,
    }

    fn observe(
        c: &Candidate<'_>,
        proof: &VerifiedProgram,
    ) -> Result<OwnO0NominalCallModelReport, String> {
        let plan = c.geometry(proof)?;
        // The entire stored original call graph uses the bounded 13-word
        // envelope, not merely the calls reached by this closed invocation.
        if c.mode != PacketMode::Narrow
            || c.local_mode != LocalMode::Nominal
            || c.catalog.sites().iter().any(|site| site.wire_words > 13)
        {
            return Err(err("nominal model original stored packet exceeds 13 words"));
        }
        matched_report(c, plan)
    }

    fn matched_report(
        c: &Candidate<'_>,
        mut plan: OrdinaryCopyPlan,
    ) -> Result<OwnO0NominalCallModelReport, String> {
        let (v, expected, traffic) = required(c, &mut plan)?;
        let observed = compare(&c.image, &plan, v, &expected, &traffic)?;
        let source = c.catalog.source_model();
        Ok(OwnO0NominalCallModelReport {
            result: source.source_result().clone(),
            calls: source.calls().to_vec(),
            machine_events: observed.ordinary.events.len(),
            stack_word_events: observed.stack_words.len(),
            hidden_store_events: observed
                .ordinary
                .events
                .iter()
                .filter(|e| matches!(e, Actual::HiddenStore { .. }))
                .count(),
        })
    }

    /// Retains only private model authority over the same read-only machine
    /// image and original verification token; cannot be used as an artifact.
    /// No bytes, process, path or native execution API.
    ///
    /// ```compile_fail
    /// use rable_codegen::{OwnO0NominalCallModel, OwnO0Route, publish_experimental_own_o0};
    /// fn cannot_publish(model: &OwnO0NominalCallModel<'_>, proof: &rable_logic::VerifiedProgram) {
    ///     let _ = publish_experimental_own_o0(model, proof, OwnO0Route::NominalSumCopy, std::path::Path::new(""));
    /// }
    /// ```
    pub struct OwnO0NominalCallModel<'p> {
        candidate: Candidate<'p>,
        report: OwnO0NominalCallModelReport,
    }
    impl std::fmt::Debug for OwnO0NominalCallModel<'_> {
        fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            out.debug_struct("OwnO0NominalCallModel")
                .field("report", &self.report)
                .finish_non_exhaustive()
        }
    }
    impl OwnO0NominalCallModel<'_> {
        pub fn report(&self) -> &OwnO0NominalCallModelReport {
            &self.report
        }

        pub fn check_binding(&self, proof: &VerifiedProgram) -> Result<(), OwnO0Error> {
            // Geometry validates proof identity, retained readback and original
            // packet ABI. Independently rerun source/CPU on that same image,
            // without recompiling or relinking a replacement program.
            let fresh = observe(&self.candidate, proof).map_err(OwnO0Error::BindingRejected)?;
            if fresh != self.report {
                return Err(OwnO0Error::BindingRejected(err(
                    "nominal model sealed report differs",
                )));
            }
            Ok(())
        }
    }

    pub fn model_experimental_own_o0_nominal_call(
        proof: &VerifiedProgram,
    ) -> Result<OwnO0NominalCallModel<'_>, OwnO0Error> {
        let candidate = Candidate::new(proof).map_err(OwnO0Error::RouteRejected)?;
        let report = observe(&candidate, proof).map_err(OwnO0Error::ModelRejected)?;
        Ok(OwnO0NominalCallModel { candidate, report })
    }

    #[cfg(feature = "own-o0-nominal-call-wide-model")]
    mod wide_model {
        use super::*;

        /// Summary of the exact selected original live wide nominal calls
        /// after complete independent matching on one held original image.
        #[derive(Clone, Debug, Eq, PartialEq)]
        pub struct OwnO0WideNominalCallModelReport {
            pub matched: OwnO0NominalCallModelReport,
            pub wide_nominal_calls: usize,
            pub largest_nominal_packet_words: usize,
        }
        fn observe_wide(
            c: &Candidate<'_>,
            proof: &VerifiedProgram,
        ) -> Result<OwnO0WideNominalCallModelReport, String> {
            // Geometry reconstructs the sealed wide capability and checks
            // original proof + held image readback; never rebuilds an ELF.
            let plan = c.geometry(proof)?;
            if c.mode != PacketMode::Wide || c.local_mode != LocalMode::Nominal {
                return Err(err("nominal wide model wrong explicit packet mode"));
            }
            let matched = matched_report(c, plan)?;
            let mut wide_nominal_calls = 0;
            let mut largest_nominal_packet_words = 0;
            for call in &matched.calls {
                let nominal = call
                    .arguments
                    .iter()
                    .any(|a| matches!(a.ty, Ty::Enum { .. } | Ty::Sum { .. }))
                    || matches!(call.result.ty, Ty::Enum { .. } | Ty::Sum { .. });
                if !nominal {
                    continue;
                }
                let s = c
                    .catalog
                    .sites()
                    .iter()
                    .find(|s| {
                        (s.caller, s.callee, s.block, s.statement)
                            == (call.caller, call.callee, call.block, call.statement)
                    })
                    .ok_or_else(|| err("nominal wide report original call absent"))?;
                let words = usize::from(matches!(call.result.ty, Ty::Sum { .. }))
                    + call.arguments.iter().map(|a| a.words.len()).sum::<usize>();
                if s.wire_words != words || words > 32 {
                    return Err(err("nominal wide report packet/source width differs"));
                }
                largest_nominal_packet_words = largest_nominal_packet_words.max(words);
                wide_nominal_calls += usize::from(words > 13);
            }
            if wide_nominal_calls == 0 {
                return Err(err(
                    "nominal wide report lacks actually observed live wide boundary",
                ));
            }
            Ok(OwnO0WideNominalCallModelReport {
                matched,
                wide_nominal_calls,
                largest_nominal_packet_words,
            })
        }

        /// Immutable wide nominal model data, not an executable artifact.
        /// Holds the original source token and private image for replay only.
        ///
        /// ```compile_fail
        /// use rable_codegen::{OwnO0WideNominalCallModel, OwnO0Route, publish_experimental_own_o0};
        /// fn cannot_publish(model: &OwnO0WideNominalCallModel<'_>, proof: &rable_logic::VerifiedProgram) {
        ///     let _ = publish_experimental_own_o0(model, proof, OwnO0Route::NominalSumCopy, std::path::Path::new(""));
        /// }
        /// ```
        pub struct OwnO0WideNominalCallModel<'p> {
            candidate: Candidate<'p>,
            report: OwnO0WideNominalCallModelReport,
        }
        impl std::fmt::Debug for OwnO0WideNominalCallModel<'_> {
            fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                out.debug_struct("OwnO0WideNominalCallModel")
                    .field("report", &self.report)
                    .finish_non_exhaustive()
            }
        }
        impl OwnO0WideNominalCallModel<'_> {
            pub fn report(&self) -> &OwnO0WideNominalCallModelReport {
                &self.report
            }
            pub fn check_binding(&self, proof: &VerifiedProgram) -> Result<(), OwnO0Error> {
                let fresh =
                    observe_wide(&self.candidate, proof).map_err(OwnO0Error::BindingRejected)?;
                if fresh != self.report {
                    return Err(OwnO0Error::BindingRejected(err(
                        "nominal wide sealed report differs",
                    )));
                }
                Ok(())
            }
        }
        pub fn model_experimental_own_o0_wide_nominal_call(
            proof: &VerifiedProgram,
        ) -> Result<OwnO0WideNominalCallModel<'_>, OwnO0Error> {
            // Never attempt the narrow route or another producer.
            let candidate =
                Candidate::new_mode(proof, PacketMode::Wide).map_err(OwnO0Error::RouteRejected)?;
            let report = observe_wide(&candidate, proof).map_err(OwnO0Error::ModelRejected)?;
            Ok(OwnO0WideNominalCallModel { candidate, report })
        }

        #[cfg(test)]
        #[test]
        fn exact_normal_wide_nominal_call_model_rejects_paired_image_and_report_changes() {
            let p = proof(&crate::o0::sum_copy::nominal_call_emit::wide_tests::source(
                32, -12345,
            ));
            let mut m = model_experimental_own_o0_wide_nominal_call(&p).unwrap();
            m.report.largest_nominal_packet_words -= 1;
            assert!(m.check_binding(&p).is_err());
            m.report.largest_nominal_packet_words += 1;
            assert!(m.check_binding(&p).is_ok());
            let c = &mut m.candidate;
            let site = c
                .catalog
                .sites()
                .iter()
                .find(|s| s.wire_words == 32)
                .unwrap();
            let call = &c.frames[site.caller].calls[&(site.block, site.statement)];
            let range = c
                .ranges
                .iter()
                .find(|r| r.function.index() == site.caller)
                .unwrap();
            let ordinal = 28;
            let at = range.start + call.opcode - 42 - 14 * (32 - ordinal) + 3;
            let previous = c
                .catalog
                .frame(site.caller)
                .staging(ordinal - 1)
                .unwrap()
                .displacement();
            let mut raw = c.text.bytes.clone();
            raw[at..at + 4].copy_from_slice(&previous.to_le_bytes());
            c.text = Text::new(raw, 0).unwrap();
            c.image = image(&c.text).unwrap();
            assert_eq!(
                rable_semantics::model_linux_elf(&c.image, FUEL)
                    .unwrap()
                    .exit_arg,
                (-12345i64) as u64
            );
            assert!(m.check_binding(&p).is_err());
        }
    }

    #[cfg(feature = "own-o0-nominal-call-wide-model")]
    pub use wide_model::{
        OwnO0WideNominalCallModel, OwnO0WideNominalCallModelReport,
        model_experimental_own_o0_wide_nominal_call,
    };

    #[cfg(test)]
    #[test]
    fn exact_normal_nominal_call_model_refuses_paired_image_and_report_changes() {
        let p = proof(SOURCE);
        let mut m = model_experimental_own_o0_nominal_call(&p).unwrap();
        m.report.hidden_store_events += 1;
        assert!(m.check_binding(&p).is_err());
        m.report.hidden_store_events -= 1;
        assert!(m.check_binding(&p).is_ok());
        let c = &mut m.candidate;
        let s = c
            .catalog
            .sites()
            .iter()
            .find(|s| s.wire_words == 9)
            .unwrap();
        let call = &c.frames[s.caller].calls[&(s.block, s.statement)];
        let r = c
            .ranges
            .iter()
            .find(|r| r.function.index() == s.caller)
            .unwrap();
        let at = r.start + call.opcode - 42 - 14 + 3;
        let displaced = c.catalog.frame(s.caller).staging(7).unwrap().displacement();
        let mut raw = c.text.bytes.clone();
        raw[at..at + 4].copy_from_slice(&displaced.to_le_bytes());
        c.text = Text::new(raw, 0).unwrap();
        c.image = image(&c.text).unwrap();
        assert_eq!(
            rable_semantics::model_linux_elf(&c.image, FUEL)
                .unwrap()
                .exit_arg,
            42
        );
        assert!(m.check_binding(&p).is_err());
    }
}

#[cfg(feature = "own-o0-nominal-call-model")]
pub use normal_model::{
    OwnO0NominalCallModel, OwnO0NominalCallModelReport, model_experimental_own_o0_nominal_call,
};

#[cfg(feature = "own-o0-nominal-call-wide-model")]
pub use normal_model::{
    OwnO0WideNominalCallModel, OwnO0WideNominalCallModelReport,
    model_experimental_own_o0_wide_nominal_call,
};

#[cfg(test)]
use crate::o0::copy_call_abi::nominal_abi_catalog::SOURCE;
#[cfg(test)]
fn proof(source: &str) -> VerifiedProgram {
    let p = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
    rable_logic::verify(&p).verified.unwrap()
}
#[test]
fn exact_nominal_direct_call_machine_original_abi_and_source_words_no_launch() {
    let p = proof(SOURCE);
    let c = Candidate::new(&p).unwrap();
    let mut plan = c.geometry(&p).unwrap();
    let (v, expected, traffic) = required(&c, &mut plan).unwrap();
    let actual = compare(&c.image, &plan, v, &expected, &traffic).unwrap();
    assert_eq!(actual.ordinary.elf.exit_arg, 42);
    assert_eq!(actual.stack_words.len(), 6);
    assert_eq!(
        actual
            .ordinary
            .events
            .iter()
            .filter(|e| matches!(e, Actual::HiddenStore { .. }))
            .count(),
        3
    );
    assert!(c.geometry(&proof(SOURCE)).is_err());
    let site = c
        .catalog
        .sites()
        .iter()
        .find(|s| s.wire_words == 9)
        .unwrap();
    let call = &c.frames[site.caller].calls[&(site.block, site.statement)];
    let range = c
        .ranges
        .iter()
        .find(|r| r.function.index() == site.caller)
        .unwrap();
    let mut wrong = c.image.clone();
    // Last outgoing argument (unit enum) is a real source word. Redirect its
    // load to the preceding staged u64 zero; both tags are canonical and the
    // original callee ignores them. Only the exact source ABI gate rejects it.
    let at = 193 + range.start + call.opcode - 42 - 14 + 3;
    let wrong_stage = c.catalog.frame(site.caller).staging(7).unwrap();
    wrong[at..at + 4].copy_from_slice(&wrong_stage.displacement().to_le_bytes());
    assert_eq!(
        rable_semantics::model_linux_elf(&wrong, FUEL)
            .unwrap()
            .exit_arg,
        v
    );
    assert!(compare(&wrong, &plan, v, &expected, &traffic).is_err());
}
#[test]
fn exact_nominal_direct_call_machine_consumes_real_returned_payload_no_launch() {
    let src=SOURCE.replace("->M {return a;}", "->M ensures{result==old(a)} {return a;}")
        .replace("fn main()->u8 ensures{result==42}","fn main()->i16 ensures{result==-32768}")
        .replace("let c2:Color=color(c);return 42;", "let c2:Color=color(c);match a2 { M::Signed(v) => {return v;}, M::Empty => {return 0;}, M::Flag(b) => {return 1;} }");
    let p = proof(&src);
    let c = Candidate::new(&p).unwrap();
    let mut plan = c.geometry(&p).unwrap();
    let (v, expected, traffic) = required(&c, &mut plan).unwrap();
    let actual = compare(&c.image, &plan, v, &expected, &traffic).unwrap();
    assert_eq!(actual.ordinary.elf.exit_arg, (-32768i64) as u64);
    let other = src.replace("-32768", "-12345");
    let p2 = proof(&other);
    let c2 = Candidate::new(&p2).unwrap();
    let mut plan2 = c2.geometry(&p2).unwrap();
    let (v2, expected2, traffic2) = required(&c2, &mut plan2).unwrap();
    assert_eq!(
        compare(&c2.image, &plan2, v2, &expected2, &traffic2)
            .unwrap()
            .ordinary
            .elf
            .exit_arg,
        (-12345i64) as u64
    );
    assert_ne!(c.image, c2.image);
}

#[cfg(all(test, feature = "own-o0-nominal-call-wide-private"))]
mod wide_tests {
    use super::*;
    pub(super) fn source(words: usize, signed: i16) -> String {
        // Hidden result + M + N + padding scalars + last M = 10 + padding.
        let mut extra_formals = String::new();
        let mut extra_values = String::new();
        for n in 0..words - 10 {
            extra_formals.push_str(&format!(",p{n}:u64"));
            extra_values.push_str(&format!(",{}", n + 100));
        }
        format!(
            r#"
enum M {{ Empty, Signed(i16), Flag(bool) }}
enum N {{ Empty, Signed(i16), Flag(bool) }}
#[verified] #[total] fn echo(a:M,b:N{extra_formals},last:M)->M ensures{{result==old(last)}}{{return last;}}
#[verified] #[total] fn main()->i16 ensures{{result=={signed}}}{{
    let h:M=M::Flag(false);let p:N=N::Flag(true);let t:M=M::Signed({signed});
    let v:M=echo(h,p{extra_values},t);
    match v {{ M::Signed(x) => {{return x;}}, M::Empty => {{return 0;}}, M::Flag(b) => {{return 1;}} }}
}}
"#
        )
    }

    #[test]
    fn exact_original_wide_nominal_call_14_and_32_full_cpu_chronology_no_launch() {
        for (width, signed) in [(14, -32768i16), (32, -12345i16)] {
            let src = source(width, signed);
            let p = proof(&src);
            let c = Candidate::new_mode(&p, PacketMode::Wide).unwrap();
            let mut plan = c.geometry(&p).unwrap();
            let (v, expected, traffic) = required(&c, &mut plan).unwrap();
            let actual = compare(&c.image, &plan, v, &expected, &traffic).unwrap();
            assert_eq!(actual.ordinary.elf.exit_arg, signed as i64 as u64);
            assert_eq!(actual.stack_words.len(), (width - 6) * 2);
            let (send, recv) = actual.stack_words.split_at(width - 6);
            for (i, (a, b)) in send.iter().zip(recv).enumerate() {
                assert_eq!((a.ordinal, b.ordinal), (i + 6, i + 6));
                assert!(!a.ingress && b.ingress);
                assert_eq!(a.word, b.word);
            }
            assert_eq!(
                send[send.len() - 3..]
                    .iter()
                    .map(|w| w.word)
                    .collect::<Vec<_>>(),
                [1, signed as i64 as u64, 0]
            );
            assert_eq!(
                actual
                    .ordinary
                    .events
                    .iter()
                    .filter(|e| matches!(e, Actual::HiddenStore { .. }))
                    .count(),
                3
            );
            let call = &c.catalog.source_model().calls()[0];
            assert_eq!(call.arguments[0].words, [2, 0, 0]);
            assert_eq!(call.arguments[1].words, [2, 0, 1]);
            assert_ne!(call.arguments[0].ty, call.arguments[1].ty);
            assert_eq!(call.result.words, [1, signed as i64 as u64, 0]);
            assert!(c.geometry(&proof(&src)).is_err());
            // The normal <=13 route still rejects precisely these original
            // wider source graphs, never silently selecting the wide profile.
            assert!(normal_model::model_experimental_own_o0_nominal_call(&p).is_err());
        }
        let p = proof(SOURCE);
        assert!(Candidate::new_mode(&p, PacketMode::Wide).is_err());
        assert!(normal_model::model_experimental_own_o0_nominal_call(&p).is_ok());
        // Original stored wide call in an unreachable branch, but the
        // actual completed source chronology only crosses a narrow boundary.
        let dead=source(14,-12345)
            .replace("#[verified] #[total] fn main()", "#[verified] #[total] fn small(x:M)->M ensures{result==old(x)}{return x;} #[verified] #[total] fn main()")
            .replace("let v:M=echo(h,p,100,101,102,103,t);", "if false {let unused:M=echo(h,p,100,101,102,103,t);} let v:M=small(t);");
        let p_dead = proof(&dead);
        let source_only=crate::o0::ordinary_nominal_source_model::model_experimental_own_o0_nominal_call_source(&p_dead).unwrap();
        assert_eq!(source_only.calls().len(), 1);
        assert!(
            p_dead
                .program()
                .functions
                .iter()
                .flat_map(|f| &f.blocks)
                .flat_map(|b| &b.statements)
                .any(|s| matches!(s, Statement::Call {function,..} if function=="echo"))
        );
        assert!(Candidate::new_mode(&p_dead, PacketMode::Wide).is_err());
        let src = source(33, -12345);
        let diagnostics = rable_mir::lower(&rable_syntax::parse(&src).unwrap()).unwrap_err();
        assert!(
            diagnostics
                .iter()
                .any(|d| d.message.contains("exceeds 32 flattened ABI words")),
            "{diagnostics:?}"
        );
    }

    #[test]
    fn exact_original_wide_nominal_rejects_same_result_outgoing_and_ingress_substitution() {
        let p = proof(&source(32, -12345));
        let c = Candidate::new_mode(&p, PacketMode::Wide).unwrap();
        let mut plan = c.geometry(&p).unwrap();
        let (v, expected, traffic) = required(&c, &mut plan).unwrap();
        compare(&c.image, &plan, v, &expected, &traffic).unwrap();
        let site = c
            .catalog
            .sites()
            .iter()
            .find(|s| s.wire_words == 32)
            .unwrap();
        let call = &c.frames[site.caller].calls[&(site.block, site.statement)];
        let caller_range = c
            .ranges
            .iter()
            .find(|r| r.function.index() == site.caller)
            .unwrap();
        let callee_range = c
            .ranges
            .iter()
            .find(|r| r.function.index() == site.callee)
            .unwrap();
        let ordinal = 28;
        let old_stage = c
            .catalog
            .frame(site.caller)
            .staging(ordinal)
            .unwrap()
            .displacement();
        let prev_stage = c
            .catalog
            .frame(site.caller)
            .staging(ordinal - 1)
            .unwrap()
            .displacement();
        let out_at = 193 + caller_range.start + call.opcode - 42 - 14 * (32 - ordinal);
        let in_at =
            193 + callee_range.start + c.frames[site.callee].ingress_end - 14 * (32 - ordinal);
        // Verify exact opcode/displacement first. Both words are ignored pad
        // scalar parameters, but independently observed source traffic differs.
        assert_eq!(&c.image[out_at..out_at + 3], &[0x48, 0x8b, 0x85]);
        assert_eq!(&c.image[out_at + 3..out_at + 7], &old_stage.to_le_bytes());
        assert_eq!(&c.image[in_at..in_at + 3], &[0x48, 0x8b, 0x85]);
        let old_offset = 16 + 8 * (ordinal - 6) as i32;
        assert_eq!(&c.image[in_at + 3..in_at + 7], &old_offset.to_le_bytes());
        for (at, replacement) in [(out_at, prev_stage), (in_at, old_offset - 8)] {
            let mut changed = c.image.clone();
            changed[at + 3..at + 7].copy_from_slice(&replacement.to_le_bytes());
            assert_eq!(
                rable_semantics::model_linux_elf(&changed, FUEL)
                    .unwrap()
                    .exit_arg,
                v
            );
            assert!(compare(&changed, &plan, v, &expected, &traffic).is_err());
        }
    }
}

#[cfg(all(test, feature = "own-o0-nominal-copy-locals-private"))]
mod copy_local_tests {
    use super::*;
    pub(super) const MIXED: &str = r#"
enum M { Empty, Signed(i16), Flag(bool) }
struct Pair { x:i16, peer:i16 }
#[verified] #[total] fn echo(seed:i16,v:M,p0:u64,p1:u64,p2:u64,p3:u64)->M ensures{result==M::Signed(seed)} {
    let r:Pair=new Pair{x:seed,peer:19};let mut q:Pair=r;q=q;
    let a:[i16;2]=[q.x,q.peer];let b:[i16;2]=a;
    let y:i16=b[0];return M::Signed(y);
}
#[verified] #[total] fn main()->i16 ensures{result==-32768}{
    let p:Pair=new Pair{x:-32768,peer:7};let n:i16=p.x;
    let s:M=M::Flag(true);let r:M=echo(n,s,7,8,9,10);
    match r { M::Signed(x)=>{return x;}, M::Empty=>{return 0;}, M::Flag(b)=>{return 1;} }
}
"#;
    pub(super) fn wide_source() -> String {
        wide_tests::source(32,-12345)
            .replace("enum M {","struct Pair {x:i16,peer:i16} enum M {")
            .replace("let t:M=M::Signed(-12345);","let p2:Pair=new Pair{x:-12345,peer:5};let a:[i16;2]=[p2.x,p2.peer];let b:[i16;2]=a;let y:i16=b[0];let t:M=M::Signed(y);")
    }

    #[test]
    fn exact_original_nominal_mixed_copy_locals_and_bounds_full_cpu_no_launch() {
        for (src, mode, signed, stack_words) in [
            (MIXED.to_owned(), PacketMode::Narrow, -32768i16, 6),
            (wide_source(), PacketMode::Wide, -12345, 52),
        ] {
            let p = proof(&src);
            let c = Candidate::new_modes(&p, mode, LocalMode::CopyLocals).unwrap();
            let mut plan = c.geometry(&p).unwrap();
            let (v, expected, traffic) = required(&c, &mut plan).unwrap();
            let actual = compare(&c.image, &plan, v, &expected, &traffic).unwrap();
            assert_eq!(actual.ordinary.elf.exit_arg, signed as i64 as u64);
            assert_eq!(actual.stack_words.len(), stack_words);
            assert_eq!(
                actual
                    .ordinary
                    .events
                    .iter()
                    .filter(|e| matches!(e, Actual::HiddenStore { .. }))
                    .count(),
                3
            );
            let source = c.catalog.source_model();
            assert_eq!(source.calls()[0].result.words, [1, signed as i64 as u64, 0]);
            assert!(source.source_trace().iter().any(|e| matches!(
                e,
                Event::Assign {
                    value: Value::Record { .. },
                    ..
                }
            )));
            assert!(source.source_trace().iter().any(|e| matches!(
                e,
                Event::Assign {
                    value: Value::Array(..),
                    ..
                }
            )));
            assert!(
                p.program()
                    .functions
                    .iter()
                    .flat_map(|f| &f.blocks)
                    .flat_map(|b| &b.statements)
                    .any(|s| matches!(
                        s,
                        Statement::Check {
                            kind: rable_mir::CheckKind::Bounds,
                            ..
                        }
                    ))
            );
            assert!(c.geometry(&proof(&src)).is_err());
            assert!(normal_model::model_experimental_own_o0_nominal_call(&p).is_err());
            assert!(normal_model::model_experimental_own_o0_wide_nominal_call(&p).is_err());
        }
    }

    #[test]
    fn exact_original_nominal_copy_local_rejects_same_result_peer_word_and_unsupported_shapes() {
        let p = proof(MIXED);
        let c = Candidate::new_modes(&p, PacketMode::Narrow, LocalMode::CopyLocals).unwrap();
        let mut plan = c.geometry(&p).unwrap();
        let (v, expected, traffic) = required(&c, &mut plan).unwrap();
        compare(&c.image, &plan, v, &expected, &traffic).unwrap();
        // Locate an actual original full Record-copy assignment and its
        // emitted two-word stage, not a result-derived offset.
        let (id, block, statement) = p
            .program()
            .functions
            .iter()
            .enumerate()
            .find_map(|(id, f)| {
                f.blocks.iter().enumerate().find_map(|(block, b)| {
                    b.statements.iter().enumerate().find_map(|(i, s)| {
                        matches!(
                            s,
                            Statement::Assign {
                                value: Expr {
                                    kind: ExprKind::Local(_),
                                    ty: Ty::Record { .. }
                                },
                                ..
                            }
                        )
                        .then_some((id, block, i))
                    })
                })
            })
            .unwrap();
        let stage = &c.frames[id].assigns[&(block, statement)];
        assert_eq!(stage.slots.len(), 2);
        let range = c.ranges.iter().find(|r| r.function.index() == id).unwrap();
        let at = 193 + range.start + stage.end + 14;
        assert_eq!(&c.image[at..at + 3], &[0x48, 0x8b, 0x85]);
        assert_eq!(
            &c.image[at + 3..at + 7],
            &stage.slots[1].displacement().to_le_bytes()
        );
        let mut changed = c.image.clone();
        changed[at + 3..at + 7].copy_from_slice(&stage.slots[0].displacement().to_le_bytes());
        assert_eq!(
            rable_semantics::model_linux_elf(&changed, FUEL)
                .unwrap()
                .exit_arg,
            v
        );
        assert!(compare(&changed, &plan, v, &expected, &traffic).is_err());
        for src in [
            MIXED.replace("let y:i16=b[0];","let i:u64=0;let y:i16=b[i];"),
            MIXED.replace("q=q;","q=q;q.peer=19;"),
            MIXED.replace("let p:Pair=", "let empty:[i16;0]=[];let p:Pair="),
            MIXED.replace("#[verified] #[total] fn main()", "#[verified] #[total] fn take(p:Pair)->i16 ensures{result==p.x}{return p.x;} #[verified] #[total] fn main()").replace("let n:i16=p.x;","let n:i16=take(p);")
        ] {
            let rejected=proof(&src);
            assert!(Candidate::new_modes(&rejected,PacketMode::Narrow,LocalMode::CopyLocals).is_err(),"{src}");
        }
        let no_copy = proof(SOURCE);
        assert!(Candidate::new_modes(&no_copy, PacketMode::Narrow, LocalMode::CopyLocals).is_err());
    }
}

#[cfg(all(test, feature = "own-o0-nominal-register-private"))]
mod register_tests {
    use super::*;
    pub(super) const NOMINAL: &str = r#"
enum M { Empty, Signed(i16), Flag(bool) }
enum Color { Red, Blue }
#[verified] #[total] fn echo(a:M,b:u64,c:Color)->M ensures{result==old(a)}{return a;}
#[verified] #[total] fn color(c:Color)->Color{return c;}
#[verified] #[total] fn main()->i16 ensures{result==-12345}{
 let a:M=M::Signed(-12345);let c:Color=Color::Blue;
 let r:M=echo(a,0,c);let c2:Color=color(c);
 match r { M::Signed(x)=>{return x;}, M::Empty=>{return 0;}, M::Flag(b)=>{return 1;} }
}
"#;
    pub(super) fn mixed() -> String {
        copy_local_tests::MIXED
            .replace("v:M,p0:u64,p1:u64,p2:u64,p3:u64", "v:M")
            .replace("echo(n,s,7,8,9,10)", "echo(n,s)")
    }

    #[test]
    fn exact_original_nominal_and_fixed_copy_register_only_source_cpu_no_launch() {
        for (src, local_mode, wire, signed) in [
            (NOMINAL.to_owned(), LocalMode::Nominal, 6, -12345i16),
            (mixed(), LocalMode::CopyLocals, 5, -32768i16),
        ] {
            let p = proof(&src);
            let c = Candidate::new_modes(&p, PacketMode::Register, local_mode).unwrap();
            let mut plan = c.geometry(&p).unwrap();
            let (v, expected, traffic) = required(&c, &mut plan).unwrap();
            assert!(traffic.is_empty());
            assert_eq!(
                c.catalog.sites().iter().map(|s| s.wire_words).max(),
                Some(wire)
            );
            let actual = compare_register(&c.image, &plan, v, &expected, &traffic).unwrap();
            assert_eq!(actual.elf.exit_arg, signed as i64 as u64);
            assert_eq!(
                actual
                    .events
                    .iter()
                    .filter(|e| matches!(e, Actual::HiddenStore { .. }))
                    .count(),
                3
            );
            let source = c.catalog.source_model();
            assert_eq!(source.calls()[0].result.words, [1, signed as i64 as u64, 0]);
            if local_mode == LocalMode::CopyLocals {
                assert!(source.source_trace().iter().any(|e| matches!(
                    e,
                    Event::Assign {
                        value: Value::Record { .. },
                        ..
                    }
                )));
                assert!(source.source_trace().iter().any(|e| matches!(
                    e,
                    Event::Assign {
                        value: Value::Array(..),
                        ..
                    }
                )));
                assert!(
                    p.program()
                        .functions
                        .iter()
                        .flat_map(|f| &f.blocks)
                        .flat_map(|b| &b.statements)
                        .any(|s| matches!(
                            s,
                            Statement::Check {
                                kind: rable_mir::CheckKind::Bounds,
                                ..
                            }
                        ))
                );
            }
            assert!(c.geometry(&proof(&src)).is_err());
            // No implicit switch in the earlier stack-only normal APIs.
            assert!(compare(&c.image, &plan, v, &expected, &traffic).is_err());
            assert!(normal_model::model_experimental_own_o0_nominal_call(&p).is_err());
            assert!(normal_model::model_experimental_own_o0_wide_nominal_call(&p).is_err());
        }
        let p = proof(SOURCE);
        assert!(Candidate::new_modes(&p, PacketMode::Register, LocalMode::Nominal).is_err());
        let p = proof(&wide_tests::source(32, -12345));
        assert!(Candidate::new_modes(&p, PacketMode::Register, LocalMode::Nominal).is_err());
    }

    #[test]
    fn exact_original_nominal_register_rejects_same_result_register_and_peer_copy_mutation() {
        let p = proof(NOMINAL);
        let c = Candidate::new_modes(&p, PacketMode::Register, LocalMode::Nominal).unwrap();
        let mut plan = c.geometry(&p).unwrap();
        let (v, expected, traffic) = required(&c, &mut plan).unwrap();
        compare_register(&c.image, &plan, v, &expected, &traffic).unwrap();
        let s = c
            .catalog
            .sites()
            .iter()
            .find(|s| s.wire_words == 6)
            .unwrap();
        let call = &c.frames[s.caller].calls[&(s.block, s.statement)];
        let range = c
            .ranges
            .iter()
            .find(|r| r.function.index() == s.caller)
            .unwrap();
        // Last genuine argument is Blue enum; replace the R9 source slot
        // by previous scalar zero (canonical Red) without affecting result.
        let at = 193 + range.start + call.opcode - 7;
        let f = c.catalog.frame(s.caller);
        assert_eq!(&c.image[at..at + 3], &[0x4c, 0x8b, 0x8d]);
        assert_eq!(
            &c.image[at + 3..at + 7],
            &f.staging(5).unwrap().displacement().to_le_bytes()
        );
        let mut wrong = c.image.clone();
        wrong[at + 3..at + 7].copy_from_slice(&f.staging(4).unwrap().displacement().to_le_bytes());
        assert_eq!(
            rable_semantics::model_linux_elf(&wrong, FUEL)
                .unwrap()
                .exit_arg,
            v
        );
        assert!(compare_register(&wrong, &plan, v, &expected, &traffic).is_err());

        let p = proof(&mixed());
        let c = Candidate::new_modes(&p, PacketMode::Register, LocalMode::CopyLocals).unwrap();
        let mut plan = c.geometry(&p).unwrap();
        let (v, expected, traffic) = required(&c, &mut plan).unwrap();
        compare_register(&c.image, &plan, v, &expected, &traffic).unwrap();
        let (id, block, statement) = p
            .program()
            .functions
            .iter()
            .enumerate()
            .find_map(|(id, f)| {
                f.blocks.iter().enumerate().find_map(|(block, b)| {
                    b.statements.iter().enumerate().find_map(|(i, s)| {
                        matches!(
                            s,
                            Statement::Assign {
                                value: Expr {
                                    kind: ExprKind::Local(_),
                                    ty: Ty::Record { .. }
                                },
                                ..
                            }
                        )
                        .then_some((id, block, i))
                    })
                })
            })
            .unwrap();
        let stage = &c.frames[id].assigns[&(block, statement)];
        assert_eq!(stage.slots.len(), 2);
        let range = c.ranges.iter().find(|r| r.function.index() == id).unwrap();
        let at = 193 + range.start + stage.end + 14;
        assert_eq!(&c.image[at..at + 3], &[0x48, 0x8b, 0x85]);
        assert_eq!(
            &c.image[at + 3..at + 7],
            &stage.slots[1].displacement().to_le_bytes()
        );
        let mut changed = c.image.clone();
        changed[at + 3..at + 7].copy_from_slice(&stage.slots[0].displacement().to_le_bytes());
        assert_eq!(
            rable_semantics::model_linux_elf(&changed, FUEL)
                .unwrap()
                .exit_arg,
            v
        );
        assert!(compare_register(&changed, &plan, v, &expected, &traffic).is_err());
    }
}
