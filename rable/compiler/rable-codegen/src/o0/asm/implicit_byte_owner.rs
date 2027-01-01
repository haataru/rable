//! Actual own x86-64 O0 caller body for the original bounded implicit
//! byte-buffer CFG. Machine bytes plus exact runtime call placeholders and
//! micro-step ranges only; no runtime/link/host/default or public admission.
#[cfg(any(
    test,
    feature = "own-o0-file-buffer-model",
    feature = "own-o0-original-byte-model"
))]
use super::super::implicit_byte_owner::Origin;
use super::super::implicit_byte_owner::{Cell, Layout, Predicate, Runtime, Scratch, Step, Value};
#[cfg(any(test, feature = "own-o0-original-byte-model"))]
use super::super::implicit_byte_owner::{Packet, Plan};
use super::{AsmError, Assembler, Condition, FrameLayout, Label, Register, StackSlot};
#[cfg(any(test, feature = "own-o0-original-byte-model"))]
use rable_logic::VerifiedByteBuffer;
use rable_mir::ownership::byte_buffer::LocalType;
use std::collections::{BTreeMap, BTreeSet};
type R<T> = Result<T, String>;
const A: Register = Register::Rax;
const C: Register = Register::Rcx;
#[cfg(any(test, feature = "own-o0-bulk-stream-object"))]
#[path = "implicit_bulk_stream_emit.rs"]
pub(in super::super) mod bulk_stream;
#[cfg(any(test, feature = "own-o0-file-buffer-model"))]
#[path = "implicit_file_owner_emit.rs"]
pub(in super::super) mod file;
#[cfg(any(test, feature = "own-o0-scalar-stream-model"))]
#[path = "implicit_stream_loop_emit.rs"]
pub(in super::super) mod stream;
fn err(s: &str) -> String {
    format!("implicit byte owner machine: {s}")
}
fn asm<T>(r: Result<T, AsmError>) -> R<T> {
    r.map_err(|why| format!("implicit O0 assembler: {why:?}"))
}

/// The exact source packet and branch-local micro-step identity. Branch and
/// child indices are unambiguous: path begins at root step, appends [0|1,i]
/// for each Choose arm, where i is that arm's step index.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in super::super) struct Site {
    pub(in super::super) packet: usize,
    pub(in super::super) path: Vec<usize>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in super::super) struct RuntimeCall {
    pub(in super::super) site: Site,
    pub(in super::super) runtime: Runtime,
    pub(in super::super) args: Vec<Value>,
    pub(in super::super) out: Scratch,
    pub(in super::super) start: usize,
    pub(in super::super) opcode: usize,
    pub(in super::super) next: usize,
    pub(in super::super) end: usize,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in super::super) enum StepKind {
    Store(Cell),
    Bool(Cell),
    Guard { trap: usize },
    Call(Runtime),
    Choose,
    Retag { owner: usize, to_text: bool },
    Goto { block: usize },
    Return,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in super::super) struct StepRange {
    pub(in super::super) site: Site,
    pub(in super::super) kind: StepKind,
    pub(in super::super) start: usize,
    pub(in super::super) end: usize,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in super::super) struct PacketRange {
    pub(in super::super) packet: usize,
    pub(in super::super) block: usize,
    pub(in super::super) statement: Option<usize>,
    pub(in super::super) start: usize,
    pub(in super::super) end: usize,
}
#[derive(Debug, Eq, PartialEq)]
pub(in super::super) struct Emission {
    pub(in super::super) bytes: Vec<u8>,
    pub(in super::super) frame_bytes: u32,
    pub(in super::super) local_words: usize,
    pub(in super::super) entry: usize,
    pub(in super::super) return_kind: Option<LocalType>,
    pub(in super::super) blocks: BTreeMap<usize, usize>,
    pub(in super::super) packets: Vec<PacketRange>,
    pub(in super::super) steps: Vec<StepRange>,
    pub(in super::super) calls: Vec<RuntimeCall>,
}
/// Frame geometry is scoped to the original implicit profile's 256 local
/// words plus precisely its three scratch words. Other O0 frame constructors
/// remain unchanged, including their 256-word limit.
fn frame(layout: &Layout) -> R<FrameLayout> {
    let count = layout.locals.len();
    let slots = count.checked_add(3).ok_or_else(|| err("scratch extent"))?;
    if count > 256
        || layout.scratch != [count, count + 1, count + 2]
        || layout.frame_bytes != (slots * 8 + 15) & !15
        || layout.frame_bytes > 256 * 1024
    {
        return Err(err("implicit frame differs"));
    }
    Ok(FrameLayout {
        slots,
        bytes: u32::try_from(layout.frame_bytes).map_err(|_| err("frame bytes"))?,
    })
}
struct Emit<'a> {
    layout: &'a Layout,
    frame: FrameLayout,
    code: Assembler,
    labels: BTreeMap<usize, Label>,
    blocks: BTreeMap<usize, usize>,
    packets: Vec<PacketRange>,
    steps: Vec<StepRange>,
    calls: Vec<RuntimeCall>,
}
impl Emit<'_> {
    fn slot(&self, cell: Cell) -> R<StackSlot> {
        let displacement = self.layout.displacement(cell)?;
        if displacement >= 0
            || !displacement.unsigned_abs().is_multiple_of(8)
            || displacement.unsigned_abs() > self.frame.frame_bytes()
        {
            return Err(err("cell outside exact frame"));
        }
        Ok(StackSlot {
            slots: self.frame.slot_count(),
            displacement,
        })
    }
    fn load_value(&mut self, reg: Register, value: Value) -> R<()> {
        match value {
            Value::Literal(v) => asm(self.code.mov_imm(reg, v)),
            Value::Cell(cell) => {
                let slot = self.slot(cell)?;
                asm(self.code.load(reg, slot))
            }
        }
    }
    fn store(&mut self, cell: Cell, reg: Register) -> R<()> {
        let slot = self.slot(cell)?;
        asm(self.code.store(slot, reg))
    }
    fn cmp(&mut self, l: Value, r: Value) -> R<()> {
        self.load_value(A, l)?;
        self.load_value(C, r)?;
        asm(self.code.cmp(A, C))
    }
    fn branch_true(&mut self, p: &Predicate, target: Label) -> R<()> {
        match p {
            Predicate::Eq(a, b) => {
                self.cmp(*a, *b)?;
                asm(self.code.jcc(Condition::Eq, target))
            }
            Predicate::UnsignedLe(a, b) => {
                self.cmp(*a, *b)?;
                asm(self.code.jcc(Condition::BelowEq, target))
            }
            Predicate::PositiveSigned(a) => {
                self.cmp(*a, Value::Literal(0))?;
                asm(self.code.jcc(Condition::Greater, target))
            }
            Predicate::OneOf(v, choices) => {
                if choices.is_empty()
                    || choices.len() > 3
                    || choices.iter().copied().collect::<BTreeSet<_>>().len() != choices.len()
                {
                    return Err(err("unexpected status choice catalog"));
                }
                self.load_value(A, *v)?;
                for &choice in choices {
                    asm(self.code.mov_imm(C, choice))?;
                    asm(self.code.cmp(A, C))?;
                    asm(self.code.jcc(Condition::Eq, target))?;
                }
                Ok(())
            }
        }
    }
    fn sequence(&mut self, packet: usize, parent: &[usize], steps: &[Step]) -> R<bool> {
        let mut falls = true;
        for (i, step) in steps.iter().enumerate() {
            if !falls {
                return Err(err("microstep after terminal transfer"));
            }
            let mut path = parent.to_vec();
            path.push(i);
            falls = self.step(Site { packet, path }, step)?;
        }
        Ok(falls)
    }
    fn step(&mut self, site: Site, step: &Step) -> R<bool> {
        let start = self.code.position();
        let mut falls = true;
        let kind = match step {
            Step::Store(cell, v) => {
                self.load_value(A, *v)?;
                self.store(*cell, A)?;
                StepKind::Store(*cell)
            }
            Step::Bool(cell, p) => {
                let yes = asm(self.code.new_label())?;
                let join = asm(self.code.new_label())?;
                self.branch_true(p, yes)?;
                asm(self.code.mov_imm(A, 0))?;
                asm(self.code.jmp(join))?;
                asm(self.code.bind(yes))?;
                asm(self.code.mov_imm(A, 1))?;
                asm(self.code.bind(join))?;
                self.store(*cell, A)?;
                StepKind::Bool(*cell)
            }
            Step::Guard(p) => {
                let ok = asm(self.code.new_label())?;
                self.branch_true(p, ok)?;
                let trap = self.code.position();
                asm(self.code.trap())?;
                asm(self.code.bind(ok))?;
                StepKind::Guard { trap }
            }
            Step::Call { runtime, args, out } => {
                if args.len() != runtime.signature().1.len() {
                    return Err(err("fixed call ABI arity differs"));
                }
                // Only RAX is used for argument transport. Each source word
                // arrives in its own System V argument register, before E8.
                for (i, &arg) in args.iter().enumerate() {
                    self.load_value(A, arg)?;
                    asm(self.code.mov_reg(asm(Register::sysv_argument(i))?, A))?;
                }
                let opcode = self.code.position();
                asm(self.code.emit(&[0xe8, 0, 0, 0, 0]))?;
                let next = self.code.position();
                self.store(Cell::Temp(*out), A)?;
                self.calls.push(RuntimeCall {
                    site: site.clone(),
                    runtime: *runtime,
                    args: args.clone(),
                    out: *out,
                    start,
                    opcode,
                    next,
                    end: self.code.position(),
                });
                StepKind::Call(*runtime)
            }
            Step::Choose { condition, yes, no } => {
                let positive = asm(self.code.new_label())?;
                let negative = asm(self.code.new_label())?;
                self.branch_true(condition, positive)?;
                asm(self.code.jmp(negative))?;
                asm(self.code.bind(positive))?;
                let mut p = site.path.clone();
                p.push(0);
                let yes_falls = self.sequence(site.packet, &p, yes)?;
                let join = if yes_falls {
                    let join = asm(self.code.new_label())?;
                    asm(self.code.jmp(join))?;
                    Some(join)
                } else {
                    None
                };
                asm(self.code.bind(negative))?;
                let mut p = site.path.clone();
                p.push(1);
                let no_falls = self.sequence(site.packet, &p, no)?;
                if let Some(join) = join {
                    asm(self.code.bind(join))?;
                }
                falls = yes_falls || no_falls;
                StepKind::Choose
            }
            Step::Retag { owner, to_text } => {
                if self.layout.locals.get(*owner) != Some(&LocalType::Owner) {
                    return Err(err("retag not original owner"));
                }
                StepKind::Retag {
                    owner: *owner,
                    to_text: *to_text,
                }
            }
            Step::Goto(block) => {
                asm(self.code.jmp(
                    *self
                        .labels
                        .get(block)
                        .ok_or_else(|| err("branch outside reachable graph"))?,
                ))?;
                falls = false;
                StepKind::Goto { block: *block }
            }
            Step::Return(value) => {
                self.load_value(A, *value)?;
                asm(self.code.epilogue())?;
                falls = false;
                StepKind::Return
            }
        };
        self.steps.push(StepRange {
            site,
            kind,
            start,
            end: self.code.position(),
        });
        Ok(falls)
    }
    #[cfg(any(test, feature = "own-o0-original-byte-model"))]
    fn packet(&mut self, ordinal: usize, packet: &Packet<'_>) -> R<()> {
        let (block, statement) = match packet.origin {
            Origin::Op { block, index, .. } => (block, Some(index)),
            Origin::Exit { block, .. } => (block, None),
        };
        let start = self.code.position();
        let falls = self.sequence(ordinal, &[], &packet.steps)?;
        if falls != statement.is_some() {
            return Err(err("source packet/terminator fallthrough differs"));
        }
        self.packets.push(PacketRange {
            packet: ordinal,
            block,
            statement,
            start,
            end: self.code.position(),
        });
        Ok(())
    }
}
/// Sealed original proof: reprepare internally, no detached plan or raw source
/// bytecode injection. Return word remains full original scalar; no low-byte
/// OS exit interpretation in this body. Runtime call records are placeholders.
#[cfg(any(test, feature = "own-o0-original-byte-model"))]
pub(in super::super) fn emit(proof: &VerifiedByteBuffer) -> R<Emission> {
    let plan = Plan::prepare(proof)?;
    plan.check(proof)?;
    let payload = plan.payload();
    let frame = frame(&payload.layout)?;
    if matches!(
        proof.function().return_type,
        Some(LocalType::File | LocalType::Owner)
    ) {
        return Err(err("noncopy return"));
    }
    let mut e = Emit {
        layout: &payload.layout,
        frame,
        code: Assembler::new(),
        labels: BTreeMap::new(),
        blocks: BTreeMap::new(),
        packets: vec![],
        steps: vec![],
        calls: vec![],
    };
    asm(e.code.prologue(frame))?;
    for &block in &payload.order {
        e.labels.insert(block, asm(e.code.new_label())?);
    }
    let mut current = None;
    for (ordinal, packet) in payload.packets.iter().enumerate() {
        let block = match packet.origin {
            Origin::Op { block, .. } | Origin::Exit { block, .. } => block,
        };
        if current != Some(block) {
            if e.blocks.contains_key(&block) {
                return Err(err("repeated source block"));
            }
            current = Some(block);
            asm(e.code.bind(e.labels[&block]))?;
            e.blocks.insert(block, e.code.position());
        }
        e.packet(ordinal, packet)?;
    }
    if e.blocks.keys().copied().collect::<BTreeSet<_>>() != payload.order.iter().copied().collect()
        || e.calls.iter().map(|c| c.runtime).collect::<BTreeSet<_>>() != payload.imports
    {
        return Err(err("emitted source blocks/imports differ"));
    }
    // Every raw E8 is tied to a source microstep. The original source limits
    // imply at most four static calls per operation (append has two alternative sites) plus one per terminator.
    if e.calls.len() > 4 * 4096 + 256 {
        return Err(err("original call extent exceeded"));
    }
    e.steps
        .sort_by(|a, b| (&a.site.packet, &a.site.path).cmp(&(&b.site.packet, &b.site.path)));
    let bytes = asm(e.code.finish())?;
    if e.calls.iter().any(|c| {
        c.next != c.opcode + 5
            || bytes.get(c.opcode..c.next) != Some(&[0xe8, 0, 0, 0, 0])
            || c.start > c.opcode
            || c.end != c.next + 7
    }) {
        return Err(err("actual runtime E8/result capture differs"));
    }
    Ok(Emission {
        bytes,
        frame_bytes: frame.frame_bytes(),
        local_words: payload.layout.locals.len(),
        entry: proof.function().entry,
        return_kind: proof.function().return_type,
        blocks: e.blocks,
        packets: e.packets,
        steps: e.steps,
        calls: e.calls,
    })
}

#[cfg(test)]
mod tests {
    use super::super::super::implicit_byte_owner::Scratch;
    use super::*;
    use rable_mir::ownership::byte_buffer as ir;
    fn checked(source: &str) -> VerifiedByteBuffer {
        let (f, allowed) = ir::lower_source_multi(&rable_syntax::parse(source).unwrap()).unwrap();
        rable_logic::verify_byte_buffer_multi(&f, &allowed).unwrap()
    }
    #[test]
    fn exact_existing_source_machine_bodies_and_stored_call_replies() {
        for source in [
            include_str!("../../../../rable-mir/tests/fixtures/byte-buffer/closed-main.rb"),
            include_str!("../../../../rable-mir/tests/fixtures/byte-buffer/four-owners.rb"),
            include_str!("../../../../rable-mir/tests/fixtures/byte-buffer/string-append.rb"),
            include_str!("../../../../rable-mir/tests/fixtures/byte-buffer/string-roundtrip.rb"),
            include_str!("../../../../rable-mir/tests/fixtures/byte-buffer/utf8-valid.rb"),
            include_str!("../../../../rable-mir/tests/fixtures/byte-buffer/owning-result.rb"),
            include_str!("../../../../rable-mir/tests/fixtures/stdio/echo-byte.rb"),
        ] {
            let proof = checked(source);
            let plan = Plan::prepare(&proof).unwrap();
            let e = emit(&proof).unwrap();
            assert_eq!(e, emit(&proof).unwrap());
            assert_eq!(e.packets.len(), plan.payload().packets.len());
            assert_eq!(e.blocks.len(), plan.payload().order.len());
            assert_eq!(e.frame_bytes as usize, plan.payload().layout.frame_bytes);
            assert!(e.bytes.starts_with(&[0x55, 0x48, 0x89, 0xe5]));
            for call in &e.calls {
                let mut store = vec![0x48, 0x89, 0x85];
                store.extend(
                    plan.payload()
                        .layout
                        .displacement(Cell::Temp(call.out))
                        .unwrap()
                        .to_le_bytes(),
                );
                assert_eq!(&e.bytes[call.next..call.end], store);
                assert_eq!(&e.bytes[call.opcode..call.next], &[0xe8, 0, 0, 0, 0]);
            }
            for step in &e.steps {
                match step.kind {
                    StepKind::Guard { trap } => assert_eq!(&e.bytes[trap..trap + 2], &[0x0f, 0x0b]),
                    StepKind::Retag { .. } => assert_eq!(step.start, step.end),
                    _ => {}
                }
            }
            if plan.payload().needs.bulk {
                let new = e
                    .calls
                    .iter()
                    .find(|c| c.runtime == Runtime::New && c.out == Scratch::FreshToken)
                    .unwrap();
                assert!(e.calls.iter().any(|c| c.runtime == Runtime::Append
                    && c.args.first() == Some(&Value::Cell(Cell::Temp(Scratch::FreshToken)))
                    && c.opcode > new.opcode));
            }
        }
    }
    #[test]
    fn layout_three_scratch_at_exact_original_max_locals_without_generic_frame_widening() {
        let mut f = ir::BufferFunction {
            locals: vec![LocalType::U64; 256],
            params: vec![],
            return_type: None,
            entry: 0,
            blocks: vec![ir::Block {
                ops: vec![],
                exit: ir::Exit::Return(None),
            }],
        };
        f.locals[0] = LocalType::Owner;
        f.blocks[0].ops = vec![ir::Op::Empty { owner: 0 }, ir::Op::Drop { owner: 0 }];
        let p = rable_logic::verify_byte_buffer_multi(&f, &[None]).unwrap();
        let e = emit(&p).unwrap();
        assert_eq!(e.local_words, 256);
        assert_eq!(e.frame_bytes, 2080);
        assert!(FrameLayout::new(259).is_err());
    }
}
