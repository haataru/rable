//! Original proof-bound bounded file-prefix caller in own O0. All call
//! instructions are unlinked E8 placeholders with original source identities;
//! no companion fabrication, runtime changes, ELF, file access or publication.
use super::{
    asm::{
        AsmError, Assembler, Condition, FrameLayout, FunctionId, IntegerWidth, Label, Register,
        ShiftDirection, Signedness, StackSlot,
    },
    file_prefix_lower::{
        self as prefix, Action, PrefixPlan, ReadRole, Runtime, SnapshotBinding, Tail,
    },
    io_abi,
    word_width::WordKind,
};
use rable_logic::file_prefix_composite::VerifiedFilePrefixComposite;
use rable_mir::{
    byte_buffer::{LocalType, Op, Operand},
    file_prefix::FilePrefixOp as F,
    file_validator::FileValidatorOp as V,
};
use std::collections::BTreeSet;

type R<T> = Result<T, String>;
fn err(why: &str) -> String {
    format!("private own O0 file prefix caller: {why}")
}
fn asm<T>(r: Result<T, AsmError>) -> R<T> {
    r.map_err(|why| format!("{why:?}"))
}
const A: Register = Register::Rax;
const C: Register = Register::Rcx;
const D: Register = Register::Rdx;
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Capture {
    pub(super) block: usize,
    /// None denotes an original tail, not an arbitrary attached call.
    pub(super) ordinal: Option<usize>,
    pub(super) phase: usize,
    pub(super) runtime: Runtime,
    pub(super) opcode: usize,
    pub(super) next: usize,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct BlockRange {
    pub(super) source: usize,
    pub(super) start: usize,
    pub(super) tail: usize,
    pub(super) end: usize,
}
#[derive(Debug)]
pub(super) struct PrefixEmission<'p> {
    pub(super) proof: &'p VerifiedFilePrefixComposite,
    pub(super) layout: FrameLayout,
    pub(super) bytes: Vec<u8>,
    pub(super) calls: Vec<Capture>,
    pub(super) blocks: Vec<BlockRange>,
    pub(super) imports: BTreeSet<&'static str>,
    pub(super) selected: usize,
}
// Encoder-only local relocation key. Linker must bind exact original
// symbol, not interpret these numbers as source function identities.
fn target(r: Runtime) -> FunctionId {
    FunctionId::new(match r {
        Runtime::New => 1,
        Runtime::Push => 2,
        Runtime::Read => 3,
        Runtime::Length => 4,
        Runtime::Capacity => 5,
        Runtime::Release => 6,
        Runtime::PathValid => 7,
        Runtime::OpenReadonly => 8,
        Runtime::ReadInto => 9,
        Runtime::Close => 10,
        Runtime::Callback => 11,
    })
}
#[derive(Clone, Copy)]
enum Word {
    Imm(u64),
    Slot(StackSlot),
}
struct Emit<'a, 'p> {
    a: Assembler,
    plan: &'a PrefixPlan<'p>,
    calls: Vec<Capture>,
    site: (usize, Option<usize>),
    phase: usize,
    allowed: &'static [Runtime],
    labels: Vec<Label>,
}
impl Emit<'_, '_> {
    fn role(&self, id: usize) -> R<StackSlot> {
        self.plan.role(id)
    }
    fn w(&self, id: usize) -> R<Word> {
        Ok(Word::Slot(self.role(id)?))
    }
    fn scratch(&self, n: usize) -> R<Word> {
        Ok(Word::Slot(self.plan.scratch(n)?))
    }
    fn value(&self, v: Operand) -> R<Word> {
        Ok(match v {
            Operand::U64(v) => Word::Imm(v),
            Operand::U8(v) => Word::Imm(v.into()),
            Operand::Bool(v) => Word::Imm(v.into()),
            Operand::Local(id) => self.w(id)?,
        })
    }
    fn load(&mut self, reg: Register, w: Word) -> R<()> {
        match w {
            Word::Imm(n) if matches!(reg, A | C) => asm(self.a.mov_imm(reg, n)),
            Word::Imm(n) => {
                asm(self.a.mov_imm(A, n))?;
                asm(self.a.mov_reg(reg, A))
            }
            Word::Slot(s) => asm(self.a.load(reg, s)),
        }
    }
    fn store(&mut self, id: usize, reg: Register) -> R<()> {
        asm(self.a.store(self.role(id)?, reg))
    }
    fn save(&mut self, n: usize, reg: Register) -> R<()> {
        asm(self.a.store(self.plan.scratch(n)?, reg))
    }
    fn set(&mut self, id: usize, w: Word) -> R<()> {
        self.load(A, w)?;
        self.store(id, A)
    }
    fn set_scratch(&mut self, n: usize, w: Word) -> R<()> {
        self.load(A, w)?;
        self.save(n, A)
    }
    fn require(&mut self, cc: Condition) -> R<()> {
        let okay = asm(self.a.new_label())?;
        asm(self.a.jcc(cc, okay))?;
        asm(self.a.trap())?;
        asm(self.a.bind(okay))
    }
    fn cmp_imm(&mut self, n: u64) -> R<()> {
        asm(self.a.mov_imm(C, n))?;
        asm(self.a.cmp(A, C))
    }
    fn guard(&mut self, cc: Condition, n: u64) -> R<()> {
        self.cmp_imm(n)?;
        self.require(cc)
    }
    fn compare(&mut self, l: Word, r: Word, cc: Condition) -> R<()> {
        self.load(A, l)?;
        self.load(C, r)?;
        asm(self.a.cmp(A, C))?;
        self.require(cc)
    }
    fn exact(&mut self, id: usize, n: u64) -> R<()> {
        self.compare(self.w(id)?, Word::Imm(n), Condition::Eq)
    }
    fn live_owner(&mut self, owner: usize) -> R<()> {
        self.load(A, self.w(owner)?)?;
        self.guard(Condition::Greater, 0)
    }
    fn live_file(&mut self, file: usize) -> R<()> {
        self.load(A, self.w(file)?)?;
        self.guard(Condition::Above, i64::MIN as u64)
    }
    fn call(&mut self, r: Runtime, args: &[Word]) -> R<()> {
        let (_, arity, _) = r.signature();
        if args.len() != arity || !self.allowed.contains(&r) {
            return Err(err("runtime outside exact source operation or arity"));
        }
        for (i, &w) in args.iter().enumerate() {
            self.load(asm(Register::sysv_argument(i))?, w)?;
        }
        let c = asm(self.a.call_local(target(r)))?;
        self.calls.push(Capture {
            block: self.site.0,
            ordinal: self.site.1,
            phase: self.phase,
            runtime: r,
            opcode: c.opcode_offset,
            next: c.return_offset,
        });
        self.phase += 1;
        Ok(())
    }
    fn exact_buffer(&mut self, owner: usize, cap: u64, len: Word) -> R<()> {
        if cap == 0 {
            self.exact(owner, 0)?;
            self.compare(len, Word::Imm(0), Condition::Eq)?;
        } else {
            self.live_owner(owner)?;
            self.call(Runtime::Capacity, &[self.w(owner)?])?;
            self.guard(Condition::Eq, cap)?;
            self.call(Runtime::Length, &[self.w(owner)?])?;
            self.load(C, len)?;
            asm(self.a.cmp(A, C))?;
            self.require(Condition::Eq)?;
        }
        Ok(())
    }
    fn distinct(&mut self, a: usize, b: usize) -> R<()> {
        self.compare(self.w(a)?, self.w(b)?, Condition::Ne)
    }
    fn status_bool(&mut self, dest: usize, err_raw: u64) -> R<()> {
        let okay = asm(self.a.new_label())?;
        let end = asm(self.a.new_label())?;
        self.cmp_imm(0)?;
        asm(self.a.jcc(Condition::Eq, okay))?;
        self.guard(Condition::Eq, err_raw)?;
        self.set(dest, Word::Imm(0))?;
        asm(self.a.jmp(end))?;
        asm(self.a.bind(okay))?;
        self.set(dest, Word::Imm(1))?;
        asm(self.a.bind(end))
    }
    fn reserve(&mut self, owner: usize, cap: u64, success: usize) -> R<()> {
        self.exact(owner, 0)?;
        if cap == 0 {
            return self.set(success, Word::Imm(1));
        }
        self.call(Runtime::New, &[Word::Imm(cap)])?;
        let accepted = asm(self.a.new_label())?;
        let done = asm(self.a.new_label())?;
        self.cmp_imm(0)?;
        asm(self.a.jcc(Condition::Greater, accepted))?;
        self.guard(Condition::Eq, (-7i64) as u64)?;
        self.set(success, Word::Imm(0))?;
        asm(self.a.jmp(done))?;
        asm(self.a.bind(accepted))?;
        self.store(owner, A)?;
        self.exact_buffer(owner, cap, Word::Imm(0))?;
        self.set(success, Word::Imm(1))?;
        asm(self.a.bind(done))
    }
    fn push(&mut self, owner: usize, byte: u8, success: usize) -> R<()> {
        let empty = asm(self.a.new_label())?;
        let done = asm(self.a.new_label())?;
        self.load(A, self.w(owner)?)?;
        self.cmp_imm(0)?;
        asm(self.a.jcc(Condition::Eq, empty))?;
        self.require(Condition::Greater)?;
        self.call(Runtime::Push, &[self.w(owner)?, Word::Imm(byte.into())])?;
        self.status_bool(success, (-4i64) as u64)?;
        asm(self.a.jmp(done))?;
        asm(self.a.bind(empty))?;
        self.set(success, Word::Imm(0))?;
        asm(self.a.bind(done))
    }
    fn path_valid(&mut self, path: usize, dest: usize) -> R<()> {
        let empty = asm(self.a.new_label())?;
        let done = asm(self.a.new_label())?;
        self.load(A, self.w(path)?)?;
        self.cmp_imm(0)?;
        asm(self.a.jcc(Condition::Eq, empty))?;
        self.require(Condition::Greater)?;
        self.call(Runtime::PathValid, &[self.w(path)?])?;
        self.guard(Condition::BelowEq, 1)?;
        self.store(dest, A)?;
        asm(self.a.jmp(done))?;
        asm(self.a.bind(empty))?;
        self.set(dest, Word::Imm(0))?;
        asm(self.a.bind(done))
    }
    fn drop_owner(&mut self, owner: usize) -> R<()> {
        let empty = asm(self.a.new_label())?;
        self.load(A, self.w(owner)?)?;
        self.cmp_imm(0)?;
        asm(self.a.jcc(Condition::Eq, empty))?;
        self.require(Condition::Greater)?;
        self.call(Runtime::Release, &[self.w(owner)?])?;
        self.guard(Condition::Eq, 0)?;
        asm(self.a.bind(empty))?;
        self.set(owner, Word::Imm(0))
    }
    fn close(&mut self, file: usize, success: usize) -> R<()> {
        self.live_file(file)?;
        self.call(Runtime::Close, &[self.w(file)?])?;
        self.status_bool(success, (-10i64) as u64)?;
        // Both normal responses consume the original file capability.
        self.set(file, Word::Imm(0))
    }
    fn read_into(&mut self, action: Action) -> R<()> {
        let Action::ReadInto {
            role,
            file,
            owner,
            requested,
            actual,
            status,
            total,
            limit,
            peer,
        } = action
        else {
            return Err(err("not a read packet"));
        };
        let ids = &self.plan.source().ids;
        self.live_file(file)?;
        self.compare(self.w(total)?, Word::Imm(limit), Condition::BelowEq)?;
        self.distinct(owner, peer)?;
        self.exact_buffer(ids.main, limit, self.w(total)?)?;
        self.exact_buffer(ids.probe, 1, Word::Imm(0))?;
        let req = self.value(requested)?;
        self.compare(req, Word::Imm(0), Condition::Above)?;
        let (cap, before) = match role {
            ReadRole::MainRemaining => {
                self.compare(self.w(total)?, Word::Imm(limit), Condition::Below)?;
                self.load(A, Word::Imm(limit))?;
                self.load(C, self.w(total)?)?;
                asm(self.a.sub(A, C))?;
                self.load(C, req)?;
                asm(self.a.cmp(A, C))?;
                self.require(Condition::Eq)?;
                (limit, self.w(total)?)
            }
            ReadRole::DistinctProbe => {
                self.exact(total, limit)?;
                self.compare(req, Word::Imm(1), Condition::Eq)?;
                (1, Word::Imm(0))
            }
        };
        self.call(Runtime::ReadInto, &[self.w(file)?, self.w(owner)?, req])?;
        let eof = asm(self.a.new_label())?;
        let error = asm(self.a.new_label())?;
        let joined = asm(self.a.new_label())?;
        self.cmp_imm(0)?;
        asm(self.a.jcc(Condition::Eq, eof))?;
        self.cmp_imm((-10i64) as u64)?;
        asm(self.a.jcc(Condition::Eq, error))?;
        self.load(C, req)?;
        asm(self.a.cmp(A, C))?;
        self.require(Condition::BelowEq)?;
        self.save(0, A)?;
        self.set_scratch(1, Word::Imm(0))?;
        asm(self.a.jmp(joined))?;
        asm(self.a.bind(eof))?;
        self.set_scratch(0, Word::Imm(0))?;
        self.set_scratch(1, Word::Imm(1))?;
        asm(self.a.jmp(joined))?;
        asm(self.a.bind(error))?;
        self.set_scratch(0, Word::Imm(0))?;
        self.set_scratch(1, Word::Imm(2))?;
        asm(self.a.bind(joined))?;
        self.load(A, before)?;
        self.load(C, self.scratch(0)?)?;
        asm(self.a.add(A, C))?;
        self.load(C, before)?;
        asm(self.a.cmp(A, C))?;
        self.require(Condition::AboveEq)?;
        self.guard(Condition::BelowEq, cap)?;
        self.save(2, A)?;
        self.exact_buffer(owner, cap, self.scratch(2)?)?;
        match role {
            ReadRole::MainRemaining => self.exact_buffer(peer, 1, Word::Imm(0))?,
            ReadRole::DistinctProbe => self.exact_buffer(peer, limit, self.w(total)?)?,
        }
        // Only publish actual and status after actual post-read metadata checks.
        self.set(actual, self.scratch(0)?)?;
        self.set(status, self.scratch(1)?)
    }
    fn snapshot(&mut self, b: SnapshotBinding) -> R<()> {
        self.exact(b.complete, 1)?;
        self.live_file(b.file)?;
        self.compare(self.w(b.total)?, Word::Imm(b.limit), Condition::BelowEq)?;
        self.distinct(b.owner, b.empty_probe)?;
        self.exact_buffer(b.owner, b.limit, self.w(b.total)?)?;
        self.exact_buffer(b.empty_probe, 1, Word::Imm(0))?;
        self.set(b.copy.used, self.w(b.total)?)?;
        self.set(b.copy.lo, Word::Imm(0))?;
        self.set(b.copy.hi, Word::Imm(0))?;
        for index in 0..b.limit {
            let skip = asm(self.a.new_label())?;
            self.load(A, self.w(b.total)?)?;
            self.cmp_imm(index)?;
            asm(self.a.jcc(Condition::BelowEq, skip))?;
            self.call(Runtime::Read, &[self.w(b.owner)?, Word::Imm(index)])?;
            self.guard(Condition::BelowEq, 255)?;
            let shift = (index % 8) * 8;
            if shift != 0 {
                self.load(C, Word::Imm(shift))?;
                asm(self.a.shift_rax(
                    IntegerWidth::W64,
                    Signedness::Unsigned,
                    ShiftDirection::Left,
                ))?;
            }
            let lane = if index < 8 { b.copy.lo } else { b.copy.hi };
            self.load(C, self.w(lane)?)?;
            asm(self.a.or(A, C))?;
            self.store(lane, A)?;
            asm(self.a.bind(skip))?;
        }
        self.exact_buffer(b.owner, b.limit, self.w(b.total)?)?;
        self.exact_buffer(b.empty_probe, 1, Word::Imm(0))
    }
    fn scalar(&mut self, source: &F) -> R<()> {
        match *source {
            F::Acquisition(V::Base(Op::Assign { dest, value })) => {
                self.set(dest, self.value(value)?)
            }
            F::Acquisition(V::Base(Op::Eq { dest, left, right }))
            | F::Acquisition(V::LtU64 { dest, left, right }) => {
                let cc = if matches!(source, F::Acquisition(V::LtU64 { .. })) {
                    Condition::Below
                } else {
                    Condition::Eq
                };
                self.load(A, self.value(left)?)?;
                self.load(C, self.value(right)?)?;
                asm(self.a.cmp(A, C))?;
                asm(self.a.setcc(A, cc))?;
                self.store(dest, A)
            }
            F::Acquisition(V::CheckedAddU64 { dest, left, right }) => {
                self.load(A, self.value(left)?)?;
                self.load(C, self.value(right)?)?;
                asm(self.a.add(A, C))?;
                self.load(C, self.value(left)?)?;
                asm(self.a.cmp(A, C))?;
                self.require(Condition::AboveEq)?;
                self.store(dest, A)
            }
            F::Acquisition(V::CheckedSubU64 { dest, left, right }) => {
                self.load(A, self.value(left)?)?;
                self.load(C, self.value(right)?)?;
                asm(self.a.cmp(A, C))?;
                self.require(Condition::AboveEq)?;
                asm(self.a.sub(A, C))?;
                self.store(dest, A)
            }
            _ => Err(err("source scalar op differs")),
        }
    }
    fn action(&mut self, source: &F, action: Action) -> R<()> {
        match action {
            Action::Scalar => self.scalar(source),
            Action::Empty { owner } => {
                self.exact(owner, 0)?;
                self.set(owner, Word::Imm(0))
            }
            Action::ReserveExact {
                owner,
                capacity,
                success,
                ..
            } => self.reserve(owner, capacity, success),
            Action::PushPath {
                owner,
                byte,
                success,
            } => self.push(owner, byte, success),
            Action::PathValid { path, dest } => self.path_valid(path, dest),
            Action::ReadInto { .. } => self.read_into(action),
            Action::Close { file, success } => self.close(file, success),
            Action::Drop { owner } => self.drop_owner(owner),
            Action::Snapshot(b) => self.snapshot(b),
        }
    }
    fn tail(&mut self, tail: Tail) -> R<()> {
        match tail {
            Tail::Goto(id) => asm(self.a.jmp(self.labels[id])),
            Tail::Branch { condition, yes, no } => {
                self.load(A, self.value(condition)?)?;
                self.guard(Condition::BelowEq, 1)?;
                self.cmp_imm(1)?;
                asm(self.a.jcc(Condition::Eq, self.labels[yes]))?;
                asm(self.a.jmp(self.labels[no]))
            }
            Tail::Open {
                path,
                file,
                error,
                ok,
                err: failed,
            } => {
                let n = self.plan.source().path.len() as u64;
                self.exact(file, 0)?;
                self.exact_buffer(path, n, Word::Imm(n))?;
                self.call(Runtime::OpenReadonly, &[self.w(path)?])?;
                let opened = asm(self.a.new_label())?;
                let denied = asm(self.a.new_label())?;
                self.cmp_imm(i64::MIN as u64)?;
                asm(self.a.jcc(Condition::Above, opened))?;
                self.cmp_imm(1)?;
                asm(self.a.jcc(Condition::Eq, denied))?;
                self.guard(Condition::Eq, 3)?;
                asm(self.a.bind(denied))?;
                self.store(error, A)?;
                asm(self.a.jmp(self.labels[failed]))?;
                asm(self.a.bind(opened))?;
                self.store(file, A)?;
                asm(self.a.jmp(self.labels[ok]))
            }
            Tail::Ready(binding) => {
                for id in binding.require_zero {
                    self.exact(id, 0)?;
                }
                for id in binding.require_true {
                    self.exact(id, 1)?;
                }
                self.compare(
                    self.w(binding.copy.used)?,
                    Word::Imm(binding.limit),
                    Condition::BelowEq,
                )?;
                self.compare(
                    self.w(binding.copy.used)?,
                    self.w(binding.exact_used)?,
                    Condition::Eq,
                )?;
                let abi = io_abi::prefix_callback(self.plan)?;
                if abi.selected != binding.wrapper
                    || !std::ptr::eq(abi.body, self.plan.callback().entries().wrapper)
                    || abi.result
                        != WordKind::from_ty(&rable_mir::Ty::U8)
                            .map_err(|why| format!("{why:?}"))?
                    || abi.args.len() != 3
                {
                    return Err(err("conditional ABI binding differs"));
                }
                let mut args = Vec::new();
                for (position, arg) in abi.args.iter().enumerate() {
                    if arg.position != position
                        || arg.formal != abi.body.params[position]
                        || arg.kind
                            != WordKind::from_ty(&rable_mir::Ty::U64)
                                .map_err(|why| format!("{why:?}"))?
                        || arg.register != asm(Register::sysv_argument(position))?
                    {
                        return Err(err("original conditional argument identity differs"));
                    }
                    let id = arg.origin.local()?;
                    self.load(A, self.w(id)?)?;
                    asm(self.a.store(arg.stage, A))?;
                    args.push(Word::Slot(arg.stage));
                }
                self.call(Runtime::Callback, &args)?;
                self.guard(Condition::Eq, 0)?;
                asm(self.a.mov_reg(A, D))?;
                self.guard(Condition::BelowEq, abi.result_max)?;
                asm(self.a.epilogue())
            }
            Tail::Failed { code } => {
                // Ordinary transport failures never request the callback.
                let ids = &self.plan.source().ids;
                for id in [ids.path, ids.main, ids.probe, ids.file] {
                    self.exact(id, 0)?;
                }
                self.load(A, self.value(code)?)?;
                self.guard(Condition::AboveEq, 2)?;
                self.guard(Condition::BelowEq, 7)?;
                self.load(C, Word::Imm(128))?;
                asm(self.a.add(A, C))?;
                asm(self.a.epilogue())
            }
        }
    }
}
// Recompute the exact static runtime chronology independently of emitted
// call captures. Conditional calls remain static placeholders even when a
// source branch is unreachable in a particular complete observation.
fn expected_action(action: Action) -> Vec<Runtime> {
    use Runtime as P;
    let metadata = [P::Capacity, P::Length];
    match action {
        Action::Scalar | Action::Empty { .. } | Action::ReserveExact { capacity: 0, .. } => vec![],
        Action::ReserveExact { .. } => vec![P::New, P::Capacity, P::Length],
        Action::PushPath { .. } => vec![P::Push],
        Action::PathValid { .. } => vec![P::PathValid],
        Action::Close { .. } => vec![P::Close],
        Action::Drop { .. } => vec![P::Release],
        Action::ReadInto { limit, .. } => {
            let mut expected = Vec::new();
            if limit > 0 {
                expected.extend(metadata);
            }
            expected.extend(metadata);
            expected.push(P::ReadInto);
            // After the operation the selected owner is checked first.
            // Either way the same inventory of Cap/Len calls occurs.
            if limit > 0 {
                expected.extend(metadata);
            }
            expected.extend(metadata);
            expected
        }
        Action::Snapshot(binding) => {
            let mut expected = Vec::new();
            if binding.limit > 0 {
                expected.extend(metadata);
            }
            expected.extend(metadata);
            expected.extend(std::iter::repeat_n(P::Read, binding.limit as usize));
            if binding.limit > 0 {
                expected.extend(metadata);
            }
            expected.extend(metadata);
            expected
        }
    }
}
fn check_catalog(plan: &PrefixPlan<'_>, calls: &[Capture]) -> R<()> {
    let mut expected = Vec::new();
    for b in plan.blocks() {
        for i in &b.instructions {
            for (phase, runtime) in expected_action(i.action).into_iter().enumerate() {
                expected.push((b.id, Some(i.ordinal), phase, runtime));
            }
        }
        for (phase, &runtime) in b.tail.imports().iter().enumerate() {
            expected.push((b.id, None, phase, runtime));
        }
    }
    if expected
        != calls
            .iter()
            .map(|c| (c.block, c.ordinal, c.phase, c.runtime))
            .collect::<Vec<_>>()
    {
        return Err(err(
            "actual call choreography differs from exact source catalog",
        ));
    }
    Ok(())
}
pub(super) fn emit_prefix(proof: &VerifiedFilePrefixComposite) -> R<PrefixEmission<'_>> {
    let plan = prefix::plan_file_prefix(proof)?;
    let abi = io_abi::prefix_callback(&plan)?;
    if !std::ptr::eq(plan.proof(), proof)
        || plan.cases().len() != proof.cases().len()
        || plan.cases().iter().any(|row| {
            row.lifecycle.reason != row.proof.reason
                || !proof
                    .cases()
                    .iter()
                    .any(|original| std::ptr::eq(original, row.proof))
                || (row.terminal == rable_logic::file_prefix_rule::Terminal::SnapshotReady)
                    != matches!(
                        row.proof.returned,
                        rable_logic::file_prefix_composite::CompositeReturn::Application { .. }
                    )
        })
    {
        return Err(err("original terminal proof identity differs"));
    }
    let selected = abi.selected;
    let mut a = Assembler::new();
    let labels = (0..plan.blocks().len())
        .map(|_| asm(a.new_label()))
        .collect::<R<Vec<_>>>()?;
    let mut e = Emit {
        a,
        plan: &plan,
        calls: vec![],
        site: (0, None),
        phase: 0,
        allowed: &[],
        labels,
    };
    asm(e.a.prologue(plan.layout()))?;
    // Only physical owner/file initialization. Original graph still
    // provides scalar definite initialization; do not relax source proof.
    for (id, ty) in plan.source().locals.iter().enumerate() {
        if matches!(ty, LocalType::Owner | LocalType::File) {
            e.set(id, Word::Imm(0))?;
        }
    }
    let mut blocks = Vec::new();
    for b in plan.blocks() {
        if !std::ptr::eq(b.source, &plan.source().blocks[b.id]) {
            return Err(err("original block identity differs"));
        }
        let start = e.a.position();
        asm(e.a.bind(e.labels[b.id]))?;
        for i in &b.instructions {
            e.site = (b.id, Some(i.ordinal));
            e.phase = 0;
            e.allowed = i.action.imports();
            e.action(i.source, i.action)?;
        }
        let tail = e.a.position();
        e.site = (b.id, None);
        e.phase = 0;
        e.allowed = b.tail.imports();
        e.tail(b.tail)?;
        blocks.push(BlockRange {
            source: b.id,
            start,
            tail,
            end: e.a.position(),
        });
    }
    check_catalog(&plan, &e.calls)?;
    let reloc = asm(e.a.finish_relocatable(FunctionId::new(0)))?;
    if reloc.call_sites().len() != e.calls.len() {
        return Err(err("unexpected raw calls"));
    }
    for (actual, capture) in reloc.call_sites().iter().zip(&e.calls) {
        if actual.target != target(capture.runtime)
            || actual.opcode_offset != capture.opcode
            || actual.return_offset != capture.next
            || capture.next != capture.opcode + 5
            || reloc.bytes().get(capture.opcode..capture.next) != Some(&[0xe8, 0, 0, 0, 0])
        {
            return Err(err("relocation placeholder/source target differs"));
        }
    }
    if e.calls
        .iter()
        .filter(|c| c.runtime == Runtime::Callback)
        .count()
        != 1
        || e.calls
            .iter()
            .filter(|c| c.runtime == Runtime::Read)
            .count()
            != plan.source().limit as usize
        || e.calls
            .iter()
            .filter(|c| c.runtime == Runtime::ReadInto)
            .count()
            != 2
        || e.calls
            .iter()
            .filter(|c| c.runtime == Runtime::OpenReadonly)
            .count()
            != 1
    {
        return Err(err("exact acquisition/callback site counts differ"));
    }
    let imports = e.calls.iter().map(|c| c.runtime.signature().0).collect();
    Ok(PrefixEmission {
        proof,
        layout: plan.layout(),
        bytes: reloc.bytes().to_vec(),
        calls: e.calls,
        blocks,
        imports,
        selected,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::file_prefix_composite::verify_file_prefix_composite;
    use rable_mir::file_prefix_composite::check_file_prefix_composite_source;
    fn source(n: u64) -> String {
        let a = include_str!(
            "../../../rable-mir/tests/fixtures/file-prefix/acquire-prefix-draft.rb.txt"
        );
        let b = include_str!(
            "../../../rable-mir/tests/fixtures/file-prefix/composite-entry-draft.rb.txt"
        );
        format!("{a}\n{b}")
            .replace("\r\n", "\n")
            .replace(
                "vec_try_reserve(&mut main_bytes, 16)",
                &format!("vec_try_reserve(&mut main_bytes, {n})"),
            )
            .replace("total < 16", &format!("total < {n}"))
            .replace("total <= 16", &format!("total <= {n}"))
            .replace(
                "proof_cap(&main_bytes) == 16",
                &format!("proof_cap(&main_bytes) == {n}"),
            )
            .replace("16 - total", &format!("{n} - total"))
            .replace("total == 16", &format!("total == {n}"))
    }
    #[test]
    fn exact_original_caller_and_all_static_call_sites() {
        for n in [0, 1, 16] {
            let original =
                check_file_prefix_composite_source(&rable_syntax::parse(&source(n)).unwrap())
                    .unwrap();
            let proof = verify_file_prefix_composite(&original).unwrap();
            let plan = prefix::plan_file_prefix(&proof).unwrap();
            let e = emit_prefix(&proof).unwrap();
            assert!(std::ptr::eq(e.proof, &proof));
            assert_eq!(e.layout, plan.layout());
            assert_eq!(e.selected, plan.callback().wrapper_index());
            assert_eq!(e.blocks.len(), plan.blocks().len());
            assert!(e.blocks.iter().enumerate().all(|(i, b)| b.source == i
                && b.start <= b.tail
                && b.tail < b.end
                && b.end <= e.bytes.len()));
            assert_eq!(
                e.calls
                    .iter()
                    .filter(|c| c.runtime == Runtime::Read)
                    .count(),
                n as usize
            );
            assert_eq!(
                e.calls
                    .iter()
                    .filter(|c| c.runtime == Runtime::ReadInto)
                    .count(),
                2
            );
            assert_eq!(
                e.calls
                    .iter()
                    .filter(|c| c.runtime == Runtime::Callback)
                    .count(),
                1
            );
            let callback = e
                .calls
                .iter()
                .find(|c| c.runtime == Runtime::Callback)
                .unwrap();
            assert_eq!(
                (callback.block, callback.ordinal),
                (plan.source().cutpoints.ready, None)
            );
            assert!(
                e.calls
                    .iter()
                    .all(|c| e.bytes.get(c.opcode..c.next) == Some(&[0xe8, 0, 0, 0, 0]))
            );
            assert_eq!(
                e.imports,
                e.calls.iter().map(|c| c.runtime.signature().0).collect()
            );
            assert_eq!(e.imports.contains(Runtime::Read.signature().0), n > 0);
            let mut wrong = e.calls.clone();
            wrong[0].phase += 1;
            assert!(check_catalog(&plan, &wrong).is_err());
            wrong = e.calls.clone();
            wrong.retain(|c| c.runtime != Runtime::Callback);
            assert!(check_catalog(&plan, &wrong).is_err());
        }
    }
}
