//! Original proof-bound FileFold/Report caller in own O0. This body
//! uses the unchanged fixed runtime and direct source-qualified helper
//! relocations. No helper fallback, ELF or execution is produced.
use super::{
    asm::{
        AsmError, Assembler, Condition, FunctionId, IntegerWidth, Label, Register, ShiftDirection,
        Signedness as MachineSign, StackSlot, fold_frame::FoldSlots,
    },
    file_fold_abi::{self as fold, Arg, FoldAbi, Role, Transport},
    word_width::{Signedness, Width, WordKind},
};
use rable_logic::file_fold::{VerifiedFileFold, VerifiedFileFoldReport};
use rable_mir::{
    byte_buffer::{Exit, LocalType, Op, Operand},
    file_validator::{FileValidatorOp as V, FileValidatorPlan},
};
use std::collections::BTreeSet;
type R<T> = Result<T, String>;
fn err(why: &str) -> String {
    format!("private own O0 file-fold emission: {why}")
}
fn asm<T>(r: Result<T, AsmError>) -> R<T> {
    r.map_err(|why| format!("{why:?}"))
}
const A: Register = Register::Rax;
const C: Register = Register::Rcx;
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Runtime {
    New,
    Push,
    Read,
    Length,
    Capacity,
    Release,
    PathValid,
    OpenReadonly,
    ReadInto,
    Close,
    Utf8,
    Write,
}
impl Runtime {
    pub(super) fn signature(self) -> (&'static str, usize) {
        use crate::buffer_link as b;
        match self {
            Self::New => b::FUNCTIONS[0],
            Self::Push => b::FUNCTIONS[2],
            Self::Read => b::FUNCTIONS[3],
            Self::Length => b::FUNCTIONS[5],
            Self::Capacity => b::FUNCTIONS[6],
            Self::Release => b::FUNCTIONS[7],
            Self::PathValid => b::PATH_VALID_FUNCTION,
            Self::OpenReadonly => b::FILE_FUNCTIONS[0],
            Self::ReadInto => b::FILE_FUNCTIONS[1],
            Self::Close => b::FILE_FUNCTIONS[2],
            Self::Utf8 => b::UTF8_FUNCTION,
            Self::Write => ("rable_io_write_byte", 1),
        }
    }
    fn id(self) -> usize {
        1 + match self {
            Self::New => 0,
            Self::Push => 1,
            Self::Read => 2,
            Self::Length => 3,
            Self::Capacity => 4,
            Self::Release => 5,
            Self::PathValid => 6,
            Self::OpenReadonly => 7,
            Self::ReadInto => 8,
            Self::Close => 9,
            Self::Utf8 => 10,
            Self::Write => 11,
        }
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Target {
    Runtime(Runtime),
    Helper { role: Role, source_index: usize },
}
impl Target {
    fn id(self) -> FunctionId {
        FunctionId::new(match self {
            Self::Runtime(r) => r.id(),
            Self::Helper { role, .. } => match role {
                Role::Init => 20,
                Role::Step => 21,
                Role::Finish => 22,
                Role::Format => 23,
            },
        })
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Site {
    Operation { block: usize, ordinal: usize },
    Tail { block: usize },
    Snapshot,
    Application,
    Report,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Capture {
    pub(super) site: Site,
    pub(super) phase: usize,
    pub(super) target: Target,
    pub(super) opcode: usize,
    pub(super) next: usize,
}
#[derive(Debug)]
pub(super) struct FoldEmission<'p> {
    pub(super) abi: FoldAbi<'p>,
    pub(super) bytes: Vec<u8>,
    pub(super) calls: Vec<Capture>,
    pub(super) imports: BTreeSet<&'static str>,
    pub(super) blocks: Vec<(usize, usize, usize)>,
}
#[derive(Clone, Copy)]
enum Word {
    Imm(u64),
    Slot(StackSlot),
}
#[derive(Clone, Copy)]
struct ReadPacket {
    main: bool,
    file: usize,
    owner: usize,
    peer: usize,
    requested: Operand,
    actual: usize,
    status: usize,
    total: usize,
    limit: u64,
}
struct Emit<'a, 'p> {
    a: Assembler,
    abi: &'a FoldAbi<'p>,
    slots: FoldSlots<'a>,
    source: &'p FileValidatorPlan,
    calls: Vec<Capture>,
    site: Site,
    phase: usize,
    labels: Vec<Label>,
}
impl Emit<'_, '_> {
    fn role(&self, id: usize) -> R<StackSlot> {
        self.slots.slot(self.abi.frame.role(id)?)
    }
    fn w(&self, id: usize) -> R<Word> {
        Ok(Word::Slot(self.role(id)?))
    }
    fn scratch(&self, n: usize) -> R<Word> {
        Ok(Word::Slot(self.slots.scratch(n)?))
    }
    fn value(&self, v: Operand) -> R<Word> {
        Ok(match v {
            Operand::Local(id) => self.w(id)?,
            Operand::U64(n) => Word::Imm(n),
            Operand::U8(n) => Word::Imm(n.into()),
            Operand::Bool(n) => Word::Imm(n.into()),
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
        asm(self.a.store(self.slots.scratch(n)?, reg))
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
    fn capture(&mut self, target: Target) -> R<()> {
        let c = asm(self.a.call_local(target.id()))?;
        self.calls.push(Capture {
            site: self.site,
            phase: self.phase,
            target,
            opcode: c.opcode_offset,
            next: c.return_offset,
        });
        self.phase += 1;
        Ok(())
    }
    fn call(&mut self, r: Runtime, args: &[Word]) -> R<()> {
        if args.len() != r.signature().1 {
            return Err(err("fixed runtime signature differs"));
        }
        for (i, &w) in args.iter().enumerate() {
            self.load(asm(Register::sysv_argument(i))?, w)?;
        }
        self.capture(Target::Runtime(r))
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
    fn read_into(&mut self, p: ReadPacket) -> R<()> {
        let ReadPacket {
            main,
            file,
            owner,
            peer,
            requested,
            actual,
            status,
            total,
            limit,
        } = p;
        let ids = &self.source.ids;
        self.live_file(file)?;
        self.compare(self.w(total)?, Word::Imm(limit), Condition::BelowEq)?;
        self.distinct(owner, peer)?;
        self.exact_buffer(ids.main, limit, self.w(total)?)?;
        self.exact_buffer(ids.probe, 1, Word::Imm(0))?;
        let req = self.value(requested)?;
        self.compare(req, Word::Imm(0), Condition::Above)?;
        let (cap, before) = match main {
            true => {
                self.compare(self.w(total)?, Word::Imm(limit), Condition::Below)?;
                self.load(A, Word::Imm(limit))?;
                self.load(C, self.w(total)?)?;
                asm(self.a.sub(A, C))?;
                self.load(C, req)?;
                asm(self.a.cmp(A, C))?;
                self.require(Condition::Eq)?;
                (limit, self.w(total)?)
            }
            false => {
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
        match main {
            true => self.exact_buffer(peer, 1, Word::Imm(0))?,
            false => self.exact_buffer(peer, limit, self.w(total)?)?,
        }
        // Only publish actual and status after actual post-read metadata checks.
        self.set(actual, self.scratch(0)?)?;
        self.set(status, self.scratch(1)?)
    }
    fn utf8(&mut self, owner: usize, dest: usize) -> R<()> {
        let empty = asm(self.a.new_label())?;
        let done = asm(self.a.new_label())?;
        self.load(A, self.w(owner)?)?;
        self.cmp_imm(0)?;
        asm(self.a.jcc(Condition::Eq, empty))?;
        self.require(Condition::Greater)?;
        self.call(Runtime::Utf8, &[self.w(owner)?])?;
        self.guard(Condition::BelowEq, 1)?;
        self.store(dest, A)?;
        asm(self.a.jmp(done))?;
        asm(self.a.bind(empty))?;
        self.set(dest, Word::Imm(1))?;
        asm(self.a.bind(done))
    }
    fn action(&mut self, op: &V, block: usize) -> R<()> {
        let i = &self.source.ids;
        let limit = self.source.limit;
        match *op {
            V::Base(Op::Assign { dest, value }) => self.set(dest, self.value(value)?),
            V::Base(Op::Eq { dest, left, right }) | V::LtU64 { dest, left, right } => {
                let cc = if matches!(op, V::LtU64 { .. }) {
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
            V::CheckedAddU64 { dest, left, right } => {
                self.load(A, self.value(left)?)?;
                self.load(C, self.value(right)?)?;
                asm(self.a.add(A, C))?;
                self.load(C, self.value(left)?)?;
                asm(self.a.cmp(A, C))?;
                self.require(Condition::AboveEq)?;
                self.store(dest, A)
            }
            V::CheckedSubU64 { dest, left, right } => {
                self.load(A, self.value(left)?)?;
                self.load(C, self.value(right)?)?;
                asm(self.a.cmp(A, C))?;
                self.require(Condition::AboveEq)?;
                asm(self.a.sub(A, C))?;
                self.store(dest, A)
            }
            V::Base(Op::Empty { owner }) => {
                self.exact(owner, 0)?;
                self.set(owner, Word::Imm(0))
            }
            V::Base(Op::ReserveTo {
                owner,
                capacity: Operand::U64(cap),
                success,
            }) => {
                let want = if owner == i.path {
                    (self.source.path.len() as u64, i.path_reserved)
                } else if owner == i.main {
                    (limit, i.main_reserved)
                } else if owner == i.probe {
                    (1, i.probe_reserved)
                } else {
                    return Err(err("reserve source role differs"));
                };
                if (cap, success) != want {
                    return Err(err("reserve exact source capacity/result differs"));
                }
                self.reserve(owner, cap, success)
            }
            V::Base(Op::Push {
                owner,
                byte: Operand::U8(byte),
                success,
            }) if owner == i.path => {
                let idx = i
                    .path_pushes
                    .iter()
                    .position(|v| *v == success)
                    .ok_or_else(|| err("path push index absent"))?;
                if self.source.path.get(idx) != Some(&byte) {
                    return Err(err("literal fixed path byte differs"));
                }
                self.push(owner, byte, success)
            }
            V::Base(Op::PathValid { path, dest }) if path == i.path && dest == i.path_ok => {
                self.path_valid(path, dest)
            }
            V::Base(Op::Utf8Valid { owner, dest }) if owner == i.main && dest == i.valid => {
                self.utf8(owner, dest)
            }
            V::Base(Op::FileReadInto {
                file,
                owner,
                requested,
                actual,
                status,
            }) => {
                let (main, peer) = if block == self.source.cutpoint.read
                    && owner == i.main
                    && requested == Operand::Local(i.requested)
                    && status == i.status
                {
                    (true, i.probe)
                } else if block == self.source.cutpoint.probe
                    && owner == i.probe
                    && requested == Operand::U64(1)
                    && status == i.probe_status
                {
                    (false, i.main)
                } else {
                    return Err(err("exact original read role differs"));
                };
                if file != i.file || actual != i.actual {
                    return Err(err("original descriptor/actual role differs"));
                }
                self.read_into(ReadPacket {
                    main,
                    file,
                    owner,
                    peer,
                    requested,
                    actual,
                    status,
                    total: i.total,
                    limit,
                })
            }
            V::Base(Op::FileClose { file, success })
                if file == i.file && [i.closed, i.denied_closed].contains(&success) =>
            {
                self.close(file, success)
            }
            V::Base(Op::Drop { owner }) if [i.path, i.main, i.probe].contains(&owner) => {
                self.drop_owner(owner)
            }
            _ => Err(err("unsupported original file validator operation")),
        }
    }
    fn snapshot(&mut self) -> R<()> {
        let i = &self.source.ids;
        let limit = self.source.limit;
        let done = asm(self.a.new_label())?;
        self.load(A, self.w(i.primary)?)?;
        self.cmp_imm(1)?;
        asm(self.a.jcc(Condition::Above, done))?;
        self.load(A, self.w(i.closed)?)?;
        self.cmp_imm(1)?;
        asm(self.a.jcc(Condition::Ne, done))?;
        for id in [i.path, i.file, i.probe] {
            self.exact(id, 0)?;
        }
        self.exact(i.complete, 1)?;
        self.compare(self.w(i.total)?, Word::Imm(limit), Condition::BelowEq)?;
        self.exact_buffer(i.main, limit, self.w(i.total)?)?;
        self.set_scratch(3, Word::Imm(0))?;
        if limit > 0 {
            let head = asm(self.a.new_label())?;
            asm(self.a.bind(head))?;
            self.load(A, self.scratch(3)?)?;
            self.load(C, self.w(i.total)?)?;
            asm(self.a.cmp(A, C))?;
            asm(self.a.jcc(Condition::AboveEq, done))?;
            self.call(Runtime::Read, &[self.w(i.main)?, self.scratch(3)?])?;
            self.guard(Condition::BelowEq, 255)?;
            self.load(C, self.scratch(3)?)?;
            self.slots.snapshot_store(&mut self.a)?;
            self.load(A, self.scratch(3)?)?;
            self.load(C, Word::Imm(1))?;
            asm(self.a.add(A, C))?;
            self.save(3, A)?;
            asm(self.a.jmp(head))?;
        }
        asm(self.a.bind(done))
    }
    fn canonical(&mut self, kind: WordKind) -> R<()> {
        match kind {
            WordKind::Bool => self.guard(Condition::BelowEq, 1),
            WordKind::Integer {
                width: Width::W64, ..
            } => Ok(()),
            WordKind::Integer { width, sign } => {
                let width = match width {
                    Width::W8 => IntegerWidth::W8,
                    Width::W16 => IntegerWidth::W16,
                    Width::W32 => IntegerWidth::W32,
                    Width::W64 => IntegerWidth::W64,
                };
                let sign = match sign {
                    Signedness::Signed => MachineSign::Signed,
                    Signedness::Unsigned => MachineSign::Unsigned,
                };
                asm(self.a.mov_reg(C, A))?;
                asm(self.a.normalize_rax(width, sign))?;
                asm(self.a.cmp(A, C))?;
                self.require(Condition::Eq)
            }
        }
    }
    fn helper(&mut self, role: Role) -> R<()> {
        let abi = self.abi;
        let call = abi
            .calls
            .iter()
            .find(|c| c.role == role)
            .ok_or_else(|| err("source-selected helper absent"))?;
        for (i, (arg, _)) in call.arguments.iter().enumerate() {
            match *arg {
                Arg::HiddenResult(r) => self.slots.hidden_address(&mut self.a, r)?,
                Arg::Committed { slot, kind, .. } => {
                    self.load(A, Word::Slot(self.slots.slot(slot)?))?;
                    self.canonical(kind)?;
                }
                Arg::Chunk { slot, .. } => self.load(A, Word::Slot(self.slots.slot(slot)?))?,
            }
            asm(self
                .a
                .store(self.slots.slot(self.abi.frame.stages.word(i)?)?, A))?;
        }
        for (i, (_, transport)) in call.arguments.iter().enumerate() {
            let w = Word::Slot(self.slots.slot(self.abi.frame.stages.word(i)?)?);
            match *transport {
                Transport::Register(r) => self.load(r, w)?,
                Transport::Stack { caller, .. } => {
                    self.load(A, w)?;
                    self.slots.outgoing(&mut self.a, caller, A)?;
                }
            }
        }
        self.capture(Target::Helper {
            role,
            source_index: call.source_index,
        })
    }
    fn canonical_state(&mut self, r: fold::Region) -> R<()> {
        for (i, &kind) in self.abi.state.iter().enumerate() {
            self.load(A, Word::Slot(self.slots.slot(r.word(i)?)?))?;
            self.canonical(kind)?;
        }
        Ok(())
    }
    fn pack_chunk(&mut self) -> R<()> {
        // scratch3 absolute chunk offset, scratch4 actual used (1..16).
        let chunk = self.abi.frame.chunk;
        let lo = self.slots.slot(chunk.word(0)?)?;
        let hi = self.slots.slot(chunk.word(1)?)?;
        self.load(A, Word::Imm(0))?;
        asm(self.a.store(lo, A))?;
        asm(self.a.store(hi, A))?;
        self.load(A, self.scratch(4)?)?;
        asm(self.a.store(self.slots.slot(chunk.word(2)?)?, A))?;
        for byte in 0..16u64 {
            let skip = asm(self.a.new_label())?;
            self.load(A, self.scratch(4)?)?;
            self.cmp_imm(byte)?;
            asm(self.a.jcc(Condition::BelowEq, skip))?;
            self.load(A, self.scratch(3)?)?;
            self.load(C, Word::Imm(byte))?;
            asm(self.a.add(A, C))?;
            self.load(C, self.w(self.source.ids.total)?)?;
            asm(self.a.cmp(A, C))?;
            self.require(Condition::Below)?;
            asm(self.a.mov_reg(C, A))?;
            self.slots.snapshot_load(&mut self.a)?;
            let shift = (byte % 8) * 8;
            if shift != 0 {
                self.load(C, Word::Imm(shift))?;
                asm(self.a.shift_rax(
                    IntegerWidth::W64,
                    MachineSign::Unsigned,
                    ShiftDirection::Left,
                ))?;
            }
            let dst = if byte < 8 { lo } else { hi };
            self.load(C, Word::Slot(dst))?;
            asm(self.a.or(A, C))?;
            asm(self.a.store(dst, A))?;
            asm(self.a.bind(skip))?;
        }
        Ok(())
    }
    fn application(&mut self) -> R<()> {
        let i = &self.source.ids;
        let limit = self.source.limit;
        for id in [i.path, i.file, i.probe, i.main] {
            self.exact(id, 0)?;
        }
        for id in [i.complete, i.closed] {
            self.exact(id, 1)?;
        }
        self.compare(self.w(i.total)?, Word::Imm(limit), Condition::BelowEq)?;
        // Actual snapshot loop count is the initialized prefix extent.
        self.compare(self.scratch(3)?, self.w(i.total)?, Condition::Eq)?;
        self.helper(Role::Init)?;
        self.guard(Condition::Eq, 0)?;
        self.canonical_state(self.abi.frame.committed)?;
        self.set_scratch(3, Word::Imm(0))?;
        if limit > 0 {
            let head = asm(self.a.new_label())?;
            let done = asm(self.a.new_label())?;
            let short = asm(self.a.new_label())?;
            asm(self.a.bind(head))?;
            self.load(A, self.scratch(3)?)?;
            self.load(C, self.w(i.total)?)?;
            asm(self.a.cmp(A, C))?;
            asm(self.a.jcc(Condition::AboveEq, done))?;
            self.load(A, self.w(i.total)?)?;
            self.load(C, self.scratch(3)?)?;
            asm(self.a.sub(A, C))?;
            self.cmp_imm(16)?;
            asm(self.a.jcc(Condition::BelowEq, short))?;
            self.load(A, Word::Imm(16))?;
            asm(self.a.bind(short))?;
            self.guard(Condition::Above, 0)?;
            self.save(4, A)?;
            self.pack_chunk()?;
            self.helper(Role::Step)?;
            self.guard(Condition::Eq, 0)?;
            // Fetch each proposal lane exactly once (the original observer
            // rejects duplicate reads). Validate into private outside-slot
            // stage words before writing any committed state byte.
            for (lane, &kind) in self.abi.state.iter().enumerate() {
                self.load(
                    A,
                    Word::Slot(self.slots.slot(self.abi.frame.proposal.word(lane)?)?),
                )?;
                self.canonical(kind)?;
                asm(self
                    .a
                    .store(self.slots.slot(self.abi.frame.stages.word(lane)?)?, A))?;
            }
            for lane in 0..self.abi.state.len() {
                self.load(
                    A,
                    Word::Slot(self.slots.slot(self.abi.frame.stages.word(lane)?)?),
                )?;
                asm(self
                    .a
                    .store(self.slots.slot(self.abi.frame.committed.word(lane)?)?, A))?;
            }
            self.load(A, self.scratch(3)?)?;
            self.load(C, self.scratch(4)?)?;
            asm(self.a.add(A, C))?;
            self.load(C, self.w(i.total)?)?;
            asm(self.a.cmp(A, C))?;
            self.require(Condition::BelowEq)?;
            self.save(3, A)?;
            asm(self.a.jmp(head))?;
            asm(self.a.bind(done))?;
        }
        self.compare(self.scratch(3)?, self.w(i.total)?, Condition::Eq)?;
        self.helper(Role::Finish)?;
        self.guard(Condition::BelowEq, 127)?;
        if self.abi.frame.report.is_some() {
            self.save(7, A)?;
            self.report()
        } else {
            asm(self.a.epilogue())
        }
    }
    fn report(&mut self) -> R<()> {
        self.site = Site::Report;
        self.phase = 0;
        let r = self
            .abi
            .frame
            .report
            .ok_or_else(|| err("report region absent"))?;
        let used = Word::Slot(self.slots.slot(r.word(2)?)?);
        self.helper(Role::Format)?;
        self.guard(Condition::Eq, 0)?;
        self.compare(used, Word::Imm(16), Condition::BelowEq)?;
        self.set_scratch(4, Word::Imm(0))?;
        let head = asm(self.a.new_label())?;
        let done = asm(self.a.new_label())?;
        let accepted = asm(self.a.new_label())?;
        asm(self.a.bind(head))?;
        self.load(A, self.scratch(4)?)?;
        self.load(C, used)?;
        asm(self.a.cmp(A, C))?;
        asm(self.a.jcc(Condition::AboveEq, done))?;
        self.load(C, self.scratch(4)?)?;
        self.slots.report_load(&mut self.a)?;
        // Fixed single-byte runtime argument, staged before the call.
        self.save(5, A)?;
        self.call(Runtime::Write, &[self.scratch(5)?])?;
        self.cmp_imm(0)?;
        asm(self.a.jcc(Condition::Eq, accepted))?;
        self.guard(Condition::Eq, u64::MAX)?;
        self.load(A, Word::Imm(136))?;
        asm(self.a.epilogue())?;
        asm(self.a.bind(accepted))?;
        self.load(A, self.scratch(4)?)?;
        self.load(C, Word::Imm(1))?;
        asm(self.a.add(A, C))?;
        self.save(4, A)?;
        asm(self.a.jmp(head))?;
        asm(self.a.bind(done))?;
        self.load(A, self.scratch(7)?)?;
        asm(self.a.epilogue())
    }
    fn tail(&mut self, block: usize, tail: &Exit) -> R<()> {
        let i = &self.source.ids;
        match *tail {
            Exit::Goto(next) => asm(self.a.jmp(self.labels[next])),
            Exit::Branch {
                condition,
                then_block,
                else_block,
            } => {
                self.load(A, self.value(condition)?)?;
                self.guard(Condition::BelowEq, 1)?;
                self.cmp_imm(1)?;
                asm(self.a.jcc(Condition::Eq, self.labels[then_block]))?;
                asm(self.a.jmp(self.labels[else_block]))
            }
            Exit::TryOpenReadonly {
                path,
                file,
                error,
                ok_block,
                err_block,
            } => {
                if (path, file, error) != (i.path, i.file, i.error) {
                    return Err(err("original open roles differ"));
                }
                let n = self.source.path.len() as u64;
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
                asm(self.a.jmp(self.labels[err_block]))?;
                asm(self.a.bind(opened))?;
                self.store(file, A)?;
                asm(self.a.jmp(self.labels[ok_block]))
            }
            Exit::Return(Some(status)) => {
                if status == Operand::Local(i.primary) {
                    if block != self.abi.application_block {
                        return Err(err("original application cutpoint differs"));
                    }
                    let transport = asm(self.a.new_label())?;
                    self.load(A, self.value(status)?)?;
                    self.cmp_imm(1)?;
                    asm(self.a.jcc(Condition::Above, transport))?;
                    self.site = Site::Application;
                    self.phase = 0;
                    self.application()?;
                    asm(self.a.bind(transport))?;
                    self.site = Site::Tail { block };
                    self.phase = 0;
                }
                for id in [i.path, i.file, i.probe, i.main] {
                    self.exact(id, 0)?;
                }
                self.load(A, self.value(status)?)?;
                self.guard(Condition::AboveEq, 2)?;
                self.guard(Condition::BelowEq, 7)?;
                self.load(C, Word::Imm(128))?;
                asm(self.a.add(A, C))?;
                asm(self.a.epilogue())
            }
            _ => Err(err("original file validator exit unsupported")),
        }
    }
}
fn check_catalog(abi: &FoldAbi<'_>, calls: &[Capture]) -> R<()> {
    use Runtime as P;
    let source = abi.evidence.fold().acquisition();
    let mut expected = Vec::new();
    let mut add = |site, runtime: Vec<Target>| {
        for (phase, target) in runtime.into_iter().enumerate() {
            expected.push((site, phase, target));
        }
    };
    let rt = |v: Vec<P>| v.into_iter().map(Target::Runtime).collect::<Vec<_>>();
    let helper = |role| -> R<Target> {
        let c = abi
            .calls
            .iter()
            .find(|c| c.role == role)
            .ok_or_else(|| err("source-selected helper absent"))?;
        Ok(Target::Helper {
            role,
            source_index: c.source_index,
        })
    };
    let metadata = [P::Capacity, P::Length];
    for (block, b) in source.blocks.iter().enumerate() {
        for (ordinal, op) in b.ops.iter().enumerate() {
            if (block, ordinal) == abi.snapshot_site {
                add(
                    Site::Snapshot,
                    rt(if source.limit > 0 {
                        vec![P::Capacity, P::Length, P::Read]
                    } else {
                        vec![]
                    }),
                );
            }
            let v = match op {
                V::Base(Op::ReserveTo {
                    capacity: Operand::U64(0),
                    ..
                }) => vec![],
                V::Base(Op::ReserveTo {
                    capacity: Operand::U64(_),
                    ..
                }) => vec![P::New, P::Capacity, P::Length],
                V::Base(Op::Push { .. }) => vec![P::Push],
                V::Base(Op::PathValid { .. }) => vec![P::PathValid],
                V::Base(Op::Utf8Valid { .. }) => vec![P::Utf8],
                V::Base(Op::FileClose { .. }) => vec![P::Close],
                V::Base(Op::Drop { .. }) => vec![P::Release],
                V::Base(Op::FileReadInto { .. }) => {
                    let mut v = vec![];
                    if source.limit > 0 {
                        v.extend(metadata);
                    }
                    v.extend(metadata);
                    v.push(P::ReadInto);
                    if source.limit > 0 {
                        v.extend(metadata);
                    }
                    v.extend(metadata);
                    v
                }
                V::Base(Op::Assign { .. } | Op::Eq { .. } | Op::Empty { .. })
                | V::LtU64 { .. }
                | V::CheckedAddU64 { .. }
                | V::CheckedSubU64 { .. } => vec![],
                _ => return Err(err("source operation outside independent call catalog")),
            };
            add(Site::Operation { block, ordinal }, rt(v));
        }
        match b.exit {
            Exit::TryOpenReadonly { .. } => add(
                Site::Tail { block },
                rt(vec![P::Capacity, P::Length, P::OpenReadonly]),
            ),
            Exit::Return(Some(Operand::Local(id))) if id == source.ids.primary => {
                let mut v = vec![helper(Role::Init)?];
                if source.limit > 0 {
                    v.push(helper(Role::Step)?);
                }
                v.push(helper(Role::Finish)?);
                add(Site::Application, v);
                if abi.frame.report.is_some() {
                    add(
                        Site::Report,
                        vec![helper(Role::Format)?, Target::Runtime(P::Write)],
                    );
                }
            }
            _ => {}
        }
    }
    if expected
        != calls
            .iter()
            .map(|c| (c.site, c.phase, c.target))
            .collect::<Vec<_>>()
    {
        return Err(err(
            "actual call choreography differs from exact original stored source",
        ));
    }
    Ok(())
}
fn emit(abi: FoldAbi<'_>) -> R<FoldEmission<'_>> {
    let source = abi.evidence.fold().acquisition();
    let mut a = Assembler::new();
    let slots = FoldSlots::new(&abi)?;
    asm(a.prologue(slots.layout()))?;
    let labels = (0..source.blocks.len())
        .map(|_| asm(a.new_label()))
        .collect::<R<Vec<_>>>()?;
    let mut e = Emit {
        a,
        abi: &abi,
        slots,
        source,
        calls: vec![],
        site: Site::Tail { block: 0 },
        phase: 0,
        labels,
    };
    for (id, ty) in source.locals.iter().enumerate() {
        if matches!(ty, LocalType::Owner | LocalType::File) {
            e.set(id, Word::Imm(0))?;
        }
    }
    let mut blocks = Vec::new();
    for (block, b) in source.blocks.iter().enumerate() {
        let start = e.a.position();
        asm(e.a.bind(e.labels[block]))?;
        for (ordinal, op) in b.ops.iter().enumerate() {
            if (block, ordinal) == abi.snapshot_site {
                e.site = Site::Snapshot;
                e.phase = 0;
                e.snapshot()?;
            }
            e.site = Site::Operation { block, ordinal };
            e.phase = 0;
            e.action(op, block)?;
        }
        e.site = Site::Tail { block };
        e.phase = 0;
        e.tail(block, &b.exit)?;
        blocks.push((block, start, e.a.position()));
    }
    check_catalog(&abi, &e.calls)?;
    let reloc = asm(e.a.finish_relocatable(FunctionId::new(0)))?;
    if reloc.call_sites().len() != e.calls.len() {
        return Err(err("unexpected raw calls"));
    }
    for (actual, capture) in reloc.call_sites().iter().zip(&e.calls) {
        if actual.target != capture.target.id()
            || actual.opcode_offset != capture.opcode
            || actual.return_offset != capture.next
            || capture.next != capture.opcode + 5
            || reloc.bytes().get(capture.opcode..capture.next) != Some(&[0xe8, 0, 0, 0, 0])
        {
            return Err(err("actual source call placeholder differs"));
        }
    }
    let count = |target| e.calls.iter().filter(|c| c.target == target).count();
    for call in &abi.calls {
        let expected = usize::from(call.role != Role::Step || source.limit > 0);
        if count(Target::Helper {
            role: call.role,
            source_index: call.source_index,
        }) != expected
        {
            return Err(err("exact original helper call site count differs"));
        }
    }
    if count(Target::Runtime(Runtime::Read)) != usize::from(source.limit > 0)
        || count(Target::Runtime(Runtime::ReadInto)) != 2
        || count(Target::Runtime(Runtime::OpenReadonly)) != 1
        || count(Target::Runtime(Runtime::Write)) != usize::from(abi.frame.report.is_some())
    {
        return Err(err("actual original runtime site inventory differs"));
    }
    let imports = e
        .calls
        .iter()
        .filter_map(|c| match c.target {
            Target::Runtime(r) => Some(r.signature().0),
            _ => None,
        })
        .collect();
    let calls = e.calls;
    Ok(FoldEmission {
        abi,
        bytes: reloc.bytes().to_vec(),
        calls,
        imports,
        blocks,
    })
}
pub(super) fn emit_fold(proof: &VerifiedFileFold) -> R<FoldEmission<'_>> {
    emit(fold::plan_fold(proof)?)
}
pub(super) fn emit_report(proof: &VerifiedFileFoldReport) -> R<FoldEmission<'_>> {
    emit(fold::plan_report(proof)?)
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::file_fold::{verify_fixed_file_fold, verify_fixed_file_fold_report};
    const SOURCE: &str = r#"
struct State{count:u64,check:u64,tag:i8,small:i16,medium:i32,wide:i64,top:u32,flag:bool}
#[verified] #[total] fn fold_init()->State {return new State{count:0,check:0,tag:-128,small:-32768,medium:-2147483648,wide:-9223372036854775808,top:4294967295,flag:true};}
#[verified] #[total] fn fold_step(s:State,lo:u64,hi:u64,used:u64)->State requires{s.count<=4096} requires{used>=1 && used<=16}{
    let mut count:u64=s.count+used; if count>4096 {count=4096;}
    return new State{count:count,check:0,tag:s.tag,small:s.small,medium:s.medium,wide:s.wide,top:s.top,flag:!s.flag};
}
#[verified] #[total] fn fold_finish(s:State)->u8 ensures{result<=127}{return 42;}
"#;
    #[test]
    fn exact_original_fold_loop_and_max_frame_all_relocations() {
        let pure =
            rable_mir::pure_file_fold::lower_standalone(&rable_syntax::parse(SOURCE).unwrap())
                .unwrap();
        for n in [0, 17, 4096] {
            let proof = verify_fixed_file_fold(&pure, n).unwrap();
            let e = emit_fold(&proof).unwrap();
            assert!(std::ptr::eq(
                e.abi.evidence.fold().program(),
                proof.projection()
            ));
            assert_eq!(e.abi.frame.snapshot.active, n as u32);
            assert_eq!(e.abi.frame.outgoing.active, 48);
            assert_eq!(
                e.blocks.len(),
                e.abi.evidence.fold().acquisition().blocks.len()
            );
            assert!(
                e.calls
                    .iter()
                    .all(|c| e.bytes.get(c.opcode..c.next) == Some(&[0xe8, 0, 0, 0, 0]))
            );
            assert_eq!(
                e.calls
                    .iter()
                    .filter(|c| matches!(
                        c.target,
                        Target::Helper {
                            role: Role::Step,
                            ..
                        }
                    ))
                    .count(),
                usize::from(n > 0)
            );
            assert_eq!(e.imports.contains(Runtime::Read.signature().0), n > 0);
            assert!(!e.imports.contains(Runtime::Write.signature().0));
            assert!(e.abi.frame.frame_bytes <= 8192);
            if n == 4096 {
                assert!(e.abi.frame.frame_bytes > 4096);
            }
            let mut mutated = e.calls.clone();
            mutated[0].phase += 1;
            assert!(check_catalog(&e.abi, &mutated).is_err());
        }
    }
    #[test]
    fn exact_report_separate_formatter_and_terminal_write() {
        let text = format!(
            "{SOURCE}\nstruct Report{{lo:u64,hi:u64,used:u64}}\n#[verified] #[total] fn fold_report(s:State)->Report{{return new Report{{lo:0,hi:0,used:0}};}}"
        );
        let pure = rable_mir::pure_file_fold::lower_report_standalone(
            &rable_syntax::parse(&text).unwrap(),
        )
        .unwrap();
        let proof = verify_fixed_file_fold_report(&pure, 17).unwrap();
        let e = emit_report(&proof).unwrap();
        let report = e
            .calls
            .iter()
            .filter(|c| c.site == Site::Report)
            .collect::<Vec<_>>();
        assert_eq!(report.len(), 2);
        assert!(matches!(
            report[0].target,
            Target::Helper {
                role: Role::Format,
                ..
            }
        ));
        assert_eq!(report[1].target, Target::Runtime(Runtime::Write));
        assert!(e.imports.contains(Runtime::Write.signature().0));
        assert!(e.abi.frame.report.is_some());
        assert_eq!(e.abi.frame.report.unwrap().active, 24);
        assert_eq!(
            e.abi.frame.report.unwrap().offset,
            e.abi.frame.proposal.offset + e.abi.frame.proposal.storage
        );
        let mut bad = e.calls.clone();
        bad.retain(|c| c.site != Site::Report);
        assert!(check_catalog(&e.abi, &bad).is_err());
    }
}
