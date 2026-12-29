//! Original repeated StreamReport caller emitted in own O0. The private
//! conditional aggregate companion is not yet admitted; only unlinked
//! direct calls and exact existing observer metadata are returned.
use super::{
    asm::{
        AsmError, Assembler, Condition, FunctionId, IntegerWidth, Label, Register, ShiftDirection,
        Signedness as MachineSign,
    },
    stream_report_abi::{self as stream, Arg, Plan, Region, Role, Transport},
    word_width::{Signedness, Width, WordKind},
};
use rable_logic::VerifiedStreamTransition;
use rable_mir::{Ty, pure_line_io as line};
use rable_semantics::{
    RepeatedStreamFixtureFrame, RepeatedStreamStop as Stop, StreamFixtureScalar,
};
type R<T> = Result<T, String>;
fn err(why: &str) -> String {
    format!("private own O0 stream-report caller: {why}")
}
fn asm<T>(r: Result<T, AsmError>) -> R<T> {
    r.map_err(|why| format!("{why:?}"))
}
const A: Register = Register::Rax;
const C: Register = Register::Rcx;
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Target {
    Init { source: usize },
    Step { source: usize },
    Read { stage: usize },
    Write { stage: usize },
}
impl Target {
    fn id(self) -> FunctionId {
        FunctionId::new(match self {
            Self::Init { .. } => 1,
            Self::Step { .. } => 2,
            Self::Read { .. } => 3,
            Self::Write { .. } => 4,
        })
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Capture {
    pub(super) target: Target,
    pub(super) opcode: usize,
    pub(super) next: usize,
}
#[derive(Debug)]
pub(super) struct Emission<'p> {
    pub(super) plan: Plan<'p>,
    pub(super) bytes: Vec<u8>,
    pub(super) calls: Vec<Capture>,
    pub(super) descriptor: RepeatedStreamFixtureFrame,
}
struct Emit<'a, 'p> {
    a: Assembler,
    plan: &'a Plan<'p>,
    calls: Vec<Capture>,
}
impl Emit<'_, '_> {
    fn load(&mut self, reg: Register, region: Region, lane: usize) -> R<()> {
        asm(self.a.load(reg, self.plan.frame.slot(region.word(lane)?)?))
    }
    fn store(&mut self, region: Region, lane: usize, reg: Register) -> R<()> {
        asm(self.a.store(self.plan.frame.slot(region.word(lane)?)?, reg))
    }
    fn set(&mut self, region: Region, lane: usize, n: u64) -> R<()> {
        asm(self.a.mov_imm(A, n))?;
        self.store(region, lane, A)
    }
    fn require(&mut self, cc: Condition) -> R<()> {
        let okay = asm(self.a.new_label())?;
        asm(self.a.jcc(cc, okay))?;
        asm(self.a.trap())?;
        asm(self.a.bind(okay))
    }
    fn cmp(&mut self, n: u64) -> R<()> {
        asm(self.a.mov_imm(C, n))?;
        asm(self.a.cmp(A, C))
    }
    fn guard(&mut self, cc: Condition, n: u64) -> R<()> {
        self.cmp(n)?;
        self.require(cc)
    }
    fn call(&mut self, target: Target) -> R<()> {
        let c = asm(self.a.call_local(target.id()))?;
        self.calls.push(Capture {
            target,
            opcode: c.opcode_offset,
            next: c.return_offset,
        });
        Ok(())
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
                // Reject instead of silently normalizing noncanonical input.
                asm(self.a.mov_reg(C, A))?;
                asm(self.a.normalize_rax(width, sign))?;
                asm(self.a.cmp(A, C))?;
                self.require(Condition::Eq)
            }
        }
    }
    fn stop(&mut self, code: Stop) -> R<()> {
        asm(self.a.mov_imm(A, code as u64))?;
        self.a.repeated_epilogue(&self.plan.frame)
    }
    fn helper(&mut self, role: Role) -> R<()> {
        let plan = self.plan;
        let h = plan
            .helpers
            .iter()
            .find(|h| h.role == role)
            .ok_or_else(|| err("exact selected original helper absent"))?;
        let f = &plan.frame;
        for (i, (arg, _)) in h.args.iter().enumerate() {
            match *arg {
                Arg::Hidden(region) => self.a.repeated_hidden_address(f, region)?,
                Arg::State { lane, kind } => {
                    self.load(A, f.committed, lane)?;
                    self.canonical(kind)?;
                }
                Arg::Line { lane, kind } => {
                    self.load(A, f.line, lane)?;
                    self.canonical(kind)?;
                }
            }
            self.store(f.stages, i, A)?;
        }
        // Every source lane/address is staged first. Install register and
        // ascending outgoing stack words from disjoint private storage.
        for (i, (_, transport)) in h.args.iter().enumerate() {
            match *transport {
                Transport::Register(reg) => self.load(reg, f.stages, i)?,
                Transport::Stack { caller, .. } => {
                    self.load(A, f.stages, i)?;
                    self.a.repeated_outgoing(f, caller, A)?;
                }
            }
        }
        self.call(match role {
            Role::Init => Target::Init {
                source: h.source_index,
            },
            Role::Step => Target::Step {
                source: h.source_index,
            },
        })?;
        self.guard(Condition::Eq, 0)
    }
    fn terminal_line(&mut self, used: usize, kind: u8, done: Label) -> R<()> {
        let l = self.plan.frame.line;
        self.set(l, 2, used as u64)?;
        self.set(l, 3, kind.into())?;
        asm(self.a.jmp(done))
    }
    /// Exactly 17 distinct static runtime sites. At most 16 non-LF
    /// bytes are appended to two zero-initialized packed words. Byte 17
    /// is terminal data (overflow), never an additional stored byte.
    fn read_line(&mut self) -> R<()> {
        let line_region = self.plan.frame.line;
        self.set(line_region, 0, 0)?;
        self.set(line_region, 1, 0)?;
        let done = asm(self.a.new_label())?;
        for i in 0..17 {
            let eof = asm(self.a.new_label())?;
            let error = asm(self.a.new_label())?;
            let lf = asm(self.a.new_label())?;
            let data = asm(self.a.new_label())?;
            self.call(Target::Read { stage: i })?;
            self.guard(Condition::BelowEq, 257)?;
            self.cmp(256)?;
            asm(self.a.jcc(Condition::Eq, eof))?;
            self.cmp(257)?;
            asm(self.a.jcc(Condition::Eq, error))?;
            self.cmp(10)?;
            asm(self.a.jcc(Condition::Eq, lf))?;
            asm(self.a.jmp(data))?;
            asm(self.a.bind(eof))?;
            self.terminal_line(
                i,
                if i == 0 {
                    line::EMPTY_EOF
                } else {
                    line::PARTIAL_EOF
                },
                done,
            )?;
            asm(self.a.bind(error))?;
            self.terminal_line(i, line::READ_ERROR, done)?;
            asm(self.a.bind(lf))?;
            self.terminal_line(i, line::LF, done)?;
            asm(self.a.bind(data))?;
            if i == 16 {
                self.terminal_line(16, line::OVERLONG, done)?;
            } else {
                let shift = (8 * (i % 8)) as u64;
                if shift != 0 {
                    asm(self.a.mov_imm(C, shift))?;
                    asm(self.a.shift_rax(
                        IntegerWidth::W64,
                        MachineSign::Unsigned,
                        ShiftDirection::Left,
                    ))?;
                }
                let lane = i / 8;
                self.load(C, line_region, lane)?;
                asm(self.a.or(A, C))?;
                self.store(line_region, lane, A)?;
            }
        }
        asm(self.a.bind(done))
    }
    fn write_report(&mut self) -> R<()> {
        let f = &self.plan.frame;
        let n = self.plan.state.len();
        // Full output metadata is read only after fresh aggregate return.
        // Leave proposed next-state untouched until all writes succeed.
        for i in 0..5 {
            self.load(A, f.proposal, n + i)?;
            self.store(f.report, i, A)?;
        }
        for (lane, max) in [(2, 16), (3, 255), (4, 1)] {
            self.load(A, f.report, lane)?;
            self.guard(Condition::BelowEq, max)?;
        }
        let complete = asm(self.a.new_label())?;
        let failure = asm(self.a.new_label())?;
        for i in 0..16 {
            self.load(A, f.report, 2)?;
            self.cmp(i as u64)?;
            asm(self.a.jcc(Condition::BelowEq, complete))?;
            self.load(A, f.report, i / 8)?;
            let shift = (8 * (i % 8)) as u64;
            if shift != 0 {
                asm(self.a.mov_imm(C, shift))?;
                asm(self.a.shift_rax(
                    IntegerWidth::W64,
                    MachineSign::Unsigned,
                    ShiftDirection::Right,
                ))?;
            }
            asm(self.a.mov_imm(C, 255))?;
            asm(self.a.and(A, C))?;
            asm(self.a.mov_reg(Register::Rdi, A))?;
            self.call(Target::Write { stage: i })?;
            self.cmp(0)?;
            asm(self.a.jcc(Condition::Ne, failure))?;
        }
        asm(self.a.jmp(complete))?;
        asm(self.a.bind(failure))?;
        self.guard(Condition::Eq, u64::MAX)?;
        self.stop(Stop::WriteFailure)?;
        asm(self.a.bind(complete))
    }
    fn commit(&mut self) -> R<()> {
        let plan = self.plan;
        let f = &plan.frame;
        // Only outside-slot private stages receive the exact canonical
        // next-state words until all have been checked. The original
        // observer recognizes actual fresh stores of every committed lane.
        for (lane, &kind) in plan.state.iter().enumerate() {
            self.load(A, f.proposal, lane)?;
            self.canonical(kind)?;
            self.store(f.stages, lane, A)?;
        }
        for lane in 0..plan.state.len() {
            self.load(A, f.stages, lane)?;
            self.store(f.committed, lane, A)?;
        }
        Ok(())
    }
    fn after_commit(&mut self, head: Label) -> R<()> {
        let f = &self.plan.frame;
        let lf = asm(self.a.new_label())?;
        let partial = asm(self.a.new_label())?;
        let overflow = asm(self.a.new_label())?;
        let error = asm(self.a.new_label())?;
        self.load(A, f.line, 3)?;
        for (kind, label) in [
            (line::LF, lf),
            (line::PARTIAL_EOF, partial),
            (line::OVERLONG, overflow),
            (line::READ_ERROR, error),
        ] {
            self.cmp(kind.into())?;
            asm(self.a.jcc(Condition::Eq, label))?;
        }
        asm(self.a.trap())?;
        asm(self.a.bind(partial))?;
        self.stop(Stop::PartialEof)?;
        asm(self.a.bind(overflow))?;
        self.stop(Stop::Overflow)?;
        asm(self.a.bind(error))?;
        self.stop(Stop::ReadError)?;
        asm(self.a.bind(lf))?;
        let app = asm(self.a.new_label())?;
        let cap = asm(self.a.new_label())?;
        self.load(A, f.report, 4)?;
        self.cmp(1)?;
        asm(self.a.jcc(Condition::Eq, app))?;
        self.load(A, f.attempts, 0)?;
        self.guard(Condition::Below, stream::LINES as u64)?;
        asm(self.a.mov_imm(C, 1))?;
        asm(self.a.add(A, C))?;
        self.cmp(stream::LINES as u64)?;
        asm(self.a.jcc(Condition::Eq, cap))?;
        self.store(f.attempts, 0, A)?;
        asm(self.a.jmp(head))?;
        asm(self.a.bind(app))?;
        self.stop(Stop::ApplicationStop)?;
        asm(self.a.bind(cap))?;
        self.stop(Stop::LineLimit)
    }
    fn body(&mut self) -> R<()> {
        let f = &self.plan.frame;
        asm(self.a.prologue(f.layout))?;
        self.helper(Role::Init)?;
        self.set(f.attempts, 0, 0)?;
        let head = asm(self.a.new_label())?;
        let nonempty = asm(self.a.new_label())?;
        asm(self.a.bind(head))?;
        self.read_line()?;
        self.load(A, f.line, 3)?;
        self.cmp(line::EMPTY_EOF.into())?;
        asm(self.a.jcc(Condition::Ne, nonempty))?;
        self.stop(Stop::EmptyEof)?;
        asm(self.a.bind(nonempty))?;
        self.helper(Role::Step)?;
        self.write_report()?;
        self.commit()?;
        self.after_commit(head)
    }
}
fn scalar(ty: &Ty) -> R<StreamFixtureScalar> {
    Ok(match ty {
        Ty::I8 => StreamFixtureScalar::I8,
        Ty::I16 => StreamFixtureScalar::I16,
        Ty::I32 => StreamFixtureScalar::I32,
        Ty::I64 => StreamFixtureScalar::I64,
        Ty::U8 => StreamFixtureScalar::U8,
        Ty::U16 => StreamFixtureScalar::U16,
        Ty::U32 => StreamFixtureScalar::U32,
        Ty::U64 => StreamFixtureScalar::U64,
        Ty::Bool => StreamFixtureScalar::Bool,
        _ => return Err(err("original state lane outside scalar schema")),
    })
}
fn catalog(plan: &Plan<'_>, calls: &[Capture]) -> R<RepeatedStreamFixtureFrame> {
    if (plan.read_sites, plan.write_sites) != (17, 16) {
        return Err(err("retained original fixed runtime site counts differ"));
    }
    let expected = std::iter::once(Target::Init {
        source: plan.abi.init_index(),
    })
    .chain((0..17).map(|stage| Target::Read { stage }))
    .chain([Target::Step {
        source: plan.abi.step_index(),
    }])
    .chain((0..16).map(|stage| Target::Write { stage }))
    .collect::<Vec<_>>();
    if calls.iter().map(|c| c.target).collect::<Vec<_>>() != expected {
        return Err(err(
            "exact original static caller call inventory/order differs",
        ));
    }
    let site = |i: usize| u32::try_from(calls[i].opcode).map_err(|_| err("call site overflow"));
    let reads = (1..18).map(site).collect::<R<Vec<_>>>()?;
    let writes = (19..35).map(site).collect::<R<Vec<_>>>()?;
    Ok(RepeatedStreamFixtureFrame {
        state_types: plan
            .abi
            .state_fields()
            .iter()
            .map(|(_, ty)| scalar(ty))
            .collect::<R<Vec<_>>>()?,
        frame_size: plan.frame.frame_size,
        slot_offset: plan.frame.slot_offset,
        slot_size: plan.frame.slot_size,
        init_site: site(0)?,
        step_site: site(18)?,
        read_sites: reads
            .try_into()
            .map_err(|_| err("missing original read sites"))?,
        write_sites: writes
            .try_into()
            .map_err(|_| err("missing original write sites"))?,
    })
}
pub(super) fn emit(proof: &VerifiedStreamTransition) -> R<Emission<'_>> {
    let plan = stream::prepare(proof)?;
    let mut e = Emit {
        a: Assembler::new(),
        plan: &plan,
        calls: vec![],
    };
    e.body()?;
    let descriptor = catalog(&plan, &e.calls)?;
    let reloc = asm(e.a.finish_relocatable(FunctionId::new(0)))?;
    if reloc.call_sites().len() != e.calls.len() {
        return Err(err("extra untagged calls"));
    }
    for (actual, c) in reloc.call_sites().iter().zip(&e.calls) {
        if actual.target != c.target.id()
            || actual.opcode_offset != c.opcode
            || actual.return_offset != c.next
            || c.next != c.opcode + 5
            || reloc.bytes().get(c.opcode..c.next) != Some(&[0xe8, 0, 0, 0, 0])
        {
            return Err(err("actual call relocation source placeholder differs"));
        }
    }
    let calls = e.calls;
    Ok(Emission {
        plan,
        bytes: reloc.bytes().to_vec(),
        calls,
        descriptor,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::verify_pure_stream_transition;
    use rable_mir::{RawModuleUnit, pure_stream_transition};
    const SOURCE: &str = r#"
struct State{count:u8,tag:i8,small:i16,medium:i32,wide:i64,mark:u16,top:u64,flag:bool}
struct Report{lo:u64,hi:u64,used:u64}
struct Step{next:State,report:Report,status:u8,stop:bool}
#[verified] #[total] fn stream_init()->State ensures{result.count==0}{return new State{count:0,tag:-128,small:-32768,medium:-2147483648,wide:-9223372036854775808,mark:65535,top:18446744073709551615,flag:true};}
#[verified] #[total] fn stream_step(s:State,lo:u64,hi:u64,used:u64,kind:u8)->Step requires{s.count<=32} requires{used<=16&&kind<=4} ensures{result.next.count<=32}{
    let mut count:u8=s.count;if count<32{count=count+1;}
    let mut next=s; next.count=count;next.flag=!s.flag;
    return new Step{next,report:new Report{lo,hi,used},status:255,stop:kind==0&&used==1&&lo==88};
}
"#;
    const ONE: &str = r#"
struct State{count:u8}
struct Report{lo:u64,hi:u64,used:u64}
struct Step{next:State,report:Report,status:u8,stop:bool}
#[verified] #[total] fn stream_init()->State ensures{result.count==0}{return new State{count:0};}
#[verified] #[total] fn stream_step(s:State,lo:u64,hi:u64,used:u64,kind:u8)->Step requires{s.count<=32} requires{used<=16&&kind<=4} ensures{result.next.count<=32}{
    let mut count:u8=s.count;if count<32{count=count+1;}
    return new Step{next:new State{count},report:new Report{lo,hi,used},status:255,stop:kind==0&&used==1&&lo==88};
}
"#;
    #[test]
    fn exact_original_repeated_caller_static_sites_and_frame() {
        for (source, n) in [(ONE, 1), (SOURCE, 8)] {
            let units = vec![RawModuleUnit {
                path: vec![],
                offset: 0,
                file: rable_syntax::parse_project_module(source).unwrap(),
            }];
            let proof = verify_pure_stream_transition(
                &pure_stream_transition::lower_project(units).unwrap(),
            )
            .unwrap();
            let e = emit(&proof).unwrap();
            assert!(std::ptr::eq(e.plan.proof, &proof));
            assert_eq!(e.descriptor.state_types.len(), n);
            assert_eq!(e.descriptor.slot_size as usize, (2 * n + 5) * 8);
            assert_eq!(e.calls.len(), 35);
            assert_eq!(e.descriptor.read_sites.len(), 17);
            assert_eq!(e.descriptor.write_sites.len(), 16);
            assert_eq!(e.descriptor.init_site, e.calls[0].opcode as u32);
            assert_eq!(e.descriptor.step_site, e.calls[18].opcode as u32);
            assert!(
                e.calls
                    .iter()
                    .all(|c| e.bytes.get(c.opcode..c.next) == Some(&[0xe8, 0, 0, 0, 0]))
            );
            let allocation = e.plan.frame.layout.frame_bytes();
            assert_eq!(&e.bytes[..7], &[0x55, 0x48, 0x89, 0xe5, 0x48, 0x81, 0xec]);
            assert_eq!(&e.bytes[7..11], &allocation.to_le_bytes());
            let mut epilogue = vec![0x48, 0x81, 0xc4];
            epilogue.extend(allocation.to_le_bytes());
            epilogue.extend([0x48, 0x89, 0xec, 0x5d, 0xc3]);
            // All seven distinct stop outcomes have exact explicit frame
            // deallocation, not a plain RET or synthesized status.
            assert_eq!(
                e.bytes
                    .windows(epilogue.len())
                    .filter(|w| *w == epilogue)
                    .count(),
                7
            );
            assert!(e.plan.require_own_companion().is_err());
            let mut bad = e.calls.clone();
            bad[1].target = Target::Read { stage: 1 };
            assert!(catalog(&e.plan, &bad).is_err());
        }
    }
}
