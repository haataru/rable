//! Exhaustive bounded concrete exploration of the staged byte-buffer CFG.
//! No source lowering, VC generation, proof admission or machine execution.
pub use crate::byte_vec::Value;
use crate::byte_vec::{self, ByteFrame, ReleaseOutcome, ReserveOutcome, VecOp};
use crate::memory_model::Place;
use rable_mir::byte_buffer::{self, BufferFunction, Diagnostic, Exit, LocalType, Op, Operand};
use rable_mir::ownership::cfg::Location;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rejected {
    Structural(Diagnostic),
    OpenFunction,
    Cyclic,
    MemoryProfile(byte_vec::Stop),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    ScalarType,
    UninitializedScalar,
    Memory(byte_vec::Fault),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stop {
    Fault(Fault),
    Inconclusive(byte_vec::Inconclusive),
}

impl From<byte_vec::Stop> for Stop {
    fn from(value: byte_vec::Stop) -> Self {
        match value {
            byte_vec::Stop::Fault(error) => Self::Fault(Fault::Memory(error)),
            byte_vec::Stop::Inconclusive(reason) => Self::Inconclusive(reason),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReadOutcome {
    Byte(u8),
    Eof,
    Error,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WriteObservation {
    pub byte: u8,
    pub success: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NormalObservation {
    pub return_value: Value,
    pub read: Option<ReadOutcome>,
    pub write: Option<WriteObservation>,
}

impl NormalObservation {
    /// A failed or unattempted write creates no output byte.
    pub fn stdout_byte(self) -> Option<u8> {
        self.write.filter(|w| w.success).map(|w| w.byte)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stopped {
    pub location: Location,
    pub reason: Stop,
    pub read: Option<ReadOutcome>,
    pub write: Option<WriteObservation>,
}

/// Distinct normal observations with separate counts for all completed paths.
/// Normal-release assumption: unexpected host mapping-release faults are not
/// enumerated nondeterministic alternatives. This models all ordinary
/// Available/Denied reservation choices and one-byte standard I/O outcomes, not arbitrary host failures.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Exploration {
    returns: Vec<Value>,
    observations: Vec<NormalObservation>,
    stopped: Vec<Stopped>,
    normal_paths: usize,
    visited: usize,
}

impl Exploration {
    /// Partial observations, even if a different path faults or fuel expires.
    pub fn observed_returns(&self) -> &[Value] {
        &self.returns
    }
    pub fn observed_normal_observations(&self) -> &[NormalObservation] {
        &self.observations
    }
    pub fn complete_normal_observations(&self) -> Option<&[NormalObservation]> {
        (self.stopped.is_empty() && self.normal_paths != 0).then_some(&self.observations)
    }
    pub fn stopped(&self) -> &[Stopped] {
        &self.stopped
    }
    pub fn normal_paths(&self) -> usize {
        self.normal_paths
    }
    pub fn visited(&self) -> usize {
        self.visited
    }

    /// The complete ordinary-host normal-return set exists only when all
    /// explored paths returned and the search did not exhaust a budget.
    pub fn complete_normal_returns(&self) -> Option<&[Value]> {
        (self.stopped.is_empty() && self.normal_paths != 0).then_some(&self.returns)
    }
}

fn acyclic(f: &BufferFunction) -> bool {
    fn targets(exit: &Exit) -> [Option<usize>; 2] {
        match *exit {
            Exit::Goto(b) => [Some(b), None],
            Exit::Branch {
                then_block,
                else_block,
                ..
            } => [Some(then_block), Some(else_block)],
            Exit::TryIntoText {
                ok_block,
                err_block,
                ..
            }
            | Exit::TryOpenReadonly {
                ok_block,
                err_block,
                ..
            } => [Some(ok_block), Some(err_block)],
            Exit::Return(_) => [None, None],
        }
    }
    // Called after structural checking, so all block IDs are in range.
    let mut incoming = vec![0usize; f.blocks.len()];
    for b in &f.blocks {
        for t in targets(&b.exit).into_iter().flatten() {
            incoming[t] += 1;
        }
    }
    let mut ready: Vec<_> = (0..incoming.len()).filter(|&b| incoming[b] == 0).collect();
    let mut removed = 0;
    while let Some(b) = ready.pop() {
        removed += 1;
        for t in targets(&f.blocks[b].exit).into_iter().flatten() {
            incoming[t] -= 1;
            if incoming[t] == 0 {
                ready.push(t);
            }
        }
    }
    removed == f.blocks.len()
}

// Owner locals are mapped to distinct dense logical places in State. No
// integer local value itself can identify or grant access to an allocation.
#[derive(Clone)]
struct State {
    block: usize,
    index: usize,
    locals: Vec<Option<Value>>,
    owners: Vec<usize>,
    buffer: ByteFrame,
    read: Option<ReadOutcome>,
    write: Option<WriteObservation>,
}

impl State {
    fn owner_place(&self, local: usize) -> Result<Place, Stop> {
        self.owners
            .iter()
            .position(|&id| id == local)
            .map(|p| Place(p as u32))
            .ok_or(Stop::Fault(Fault::Memory(byte_vec::Fault::WrongPlace)))
    }
    fn read_arm(&mut self, byte: usize, status: usize, choice: ReadOutcome) -> Result<(), Stop> {
        // Static checking requires a previously initialized distinct U8 slot;
        // independently check concrete initializedness/type before overwriting.
        self.u8(Operand::Local(byte))?;
        let (value, code) = match choice {
            ReadOutcome::Byte(x) => (x, 0),
            ReadOutcome::Eof => (0, 1),
            ReadOutcome::Error => (0, 2),
        };
        self.set(byte, Value::U8(value))?;
        self.set(status, Value::U8(code))?;
        self.read = Some(choice);
        Ok(())
    }
    fn write_arm(&mut self, byte: Operand, success: usize, outcome: bool) -> Result<(), Stop> {
        let value = self.u8(byte)?;
        self.set(success, Value::Bool(outcome))?;
        self.write = Some(WriteObservation {
            byte: value,
            success: outcome,
        });
        Ok(())
    }
    fn operand(&self, operand: Operand) -> Result<Value, Stop> {
        match operand {
            Operand::Local(id) => self
                .locals
                .get(id)
                .copied()
                .flatten()
                .ok_or(Stop::Fault(Fault::UninitializedScalar)),
            Operand::U8(v) => Ok(Value::U8(v)),
            Operand::U64(v) => Ok(Value::U64(v)),
            Operand::Bool(v) => Ok(Value::Bool(v)),
        }
    }

    fn set(&mut self, local: usize, value: Value) -> Result<(), Stop> {
        let slot = self
            .locals
            .get_mut(local)
            .ok_or(Stop::Fault(Fault::ScalarType))?;
        *slot = Some(value);
        Ok(())
    }

    fn u64(&self, op: Operand) -> Result<u64, Stop> {
        match self.operand(op)? {
            Value::U64(v) => Ok(v),
            _ => Err(Stop::Fault(Fault::ScalarType)),
        }
    }

    fn u8(&self, op: Operand) -> Result<u8, Stop> {
        match self.operand(op)? {
            Value::U8(v) => Ok(v),
            _ => Err(Stop::Fault(Fault::ScalarType)),
        }
    }

    fn boolean(&self, op: Operand) -> Result<bool, Stop> {
        match self.operand(op)? {
            Value::Bool(v) => Ok(v),
            _ => Err(Stop::Fault(Fault::ScalarType)),
        }
    }

    fn apply(&mut self, op: &Op, reserve: ReserveOutcome) -> Result<(), Stop> {
        let (dest, value) = match *op {
            Op::Assign { dest, value } => (dest, self.operand(value)?),
            Op::Eq { dest, left, right } => (
                dest,
                Value::Bool(self.operand(left)? == self.operand(right)?),
            ),
            // Effect choices are expanded by the worklist, never invented as
            // a single deterministic fallback.
            Op::ReadStdinByte { .. }
            | Op::WriteStdoutByte { .. }
            | Op::PathValid { .. }
            | Op::FileReadInto { .. }
            | Op::FileClose { .. } => {
                return Err(Stop::Fault(Fault::ScalarType));
            }
            Op::Empty { owner } => {
                let p = self.owner_place(owner)?;
                self.buffer.step(VecOp::Empty(p))?;
                return Ok(());
            }
            Op::ReserveTo {
                owner,
                capacity,
                success,
            } => {
                let p = self.owner_place(owner)?;
                let cap = self.u64(capacity)?;
                (
                    success,
                    self.buffer.step(VecOp::ReserveTo(p, cap, reserve))?,
                )
            }
            Op::Push {
                owner,
                byte,
                success,
            } => {
                let p = self.owner_place(owner)?;
                let byte = self.u8(byte)?;
                (success, self.buffer.step(VecOp::Push(p, byte))?)
            }
            Op::Len { owner, dest } => {
                let p = self.owner_place(owner)?;
                (dest, self.buffer.step(VecOp::Len(p))?)
            }
            Op::IntoText { owner } => {
                let p = self.owner_place(owner)?;
                self.buffer.step(VecOp::IntoText(p))?;
                return Ok(());
            }
            Op::IntoBytes { owner } => {
                let p = self.owner_place(owner)?;
                self.buffer.step(VecOp::IntoBytes(p))?;
                return Ok(());
            }
            Op::AppendOwner { dst, src, success } => {
                let a = self.owner_place(dst)?;
                let b = self.owner_place(src)?;
                (
                    success,
                    self.buffer.step(VecOp::AppendOwner(a, b, reserve))?,
                )
            }
            Op::Utf8Valid { owner, dest } => {
                let p = self.owner_place(owner)?;
                (dest, self.buffer.step(VecOp::Utf8Valid(p))?)
            }
            Op::At { owner, index, dest } => {
                let p = self.owner_place(owner)?;
                let i = self.u64(index)?;
                (dest, self.buffer.step(VecOp::At(p, i))?)
            }
            Op::Drop { owner } => {
                let p = self.owner_place(owner)?;
                self.buffer.step(VecOp::Drop(p, ReleaseOutcome::Released))?;
                return Ok(());
            }
        };
        self.set(dest, value)
    }

    fn location(&self, f: &BufferFunction) -> Location {
        if self.index == f.blocks[self.block].ops.len() {
            Location::Terminator(self.block)
        } else {
            Location::Event {
                block: self.block,
                index: self.index,
            }
        }
    }
}

enum Work {
    Visit(State),
    // Lazy read-arm expansion: do not clone a potentially large initialized
    // byte buffer 258 times at once.
    ReadArm {
        base: State,
        next: u16,
        byte: usize,
        status: usize,
    },
}

fn record(result: &mut Exploration, state: &State, location: Location, reason: Stop) {
    let stop = Stopped {
        location,
        reason,
        read: state.read,
        write: state.write,
    };
    if !result.stopped.contains(&stop) {
        result.stopped.push(stop);
    }
}

/// Enumerate all normally modeled host responses for a closed,
/// acyclic CFG. Fuel is a global node-visit bound, not a per-path bound. It
/// counts one occupied CFG operation/terminator per popped work item; a
/// reservation fork generates at most two successors, and input choices are
/// expanded lazily across exactly 258 arms. The structural check
/// validates even dead blocks, and any cycle (even dead) rejects the profile.
/// No search result is used to authorize native emission.
pub fn explore_closed(f: &BufferFunction, fuel: usize) -> Result<Exploration, Rejected> {
    byte_buffer::check(f).map_err(Rejected::Structural)?;
    explore_checked(f, fuel)
}

/// Separate staged multi-owner reference entry point. All other profile
/// restrictions, fuel and ordinary-host response semantics are unchanged.
/// The established single-owner entry point retains its structural gate.
pub fn explore_closed_multi(f: &BufferFunction, fuel: usize) -> Result<Exploration, Rejected> {
    byte_buffer::check_multi(f).map_err(Rejected::Structural)?;
    explore_checked(f, fuel)
}

fn explore_checked(f: &BufferFunction, fuel: usize) -> Result<Exploration, Rejected> {
    if !f.params.is_empty() {
        return Err(Rejected::OpenFunction);
    }
    if !acyclic(f) {
        return Err(Rejected::Cyclic);
    }
    let mut result = Exploration {
        returns: vec![],
        observations: vec![],
        stopped: vec![],
        normal_paths: 0,
        visited: 0,
    };
    let owners: Vec<_> = f
        .locals
        .iter()
        .enumerate()
        .filter_map(|(id, ty)| (*ty == LocalType::Owner).then_some(id))
        .collect();
    if owners.len() > byte_vec::OWNER_LIMIT {
        return Err(Rejected::MemoryProfile(byte_vec::Stop::Fault(
            byte_vec::Fault::OwnerLimit,
        )));
    }
    let places: Vec<_> = (0..owners.len()).map(|p| Place(p as u32)).collect();
    let buffer = ByteFrame::new(&places).map_err(Rejected::MemoryProfile)?;
    let mut pending = vec![Work::Visit(State {
        block: f.entry,
        index: 0,
        locals: vec![None; f.locals.len()],
        owners,
        buffer,
        read: None,
        write: None,
    })];
    while let Some(work) = pending.pop() {
        let mut s = match work {
            Work::Visit(s) => s,
            Work::ReadArm {
                base,
                next,
                byte,
                status,
            } => {
                let location = base.location(f);
                if result.visited == fuel {
                    record(
                        &mut result,
                        &base,
                        location,
                        Stop::Inconclusive(byte_vec::Inconclusive::Fuel),
                    );
                    break;
                }
                let choice = match next {
                    0..=255 => ReadOutcome::Byte(next as u8),
                    256 => ReadOutcome::Eof,
                    _ => ReadOutcome::Error,
                };
                let mut arm = base.clone();
                if next < 257 {
                    pending.push(Work::ReadArm {
                        base,
                        next: next + 1,
                        byte,
                        status,
                    });
                }
                match arm.read_arm(byte, status, choice) {
                    Ok(()) => {
                        arm.index += 1;
                        pending.push(Work::Visit(arm));
                    }
                    Err(reason) => record(&mut result, &arm, location, reason),
                }
                continue;
            }
        };
        let location = s.location(f);
        if result.visited == fuel {
            record(
                &mut result,
                &s,
                location,
                Stop::Inconclusive(byte_vec::Inconclusive::Fuel),
            );
            break;
        }
        result.visited += 1;
        let block = &f.blocks[s.block];
        if let Some(op) = block.ops.get(s.index) {
            match *op {
                Op::ReadStdinByte { byte, status } => {
                    pending.push(Work::ReadArm {
                        base: s,
                        next: 0,
                        byte,
                        status,
                    });
                    continue;
                }
                Op::WriteStdoutByte { byte, success } => {
                    for outcome in [false, true] {
                        let mut arm = s.clone();
                        match arm.write_arm(byte, success, outcome) {
                            Ok(()) => {
                                arm.index += 1;
                                pending.push(Work::Visit(arm));
                            }
                            Err(reason) => record(&mut result, &arm, location, reason),
                        }
                    }
                    continue;
                }
                _ => (),
            }
            // Unknown is a probe, not a success or false fallback. Only a
            // real host-dependent reservation triggers the two concrete arms.
            match s.apply(op, ReserveOutcome::Unknown) {
                Err(Stop::Inconclusive(byte_vec::Inconclusive::Reservation)) => {
                    for choice in [ReserveOutcome::Denied, ReserveOutcome::Available] {
                        let mut arm = s.clone();
                        match arm.apply(op, choice) {
                            Ok(()) => {
                                arm.index += 1;
                                pending.push(Work::Visit(arm));
                            }
                            Err(reason) => record(&mut result, &arm, location, reason),
                        }
                    }
                }
                Ok(()) => {
                    s.index += 1;
                    pending.push(Work::Visit(s));
                }
                Err(reason) => record(&mut result, &s, location, reason),
            }
        } else {
            match block.exit {
                Exit::Goto(to) => {
                    s.block = to;
                    s.index = 0;
                    pending.push(Work::Visit(s));
                }
                Exit::Branch {
                    condition,
                    then_block,
                    else_block,
                } => match s.boolean(condition) {
                    Ok(value) => {
                        s.block = if value { then_block } else { else_block };
                        s.index = 0;
                        pending.push(Work::Visit(s));
                    }
                    Err(reason) => record(&mut result, &s, location, reason),
                },
                Exit::TryIntoText {
                    owner,
                    ok_block,
                    err_block,
                } => match s
                    .owner_place(owner)
                    .and_then(|p| s.buffer.try_into_text(p).map_err(Stop::from))
                {
                    Ok(valid) => {
                        // This edge is determined by the actual prefix, not
                        // nondeterministic proof status or a host response.
                        s.block = if valid { ok_block } else { err_block };
                        s.index = 0;
                        pending.push(Work::Visit(s));
                    }
                    Err(reason) => record(&mut result, &s, location, reason),
                },
                Exit::TryOpenReadonly { .. } => {
                    record(&mut result, &s, location, Stop::Fault(Fault::ScalarType))
                }
                Exit::Return(operand) => {
                    let returned = s
                        .buffer
                        .finish()
                        .map_err(Stop::from)
                        .and_then(|()| operand.map_or(Ok(Value::Unit), |op| s.operand(op)));
                    match returned {
                        Ok(value) => {
                            result.normal_paths += 1;
                            let obs = NormalObservation {
                                return_value: value,
                                read: s.read,
                                write: s.write,
                            };
                            if !result.observations.contains(&obs) {
                                result.observations.push(obs);
                            }
                            if !result.returns.contains(&value) {
                                result.returns.push(value);
                            }
                        }
                        Err(reason) => record(&mut result, &s, location, reason),
                    }
                }
            }
        }
    }
    Ok(result)
}
