//! Independent schedule interpreter for the staged typed bounded File prefix
//! graph. It follows actual checked operations and control-flow edges using
//! FileFrame primitives, not the UTF-8 classifier or symbolic exit projection.
//! No source matcher, proof token, host access or executable admission.
use crate::{
    byte_vec::{self, Value, VecOp},
    file_reference::{self, FileFrame, FilePlace, FileRef, OpenResult, ReadStatus},
    memory_model::{Allocation, Cell, Place},
};
pub use crate::{
    byte_vec::{ReleaseOutcome, ReserveOutcome},
    file_reference::{CloseResponse, CloseStatus, OpenResponse, ReadResponse},
    file_validator_reference::{
        LiveResources, OpenObservation, OpenOutcome, ReadObservation, Region, Schedule,
    },
    stream_loop_reference::Prefix,
};
use rable_mir::{
    BlockId, LocalId,
    byte_buffer::{LocalType, Op, Operand},
    file_prefix::{self, FilePrefixError, FilePrefixExit, FilePrefixOp, FilePrefixPlan},
    file_validator::FileValidatorOp,
};

const PATH: Place = Place(0);
const MAIN: Place = Place(1);
const PROBE: Place = Place(2);
const FILE: FilePlace = FilePlace(0);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CopyPrefix {
    pub lo: u64,
    pub hi: u64,
    pub used: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    Graph(BlockId),
    Invariant(BlockId),
    MalformedData { requested: u64, actual: u64 },
    File(file_reference::Fault),
    Buffer(byte_vec::Fault),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Incomplete {
    Fuel,
    MissingReadResponse,
    File(file_reference::Inconclusive),
    Buffer(byte_vec::Inconclusive),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Completion {
    Ready(CopyPrefix),
    Failed(u8),
    Fault(Fault),
    Incomplete(Incomplete),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rejected {
    TypedPlan(FilePrefixError),
    Profile(file_reference::Stop),
}

impl From<file_reference::Stop> for Completion {
    fn from(stop: file_reference::Stop) -> Self {
        match stop {
            file_reference::Stop::Fault(f) => Self::Fault(Fault::File(f)),
            file_reference::Stop::Inconclusive(i) => Self::Incomplete(Incomplete::File(i)),
            file_reference::Stop::Buffer(byte_vec::Stop::Fault(f)) => Self::Fault(Fault::Buffer(f)),
            file_reference::Stop::Buffer(byte_vec::Stop::Inconclusive(i)) => {
                Self::Incomplete(Incomplete::Buffer(i))
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Report {
    pub completion: Completion,
    pub blocks: Vec<BlockId>,
    pub path_reserved: Option<bool>,
    pub path_valid: Option<bool>,
    pub open: Option<OpenObservation>,
    pub main_reserved: Option<bool>,
    pub probe_reserved: Option<bool>,
    pub reads: Vec<ReadObservation>,
    pub reads_consumed: usize,
    pub unused_reads: usize,
    pub close: Option<CloseStatus>,
    pub path_prefix: Option<Prefix>,
    pub main_prefix: Option<Prefix>,
    pub probe_prefix: Option<Prefix>,
    /// A snapshot operation was evaluated; its copy words are only returned
    /// as Ready after a successful consuming close and all drops. Diagnostic
    /// prefix observations themselves do not authorize any helper invocation.
    pub copied_before_cleanup: bool,
    pub live_resources: LiveResources,
    pub fuel_used: u64,
}

type Progress<T> = Result<T, Completion>;
struct Machine<'a> {
    plan: &'a FilePrefixPlan,
    schedule: Schedule<'a>,
    frame: FileFrame,
    file: Option<FileRef>,
    scalars: Vec<Option<Value>>,
    block: BlockId,
    blocks: Vec<BlockId>,
    fuel: u64,
    used: u64,
    path_reserved: Option<bool>,
    path_push_failed: bool,
    path_valid: Option<bool>,
    open: Option<OpenObservation>,
    main_reserved: Option<bool>,
    probe_reserved: Option<bool>,
    main_id: Option<Allocation>,
    probe_id: Option<Allocation>,
    reads: Vec<ReadObservation>,
    close: Option<CloseStatus>,
    path_prefix: Option<Prefix>,
    main_prefix: Option<Prefix>,
    probe_prefix: Option<Prefix>,
    copied: Option<CopyPrefix>,
}

// Independently express the specified little-endian lanes via byte shifts,
// not the logic rule's pack implementation (which depends on this crate).
fn pack(prefix: &[u8]) -> Option<CopyPrefix> {
    if prefix.len() as u64 > file_prefix::MAX_PREFIX_BYTES {
        return None;
    }
    let mut lo = 0u64;
    let mut hi = 0u64;
    for (index, &byte) in prefix.iter().enumerate() {
        if index < 8 {
            lo |= u64::from(byte) << (index * 8);
        } else {
            hi |= u64::from(byte) << ((index - 8) * 8);
        }
    }
    Some(CopyPrefix {
        lo,
        hi,
        used: prefix.len() as u64,
    })
}

impl Machine<'_> {
    fn graph(&self) -> Completion {
        Completion::Fault(Fault::Graph(self.block))
    }
    fn invariant(&self) -> Completion {
        Completion::Fault(Fault::Invariant(self.block))
    }
    fn charge(&mut self) -> Progress<()> {
        if self.used == self.fuel {
            return Err(Completion::Incomplete(Incomplete::Fuel));
        }
        self.used += 1;
        Ok(())
    }
    fn get(&self, operand: Operand) -> Progress<Value> {
        match operand {
            Operand::Local(id) => self.scalars.get(id).copied().flatten().ok_or(self.graph()),
            Operand::U8(v) => Ok(Value::U8(v)),
            Operand::U64(v) => Ok(Value::U64(v)),
            Operand::Bool(v) => Ok(Value::Bool(v)),
        }
    }
    fn set(&mut self, id: LocalId, value: Value) -> Progress<()> {
        if !matches!(
            (self.plan.locals.get(id), value),
            (Some(LocalType::U8), Value::U8(_))
                | (Some(LocalType::U64), Value::U64(_))
                | (Some(LocalType::Bool), Value::Bool(_))
        ) {
            return Err(self.graph());
        }
        self.scalars[id] = Some(value);
        Ok(())
    }
    fn u64(&self, operand: Operand) -> Progress<u64> {
        if let Value::U64(value) = self.get(operand)? {
            Ok(value)
        } else {
            Err(self.graph())
        }
    }
    fn u8(&self, operand: Operand) -> Progress<u8> {
        if let Value::U8(value) = self.get(operand)? {
            Ok(value)
        } else {
            Err(self.graph())
        }
    }
    fn boolean(&self, operand: Operand) -> Progress<bool> {
        if let Value::Bool(value) = self.get(operand)? {
            Ok(value)
        } else {
            Err(self.graph())
        }
    }
    fn role(&self, id: LocalId) -> Progress<Place> {
        let ids = &self.plan.ids;
        if id == ids.path {
            Ok(PATH)
        } else if id == ids.main {
            Ok(MAIN)
        } else if id == ids.probe {
            Ok(PROBE)
        } else {
            Err(self.graph())
        }
    }
    fn step_buffer(&mut self, op: VecOp) -> Progress<Value> {
        self.frame.buffer_step(op).map_err(Completion::from)
    }
    fn unit_buffer(&mut self, op: VecOp) -> Progress<()> {
        if self.step_buffer(op)? != Value::Unit {
            return Err(self.graph());
        }
        Ok(())
    }
    fn bool_buffer(&mut self, op: VecOp) -> Progress<bool> {
        if let Value::Bool(v) = self.step_buffer(op)? {
            Ok(v)
        } else {
            Err(self.graph())
        }
    }
    fn prefix(&self, role: Place) -> Option<Prefix> {
        let observed = self.frame.observe_buffer(role)?;
        let bytes = observed
            .initialized
            .iter()
            .map(|cell| match *cell {
                Cell::Byte(b) => Some(b),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?;
        Some(Prefix {
            allocation: observed.id,
            capacity: observed.capacity,
            bytes,
        })
    }
    fn drop_role(&mut self, role: Place) -> Progress<()> {
        let prefix = self.prefix(role).ok_or(self.graph())?;
        match role {
            PATH => self.path_prefix = Some(prefix),
            MAIN => self.main_prefix = Some(prefix),
            PROBE => self.probe_prefix = Some(prefix),
            _ => return Err(self.graph()),
        }
        self.unit_buffer(VecOp::Drop(role, self.schedule.release))
    }

    // Reconstruct the acknowledged content and terminal phase independently
    // from the actual completed FileFrame transcript. Check against live owner
    // identities, capacities, buffer bytes, scalar total and file offset.
    fn relation(&self) -> Progress<bool> {
        let fail = self.invariant();
        let main = self.prefix(MAIN).ok_or(fail)?;
        let probe = self.prefix(PROBE).ok_or(fail)?;
        if Some(main.allocation) != self.main_id
            || Some(probe.allocation) != self.probe_id
            || main.allocation == probe.allocation
            || self.frame.buffer_kind(MAIN) != Some(byte_vec::OwnerKind::Bytes)
            || self.frame.buffer_kind(PROBE) != Some(byte_vec::OwnerKind::Bytes)
            || main.capacity != self.plan.limit
            || probe.capacity != 1
            || self.frame.observe_buffer(PATH).is_some()
            || self.frame.live_files() != 1
        {
            return Err(fail);
        }
        let file = self.file.as_ref().ok_or(fail)?;
        let observed = self.frame.observe_file(file)?;
        if observed.path != self.plan.path || observed.positive_requests != self.reads.len() as u64
        {
            return Err(fail);
        }
        let mut main_bytes = Vec::new();
        let mut probe_bytes = Vec::new();
        let mut terminal = false;
        let mut error = false;
        let mut probed = false;
        for row in &self.reads {
            if terminal {
                return Err(fail);
            }
            let requested = match row.region {
                Region::Main if !probed => self
                    .plan
                    .limit
                    .checked_sub(main_bytes.len() as u64)
                    .ok_or(fail)?,
                Region::Probe if !probed && main_bytes.len() as u64 == self.plan.limit => {
                    probed = true;
                    1
                }
                _ => return Err(fail),
            };
            if requested == 0 || row.requested != requested {
                return Err(fail);
            }
            match row.status {
                0 if row.actual > 0
                    && row.actual <= requested
                    && row.actual == row.bytes.len() as u64 =>
                {
                    match row.region {
                        Region::Main => main_bytes.extend_from_slice(&row.bytes),
                        Region::Probe => probe_bytes.extend_from_slice(&row.bytes),
                    }
                }
                1 | 2 if row.actual == 0 && row.bytes.is_empty() => {
                    terminal = true;
                    error = row.status == 2;
                }
                _ => return Err(fail),
            }
            if probed {
                terminal = true;
            }
        }
        let total = main_bytes.len() as u64;
        if main.bytes != main_bytes
            || probe.bytes != probe_bytes
            || total != self.u64(Operand::Local(self.plan.ids.total))?
            || total > self.plan.limit
            || self.reads.len() as u64 > self.plan.limit + 1
            || observed.offset != (!error).then_some(total + probe_bytes.len() as u64)
        {
            return Err(fail);
        }
        Ok(terminal)
    }

    fn read_into(&mut self, role: Place, requested: u64) -> Progress<(u8, u64)> {
        if self.relation()? || requested == 0 || self.reads.len() as u64 > self.plan.limit {
            return Err(self.invariant());
        }
        let total = self.u64(Operand::Local(self.plan.ids.total))?;
        let region = match role {
            MAIN if requested == self.plan.limit - total && total < self.plan.limit => Region::Main,
            PROBE if requested == 1 && total == self.plan.limit => Region::Probe,
            _ => return Err(self.invariant()),
        };
        let reply = self
            .schedule
            .reads
            .get(self.reads.len())
            .copied()
            .ok_or(Completion::Incomplete(Incomplete::MissingReadResponse))?;
        if let ReadResponse::Data(bytes) = reply
            && (bytes.is_empty() || bytes.len() as u64 > requested)
        {
            return Err(Completion::Fault(Fault::MalformedData {
                requested,
                actual: bytes.len() as u64,
            }));
        }
        let file = self.file.as_ref().ok_or(self.graph())?;
        let got = self.frame.read_into(file, role, requested, reply)?;
        let status = match got.status {
            ReadStatus::Data => 0,
            ReadStatus::Eof => 1,
            ReadStatus::Error => 2,
            ReadStatus::EmptyRequest => return Err(self.invariant()),
        };
        let actual = got.actual;
        self.reads.push(ReadObservation {
            region,
            requested,
            actual,
            status,
            bytes: got.bytes,
        });
        Ok((status, actual))
    }

    fn primitive(&mut self, op: &Op) -> Progress<()> {
        match *op {
            Op::Assign { dest, value } => self.set(dest, self.get(value)?),
            Op::Eq { dest, left, right } => {
                self.set(dest, Value::Bool(self.get(left)? == self.get(right)?))
            }
            Op::Empty { owner } => {
                let role = self.role(owner)?;
                self.unit_buffer(VecOp::Empty(role))?;
                match role {
                    MAIN => self.main_id = self.prefix(MAIN).map(|p| p.allocation),
                    PROBE => self.probe_id = self.prefix(PROBE).map(|p| p.allocation),
                    _ => (),
                };
                Ok(())
            }
            Op::ReserveTo {
                owner,
                capacity,
                success,
            } => {
                let role = self.role(owner)?;
                let response = match role {
                    PATH => self.schedule.path_reserve,
                    MAIN => self.schedule.main_reserve,
                    PROBE => self.schedule.probe_reserve,
                    _ => return Err(self.graph()),
                };
                let cap = self.u64(capacity)?;
                let result = self.bool_buffer(VecOp::ReserveTo(role, cap, response))?;
                match role {
                    PATH => self.path_reserved = Some(result),
                    MAIN => self.main_reserved = Some(result),
                    PROBE => self.probe_reserved = Some(result),
                    _ => return Err(self.graph()),
                };
                self.set(success, Value::Bool(result))
            }
            Op::Push {
                owner,
                byte,
                success,
            } => {
                let role = self.role(owner)?;
                if role != PATH {
                    return Err(self.graph());
                }
                let byte = self.u8(byte)?;
                let pushed = self.bool_buffer(VecOp::Push(role, byte))?;
                if !pushed {
                    self.path_push_failed = true;
                }
                self.set(success, Value::Bool(pushed))
            }
            Op::PathValid { path, dest } => {
                if self.role(path)? != PATH {
                    return Err(self.graph());
                }
                let snapshot = self.prefix(PATH).ok_or(self.graph())?;
                if snapshot.bytes != self.plan.path
                    || snapshot.capacity != self.plan.path.len() as u64
                {
                    return Err(self.invariant());
                }
                let valid = !snapshot.bytes.is_empty()
                    && !snapshot.bytes.contains(&0)
                    && std::str::from_utf8(&snapshot.bytes).is_ok();
                self.path_valid = Some(valid);
                self.set(dest, Value::Bool(valid))
            }
            Op::FileReadInto {
                file,
                owner,
                requested,
                actual,
                status,
            } => {
                if file != self.plan.ids.file {
                    return Err(self.graph());
                }
                let (s, n) = self.read_into(self.role(owner)?, self.u64(requested)?)?;
                self.set(actual, Value::U64(n))?;
                self.set(status, Value::U8(s))
            }
            Op::FileClose { file, success } => {
                if file != self.plan.ids.file || self.close.is_some() {
                    return Err(self.graph());
                }
                let handle = self.file.as_ref().ok_or(self.graph())?;
                let close = self.frame.close(handle, self.schedule.close)?;
                self.file = None;
                self.close = Some(close);
                self.set(success, Value::Bool(close == CloseStatus::Closed))
            }
            Op::Drop { owner } => self.drop_role(self.role(owner)?),
            // No UTF-8 application or other byte/host operations belong here.
            _ => Err(self.graph()),
        }
    }

    fn operation(&mut self, op: &FilePrefixOp) -> Progress<()> {
        self.charge()?;
        match op {
            FilePrefixOp::Acquisition(FileValidatorOp::Base(op)) => self.primitive(op),
            FilePrefixOp::Acquisition(FileValidatorOp::LtU64 { dest, left, right }) => {
                self.set(*dest, Value::Bool(self.u64(*left)? < self.u64(*right)?))
            }
            FilePrefixOp::Acquisition(FileValidatorOp::CheckedSubU64 { dest, left, right }) => {
                let result = self
                    .u64(*left)?
                    .checked_sub(self.u64(*right)?)
                    .ok_or(self.graph())?;
                self.set(*dest, Value::U64(result))
            }
            FilePrefixOp::Acquisition(FileValidatorOp::CheckedAddU64 { dest, left, right }) => {
                let result = self
                    .u64(*left)?
                    .checked_add(self.u64(*right)?)
                    .ok_or(self.graph())?;
                self.set(*dest, Value::U64(result))
            }
            FilePrefixOp::SnapshotPrefix {
                owner,
                lo,
                hi,
                used,
            } => {
                if self.block != self.plan.cutpoints.snapshot
                    || self.role(*owner)? != MAIN
                    || self.copied.is_some()
                    || !self.relation()?
                    || !self.reads.last().is_some_and(|row| row.status == 1)
                    || !self.boolean(Operand::Local(self.plan.ids.complete))?
                {
                    return Err(self.invariant());
                }
                let main = self.prefix(MAIN).ok_or(self.invariant())?;
                let copied = pack(&main.bytes).ok_or(self.invariant())?;
                if copied.used > self.plan.limit {
                    return Err(self.invariant());
                }
                self.set(*lo, Value::U64(copied.lo))?;
                self.set(*hi, Value::U64(copied.hi))?;
                self.set(*used, Value::U64(copied.used))?;
                self.copied = Some(copied);
                Ok(())
            }
        }
    }

    fn open(
        &mut self,
        path: LocalId,
        file: LocalId,
        error: LocalId,
        ok: BlockId,
        err: BlockId,
    ) -> Progress<BlockId> {
        if self.role(path)? != PATH
            || file != self.plan.ids.file
            || self.open.is_some()
            || self.file.is_some()
            || self.path_valid != Some(true)
        {
            return Err(self.graph());
        }
        let prefix = self.prefix(PATH).ok_or(self.graph())?;
        match self.frame.open(FILE, PATH, self.schedule.open)? {
            OpenResult::Opened(handle) => {
                self.file = Some(handle);
                self.open = Some(OpenObservation {
                    path: prefix.bytes,
                    outcome: OpenOutcome::Opened,
                });
                Ok(ok)
            }
            OpenResult::Denied => {
                self.open = Some(OpenObservation {
                    path: prefix.bytes,
                    outcome: OpenOutcome::Denied,
                });
                self.set(error, Value::U8(1))?;
                Ok(err)
            }
            _ => Err(self.invariant()),
        }
    }

    // Independent terminal relation, after primitive cleanup. This rejects a
    // forged Ready from initialized zero sentinels, a mismapped transport
    // failure, a discarded successful copy, or an unconsumed owner/File.
    fn finish(&self, actual: Completion) -> Progress<Completion> {
        self.frame.finish()?;
        if self.file.is_some() {
            return Err(self.invariant());
        }
        let opened = self
            .open
            .as_ref()
            .is_some_and(|open| open.outcome == OpenOutcome::Opened);
        if self.close.is_some() != opened {
            return Err(self.invariant());
        }
        let expected = if self.close == Some(CloseStatus::Error) {
            Completion::Failed(7)
        } else if self.path_reserved == Some(false)
            || self.path_push_failed
            || self.main_reserved == Some(false)
            || self.probe_reserved == Some(false)
        {
            Completion::Failed(5)
        } else if self.path_valid == Some(false) {
            Completion::Failed(6)
        } else if self
            .open
            .as_ref()
            .is_some_and(|open| open.outcome == OpenOutcome::Denied)
        {
            Completion::Failed(3)
        } else {
            match self.reads.last() {
                Some(row) if row.region == Region::Probe && row.status == 0 => {
                    Completion::Failed(4)
                }
                Some(row) if row.status == 2 => Completion::Failed(2),
                Some(row) if row.status == 1 && self.close == Some(CloseStatus::Closed) => {
                    let main = self.main_prefix.as_ref().ok_or(self.invariant())?;
                    let copied = pack(&main.bytes).ok_or(self.invariant())?;
                    if self.copied != Some(copied) {
                        return Err(self.invariant());
                    }
                    Completion::Ready(copied)
                }
                _ => return Err(self.invariant()),
            }
        };
        let eof = self.reads.last().is_some_and(|row| row.status == 1);
        if self.copied.is_some() != eof || actual != expected {
            return Err(self.invariant());
        }
        Ok(actual)
    }

    fn run(&mut self) -> Progress<Completion> {
        loop {
            self.charge()?;
            let plan = self.plan;
            let block = plan.blocks.get(self.block).ok_or(self.graph())?;
            self.blocks.push(self.block);
            let cuts = plan.cutpoints.acquisition;
            if self.block == cuts.header && self.relation()? {
                return Err(self.invariant());
            }
            if self.block == cuts.cleanup
                && self.main_reserved == Some(true)
                && self.probe_reserved == Some(true)
                && !self.relation()?
            {
                return Err(self.invariant());
            }
            for op in &block.ops {
                self.operation(op)?;
            }
            if self.block == cuts.back_edge && self.relation()? {
                return Err(self.invariant());
            }
            self.block = match block.exit {
                FilePrefixExit::Goto(next) => next,
                FilePrefixExit::Branch {
                    condition,
                    then_block,
                    else_block,
                } => {
                    if self.boolean(condition)? {
                        then_block
                    } else {
                        else_block
                    }
                }
                FilePrefixExit::TryOpenReadonly {
                    path,
                    file,
                    error,
                    ok_block,
                    err_block,
                } => self.open(path, file, error, ok_block, err_block)?,
                FilePrefixExit::Ready { lo, hi, used } => {
                    return self.finish(Completion::Ready(CopyPrefix {
                        lo: self.u64(Operand::Local(lo))?,
                        hi: self.u64(Operand::Local(hi))?,
                        used: self.u64(Operand::Local(used))?,
                    }));
                }
                FilePrefixExit::Failed { code } => {
                    return self.finish(Completion::Failed(self.u8(code)?));
                }
            };
        }
    }

    fn report(self, completion: Completion) -> Report {
        let path = self.prefix(PATH);
        let main = self.prefix(MAIN);
        let probe = self.prefix(PROBE);
        let reads_consumed = self.reads.len();
        Report {
            completion,
            blocks: self.blocks,
            path_reserved: self.path_reserved,
            path_valid: self.path_valid,
            open: self.open,
            main_reserved: self.main_reserved,
            probe_reserved: self.probe_reserved,
            reads: self.reads,
            reads_consumed,
            unused_reads: self.schedule.reads.len() - reads_consumed,
            close: self.close,
            path_prefix: self.path_prefix.or(path),
            main_prefix: self.main_prefix.or(main),
            probe_prefix: self.probe_prefix.or(probe),
            copied_before_cleanup: self.copied.is_some(),
            live_resources: LiveResources {
                path: self.frame.observe_buffer(PATH).is_some(),
                main: self.frame.observe_buffer(MAIN).is_some(),
                probe: self.frame.observe_buffer(PROBE).is_some(),
                files: self.frame.live_files(),
            },
            fuel_used: self.used,
        }
    }
}

/// Recheck the entire supplied staged graph before consuming any schedule.
/// The result is a concrete independent reference observation only, not a
/// source proof or executable admission. No real files are touched.
pub fn run_checked_file_prefix<'a>(
    plan: &'a FilePrefixPlan,
    schedule: Schedule<'a>,
    fuel: u64,
) -> Result<Report, Rejected> {
    file_prefix::check(plan).map_err(Rejected::TypedPlan)?;
    let frame = FileFrame::new(&[PATH, MAIN, PROBE], &[FILE]).map_err(Rejected::Profile)?;
    let mut machine = Machine {
        plan,
        schedule,
        frame,
        file: None,
        scalars: vec![None; plan.locals.len()],
        block: 0,
        blocks: vec![],
        fuel,
        used: 0,
        path_reserved: None,
        path_push_failed: false,
        path_valid: None,
        open: None,
        main_reserved: None,
        probe_reserved: None,
        main_id: None,
        probe_id: None,
        reads: vec![],
        close: None,
        path_prefix: None,
        main_prefix: None,
        probe_prefix: None,
        copied: None,
    };
    let completion = machine.run().unwrap_or_else(|stop| stop);
    Ok(machine.report(completion))
}
