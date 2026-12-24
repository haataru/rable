//! Admission of the closed acyclic byte-buffer CFG profile. Enumerates all
//! modeled allocator and bounded stdio responses, not just one execution. Does not
//! establish native-runtime refinement or admit the existing general MIR.
use crate::vec_contract::MAX_CAPACITY;
use rable_mir::byte_buffer::{self, BufferFunction, Exit, LocalType, Op, Operand};
use rable_mir::{BlockId, LocalId};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[path = "file_buffer.rs"]
mod file;
pub use file::{
    FileObservationMismatch, ProofFileNormalObservation, ProofFileOpenObservation,
    ProofFileOpenOutcome, ProofFileReadObservation, ProofFileReadOutcome, VerifiedFileBuffer,
};

const MAX_BLOCKS: usize = 256;
const MAX_LOCALS: usize = 256;
const MAX_OPS: usize = 4096;
const MAX_PATH_STEPS: usize = 65_536;
const MAX_STATES: usize = 8192;
const MAX_RETURNS: usize = 256;
const EXTRA_READ_OUTCOMES: usize = 257;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ByteBufferError {
    UnsupportedParameters,
    InvalidAllowedReturns,
    InvalidUtf8 {
        owner: LocalId,
        block: BlockId,
        op: usize,
    },
    Structural(byte_buffer::Diagnostic),
    /// Applies to the whole graph, even if a cycle is not reachable.
    Cycle,
    /// Exhaustion is inconclusive, never acceptance.
    ResourceLimit,
    InvalidState {
        block: BlockId,
        op: usize,
    },
    OutOfBounds {
        block: BlockId,
        op: usize,
        index: u64,
        initialized: u64,
    },
    UnexpectedReturn {
        block: BlockId,
        actual: Option<Operand>,
    },
    LiveOwnerAtReturn {
        block: BlockId,
    },
    LiveFileAtReturn {
        block: BlockId,
    },
    FileReadRange {
        block: BlockId,
        op: usize,
        requested: u64,
        spare: u64,
    },
    /// A valid bulk request needs a different proof profile.
    UnsupportedFileReadCount {
        block: BlockId,
        op: usize,
        requested: u64,
    },
    NoNormalReturn,
}

/// Independent proof-side observation data. These are modeled observations,
/// not an output trace obtained from the native operating system.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum ProofValue {
    Unit,
    U8(u8),
    U64(u64),
    Bool(bool),
}

impl ProofValue {
    fn from_return(value: Option<Operand>) -> Option<Self> {
        Some(match value {
            None => Self::Unit,
            Some(Operand::U8(n)) => Self::U8(n),
            Some(Operand::U64(n)) => Self::U64(n),
            Some(Operand::Bool(b)) => Self::Bool(b),
            Some(Operand::Local(_)) => return None,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum ProofReadOutcome {
    Byte(u8),
    Eof,
    Error,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ProofWriteObservation {
    pub byte: u8,
    pub success: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ProofNormalObservation {
    pub return_value: ProofValue,
    pub read: Option<ProofReadOutcome>,
    pub write: Option<ProofWriteObservation>,
}

impl ProofNormalObservation {
    /// Success of the modeled write is the sole source of an output byte.
    pub fn stdout_byte(self) -> Option<u8> {
        self.write.filter(|w| w.success).map(|w| w.byte)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ObservationMismatch {
    /// The reference ran out of fuel, faulted, or had no normal return.
    Incomplete,
    NormalPathCount {
        proved: usize,
        reference: usize,
    },
    Missing(ProofNormalObservation),
    Unexpected(ProofNormalObservation),
}

fn reference_observation(
    obs: rable_semantics::byte_buffer_cfg::NormalObservation,
) -> ProofNormalObservation {
    use rable_semantics::byte_buffer_cfg::{ReadOutcome, Value};
    ProofNormalObservation {
        return_value: match obs.return_value {
            Value::Unit => ProofValue::Unit,
            Value::U8(n) => ProofValue::U8(n),
            Value::U64(n) => ProofValue::U64(n),
            Value::Bool(b) => ProofValue::Bool(b),
        },
        read: obs.read.map(|event| match event {
            ReadOutcome::Byte(n) => ProofReadOutcome::Byte(n),
            ReadOutcome::Eof => ProofReadOutcome::Eof,
            ReadOutcome::Error => ProofReadOutcome::Error,
        }),
        write: obs.write.map(|event| ProofWriteObservation {
            byte: event.byte,
            success: event.success,
        }),
    }
}

/// Bound to the exact checked IR and caller-provided typed return set.
/// No public constructor. This token is distinct from VerifiedProgram;
/// it only certifies the stated closed profile under the modeled effects.
#[derive(Clone, Debug)]
pub struct VerifiedByteBuffer {
    function: BufferFunction,
    allowed_returns: Vec<Option<Operand>>,
    observed_returns: Vec<Option<Operand>>,
    observations: Vec<ProofNormalObservation>,
    normal_paths: usize,
}

impl VerifiedByteBuffer {
    pub fn function(&self) -> &BufferFunction {
        &self.function
    }
    pub fn allowed_returns(&self) -> &[Option<Operand>] {
        &self.allowed_returns
    }
    /// Distinct ordinary results found across all modeled allocation and I/O outcomes.
    pub fn observed_returns(&self) -> &[Option<Operand>] {
        &self.observed_returns
    }

    /// The exact correlated relation of read, write and return outcomes in
    /// the bounded model, not just independently projected value sets.
    pub fn observed_normal_observations(&self) -> &[ProofNormalObservation] {
        &self.observations
    }

    pub fn normal_paths(&self) -> usize {
        self.normal_paths
    }

    /// The reference must have explored self.function() completely. This is
    /// a model agreement check, not an admission constructor and not a
    /// theorem about either model's correspondence with machine code.
    pub fn check_reference_observations(
        &self,
        reference: &rable_semantics::byte_buffer_cfg::Exploration,
    ) -> Result<(), ObservationMismatch> {
        let observations = reference
            .complete_normal_observations()
            .ok_or(ObservationMismatch::Incomplete)?;
        if reference.normal_paths() != self.normal_paths {
            return Err(ObservationMismatch::NormalPathCount {
                proved: self.normal_paths,
                reference: reference.normal_paths(),
            });
        }
        let expected: BTreeSet<_> = self.observations.iter().copied().collect();
        let actual: BTreeSet<_> = observations
            .iter()
            .copied()
            .map(reference_observation)
            .collect();
        if let Some(missing) = expected.difference(&actual).next() {
            return Err(ObservationMismatch::Missing(*missing));
        }
        if let Some(unexpected) = actual.difference(&expected).next() {
            return Err(ObservationMismatch::Unexpected(*unexpected));
        }
        Ok(())
    }
}

fn literal_type(op: Operand) -> Option<LocalType> {
    match op {
        Operand::U8(_) => Some(LocalType::U8),
        Operand::U64(_) => Some(LocalType::U64),
        Operand::Bool(_) => Some(LocalType::Bool),
        Operand::Local(_) => None,
    }
}

fn successors(exit: &Exit) -> [Option<BlockId>; 2] {
    match *exit {
        Exit::Goto(next) => [Some(next), None],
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

fn acyclic(function: &BufferFunction) -> bool {
    // All successors have already passed structural bounds checking.
    let mut incoming = vec![0usize; function.blocks.len()];
    for b in &function.blocks {
        for next in successors(&b.exit).into_iter().flatten() {
            incoming[next] += 1;
        }
    }
    let mut queue: VecDeque<_> = incoming
        .iter()
        .enumerate()
        .filter_map(|(id, &count)| (count == 0).then_some(id))
        .collect();
    let mut visited = 0;
    while let Some(block) = queue.pop_front() {
        visited += 1;
        for next in successors(&function.blocks[block].exit)
            .into_iter()
            .flatten()
        {
            incoming[next] -= 1;
            if incoming[next] == 0 {
                queue.push_back(next);
            }
        }
    }
    visited == function.blocks.len()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BufferKind {
    Bytes,
    Text,
}

#[derive(Clone, Debug)]
struct Buffer {
    // Abstract identity, assigned once at Empty and never forwarded to native
    // code. The empty sentinel is a live logical owner even without a token.
    identity: u64,
    kind: BufferKind,
    capacity: u64,
    bytes: Vec<u8>,
}

#[derive(Clone, Debug)]
struct Path {
    block: BlockId,
    op: usize,
    locals: Vec<Option<Operand>>,
    buffers: BTreeMap<LocalId, Buffer>,
    next_identity: u64,
    owner_limit: usize,
    read: Option<ProofReadOutcome>,
    written: Option<ProofWriteObservation>,
    file: file::FileState,
}

impl Path {
    fn invalid(&self) -> ByteBufferError {
        ByteBufferError::InvalidState {
            block: self.block,
            op: self.op,
        }
    }
    fn value(&self, operand: Operand) -> Result<Operand, ByteBufferError> {
        match operand {
            Operand::Local(id) => self
                .locals
                .get(id)
                .copied()
                .flatten()
                .ok_or_else(|| self.invalid()),
            literal => Ok(literal),
        }
    }
    fn u64(&self, operand: Operand) -> Result<u64, ByteBufferError> {
        let Operand::U64(n) = self.value(operand)? else {
            return Err(self.invalid());
        };
        Ok(n)
    }
    fn byte(&self, operand: Operand) -> Result<u8, ByteBufferError> {
        let Operand::U8(n) = self.value(operand)? else {
            return Err(self.invalid());
        };
        Ok(n)
    }
    fn boolean(&self, operand: Operand) -> Result<bool, ByteBufferError> {
        let Operand::Bool(n) = self.value(operand)? else {
            return Err(self.invalid());
        };
        Ok(n)
    }
    fn write(&mut self, local: LocalId, value: Operand) -> Result<(), ByteBufferError> {
        let e = self.invalid();
        let slot = self.locals.get_mut(local).ok_or(e)?;
        *slot = Some(value);
        Ok(())
    }
    fn buffer(&self, owner: LocalId) -> Result<&Buffer, ByteBufferError> {
        self.buffers
            .get(&owner)
            .filter(|b| b.identity < self.next_identity)
            .ok_or_else(|| self.invalid())
    }
    fn buffer_mut(&mut self, owner: LocalId) -> Result<&mut Buffer, ByteBufferError> {
        let e = self.invalid();
        self.buffers
            .get_mut(&owner)
            .filter(|b| b.identity < self.next_identity)
            .ok_or(e)
    }

    fn require_kind(&self, owner: LocalId, kind: BufferKind) -> Result<(), ByteBufferError> {
        if self.buffer(owner)?.kind != kind {
            return Err(self.invalid());
        }
        Ok(())
    }

    /// Conservative byte traffic for variable-sized proof-state operations.
    /// A prefix visit, temporary source copy, and possible destination Vec
    /// relocation are charged before any operation executes.
    fn byte_work(&self, op: &Op) -> Result<usize, ByteBufferError> {
        match *op {
            Op::Utf8Valid { owner, .. } | Op::IntoText { owner } => {
                Ok(self.buffer(owner)?.bytes.len())
            }
            Op::AppendOwner { dst, src, .. } => {
                if dst == src {
                    return Err(self.invalid());
                }
                let destination = self.buffer(dst)?;
                let source = self.buffer(src)?;
                if destination.kind != source.kind {
                    return Err(self.invalid());
                }
                let total = destination
                    .bytes
                    .len()
                    .checked_add(source.bytes.len())
                    .ok_or(ByteBufferError::ResourceLimit)?;
                let text = destination.kind == BufferKind::Text;
                // The initial text-prefix checks are performed for all outcomes.
                let mut cost = if text { total } else { 0 };
                if !source.bytes.is_empty() && total <= MAX_CAPACITY as usize {
                    cost = cost
                        .checked_add(source.bytes.len())
                        .and_then(|n| n.checked_add(total))
                        .ok_or(ByteBufferError::ResourceLimit)?;
                    if text {
                        cost = cost
                            .checked_add(total)
                            .ok_or(ByteBufferError::ResourceLimit)?;
                    }
                    if total as u64 > destination.capacity {
                        for b in self.buffers.values() {
                            cost = cost
                                .checked_add(b.bytes.len())
                                .ok_or(ByteBufferError::ResourceLimit)?;
                        }
                    }
                }
                if !source.bytes.is_empty()
                    && total <= MAX_CAPACITY as usize
                    && total as u64 > destination.capacity
                {
                    cost = cost
                        .checked_add(self.file_trace_work()?)
                        .ok_or(ByteBufferError::ResourceLimit)?;
                }
                Ok(cost)
            }
            Op::PathValid { path, .. } => self.file_path_work(path),
            Op::FileReadInto { owner, .. } => self.file_read_work(owner),
            Op::FileClose { .. } => self.file_close_work(),
            Op::ReserveTo {
                owner, capacity, ..
            } => {
                let target = self.u64(capacity)?;
                if target > self.buffer(owner)?.capacity && target <= MAX_CAPACITY {
                    self.file_trace_work()
                } else {
                    Ok(0)
                }
            }
            _ => Ok(0),
        }
    }

    /// Take one normal operation and return each other modeled ordinary
    /// outcome. Check the remaining branch budget before cloning states.
    /// Drop's abnormal host failure cannot return; only its ordinary
    /// consuming successor is explored here.
    fn apply(&mut self, op: &Op, extra_budget: usize) -> Result<Vec<Self>, ByteBufferError> {
        match *op {
            Op::Assign { dest, value } => self.write(dest, self.value(value)?)?,
            Op::Eq { dest, left, right } => {
                let left = self.value(left)?;
                let right = self.value(right)?;
                if literal_type(left) != literal_type(right) || literal_type(left).is_none() {
                    return Err(self.invalid());
                }
                self.write(dest, Operand::Bool(left == right))?;
            }
            Op::ReadStdinByte { byte, status } => {
                // Initial profile: at most one read and one write request per
                // execution path. These caps cover failed requests too.
                if self.read.is_some() || extra_budget < EXTRA_READ_OUTCOMES {
                    return Err(ByteBufferError::ResourceLimit);
                }
                if byte == status {
                    return Err(self.invalid());
                }
                self.byte(Operand::Local(byte))?;
                let mut outcomes = Vec::with_capacity(EXTRA_READ_OUTCOMES);
                for value in 1..=u8::MAX {
                    let mut outcome = self.clone();
                    outcome.read = Some(ProofReadOutcome::Byte(value));
                    outcome.write(byte, Operand::U8(value))?;
                    outcome.write(status, Operand::U8(0))?;
                    outcomes.push(outcome);
                }
                // EOF and error each replace the by-reference byte with zero.
                for (code, event) in [(1, ProofReadOutcome::Eof), (2, ProofReadOutcome::Error)] {
                    let mut outcome = self.clone();
                    outcome.read = Some(event);
                    outcome.write(byte, Operand::U8(0))?;
                    outcome.write(status, Operand::U8(code))?;
                    outcomes.push(outcome);
                }
                self.read = Some(ProofReadOutcome::Byte(0));
                self.write(byte, Operand::U8(0))?;
                self.write(status, Operand::U8(0))?;
                return Ok(outcomes);
            }
            Op::WriteStdoutByte { byte, success } => {
                if self.written.is_some() || extra_budget == 0 {
                    return Err(ByteBufferError::ResourceLimit);
                }
                let value = self.byte(byte)?;
                let mut failed = self.clone();
                failed.written = Some(ProofWriteObservation {
                    byte: value,
                    success: false,
                });
                failed.write(success, Operand::Bool(false))?;
                self.written = Some(ProofWriteObservation {
                    byte: value,
                    success: true,
                });
                self.write(success, Operand::Bool(true))?;
                // Exact logical observation, not authentication of native output.
                return Ok(vec![failed]);
            }
            Op::Empty { owner } => {
                if self.buffers.contains_key(&owner) || self.buffers.len() >= self.owner_limit {
                    return Err(self.invalid());
                }
                let identity = self.next_identity;
                self.next_identity = identity
                    .checked_add(1)
                    .ok_or(ByteBufferError::ResourceLimit)?;
                self.buffers.insert(
                    owner,
                    Buffer {
                        identity,
                        kind: BufferKind::Bytes,
                        capacity: 0,
                        bytes: Vec::new(),
                    },
                );
            }
            Op::ReserveTo {
                owner,
                capacity,
                success,
            } => {
                self.require_kind(owner, BufferKind::Bytes)?;
                let target = self.u64(capacity)?;
                let cap = self.buffer(owner)?.capacity;
                if target <= cap {
                    self.write(success, Operand::Bool(true))?;
                } else if target > MAX_CAPACITY {
                    self.write(success, Operand::Bool(false))?;
                } else {
                    // Failure preserves ALL live buffers, logical identities,
                    // bytes and unrelated scalars; only the result destination changes.
                    if extra_budget == 0 {
                        return Err(ByteBufferError::ResourceLimit);
                    }
                    let mut denied = self.clone();
                    denied.write(success, Operand::Bool(false))?;
                    self.buffer_mut(owner)?.capacity = target;
                    self.write(success, Operand::Bool(true))?;
                    return Ok(vec![denied]);
                }
            }
            Op::Push {
                owner,
                byte,
                success,
            } => {
                self.require_kind(owner, BufferKind::Bytes)?;
                let x = self.byte(byte)?;
                let b = self.buffer_mut(owner)?;
                let appended = (b.bytes.len() as u64) < b.capacity;
                if appended {
                    b.bytes.push(x);
                }
                self.write(success, Operand::Bool(appended))?;
            }
            Op::Len { owner, dest } => {
                self.write(dest, Operand::U64(self.buffer(owner)?.bytes.len() as u64))?
            }
            Op::IntoText { owner } => {
                self.require_kind(owner, BufferKind::Bytes)?;
                // Check the present prefix, not any earlier validity query.
                if !crate::byte_utf8::valid_utf8(&self.buffer(owner)?.bytes) {
                    return Err(ByteBufferError::InvalidUtf8 {
                        owner,
                        block: self.block,
                        op: self.op,
                    });
                }
                self.buffer_mut(owner)?.kind = BufferKind::Text;
            }
            Op::IntoBytes { owner } => {
                self.require_kind(owner, BufferKind::Text)?;
                self.buffer_mut(owner)?.kind = BufferKind::Bytes;
            }
            Op::AppendOwner { dst, src, success } => {
                if dst == src {
                    return Err(self.invalid());
                }
                let destination = self.buffer(dst)?;
                let source = self.buffer(src)?;
                if destination.kind != source.kind {
                    return Err(self.invalid());
                }
                let kind = destination.kind;
                let cap = destination.capacity;
                let total = destination
                    .bytes
                    .len()
                    .checked_add(source.bytes.len())
                    .ok_or(ByteBufferError::ResourceLimit)?;
                if kind == BufferKind::Text {
                    // Strengthen the existing invariant at this new trust
                    // boundary. A valid Unicode scalar stream may be joined
                    // only to a second complete valid stream.
                    for (owner, bytes) in [(dst, &destination.bytes), (src, &source.bytes)] {
                        if !crate::byte_utf8::valid_utf8(bytes) {
                            return Err(ByteBufferError::InvalidUtf8 {
                                owner,
                                block: self.block,
                                op: self.op,
                            });
                        }
                    }
                }
                if total > MAX_CAPACITY as usize {
                    self.write(success, Operand::Bool(false))?;
                } else if source.bytes.is_empty() {
                    self.write(success, Operand::Bool(true))?;
                } else {
                    let grow = (total as u64) > cap;
                    // Fork only when exact growth is needed. The denied
                    // path preserves every byte, capacity, kind, identity,
                    // source owner and unaffected peer of the pre-state.
                    let alternate = if grow {
                        if extra_budget == 0 {
                            return Err(ByteBufferError::ResourceLimit);
                        }
                        let mut denied = self.clone();
                        denied.write(success, Operand::Bool(false))?;
                        Some(denied)
                    } else {
                        None
                    };
                    let appended = source.bytes.clone();
                    let destination = self.buffer_mut(dst)?;
                    if grow {
                        destination.capacity = total as u64;
                    }
                    destination.bytes.extend_from_slice(&appended);
                    if kind == BufferKind::Text && !crate::byte_utf8::valid_utf8(&destination.bytes)
                    {
                        return Err(ByteBufferError::InvalidUtf8 {
                            owner: dst,
                            block: self.block,
                            op: self.op,
                        });
                    }
                    self.write(success, Operand::Bool(true))?;
                    if let Some(denied) = alternate {
                        return Ok(vec![denied]);
                    }
                }
            }
            Op::Utf8Valid { owner, dest } => {
                self.require_kind(owner, BufferKind::Bytes)?;
                let valid = crate::byte_utf8::valid_utf8(&self.buffer(owner)?.bytes);
                self.write(dest, Operand::Bool(valid))?;
            }
            Op::At { owner, index, dest } => {
                let i = self.u64(index)?;
                let b = self.buffer(owner)?;
                // Compare in target width before any conversion to host usize.
                if i >= b.bytes.len() as u64 {
                    return Err(ByteBufferError::OutOfBounds {
                        block: self.block,
                        op: self.op,
                        index: i,
                        initialized: b.bytes.len() as u64,
                    });
                }
                let x = b.bytes[i as usize];
                self.write(dest, Operand::U8(x))?;
            }
            Op::PathValid { path, dest } => self.file_path_valid(path, dest)?,
            Op::FileReadInto {
                file,
                owner,
                requested,
                actual,
                status,
            } => return self.file_read(file, owner, requested, actual, status, extra_budget),
            Op::FileClose { file, success } => return self.file_close(file, success, extra_budget),
            Op::Drop { owner } => {
                self.buffer(owner)?;
                self.buffers.remove(&owner);
            }
        }
        Ok(Vec::new())
    }
}

/// Admit precisely a closed acyclic typed byte-buffer function whose ordinary
/// results belong to a nonempty explicitly typed set of constant returns.
/// None denotes the unit result. Parameters, owner results, arbitrary
/// contracts and loops require other proof machinery and are rejected.
/// Resource caps are local to this new verifier, not general MIR budgets.
///
/// The abstract allocator may deny *each* otherwise legal positive grow.
/// Both outcomes are explored; scalar branches then follow their exact value.
/// A bounded stdin read has 256 byte and two non-success outcomes; a bounded
/// stdout write has two outcomes. No output-equivalence theorem is implied.
/// Normal-return cleanup is mandatory. Host/process faults and unexpected
/// mapping-release failures may abort and are outside the ordinary-return
/// theorem; this token does not establish a totality guarantee.
pub fn verify_byte_buffer(
    function: &BufferFunction,
    allowed_returns: &[Option<Operand>],
) -> Result<VerifiedByteBuffer, ByteBufferError> {
    verify_profile(function, allowed_returns, 1, false).map(|(proof, _)| proof)
}

/// Explicit opt-in admission for up to MAX_OWNERS distinct typed owner
/// locals. The original source/native pipeline gate stays single-owner
/// until the caller deliberately uses this entry point.
pub fn verify_byte_buffer_multi(
    function: &BufferFunction,
    allowed_returns: &[Option<Operand>],
) -> Result<VerifiedByteBuffer, ByteBufferError> {
    verify_profile(function, allowed_returns, byte_buffer::MAX_OWNERS, false)
        .map(|(proof, _)| proof)
}

/// Exact closed acyclic file profile, not a bulk-read or general filesystem
/// admission. Every legal one-byte read response, ordinary open denial,
/// allocator denial and both consuming close statuses are considered.
/// A fresh one-open process cannot exhaust the private file table or serial;
/// unexpected runtime statuses and host abandonment are outside ordinary
/// returns. No stable file contents, wall-clock totality or native theorem.
pub fn verify_byte_buffer_file(
    function: &BufferFunction,
    allowed_returns: &[Option<Operand>],
) -> Result<VerifiedFileBuffer, ByteBufferError> {
    let (proof, observations) =
        verify_profile(function, allowed_returns, byte_buffer::MAX_OWNERS, true)?;
    Ok(VerifiedFileBuffer {
        proof,
        observations,
    })
}

fn verify_profile(
    function: &BufferFunction,
    allowed_returns: &[Option<Operand>],
    owner_limit: usize,
    file_profile: bool,
) -> Result<(VerifiedByteBuffer, Vec<ProofFileNormalObservation>), ByteBufferError> {
    use ByteBufferError::*;
    if !function.params.is_empty() {
        return Err(UnsupportedParameters);
    }
    // Bound all input sizes before any structural analysis or cloning.
    if function.locals.len() > MAX_LOCALS
        || function.blocks.len() > MAX_BLOCKS
        || allowed_returns.len() > MAX_RETURNS
    {
        return Err(ResourceLimit);
    }
    let mut operations = 0usize;
    for block in &function.blocks {
        operations = operations
            .checked_add(block.ops.len())
            .ok_or(ResourceLimit)?;
        if operations > MAX_OPS {
            return Err(ResourceLimit);
        }
    }
    if allowed_returns.is_empty()
        || allowed_returns.iter().any(|ret| match ret {
            None => function.return_type.is_some(),
            Some(op) => literal_type(*op).is_none() || literal_type(*op) != function.return_type,
        })
    {
        return Err(InvalidAllowedReturns);
    }
    let structure = if file_profile {
        byte_buffer::check_file(function)
    } else if owner_limit == 1 {
        byte_buffer::check(function)
    } else {
        byte_buffer::check_multi(function)
    };
    structure.map_err(|diagnostic| match diagnostic.issue {
        byte_buffer::Issue::IoOperationCount => ResourceLimit,
        byte_buffer::Issue::IoCycle | byte_buffer::Issue::FileCycle => Cycle,
        _ => Structural(diagnostic),
    })?;
    if !acyclic(function) {
        return Err(Cycle);
    }

    let mut pending = vec![Path {
        block: function.entry,
        op: 0,
        locals: vec![None; function.locals.len()],
        buffers: BTreeMap::new(),
        next_identity: 0,
        owner_limit,
        read: None,
        written: None,
        file: file::FileState::default(),
    }];
    let mut states = 1usize;
    let mut steps = 0usize;
    let mut observed = Vec::new();
    let mut observations = BTreeSet::new();
    let mut file_observations = BTreeSet::new();
    let mut normal_paths = 0usize;
    while let Some(mut path) = pending.pop() {
        loop {
            if steps >= MAX_PATH_STEPS {
                return Err(ResourceLimit);
            }
            steps += 1;
            let block = &function.blocks[path.block];
            if let Some(op) = block.ops.get(path.op) {
                steps = steps
                    .checked_add(path.byte_work(op)?)
                    .ok_or(ResourceLimit)?;
                if steps > MAX_PATH_STEPS {
                    return Err(ResourceLimit);
                }
                let other = path.apply(op, MAX_STATES - states)?;
                path.op += 1;
                states += other.len();
                for mut outcome in other {
                    outcome.op = path.op;
                    pending.push(outcome);
                }
                continue;
            }
            path.block = match block.exit {
                Exit::Goto(next) => next,
                Exit::Branch {
                    condition,
                    then_block,
                    else_block,
                } => {
                    if path.boolean(condition)? {
                        then_block
                    } else {
                        else_block
                    }
                }
                Exit::TryIntoText {
                    owner,
                    ok_block,
                    err_block,
                } => {
                    // This is a consuming result, not a second nondeterministic
                    // host outcome. Recompute the exact initialized predicate,
                    // charging the scan even when no conversion is possible.
                    path.require_kind(owner, BufferKind::Bytes)?;
                    steps = steps
                        .checked_add(path.buffer(owner)?.bytes.len())
                        .ok_or(ResourceLimit)?;
                    if steps > MAX_PATH_STEPS {
                        return Err(ResourceLimit);
                    }
                    if crate::byte_utf8::valid_utf8(&path.buffer(owner)?.bytes) {
                        // Only the kind changes. Identity, capacity, bytes,
                        // scalars and all other owners keep their frame.
                        path.buffer_mut(owner)?.kind = BufferKind::Text;
                        ok_block
                    } else {
                        err_block
                    }
                }
                Exit::TryOpenReadonly {
                    path: owner,
                    file,
                    error,
                    ok_block,
                    err_block,
                } => {
                    if !file_profile {
                        return Err(path.invalid());
                    }
                    steps = steps
                        .checked_add(path.file_open_work(owner)?)
                        .ok_or(ResourceLimit)?;
                    if steps > MAX_PATH_STEPS {
                        return Err(ResourceLimit);
                    }
                    let (next, denied) = path.file_open(
                        owner,
                        file,
                        error,
                        [ok_block, err_block],
                        MAX_STATES - states,
                    )?;
                    if let Some(other) = denied {
                        states += 1;
                        pending.push(other);
                    }
                    next
                }
                Exit::Return(ret) => {
                    if !path.buffers.is_empty() {
                        return Err(LiveOwnerAtReturn { block: path.block });
                    }
                    if path.file.live() {
                        return Err(LiveFileAtReturn { block: path.block });
                    }
                    let actual = ret.map(|op| path.value(op)).transpose()?;
                    if !allowed_returns.contains(&actual) {
                        return Err(UnexpectedReturn {
                            block: path.block,
                            actual,
                        });
                    }
                    let return_value =
                        ProofValue::from_return(actual).ok_or_else(|| path.invalid())?;
                    normal_paths += 1;
                    if file_profile {
                        file_observations.insert(path.file.observation(return_value));
                    } else {
                        observations.insert(ProofNormalObservation {
                            return_value,
                            read: path.read,
                            write: path.written,
                        });
                    }
                    if !observed.contains(&actual) {
                        observed.push(actual);
                    }
                    break;
                }
            };
            path.op = 0;
        }
    }
    if observed.is_empty() {
        return Err(NoNormalReturn);
    }
    Ok((
        VerifiedByteBuffer {
            function: function.clone(),
            allowed_returns: allowed_returns.to_vec(),
            observed_returns: observed,
            observations: observations.into_iter().collect(),
            normal_paths,
        },
        file_observations.into_iter().collect(),
    ))
}
