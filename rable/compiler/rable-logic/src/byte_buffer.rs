//! Admission of the closed acyclic byte-buffer CFG profile. Enumerates all
//! modeled allocator and bounded stdio responses, not just one execution. Does not
//! establish native-runtime refinement or admit the existing general MIR.
use crate::vec_contract::MAX_CAPACITY;
use rable_mir::byte_buffer::{self, BufferFunction, Exit, LocalType, Op, Operand};
use rable_mir::{BlockId, LocalId};
use std::collections::VecDeque;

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
    NoNormalReturn,
}

/// Bound to the exact checked IR and caller-provided typed return set.
/// No public constructor. This token is distinct from VerifiedProgram;
/// it only certifies the stated closed profile under the modeled effects.
#[derive(Clone, Debug)]
pub struct VerifiedByteBuffer {
    function: BufferFunction,
    allowed_returns: Vec<Option<Operand>>,
    observed_returns: Vec<Option<Operand>>,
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

#[derive(Clone, Debug)]
struct Buffer {
    owner: LocalId,
    capacity: u64,
    bytes: Vec<u8>,
}

#[derive(Clone, Debug)]
struct Path {
    block: BlockId,
    op: usize,
    locals: Vec<Option<Operand>>,
    buffer: Option<Buffer>,
    read_used: bool,
    write_used: bool,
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
        self.buffer
            .as_ref()
            .filter(|b| b.owner == owner)
            .ok_or_else(|| self.invalid())
    }
    fn buffer_mut(&mut self, owner: LocalId) -> Result<&mut Buffer, ByteBufferError> {
        let e = self.invalid();
        self.buffer.as_mut().filter(|b| b.owner == owner).ok_or(e)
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
                if self.read_used || extra_budget < EXTRA_READ_OUTCOMES {
                    return Err(ByteBufferError::ResourceLimit);
                }
                if byte == status {
                    return Err(self.invalid());
                }
                self.byte(Operand::Local(byte))?;
                self.read_used = true;
                let mut outcomes = Vec::with_capacity(EXTRA_READ_OUTCOMES);
                for value in 1..=u8::MAX {
                    let mut outcome = self.clone();
                    outcome.write(byte, Operand::U8(value))?;
                    outcome.write(status, Operand::U8(0))?;
                    outcomes.push(outcome);
                }
                // EOF and error each replace the by-reference byte with zero.
                for code in [1, 2] {
                    let mut outcome = self.clone();
                    outcome.write(byte, Operand::U8(0))?;
                    outcome.write(status, Operand::U8(code))?;
                    outcomes.push(outcome);
                }
                self.write(byte, Operand::U8(0))?;
                self.write(status, Operand::U8(0))?;
                return Ok(outcomes);
            }
            Op::WriteStdoutByte { byte, success } => {
                if self.write_used || extra_budget == 0 {
                    return Err(ByteBufferError::ResourceLimit);
                }
                self.byte(byte)?;
                self.write_used = true;
                let mut failed = self.clone();
                failed.write(success, Operand::Bool(false))?;
                self.write(success, Operand::Bool(true))?;
                // No output-equivalence proof: status is modeled exactly,
                // external observations are deliberately not authenticated.
                return Ok(vec![failed]);
            }
            Op::Empty { owner } => {
                if self.buffer.is_some() {
                    return Err(self.invalid());
                }
                self.buffer = Some(Buffer {
                    owner,
                    capacity: 0,
                    bytes: Vec::new(),
                });
            }
            Op::ReserveTo {
                owner,
                capacity,
                success,
            } => {
                let target = self.u64(capacity)?;
                let cap = self.buffer(owner)?.capacity;
                if target <= cap {
                    self.write(success, Operand::Bool(true))?;
                } else if target > MAX_CAPACITY {
                    self.write(success, Operand::Bool(false))?;
                } else {
                    // Failure preserves the entire buffer, contents and
                    // unrelated scalars; only the result destination changes.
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
            Op::Drop { owner } => {
                self.buffer(owner)?;
                self.buffer = None;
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
    byte_buffer::check(function).map_err(|diagnostic| match diagnostic.issue {
        byte_buffer::Issue::IoOperationCount => ResourceLimit,
        byte_buffer::Issue::IoCycle => Cycle,
        _ => Structural(diagnostic),
    })?;
    if !acyclic(function) {
        return Err(Cycle);
    }

    let mut pending = vec![Path {
        block: function.entry,
        op: 0,
        locals: vec![None; function.locals.len()],
        buffer: None,
        read_used: false,
        write_used: false,
    }];
    let mut states = 1usize;
    let mut steps = 0usize;
    let mut observed = Vec::new();
    while let Some(mut path) = pending.pop() {
        loop {
            if steps >= MAX_PATH_STEPS {
                return Err(ResourceLimit);
            }
            steps += 1;
            let block = &function.blocks[path.block];
            if let Some(op) = block.ops.get(path.op) {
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
                Exit::Return(ret) => {
                    if path.buffer.is_some() {
                        return Err(LiveOwnerAtReturn { block: path.block });
                    }
                    let actual = ret.map(|op| path.value(op)).transpose()?;
                    if !allowed_returns.contains(&actual) {
                        return Err(UnexpectedReturn {
                            block: path.block,
                            actual,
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
    Ok(VerifiedByteBuffer {
        function: function.clone(),
        allowed_returns: allowed_returns.to_vec(),
        observed_returns: observed,
    })
}
