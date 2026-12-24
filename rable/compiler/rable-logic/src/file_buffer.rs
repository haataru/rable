//! Exact proof state for the first closed file capability profile.
//! Fresh process, one static open, at most one one-byte read and no stdio.
//! The logical capability is separate from all buffer and scalar values.
use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum ProofFileOpenOutcome {
    Opened,
    Error(u8),
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ProofFileOpenObservation {
    pub path: Vec<u8>,
    pub outcome: ProofFileOpenOutcome,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum ProofFileReadOutcome {
    Data(u8),
    Eof,
    Error,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ProofFileReadObservation {
    pub destination: LocalId,
    pub requested: u64,
    pub outcome: ProofFileReadOutcome,
    pub prefix_after: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ProofFileNormalObservation {
    pub return_value: ProofValue,
    pub open: Option<ProofFileOpenObservation>,
    pub read: Option<ProofFileReadObservation>,
    pub close: Option<bool>,
}

/// The inner proof is private; the existing byte-buffer token cannot be
/// obtained from a file proof. Only this token authorizes file lowering.
#[derive(Clone, Debug)]
pub struct VerifiedFileBuffer {
    pub(super) proof: VerifiedByteBuffer,
    pub(super) observations: Vec<ProofFileNormalObservation>,
}

impl VerifiedFileBuffer {
    pub fn function(&self) -> &BufferFunction {
        self.proof.function()
    }
    pub fn allowed_returns(&self) -> &[Option<Operand>] {
        self.proof.allowed_returns()
    }
    pub fn observed_returns(&self) -> &[Option<Operand>] {
        self.proof.observed_returns()
    }
    pub fn normal_paths(&self) -> usize {
        self.proof.normal_paths()
    }
    pub fn observed_normal_observations(&self) -> &[ProofFileNormalObservation] {
        &self.observations
    }
}

#[derive(Clone, Debug, Default)]
pub(super) struct FileState {
    // A single, fresh identity can be created by the only open site; it
    // has no integer representation in proof locals or the buffer table.
    live: Option<LocalId>,
    open: Option<ProofFileOpenObservation>,
    read: Option<ProofFileReadObservation>,
    close: Option<bool>,
}

fn raw_path_valid(bytes: &[u8]) -> bool {
    (1..=4095).contains(&bytes.len()) && !bytes.contains(&0)
}
fn app_path_valid(bytes: &[u8]) -> bool {
    raw_path_valid(bytes) && crate::byte_utf8::valid_utf8(bytes)
}

impl FileState {
    pub(super) fn live(&self) -> bool {
        self.live.is_some()
    }

    pub(super) fn observation(&mut self, return_value: ProofValue) -> ProofFileNormalObservation {
        ProofFileNormalObservation {
            return_value,
            open: self.open.take(),
            read: self.read.take(),
            close: self.close.take(),
        }
    }

    fn trace_bytes(&self) -> Option<usize> {
        self.open
            .as_ref()
            .map_or(0, |o| o.path.len())
            .checked_add(self.read.as_ref().map_or(0, |r| r.prefix_after.len()))
    }
}

impl Path {
    fn file_clone_bytes(&self) -> Result<usize, ByteBufferError> {
        self.buffers.values().try_fold(
            self.file
                .trace_bytes()
                .ok_or(ByteBufferError::ResourceLimit)?,
            |n, b| {
                n.checked_add(b.bytes.len())
                    .ok_or(ByteBufferError::ResourceLimit)
            },
        )
    }

    pub(super) fn file_path_work(&self, owner: LocalId) -> Result<usize, ByteBufferError> {
        // At most a raw byte scan plus one strict UTF-8 scan.
        self.buffer(owner)?
            .bytes
            .len()
            .checked_mul(2)
            .ok_or(ByteBufferError::ResourceLimit)
    }

    pub(super) fn file_open_work(&self, owner: LocalId) -> Result<usize, ByteBufferError> {
        // Charge both snapshots of the path, the raw scan and the potential
        // alternative state clone before attempting open.
        self.buffer(owner)?
            .bytes
            .len()
            .checked_mul(3)
            .and_then(|n| n.checked_add(self.file_clone_bytes().ok()?))
            .ok_or(ByteBufferError::ResourceLimit)
    }

    pub(super) fn file_read_work(&self, owner: LocalId) -> Result<usize, ByteBufferError> {
        // One normal data byte per success. Each modeled branch records the
        // resulting initialized prefix; clones also carry the prior frame.
        let clone_cost = self.file_clone_bytes()?;
        let prefix = self
            .buffer(owner)?
            .bytes
            .len()
            .checked_add(1)
            .ok_or(ByteBufferError::ResourceLimit)?;
        clone_cost
            .checked_mul(EXTRA_READ_OUTCOMES)
            .and_then(|n| {
                prefix
                    .checked_mul(EXTRA_READ_OUTCOMES + 1)
                    .and_then(|prefix_cost| n.checked_add(prefix_cost))
            })
            .ok_or(ByteBufferError::ResourceLimit)
    }

    pub(super) fn file_path_valid(
        &mut self,
        path: LocalId,
        dest: LocalId,
    ) -> Result<(), ByteBufferError> {
        let valid = app_path_valid(&self.buffer(path)?.bytes);
        self.write(dest, Operand::Bool(valid))
    }

    /// Return the chosen block and the optional distinct host-denied
    /// successor. Invalid raw content does not fork or acquire a capability.
    pub(super) fn file_open(
        &mut self,
        path: LocalId,
        file: LocalId,
        error: LocalId,
        successors: [BlockId; 2],
        extra_budget: usize,
    ) -> Result<(BlockId, Option<Self>), ByteBufferError> {
        let [ok_block, err_block] = successors;
        if self.file.open.is_some()
            || self.file.live.is_some()
            || self.locals.get(file) != Some(&None)
            || self.locals.get(error) != Some(&None)
        {
            return Err(self.invalid());
        }
        let bytes = &self.buffer(path)?.bytes;
        if !raw_path_valid(bytes) {
            self.file.open = Some(ProofFileOpenObservation {
                path: bytes.clone(),
                outcome: ProofFileOpenOutcome::Error(3),
            });
            self.write(error, Operand::U8(3))?;
            return Ok((err_block, None));
        }
        if extra_budget == 0 {
            return Err(ByteBufferError::ResourceLimit);
        }
        // Exactly two modeled outcomes for valid raw content. Fresh private
        // table plus one static open excludes slot or serial exhaustion (4);
        // invalid token/status or an impossible exhaustion is abnormal.
        let mut denied = self.clone();
        denied.file.open = Some(ProofFileOpenObservation {
            path: bytes.clone(),
            outcome: ProofFileOpenOutcome::Error(1),
        });
        denied.write(error, Operand::U8(1))?;
        denied.block = err_block;
        denied.op = 0;
        self.file.open = Some(ProofFileOpenObservation {
            path: bytes.clone(),
            outcome: ProofFileOpenOutcome::Opened,
        });
        self.file.live = Some(file);
        Ok((ok_block, Some(denied)))
    }

    fn record_file_read(
        &mut self,
        owner: LocalId,
        actual: LocalId,
        status: LocalId,
        outcome: ProofFileReadOutcome,
    ) -> Result<(), ByteBufferError> {
        let (count, code) = match outcome {
            ProofFileReadOutcome::Data(byte) => {
                self.buffer_mut(owner)?.bytes.push(byte);
                (1, 0)
            }
            ProofFileReadOutcome::Eof => (0, 1),
            ProofFileReadOutcome::Error => (0, 2),
        };
        let prefix_after = self.buffer(owner)?.bytes.clone();
        self.file.read = Some(ProofFileReadObservation {
            destination: owner,
            requested: 1,
            outcome,
            prefix_after,
        });
        self.write(actual, Operand::U64(count))?;
        self.write(status, Operand::U8(code))
    }

    pub(super) fn file_read(
        &mut self,
        file: LocalId,
        owner: LocalId,
        requested: Operand,
        actual: LocalId,
        status: LocalId,
        extra_budget: usize,
    ) -> Result<Vec<Self>, ByteBufferError> {
        if self.file.live != Some(file)
            || self.file.read.is_some()
            || actual == status
            || requested == Operand::Local(actual)
        {
            return Err(self.invalid());
        }
        self.u64(Operand::Local(actual))?;
        self.require_kind(owner, BufferKind::Bytes)?;
        let count = self.u64(requested)?;
        let b = self.buffer(owner)?;
        let spare = b
            .capacity
            .checked_sub(b.bytes.len() as u64)
            .ok_or_else(|| self.invalid())?;
        if count == 0 || count > spare {
            return Err(ByteBufferError::FileReadRange {
                block: self.block,
                op: self.op,
                requested: count,
                spare,
            });
        }
        if count != 1 {
            // A legal bulk request is not a one-byte proof. Do not truncate
            // it, enumerate samples, or interpret it as EOF.
            return Err(ByteBufferError::UnsupportedFileReadCount {
                block: self.block,
                op: self.op,
                requested: count,
            });
        }
        if extra_budget < EXTRA_READ_OUTCOMES {
            return Err(ByteBufferError::ResourceLimit);
        }
        let mut others = Vec::with_capacity(EXTRA_READ_OUTCOMES);
        for byte in 1..=u8::MAX {
            let mut other = self.clone();
            other.record_file_read(owner, actual, status, ProofFileReadOutcome::Data(byte))?;
            others.push(other);
        }
        for outcome in [ProofFileReadOutcome::Eof, ProofFileReadOutcome::Error] {
            let mut other = self.clone();
            other.record_file_read(owner, actual, status, outcome)?;
            others.push(other);
        }
        self.record_file_read(owner, actual, status, ProofFileReadOutcome::Data(0))?;
        Ok(others)
    }

    pub(super) fn file_close(
        &mut self,
        file: LocalId,
        success: LocalId,
        extra_budget: usize,
    ) -> Result<Vec<Self>, ByteBufferError> {
        if self.file.live != Some(file) || self.file.close.is_some() {
            return Err(self.invalid());
        }
        if extra_budget == 0 {
            return Err(ByteBufferError::ResourceLimit);
        }
        // Both normal statuses irrevocably consume the same live identity.
        // No subsequent read or duplicate close is a normal successor.
        self.file.live = None;
        let mut failed = self.clone();
        failed.file.close = Some(false);
        failed.write(success, Operand::Bool(false))?;
        self.file.close = Some(true);
        self.write(success, Operand::Bool(true))?;
        Ok(vec![failed])
    }

    pub(super) fn file_close_work(&self) -> Result<usize, ByteBufferError> {
        self.file_clone_bytes()
    }

    // Existing reserve/append transitions may also clone the new trace.
    pub(super) fn file_trace_work(&self) -> Result<usize, ByteBufferError> {
        self.file
            .trace_bytes()
            .ok_or(ByteBufferError::ResourceLimit)
    }
}

/// Differences in the ordinary modeled relation. An incomplete independent
/// exploration is never agreement; matching result values alone is too weak.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FileObservationMismatch {
    Incomplete,
    NormalPathCount { proved: usize, reference: usize },
    Missing(Box<ProofFileNormalObservation>),
    Unexpected(Box<ProofFileNormalObservation>),
}

fn reference_observation(
    other: &rable_semantics::byte_buffer_cfg::FileNormalObservation,
) -> ProofFileNormalObservation {
    use rable_semantics::byte_buffer_cfg::{FileOpenOutcome, FileReadOutcome, Value};
    ProofFileNormalObservation {
        return_value: match other.return_value {
            Value::Unit => ProofValue::Unit,
            Value::U8(n) => ProofValue::U8(n),
            Value::U64(n) => ProofValue::U64(n),
            Value::Bool(b) => ProofValue::Bool(b),
        },
        open: other.open.as_ref().map(|o| ProofFileOpenObservation {
            path: o.path.clone(),
            outcome: match o.outcome {
                FileOpenOutcome::Opened => ProofFileOpenOutcome::Opened,
                FileOpenOutcome::Error(n) => ProofFileOpenOutcome::Error(n),
            },
        }),
        read: other.read.as_ref().map(|r| ProofFileReadObservation {
            destination: r.destination,
            requested: r.requested,
            outcome: match r.outcome {
                FileReadOutcome::Data(n) => ProofFileReadOutcome::Data(n),
                FileReadOutcome::Eof => ProofFileReadOutcome::Eof,
                FileReadOutcome::Error => ProofFileReadOutcome::Error,
            },
            prefix_after: r.prefix_after.clone(),
        }),
        close: other.close,
    }
}

impl VerifiedFileBuffer {
    /// Compare a complete independent exploration of self.function().
    /// Not an admission constructor, native execution or file snapshot theorem.
    pub fn check_reference_observations(
        &self,
        reference: &rable_semantics::byte_buffer_cfg::FileExploration,
    ) -> Result<(), FileObservationMismatch> {
        let observations = reference
            .complete_normal_observations()
            .ok_or(FileObservationMismatch::Incomplete)?;
        if reference.normal_paths() != self.normal_paths() {
            return Err(FileObservationMismatch::NormalPathCount {
                proved: self.normal_paths(),
                reference: reference.normal_paths(),
            });
        }
        let expected: BTreeSet<_> = self.observations.iter().cloned().collect();
        let actual: BTreeSet<_> = observations.iter().map(reference_observation).collect();
        if let Some(missing) = expected.difference(&actual).next() {
            return Err(FileObservationMismatch::Missing(Box::new(missing.clone())));
        }
        if let Some(unexpected) = actual.difference(&expected).next() {
            return Err(FileObservationMismatch::Unexpected(Box::new(
                unexpected.clone(),
            )));
        }
        Ok(())
    }
}
