//! Correlated observations for a separate, closed acyclic file CFG profile.
//! No host filesystem access; results describe ordinary modeled replies.
use crate::{
    byte_buffer_cfg::{Fault, Stop, Value},
    byte_vec::{ByteFrame, VecOp},
    file_reference::{
        self, CloseResponse, CloseStatus, FileFrame, FilePlace, FileRef, OpenResponse, OpenResult,
        ReadResponse, ReadStatus,
    },
    memory_model::{Cell, Place, Snapshot},
};
use rable_mir::ownership::cfg::Location;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FileOpenOutcome {
    Opened,
    Error(u8),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FileOpenObservation {
    pub path: Vec<u8>,
    pub outcome: FileOpenOutcome,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FileReadOutcome {
    Data(u8),
    Eof,
    Error,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FileReadObservation {
    pub destination: usize,
    pub requested: u64,
    pub outcome: FileReadOutcome,
    pub prefix_after: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FileNormalObservation {
    pub return_value: Value,
    pub open: Option<FileOpenObservation>,
    pub read: Option<FileReadObservation>,
    pub close: Option<bool>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Trace {
    pub open: Option<FileOpenObservation>,
    pub read: Option<FileReadObservation>,
    pub close: Option<bool>,
}

impl Trace {
    pub(super) fn normal(&self, return_value: Value) -> FileNormalObservation {
        FileNormalObservation {
            return_value,
            open: self.open.clone(),
            read: self.read.clone(),
            close: self.close,
        }
    }

    pub(super) fn observed_bytes(&self) -> usize {
        self.open.as_ref().map_or(0, |o| o.path.len())
            + self.read.as_ref().map_or(0, |r| r.prefix_after.len())
    }
}

/// Shared buffer operations retain their original concrete implementation.
/// Only the separately checked profile constructs the file variant.
#[derive(Clone)]
pub(super) enum Frame {
    Bytes(ByteFrame),
    File(Box<State>),
}

impl Frame {
    pub fn step(&mut self, op: VecOp) -> Result<Value, Stop> {
        match self {
            Self::Bytes(b) => Ok(b.step(op)?),
            Self::File(f) => f.step(op),
        }
    }

    pub fn try_into_text(&mut self, place: Place) -> Result<bool, Stop> {
        match self {
            Self::Bytes(b) => Ok(b.try_into_text(place)?),
            Self::File(f) => f.try_into_text(place),
        }
    }

    pub fn finish(&self) -> Result<(), Stop> {
        match self {
            Self::Bytes(b) => Ok(b.finish()?),
            Self::File(f) => f.finish(),
        }
    }

    pub fn file(&mut self) -> Result<&mut State, Stop> {
        match self {
            Self::File(f) => Ok(f),
            Self::Bytes(_) => Err(Stop::Fault(Fault::ScalarType)),
        }
    }

    pub fn trace(&self) -> Option<&Trace> {
        match self {
            Self::File(f) => Some(&f.trace),
            Self::Bytes(_) => None,
        }
    }
}

/// First profile has one statically identified file owner in a fresh
/// table. Handles stay in this private slot, never in scalar locals.
#[derive(Clone)]
pub(super) struct State {
    frame: FileFrame,
    local: usize,
    handle: Option<FileRef>,
    pub trace: Trace,
}

fn buffer_stop(stop: file_reference::Stop) -> Stop {
    match stop {
        file_reference::Stop::Buffer(reason) => reason.into(),
        other => Stop::File(other),
    }
}

impl State {
    pub fn new(places: &[Place], local: usize) -> Result<Self, file_reference::Stop> {
        Ok(Self {
            frame: FileFrame::new(places, &[FilePlace(0)])?,
            local,
            handle: None,
            trace: Trace::default(),
        })
    }

    pub fn step(&mut self, op: VecOp) -> Result<Value, Stop> {
        self.frame.buffer_step(op).map_err(buffer_stop)
    }

    pub fn try_into_text(&mut self, place: Place) -> Result<bool, Stop> {
        self.frame.try_into_text(place).map_err(buffer_stop)
    }

    pub fn finish(&self) -> Result<(), Stop> {
        self.frame.finish().map_err(buffer_stop)
    }

    // Read-only observation seam for the distinct implicit File replay.
    // FileRef stays opaque and never leaves this original reference state.
    pub(super) fn observe_buffer(&self, place: Place) -> Option<Snapshot<'_>> {
        self.frame.observe_buffer(place)
    }
    pub(super) fn buffer_kind(&self, place: Place) -> Option<crate::byte_vec::OwnerKind> {
        self.frame.buffer_kind(place)
    }
    pub(super) fn observe_file(&self) -> Result<Option<file_reference::FileSnapshot<'_>>, Stop> {
        self.handle
            .as_ref()
            .map(|h| self.frame.observe_file(h).map_err(Stop::File))
            .transpose()
    }
    fn snapshot_bytes(&self, place: Place) -> Result<Vec<u8>, Stop> {
        let Snapshot { initialized, .. } =
            self.frame
                .observe_buffer(place)
                .ok_or(Stop::File(file_reference::Stop::Fault(
                    file_reference::Fault::InvalidBuffer,
                )))?;
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(initialized.len()).map_err(|_| {
            Stop::File(file_reference::Stop::Inconclusive(
                file_reference::Inconclusive::ScratchMemory,
            ))
        })?;
        for &cell in initialized {
            match cell {
                Cell::Byte(b) => bytes.push(b),
                _ => return Err(Stop::Fault(Fault::ScalarType)),
            }
        }
        Ok(bytes)
    }

    /// The public PathValid predicate is narrower than raw Linux pathname
    /// checking: exact UTF-8 bytes, 1..4095, no interior NUL.
    pub fn path_valid(&self, place: Place) -> Result<bool, Stop> {
        let bytes = self.snapshot_bytes(place)?;
        Ok(!bytes.is_empty()
            && bytes.len() <= file_reference::MAX_PATH_BYTES
            && !bytes.contains(&0)
            && std::str::from_utf8(&bytes).is_ok())
    }

    fn require_local(&self, local: usize) -> Result<(), Stop> {
        if local != self.local {
            return Err(Stop::File(file_reference::Stop::Fault(
                file_reference::Fault::InvalidCapability,
            )));
        }
        Ok(())
    }

    /// Probe with Unknown for a determinate invalid path; otherwise expand
    /// both ordinary fresh-file open outcomes. Code4 is impossible in this
    /// one-static-open initial-state profile, never a fabricated branch.
    pub fn open(
        &mut self,
        local: usize,
        path: Place,
        response: OpenResponse,
    ) -> Result<Option<u8>, Stop> {
        self.require_local(local)?;
        if self.handle.is_some() || self.trace.open.is_some() {
            return Err(Stop::File(file_reference::Stop::Fault(
                file_reference::Fault::Occupied,
            )));
        }
        let path_bytes = self.snapshot_bytes(path)?;
        let result = self
            .frame
            .open(FilePlace(0), path, response)
            .map_err(Stop::File)?;
        let outcome = match result {
            OpenResult::Opened(handle) => {
                self.handle = Some(handle);
                FileOpenOutcome::Opened
            }
            OpenResult::Denied => FileOpenOutcome::Error(1),
            OpenResult::InvalidPath => FileOpenOutcome::Error(3),
            OpenResult::SlotExhausted => {
                return Err(Stop::File(file_reference::Stop::Fault(
                    file_reference::Fault::ModelMismatch,
                )));
            }
        };
        self.trace.open = Some(FileOpenObservation {
            path: path_bytes,
            outcome,
        });
        Ok(match outcome {
            FileOpenOutcome::Opened => None,
            FileOpenOutcome::Error(error) => Some(error),
        })
    }

    /// Exactly one positive-byte request in the first admitted acyclic
    /// profile. Unknown is an explicit probe for a valid host call.
    pub fn read(
        &mut self,
        file: usize,
        owner: usize,
        destination: Place,
        requested: u64,
        response: ReadResponse<'_>,
    ) -> Result<(u64, u8), Stop> {
        self.require_local(file)?;
        if requested != 1 {
            return Err(Stop::FileRequestOutsideProfile(requested));
        }
        if self.trace.read.is_some() {
            return Err(Stop::File(file_reference::Stop::Fault(
                file_reference::Fault::ModelMismatch,
            )));
        }
        let handle = self
            .handle
            .as_ref()
            .ok_or(Stop::File(file_reference::Stop::Fault(
                file_reference::Fault::InvalidCapability,
            )))?;
        let obs = self
            .frame
            .read_into(handle, destination, requested, response)
            .map_err(Stop::File)?;
        let outcome = match obs.status {
            ReadStatus::Data if obs.actual == 1 => FileReadOutcome::Data(obs.bytes[0]),
            ReadStatus::Eof => FileReadOutcome::Eof,
            ReadStatus::Error => FileReadOutcome::Error,
            _ => {
                return Err(Stop::File(file_reference::Stop::Fault(
                    file_reference::Fault::ModelMismatch,
                )));
            }
        };
        let prefix_after = self.snapshot_bytes(destination)?;
        self.trace.read = Some(FileReadObservation {
            destination: owner,
            requested,
            outcome,
            prefix_after,
        });
        let status = match outcome {
            FileReadOutcome::Data(_) => 0,
            FileReadOutcome::Eof => 1,
            FileReadOutcome::Error => 2,
        };
        Ok((obs.actual, status))
    }

    pub fn close(&mut self, file: usize, response: CloseResponse) -> Result<bool, Stop> {
        self.require_local(file)?;
        let handle = self
            .handle
            .as_ref()
            .ok_or(Stop::File(file_reference::Stop::Fault(
                file_reference::Fault::InvalidCapability,
            )))?;
        let result = self.frame.close(handle, response).map_err(Stop::File)?;
        self.handle = None;
        let success = result == CloseStatus::Closed;
        self.trace.close = Some(success);
        Ok(success)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FileStopped {
    pub location: Location,
    pub reason: Stop,
    pub open: Option<FileOpenObservation>,
    pub read: Option<FileReadObservation>,
    pub close: Option<bool>,
}

/// File results retain correlated open, read and close observations. No
/// ordinary return is complete if another path faulted or exhausted fuel.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FileExploration {
    pub(super) returns: Vec<Value>,
    pub(super) observations: Vec<FileNormalObservation>,
    pub(super) stopped: Vec<FileStopped>,
    pub(super) normal_paths: usize,
    pub(super) visited: usize,
}

impl FileExploration {
    pub fn observed_returns(&self) -> &[Value] {
        &self.returns
    }

    pub fn observed_normal_observations(&self) -> &[FileNormalObservation] {
        &self.observations
    }

    pub fn complete_normal_observations(&self) -> Option<&[FileNormalObservation]> {
        (self.stopped.is_empty() && self.normal_paths != 0).then_some(&self.observations)
    }

    pub fn complete_normal_returns(&self) -> Option<&[Value]> {
        (self.stopped.is_empty() && self.normal_paths != 0).then_some(&self.returns)
    }

    pub fn stopped(&self) -> &[FileStopped] {
        &self.stopped
    }

    pub fn normal_paths(&self) -> usize {
        self.normal_paths
    }

    pub fn visited(&self) -> usize {
        self.visited
    }
}
