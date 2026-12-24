//! Independent, IR-neutral regular-file capability reference semantics.
//! All host outcomes and bytes are explicit caller-supplied observations.
//! This module does not open files, use descriptors, execute syscalls, or
//! grant source or native proof admission.
use crate::{
    byte_vec::{self, ByteFrame, OwnerKind, VecOp},
    memory_model::{Cell, Place, Snapshot},
};
use std::sync::Arc;

pub const MAX_LIVE_FILES: usize = 16;
/// Reference-only finite declaration bound; not a source language limit.
pub const MAX_FILE_PLACES: usize = 32;
pub const MAX_PATH_BYTES: usize = 4095;
const MAX_ID: u64 = i64::MAX as u64;

/// File and byte-buffer places are different resource domains.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct FilePlace(pub u32);

/// An identity marker for a logical model lineage. Cloning a state for
/// finite exploration preserves its lineage; a separately created model
/// has no access to those identities. No host address is exposed.
#[derive(Clone, Debug)]
struct Origin(Arc<()>);

impl PartialEq for Origin {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}
impl Eq for Origin {}

/// Opaque reference observation, not a source value or native token.
/// Clone permits test/exploration of stale observations: it does not
/// duplicate the logical file owner, which exists only in its live slot.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FileRef {
    origin: Origin,
    place: FilePlace,
    generation: u64,
}

impl FileRef {
    pub fn place(&self) -> FilePlace {
        self.place
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OpenResponse {
    Opened,
    Denied,
    Unknown,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OpenResult {
    Opened(FileRef),
    Denied,
    InvalidPath,
    SlotExhausted,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReadResponse<'a> {
    Data(&'a [u8]),
    Eof,
    Error,
    Unknown,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReadStatus {
    Data,
    Eof,
    Error,
    EmptyRequest,
}

/// One completed logical read observation. EmptyRequest issued no modeled
/// host read. On Error the buffer prefix is preserved, not the host offset.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReadObservation {
    pub file: FileRef,
    pub destination: Place,
    pub requested: u64,
    pub actual: u64,
    pub status: ReadStatus,
    pub bytes: Vec<u8>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CloseResponse {
    Closed,
    Error,
    Unknown,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CloseStatus {
    Closed,
    Error,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    TooManyPlaces,
    DuplicatePlace,
    UnknownPlace,
    Occupied,
    InvalidCapability,
    InvalidBuffer,
    WrongBufferKind,
    InsufficientSpare,
    MalformedResponse,
    MissingClose,
    ModelMismatch,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Inconclusive {
    OpenResponse,
    ReadResponse,
    CloseResponse,
    OffsetBudget,
    ReadCountBudget,
    ScratchMemory,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stop {
    Fault(Fault),
    Inconclusive(Inconclusive),
    Buffer(byte_vec::Stop),
}

impl From<byte_vec::Stop> for Stop {
    fn from(value: byte_vec::Stop) -> Self {
        Self::Buffer(value)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct File {
    generation: u64,
    path: Vec<u8>,
    // None after any ordinary read error: the host offset is unspecified.
    offset: Option<u64>,
    positive_requests: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Slot {
    place: FilePlace,
    file: Option<File>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FileSnapshot<'a> {
    pub path: &'a [u8],
    pub offset: Option<u64>,
    pub positive_requests: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FileFrame {
    origin: Origin,
    files: Vec<Slot>,
    next_generation: u64,
    buffers: ByteFrame,
}

impl FileFrame {
    pub fn new(buffers: &[Place], file_places: &[FilePlace]) -> Result<Self, Stop> {
        if file_places.len() > MAX_FILE_PLACES {
            return Err(Stop::Fault(Fault::TooManyPlaces));
        }
        let mut places = file_places.to_vec();
        places.sort_unstable();
        if places.windows(2).any(|p| p[0] == p[1]) {
            return Err(Stop::Fault(Fault::DuplicatePlace));
        }
        Ok(Self {
            origin: Origin(Arc::new(())),
            files: places
                .into_iter()
                .map(|place| Slot { place, file: None })
                .collect(),
            next_generation: 1,
            buffers: ByteFrame::new(buffers)?,
        })
    }

    pub fn buffer_step(&mut self, op: VecOp) -> Result<byte_vec::Value, Stop> {
        Ok(self.buffers.step(op)?)
    }

    pub(crate) fn try_into_text(&mut self, place: Place) -> Result<bool, Stop> {
        Ok(self.buffers.try_into_text(place)?)
    }

    pub fn observe_buffer(&self, place: Place) -> Option<Snapshot<'_>> {
        self.buffers.observe(place)
    }

    pub fn buffer_kind(&self, place: Place) -> Option<OwnerKind> {
        self.buffers.kind(place)
    }

    pub fn live_files(&self) -> usize {
        self.files.iter().filter(|s| s.file.is_some()).count()
    }

    fn slot(&self, place: FilePlace) -> Result<usize, Stop> {
        self.files
            .iter()
            .position(|s| s.place == place)
            .ok_or(Stop::Fault(Fault::UnknownPlace))
    }

    fn lookup(&self, capability: &FileRef) -> Result<usize, Stop> {
        if capability.origin != self.origin {
            return Err(Stop::Fault(Fault::InvalidCapability));
        }
        let slot = self.slot(capability.place)?;
        if self.files[slot]
            .file
            .as_ref()
            .is_none_or(|f| f.generation != capability.generation)
        {
            return Err(Stop::Fault(Fault::InvalidCapability));
        }
        Ok(slot)
    }

    pub fn observe_file(&self, capability: &FileRef) -> Result<FileSnapshot<'_>, Stop> {
        let slot = self.lookup(capability)?;
        let file = self.files[slot]
            .file
            .as_ref()
            .ok_or(Stop::Fault(Fault::ModelMismatch))?;
        Ok(FileSnapshot {
            path: &file.path,
            offset: file.offset,
            positive_requests: file.positive_requests,
        })
    }

    /// The exact initialized pathname is observed once on open. Its owner
    /// and all buffers are framed; the capability stores an independent
    /// logical pathname observation, not a loan of that buffer. Raw
    /// non-UTF8 Linux paths are admitted by this ABI reference only.
    pub fn open(
        &mut self,
        owner: FilePlace,
        path: Place,
        response: OpenResponse,
    ) -> Result<OpenResult, Stop> {
        let slot = self.slot(owner)?;
        if self.files[slot].file.is_some() {
            return Err(Stop::Fault(Fault::Occupied));
        }
        let initialized = self
            .buffers
            .observe(path)
            .ok_or(Stop::Fault(Fault::InvalidBuffer))?
            .initialized;
        if initialized.is_empty()
            || initialized.len() > MAX_PATH_BYTES
            || initialized.contains(&Cell::Byte(0))
        {
            return Ok(OpenResult::InvalidPath);
        }
        if self.live_files() >= MAX_LIVE_FILES || self.next_generation > MAX_ID {
            return Ok(OpenResult::SlotExhausted);
        }
        match response {
            OpenResponse::Denied => return Ok(OpenResult::Denied),
            OpenResponse::Unknown => return Err(Stop::Inconclusive(Inconclusive::OpenResponse)),
            OpenResponse::Opened => {}
        }
        let mut bytes = Vec::new();
        bytes
            .try_reserve_exact(initialized.len())
            .map_err(|_| Stop::Inconclusive(Inconclusive::ScratchMemory))?;
        for &cell in initialized {
            match cell {
                Cell::Byte(b) => bytes.push(b),
                _ => return Err(Stop::Fault(Fault::ModelMismatch)),
            }
        }
        let generation = self.next_generation;
        self.next_generation += 1;
        self.files[slot].file = Some(File {
            generation,
            path: bytes,
            offset: Some(0),
            positive_requests: 0,
        });
        Ok(OpenResult::Opened(FileRef {
            origin: self.origin.clone(),
            place: owner,
            generation,
        }))
    }

    /// Read into reserved, uninitialized spare capacity. A Data response
    /// appends exactly its supplied block; a short transfer is ordinary.
    /// No implicit reserve, EOF invention, host action or retry.
    pub fn read_into(
        &mut self,
        capability: &FileRef,
        destination: Place,
        requested: u64,
        response: ReadResponse<'_>,
    ) -> Result<ReadObservation, Stop> {
        let slot = self.lookup(capability)?;
        let before = self
            .buffers
            .observe(destination)
            .ok_or(Stop::Fault(Fault::InvalidBuffer))?;
        if self.buffers.kind(destination) != Some(OwnerKind::Bytes) {
            return Err(Stop::Fault(Fault::WrongBufferKind));
        }
        let len = before.initialized.len() as u64;
        let spare = before
            .capacity
            .checked_sub(len)
            .ok_or(Stop::Fault(Fault::ModelMismatch))?;
        if requested > spare {
            return Err(Stop::Fault(Fault::InsufficientSpare));
        }

        let mut observation = ReadObservation {
            file: capability.clone(),
            destination,
            requested,
            actual: 0,
            status: ReadStatus::EmptyRequest,
            bytes: Vec::new(),
        };
        if requested == 0 {
            return Ok(observation);
        }

        let file = self.files[slot]
            .file
            .as_mut()
            .ok_or(Stop::Fault(Fault::ModelMismatch))?;
        let requests = file
            .positive_requests
            .checked_add(1)
            .ok_or(Stop::Inconclusive(Inconclusive::ReadCountBudget))?;
        let mut updated_offset = file.offset;
        match response {
            ReadResponse::Unknown => return Err(Stop::Inconclusive(Inconclusive::ReadResponse)),
            ReadResponse::Eof => observation.status = ReadStatus::Eof,
            ReadResponse::Error => {
                observation.status = ReadStatus::Error;
                updated_offset = None;
            }
            ReadResponse::Data(data) => {
                let actual = data.len() as u64;
                if actual == 0 || actual > requested {
                    return Err(Stop::Fault(Fault::MalformedResponse));
                }
                updated_offset = file
                    .offset
                    .map(|n| {
                        n.checked_add(actual)
                            .ok_or(Stop::Inconclusive(Inconclusive::OffsetBudget))
                    })
                    .transpose()?;
                observation
                    .bytes
                    .try_reserve_exact(data.len())
                    .map_err(|_| Stop::Inconclusive(Inconclusive::ScratchMemory))?;
                observation.bytes.extend_from_slice(data);
                // Atomically publish only the acknowledged bytes, with no
                // logical growth or whole-frame cloning.
                self.buffers.append_input(destination, data)?;
                observation.actual = actual;
                observation.status = ReadStatus::Data;
            }
        }
        file.offset = updated_offset;
        file.positive_requests = requests;
        Ok(observation)
    }

    /// An ordinary close error consumes the capability just like success.
    /// No retry may re-use a stale token or a newly allocated generation.
    pub fn close(
        &mut self,
        capability: &FileRef,
        response: CloseResponse,
    ) -> Result<CloseStatus, Stop> {
        let slot = self.lookup(capability)?;
        let status = match response {
            CloseResponse::Closed => CloseStatus::Closed,
            CloseResponse::Error => CloseStatus::Error,
            CloseResponse::Unknown => return Err(Stop::Inconclusive(Inconclusive::CloseResponse)),
        };
        self.files[slot].file = None;
        Ok(status)
    }

    /// Normal return requires explicit consumption of both resource domains.
    pub fn finish(&self) -> Result<(), Stop> {
        if self.live_files() != 0 {
            return Err(Stop::Fault(Fault::MissingClose));
        }
        Ok(self.buffers.finish()?)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::byte_vec::ReserveOutcome;

    #[test]
    fn generation_and_observation_budgets_are_fail_closed() {
        let path = Place(0);
        let owner = FilePlace(0);
        let mut frame = FileFrame::new(&[path], &[owner]).unwrap();
        frame.buffer_step(VecOp::Empty(path)).unwrap();
        frame
            .buffer_step(VecOp::ReserveTo(path, 2, ReserveOutcome::Available))
            .unwrap();
        frame.buffer_step(VecOp::Push(path, b'x')).unwrap();
        frame.next_generation = MAX_ID;
        let OpenResult::Opened(handle) = frame.open(owner, path, OpenResponse::Opened).unwrap()
        else {
            panic!("last generation should allocate")
        };
        let f = frame.files[0].file.as_mut().unwrap();
        f.offset = Some(u64::MAX);
        let before = frame.clone();
        assert_eq!(
            frame.read_into(&handle, path, 1, ReadResponse::Data(&[7])),
            Err(Stop::Inconclusive(Inconclusive::OffsetBudget))
        );
        assert_eq!(frame, before);
        frame.files[0].file.as_mut().unwrap().positive_requests = u64::MAX;
        let before = frame.clone();
        assert_eq!(
            frame.read_into(&handle, path, 1, ReadResponse::Eof),
            Err(Stop::Inconclusive(Inconclusive::ReadCountBudget))
        );
        assert_eq!(frame, before);
        frame.close(&handle, CloseResponse::Closed).unwrap();
        let before = frame.clone();
        assert_eq!(
            frame.open(owner, path, OpenResponse::Opened),
            Ok(OpenResult::SlotExhausted)
        );
        assert_eq!(frame, before);
    }
}
