//! Explicit bounded ordinary bulk-read responses for trusted modeled ELF.
//! No host descriptors, pointers or actual reads are used.
use crate::{ElfObservation, byte_memory::Memory};
use std::cell::RefCell;

pub const MAX_BULK_BYTES: u64 = 4096;
const EBADF: u64 = (-9i64) as u64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BulkStdin<'a> {
    Data(&'a [u8]),
    Eof,
    Error,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BulkResponseKind {
    Data,
    Eof,
    Error,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BulkStreamPolicy<'a> {
    pub reads: &'a [BulkStdin<'a>],
    /// The checked canonical byte budget. Each request must be the exact
    /// remaining byte count; the same bound limits dynamic read requests.
    pub max_bytes: u64,
    pub allow_mmap_at_most: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BulkReadObservation {
    pub response: BulkResponseKind,
    pub requested: u64,
    pub actual: u64,
    pub status: u8,
    pub bytes: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ElfBulkStreamObservation {
    pub elf: ElfObservation,
    pub reads: Vec<BulkReadObservation>,
    pub total: u64,
}

/// A decoded pre-transfer stop at the actual requested destination.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BulkPendingStop {
    Missing {
        index: u64,
        requested: u64,
    },
    Malformed {
        index: u64,
        requested: u64,
        actual: u64,
    },
}

/// Only records committed syscalls and exact pre-transfer schedule stops.
/// This survives the decoder returning an error, without inventing a
/// completed response or interpreting diagnostic strings.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct BulkTrace {
    pub reads: Vec<BulkReadObservation>,
    pub total: u64,
    pub pending: Option<BulkPendingStop>,
}

pub(super) struct Environment<'a> {
    policy: BulkStreamPolicy<'a>,
    pub(super) reads: Vec<BulkReadObservation>,
    pub(super) total: u64,
    base: Option<u64>,
    progress: Option<&'a RefCell<BulkTrace>>,
}

impl<'a> Environment<'a> {
    pub(super) fn new(policy: BulkStreamPolicy<'a>) -> Result<Self, String> {
        if policy.max_bytes > MAX_BULK_BYTES {
            return Err("bulk stream policy outside bounded profile".into());
        }
        Ok(Self {
            policy,
            reads: Vec::new(),
            total: 0,
            base: None,
            progress: None,
        })
    }

    pub(super) fn observed(
        policy: BulkStreamPolicy<'a>,
        progress: &'a RefCell<BulkTrace>,
    ) -> Result<Self, String> {
        if *progress.borrow() != BulkTrace::default() {
            return Err("bulk trace must start empty".into());
        }
        let mut env = Self::new(policy)?;
        env.progress = Some(progress);
        Ok(env)
    }

    fn note_stop(&self, stop: BulkPendingStop) {
        if let Some(trace) = self.progress {
            trace.borrow_mut().pending = Some(stop);
        }
    }

    pub(super) fn read(
        &mut self,
        memory: &mut Memory,
        fd: u64,
        addr: u64,
        requested: u64,
    ) -> Result<u64, String> {
        if self.progress.is_some_and(|p| p.borrow().pending.is_some()) {
            return Err("bulk read retried after pre-transfer stop".into());
        }
        if fd != 0 {
            return Err("unsupported bulk read descriptor".into());
        }
        // A terminal read ends this bounded source loop. A broken caller
        // must not be able to consume the next prescribed response just
        // because the byte budget has not been exhausted.
        if self
            .reads
            .last()
            .is_some_and(|last| last.response != BulkResponseKind::Data)
        {
            return Err("bulk stream read after terminal response".into());
        }
        let n = self.policy.max_bytes;
        if self.reads.len() as u64 >= n || self.total >= n {
            return Err("bulk stream read bound exhausted (inconclusive)".into());
        }
        if requested == 0 || requested > MAX_BULK_BYTES || n - self.total != requested {
            return Err(
                "bulk stream request is not the exact positive remaining byte count".into(),
            );
        }
        let base = memory.bulk_target(addr, self.total, requested, n)?;
        if self.base.is_some_and(|old| old != base) {
            return Err("bulk stream owner mapping changed across reads".into());
        }
        let index = self.reads.len() as u64;
        let Some(response) = self.policy.reads.get(self.reads.len()).copied() else {
            self.note_stop(BulkPendingStop::Missing { index, requested });
            return Err("bulk stream read schedule exhausted (inconclusive)".into());
        };
        self.reads
            .try_reserve(1)
            .map_err(|_| "bulk trace budget exhausted (inconclusive)")?;
        let (observation, value) = match response {
            BulkStdin::Data(bytes) => {
                let actual = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
                if actual == 0 || actual > requested {
                    self.note_stop(BulkPendingStop::Malformed {
                        index,
                        requested,
                        actual,
                    });
                    return Err("malformed bulk data response (inconclusive)".into());
                }
                // Validate full requested extent before committing only the
                // actual positive transferred bytes; leave suffix untouched.
                let mut observed = Vec::new();
                observed
                    .try_reserve_exact(bytes.len())
                    .map_err(|_| "bulk trace budget exhausted (inconclusive)")?;
                observed.extend_from_slice(bytes);
                memory.write_bulk_prefix(addr, requested, bytes)?;
                (
                    BulkReadObservation {
                        response: BulkResponseKind::Data,
                        requested,
                        actual,
                        status: 0,
                        bytes: observed,
                    },
                    actual,
                )
            }
            BulkStdin::Eof => (
                BulkReadObservation {
                    response: BulkResponseKind::Eof,
                    requested,
                    actual: 0,
                    status: 1,
                    bytes: vec![],
                },
                0,
            ),
            BulkStdin::Error => (
                BulkReadObservation {
                    response: BulkResponseKind::Error,
                    requested,
                    actual: 0,
                    status: 2,
                    bytes: vec![],
                },
                EBADF,
            ),
        };
        self.total += observation.actual;
        self.base = Some(base);
        if let Some(progress) = self.progress {
            let mut trace = progress.borrow_mut();
            trace.reads.push(observation.clone());
            trace.total = self.total;
        }
        self.reads.push(observation);
        Ok(value)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn map(m: &mut Memory, n: u64) -> u64 {
        m.map([0, n, 3, 0x22, u64::MAX, 0]).unwrap()
    }

    #[test]
    fn short_data_writes_only_transferred_prefix_and_terminal_preserves_slack() {
        let reads = [BulkStdin::Data(&[0, 255]), BulkStdin::Eof];
        let mut env = Environment::new(BulkStreamPolicy {
            reads: &reads,
            max_bytes: 5,
            allow_mmap_at_most: 5,
        })
        .unwrap();
        let mut m = Memory::new(5).unwrap();
        let a = map(&mut m, 5);
        assert!(m.write(a, &[11; 5]));
        assert_eq!(env.read(&mut m, 0, a, 5).unwrap(), 2);
        let mut bytes = [0; 5];
        assert!(m.read(a, &mut bytes));
        assert_eq!(bytes, [0, 255, 11, 11, 11]);
        assert_eq!(env.read(&mut m, 0, a + 2, 3).unwrap(), 0);
        assert!(m.read(a, &mut bytes));
        assert_eq!(bytes, [0, 255, 11, 11, 11]);
        assert_eq!(env.total, 2);
        assert_eq!(env.reads[0].requested, 5);
        assert_eq!(env.reads[0].bytes, &[0, 255]);
        assert_eq!(env.reads[1].requested, 3);
        assert_eq!(env.reads[1].actual, 0);
        assert_eq!(env.reads[1].status, 1);
    }

    #[test]
    fn malformed_data_wrong_offset_descriptor_or_mapping_do_not_consume_response() {
        let reads = [BulkStdin::Data(&[1, 2]), BulkStdin::Data(&[3, 4, 5, 6])];
        let mut env = Environment::new(BulkStreamPolicy {
            reads: &reads,
            max_bytes: 5,
            allow_mmap_at_most: 5,
        })
        .unwrap();
        let mut m = Memory::new(5).unwrap();
        let a = map(&mut m, 5);
        let other = map(&mut m, 5);
        m.static_segment(0x1000, &[99; 5], 5).unwrap();
        for (fd, addr, count) in [
            (1, a, 5),
            (0, a + 1, 5),
            (0, a, 4),
            (0, 0x1000, 5),
            (0, a, 0),
        ] {
            assert!(env.read(&mut m, fd, addr, count).is_err());
            assert!(env.reads.is_empty());
            assert_eq!(env.total, 0);
        }
        assert_eq!(env.read(&mut m, 0, a, 5).unwrap(), 2);
        assert!(
            env.read(&mut m, 0, other + 2, 3)
                .unwrap_err()
                .contains("mapping changed")
        );
        assert!(
            env.read(&mut m, 0, a + 2, 3)
                .unwrap_err()
                .contains("malformed bulk data")
        );
        assert_eq!(env.reads.len(), 1);
        assert_eq!(env.total, 2);
        let mut bytes = [0; 5];
        assert!(m.read(a, &mut bytes));
        assert_eq!(bytes, [1, 2, 0, 0, 0]);
        assert!(m.read(other, &mut bytes));
        assert_eq!(bytes, [0; 5]);
    }

    #[test]
    fn read_after_eof_or_error_is_rejected_without_committing_the_next_response() {
        for terminal in [BulkStdin::Eof, BulkStdin::Error] {
            let reads = [BulkStdin::Data(&[11]), terminal, BulkStdin::Data(&[99])];
            let mut env = Environment::new(BulkStreamPolicy {
                reads: &reads,
                max_bytes: 8,
                allow_mmap_at_most: 8,
            })
            .unwrap();
            let mut m = Memory::new(8).unwrap();
            let base = map(&mut m, 8);
            assert!(m.write(base, &[77; 8]));
            assert_eq!(env.read(&mut m, 0, base, 8), Ok(1));
            let expected = if terminal == BulkStdin::Eof { 0 } else { EBADF };
            assert_eq!(env.read(&mut m, 0, base + 1, 7), Ok(expected));
            let completed = env.reads.clone();
            assert_eq!(completed.len(), 2);
            assert_eq!(
                env.read(&mut m, 0, base + 1, 7).unwrap_err(),
                "bulk stream read after terminal response"
            );
            assert_eq!(env.reads, completed);
            assert_eq!(env.total, 1);
            let mut raw = [0; 8];
            assert!(m.read(base, &mut raw));
            assert_eq!(raw, [11, 77, 77, 77, 77, 77, 77, 77]);
        }
    }

    #[test]
    fn actual_trace_preserves_completed_transfers_before_typed_missing_or_malformed_stop() {
        for malformed in [false, true] {
            let reads = [BulkStdin::Data(&[11, 0]), BulkStdin::Data(&[44; 4])];
            let progress = RefCell::new(BulkTrace::default());
            let mut env = Environment::observed(
                BulkStreamPolicy {
                    reads: if malformed { &reads } else { &reads[..1] },
                    max_bytes: 5,
                    allow_mmap_at_most: 5,
                },
                &progress,
            )
            .unwrap();
            let mut memory = Memory::new(5).unwrap();
            let base = map(&mut memory, 5);
            assert!(memory.write(base, &[77; 5]));
            // Invalid actual descriptor or extent must not masquerade as
            // schedule exhaustion or as a completed response.
            assert!(env.read(&mut memory, 1, base, 5).is_err());
            assert!(env.read(&mut memory, 0, base + 1, 5).is_err());
            assert_eq!(*progress.borrow(), BulkTrace::default());
            assert_eq!(env.read(&mut memory, 0, base, 5), Ok(2));
            assert!(env.read(&mut memory, 0, base + 2, 3).is_err());
            let observed = progress.borrow().clone();
            assert_eq!(observed.reads, env.reads);
            assert_eq!(observed.total, 2);
            assert_eq!(observed.reads[0].bytes, [11, 0]);
            assert_eq!(
                observed.pending,
                Some(if malformed {
                    BulkPendingStop::Malformed {
                        index: 1,
                        requested: 3,
                        actual: 4,
                    }
                } else {
                    BulkPendingStop::Missing {
                        index: 1,
                        requested: 3,
                    }
                })
            );
            assert!(env.read(&mut memory, 0, base + 2, 3).is_err());
            assert_eq!(*progress.borrow(), observed);
            let mut raw = [0; 5];
            assert!(memory.read(base, &mut raw));
            assert_eq!(raw, [11, 0, 77, 77, 77]);
        }
    }

    #[test]
    fn maximum_positive_request_and_single_byte_transfer_count() {
        let reads = vec![BulkStdin::Data(&[42]); 4096];
        let mut env = Environment::new(BulkStreamPolicy {
            reads: &reads,
            max_bytes: 4096,
            allow_mmap_at_most: 4096,
        })
        .unwrap();
        let mut m = Memory::new(4096).unwrap();
        let a = map(&mut m, 4096);
        for offset in 0..4096 {
            assert_eq!(env.read(&mut m, 0, a + offset, 4096 - offset).unwrap(), 1);
        }
        assert_eq!(env.total, 4096);
        assert_eq!(env.reads.len(), 4096);
        assert!(
            env.read(&mut m, 0, a + 4096, 1)
                .unwrap_err()
                .contains("bound exhausted")
        );
        let mut bytes = vec![0; 4096];
        assert!(m.read(a, &mut bytes));
        assert_eq!(bytes, vec![42; 4096]);
    }
}
