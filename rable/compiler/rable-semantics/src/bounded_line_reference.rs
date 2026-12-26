//! Independent, bounded reference for one LF-framed line over completed
//! abstract read replies. This module does not read a host stream, consume a
//! compiler plan, prove a theorem, or issue executable admission.
pub use crate::byte_buffer_cfg::ReadOutcome;

pub const CAPACITY: usize = 16;
pub const MAX_READS: usize = CAPACITY + 1;

/// Stable terminal categories of the bounded line model.
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LineKind {
    Lf = 0,
    PartialEof = 1,
    EmptyEof = 2,
    Overflow = 3,
    ReadError = 4,
}

impl LineKind {
    pub fn code(self) -> u8 {
        self as u8
    }
}

/// Completed finite observation, not a proof or a capability.
/// The stored prefix excludes LF and the rejected seventeenth octet.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LineObservation<'a> {
    pub kind: LineKind,
    pub stored: [u8; CAPACITY],
    pub used: u8,
    pub lo: u64,
    pub hi: u64,
    pub attempts: u8,
    /// Successful data responses, including LF or the overflow octet.
    /// EOF and read-error responses are attempts but do not consume a byte.
    pub consumed: u8,
    /// Exact unobserved reply suffix. No reply after the first terminal
    /// response is inspected.
    pub unused: &'a [ReadOutcome],
}

/// Explicit projection for an ordinary line parser. Length 17 is strictly a
/// rejected-overflow sentinel and not the original stream's measured length.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParserTransport {
    pub lo: u64,
    pub hi: u64,
    pub used: u64,
}

impl LineObservation<'_> {
    /// An empty LF is a line; empty EOF and read error are not. Preserve the
    /// physical prefix words even on overlength; the separate sentinel causes
    /// the parser to reject before interpreting those words.
    pub fn parser_transport(&self) -> Option<ParserTransport> {
        let used = match self.kind {
            LineKind::Lf | LineKind::PartialEof => u64::from(self.used),
            LineKind::Overflow => MAX_READS as u64,
            LineKind::EmptyEof | LineKind::ReadError => return None,
        };
        Some(ParserTransport {
            lo: self.lo,
            hi: self.hi,
            used,
        })
    }
}

/// All supplied replies were exhausted without a terminal response. This is
/// inconclusive, not an implicit EOF or any proof of nontermination.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Incomplete {
    pub stored: [u8; CAPACITY],
    pub used: u8,
    pub lo: u64,
    pub hi: u64,
    pub attempts: u8,
    pub consumed: u8,
}

fn words(bytes: &[u8; CAPACITY]) -> (u64, u64) {
    let (lo, hi) = bytes.split_at(8);
    let mut low = [0; 8];
    let mut high = [0; 8];
    low.copy_from_slice(lo);
    high.copy_from_slice(hi);
    (u64::from_le_bytes(low), u64::from_le_bytes(high))
}

/// Observe the first terminal event from a completed read-reply schedule.
/// At most 16 data octets can extend the prefix and at most one further
/// response terminates it. The model stores no input-dependent allocation
/// and never treats exhaustion of the supplied schedule as a host EOF.
pub fn observe(replies: &[ReadOutcome]) -> Result<LineObservation<'_>, Incomplete> {
    let mut stored = [0; CAPACITY];
    let mut used = 0u8;
    let mut attempts = 0u8;
    let mut consumed = 0u8;

    for &reply in replies.iter().take(MAX_READS) {
        attempts += 1;
        let kind = match reply {
            ReadOutcome::Byte(byte) => {
                consumed += 1;
                if byte == b'\n' {
                    LineKind::Lf
                } else if usize::from(used) == CAPACITY {
                    LineKind::Overflow
                } else {
                    stored[usize::from(used)] = byte;
                    used += 1;
                    continue;
                }
            }
            ReadOutcome::Eof if used == 0 => LineKind::EmptyEof,
            ReadOutcome::Eof => LineKind::PartialEof,
            ReadOutcome::Error => LineKind::ReadError,
        };
        let (lo, hi) = words(&stored);
        return Ok(LineObservation {
            kind,
            stored,
            used,
            lo,
            hi,
            attempts,
            consumed,
            unused: &replies[usize::from(attempts)..],
        });
    }

    let (lo, hi) = words(&stored);
    Err(Incomplete {
        stored,
        used,
        lo,
        hi,
        attempts,
        consumed,
    })
}
