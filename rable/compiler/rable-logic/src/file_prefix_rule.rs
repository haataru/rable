//! Local symbolic transport rule for a closed bounded read-only File prefix.
//! This is independent of the UTF-8 validator's application result. It checks
//! a finite lifecycle/primitive relation and replays bounded-prefix arithmetic;
//! it does not bind source, authorize execution, prove an ordinary helper, or
//! construct an admission token.
use crate::bulk_prefix_rule::{self, BulkRule};
pub use crate::file_validator_rule::{PrefixRelation, ProbeResponse, ReadPhase, Reason};

pub const MAX_COPY_PREFIX_BYTES: u64 = 16;
pub const FIXED_PATH: &[u8; 9] = b"input.txt";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TransportFailure {
    AllocationDenied,
    InvalidPath,
    OpenDenied,
    ReadError,
    Oversize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Acquisition {
    /// A positive EOF observation has established the complete prefix.
    /// This alone does not permit a helper call: close and cleanup still matter.
    CompletePrefix,
    Failed(TransportFailure),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RoleSnapshot {
    Absent,
    /// A created logical owner with no initialized bytes (even if reserve denied).
    Empty,
    /// Exact sequence of successfully pushed literal path bytes before denial.
    LiteralPathPrefix,
    LiteralPath,
    /// Exact concatenation of acknowledged main-region Data replies (possibly empty).
    MainAcknowledgedPrefix,
    /// The one distinct positively acknowledged probe byte, not part of main.
    ProbeByte,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CloseOutcome {
    Closed,
    Error,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Terminal {
    /// Only complete EOF, successful consuming close and all owner cleanup.
    SnapshotReady,
    Failed(TransportFailure),
    /// Overrides either acquisition outcome; prior observations still matter.
    CloseError,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProbeEdge {
    pub response: ProbeResponse,
    pub status: u8,
    pub actual: u64,
    pub main: PrefixRelation,
    pub probe: PrefixRelation,
    pub acknowledged_probe: PrefixRelation,
    pub preserves_capacities_and_identities: bool,
    pub file_live: bool,
    pub cursor_known: bool,
    pub acquisition: Acquisition,
}

#[derive(Clone, Debug)]
pub struct ProbeRule {
    pub requested: u64,
    pub capacity: u64,
    pub initialized: u64,
    pub after_full_header_only: bool,
    pub distinct_probe: bool,
    pub responses: Vec<ProbeEdge>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExitRule {
    pub reason: Reason,
    pub acquisition: Acquisition,
    pub open_attempted: bool,
    pub file_opened: bool,
    pub read_phase: ReadPhase,
    pub close_attempts: u8,
    /// Creation/consumption counts for path, main, probe, respectively.
    pub created: [u8; 3],
    pub dropped: [u8; 3],
    /// Last initialized content of each role immediately before its drop,
    /// not physical addresses, simultaneous live state or an actual snapshot.
    pub snapshots: [RoleSnapshot; 3],
    /// Copy the completed main prefix while still live, before owner cleanup.
    /// This does not authorize exposing a snapshot after a failed close.
    pub copy_prefix_before_drop: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CloseRule {
    pub success_preserves_acquisition: bool,
    pub failure_is_close_error: bool,
    pub consumes_on_success: bool,
    pub consumes_on_error: bool,
    pub blocks_snapshot_on_error: bool,
}

/// An untrusted candidate specification, not a checked driver or proof token.
#[derive(Clone, Debug)]
pub struct FilePrefixRule {
    pub path: [u8; 9],
    pub limit: u64,
    pub main: BulkRule,
    pub probe: ProbeRule,
    pub exits: Vec<ExitRule>,
    pub close: CloseRule,
}

const RESPONSES: [ProbeResponse; 3] = [
    ProbeResponse::Data,
    ProbeResponse::Eof,
    ProbeResponse::Error,
];
const REASONS: [Reason; 11] = [
    Reason::PathReserveDenied,
    Reason::PathPushDenied,
    Reason::InvalidPath,
    Reason::OpenDenied,
    Reason::MainReserveDenied,
    Reason::ProbeReserveDenied,
    Reason::MainEof,
    Reason::MainError,
    Reason::ProbeData,
    Reason::ProbeEof,
    Reason::ProbeError,
];

fn probe_edge(response: ProbeResponse) -> ProbeEdge {
    use Acquisition::{CompletePrefix, Failed};
    use TransportFailure::{Oversize, ReadError};
    let (status, actual, probe, cursor_known, acquisition) = match response {
        ProbeResponse::Data => (
            0,
            1,
            PrefixRelation::AppendFreshProbeByte,
            true,
            Failed(Oversize),
        ),
        ProbeResponse::Eof => (1, 0, PrefixRelation::Preserved, true, CompletePrefix),
        ProbeResponse::Error => (2, 0, PrefixRelation::Preserved, false, Failed(ReadError)),
    };
    ProbeEdge {
        response,
        status,
        actual,
        main: PrefixRelation::Preserved,
        probe,
        acknowledged_probe: probe,
        preserves_capacities_and_identities: true,
        file_live: true,
        cursor_known,
        acquisition,
    }
}

fn exit_rule(reason: Reason) -> ExitRule {
    use Acquisition::{CompletePrefix, Failed};
    use RoleSnapshot::{
        Absent, Empty, LiteralPath, LiteralPathPrefix, MainAcknowledgedPrefix, ProbeByte,
    };
    use TransportFailure::*;
    let (acquisition, open_attempted, file_opened, read_phase, snapshots) = match reason {
        Reason::PathReserveDenied => (
            Failed(AllocationDenied),
            false,
            false,
            ReadPhase::None,
            [Empty, Absent, Absent],
        ),
        Reason::PathPushDenied => (
            Failed(AllocationDenied),
            false,
            false,
            ReadPhase::None,
            [LiteralPathPrefix, Absent, Absent],
        ),
        Reason::InvalidPath => (
            Failed(InvalidPath),
            false,
            false,
            ReadPhase::None,
            [LiteralPath, Absent, Absent],
        ),
        Reason::OpenDenied => (
            Failed(OpenDenied),
            true,
            false,
            ReadPhase::None,
            [LiteralPath, Absent, Absent],
        ),
        Reason::MainReserveDenied => (
            Failed(AllocationDenied),
            true,
            true,
            ReadPhase::None,
            [LiteralPath, Empty, Absent],
        ),
        Reason::ProbeReserveDenied => (
            Failed(AllocationDenied),
            true,
            true,
            ReadPhase::None,
            [LiteralPath, Empty, Empty],
        ),
        Reason::MainEof => (
            CompletePrefix,
            true,
            true,
            ReadPhase::MainTerminal,
            [LiteralPath, MainAcknowledgedPrefix, Empty],
        ),
        Reason::MainError => (
            Failed(ReadError),
            true,
            true,
            ReadPhase::MainTerminal,
            [LiteralPath, MainAcknowledgedPrefix, Empty],
        ),
        Reason::ProbeData => (
            Failed(Oversize),
            true,
            true,
            ReadPhase::FullThenProbe,
            [LiteralPath, MainAcknowledgedPrefix, ProbeByte],
        ),
        Reason::ProbeEof => (
            CompletePrefix,
            true,
            true,
            ReadPhase::FullThenProbe,
            [LiteralPath, MainAcknowledgedPrefix, Empty],
        ),
        Reason::ProbeError => (
            Failed(ReadError),
            true,
            true,
            ReadPhase::FullThenProbe,
            [LiteralPath, MainAcknowledgedPrefix, Empty],
        ),
    };
    let created = snapshots.map(|snapshot| u8::from(snapshot != Absent));
    ExitRule {
        reason,
        acquisition,
        open_attempted,
        file_opened,
        read_phase,
        close_attempts: u8::from(file_opened),
        created,
        dropped: created,
        snapshots,
        copy_prefix_before_drop: acquisition == CompletePrefix,
    }
}

const CLOSE: CloseRule = CloseRule {
    success_preserves_acquisition: true,
    failure_is_close_error: true,
    consumes_on_success: true,
    consumes_on_error: true,
    blocks_snapshot_on_error: true,
};

/// Construct a local rule candidate. `check_rule` must still check its bound
/// and every field; this is neither a source nor an executable witness.
pub fn bounded_file_prefix(limit: u64) -> FilePrefixRule {
    FilePrefixRule {
        path: *FIXED_PATH,
        limit,
        main: bulk_prefix_rule::bounded_bulk_read(),
        probe: ProbeRule {
            requested: 1,
            capacity: 1,
            initialized: 0,
            after_full_header_only: true,
            distinct_probe: true,
            responses: RESPONSES.into_iter().map(probe_edge).collect(),
        },
        exits: REASONS.into_iter().map(exit_rule).collect(),
        close: CLOSE,
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Failure {
    Path,
    Bound,
    Arithmetic(bulk_prefix_rule::Failure),
    ProbeShape,
    ProbeResponses,
    ProbeRelation(ProbeResponse),
    ExitCoverage,
    ExitRelation(Reason),
    Close,
    ClosePresence(Reason),
    SnapshotExtent,
    SnapshotWords,
}

/// Replay arithmetic on the existing symbolic main-read relation (proved
/// for bound <=4096, hence also the narrower <=16), and check exact primitive
/// probe, lifecycle and close relations. Includes structurally infeasible path
/// denial edges: they are never permission to fabricate actual host failures.
pub fn check_rule(rule: &FilePrefixRule) -> Result<(), Failure> {
    if rule.path != *FIXED_PATH {
        return Err(Failure::Path);
    }
    if rule.limit > MAX_COPY_PREFIX_BYTES {
        return Err(Failure::Bound);
    }
    bulk_prefix_rule::check_rule(&rule.main).map_err(Failure::Arithmetic)?;
    let probe = &rule.probe;
    if probe.requested != 1
        || probe.capacity != 1
        || probe.initialized != 0
        || !probe.after_full_header_only
        || !probe.distinct_probe
    {
        return Err(Failure::ProbeShape);
    }
    if probe.responses.len() != RESPONSES.len()
        || RESPONSES
            .iter()
            .any(|r| probe.responses.iter().filter(|e| e.response == *r).count() != 1)
    {
        return Err(Failure::ProbeResponses);
    }
    for edge in &probe.responses {
        if *edge != probe_edge(edge.response) {
            return Err(Failure::ProbeRelation(edge.response));
        }
    }
    let data = probe
        .responses
        .iter()
        .find(|e| e.response == ProbeResponse::Data)
        .ok_or(Failure::ProbeResponses)?;
    bulk_prefix_rule::check_full_probe(
        probe.requested,
        probe.capacity,
        probe.initialized,
        data.actual,
    )
    .map_err(Failure::Arithmetic)?;
    if rule.exits.len() != REASONS.len()
        || REASONS
            .iter()
            .any(|r| rule.exits.iter().filter(|e| e.reason == *r).count() != 1)
    {
        return Err(Failure::ExitCoverage);
    }
    for edge in &rule.exits {
        if *edge != exit_rule(edge.reason) {
            return Err(Failure::ExitRelation(edge.reason));
        }
    }
    if rule.close != CLOSE {
        return Err(Failure::Close);
    }
    Ok(())
}

/// Local terminal projection, not evidence that a source graph actually
/// traversed this lifecycle. A successful opened path consumes one File
/// even when close fails; no close response is permitted before an open.
pub fn finish(
    rule: &FilePrefixRule,
    reason: Reason,
    close: Option<CloseOutcome>,
) -> Result<Terminal, Failure> {
    check_rule(rule)?;
    let edge = rule
        .exits
        .iter()
        .find(|edge| edge.reason == reason)
        .ok_or(Failure::ExitCoverage)?;
    if close.is_some() != edge.file_opened {
        return Err(Failure::ClosePresence(reason));
    }
    if close == Some(CloseOutcome::Error) {
        return Ok(Terminal::CloseError);
    }
    Ok(match edge.acquisition {
        Acquisition::CompletePrefix => Terminal::SnapshotReady,
        Acquisition::Failed(why) => Terminal::Failed(why),
    })
}

/// Untyped value representation of a snapshot, not an acquisition witness.
/// No caller can derive permission to invoke a helper merely by packing bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PackedPrefix {
    pub lo: u64,
    pub hi: u64,
    pub used: u64,
}

/// Pure packing relation for an initialized prefix already supplied by a
/// caller. No owner, host file or ordinary proof is read here. The future
/// source-bound driver must prove these are the exact acknowledged bytes.
pub fn pack_snapshot(limit: u64, bytes: &[u8]) -> Result<PackedPrefix, Failure> {
    if limit > MAX_COPY_PREFIX_BYTES || bytes.len() as u64 > limit {
        return Err(Failure::SnapshotExtent);
    }
    let mut lanes = [0u8; 16];
    lanes[..bytes.len()].copy_from_slice(bytes);
    Ok(PackedPrefix {
        lo: u64::from_le_bytes(lanes[..8].try_into().expect("fixed lower lane")),
        hi: u64::from_le_bytes(lanes[8..].try_into().expect("fixed upper lane")),
        used: bytes.len() as u64,
    })
}

pub fn check_packed_snapshot(
    limit: u64,
    bytes: &[u8],
    snapshot: PackedPrefix,
) -> Result<(), Failure> {
    if pack_snapshot(limit, bytes)? != snapshot {
        return Err(Failure::SnapshotWords);
    }
    Ok(())
}
