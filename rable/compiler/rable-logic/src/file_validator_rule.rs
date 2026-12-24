//! Local symbolic application rule for bounded read-only file validation.
//! Not a source or native proof token. A subsequent graph binding must
//! establish that these exact resource, sequence and result operations
//! describe the actual typed program.
use crate::bulk_prefix_rule::{self, BulkRule};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProbeResponse {
    Data,
    Eof,
    Error,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PrefixRelation {
    Preserved,
    AppendFreshProbeByte,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Primary {
    Fixed(u8),
    /// On EOF only: a partition on the strict grammar of the whole main
    /// prefix, not on arbitrary booleans or on the final chunk.
    StrictMainUtf8 {
        valid: u8,
        invalid: u8,
    },
}

const UTF8: Primary = Primary::StrictMainUtf8 {
    valid: 0,
    invalid: 1,
};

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
    pub primary: Primary,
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

/// Distinct structural normal exit shapes, including the path-push-denial
/// cleanup edge even when a successful exact reservation makes it infeasible.
/// This is a symbolic relation, not a claim that every shape is feasible
/// for every literal path or transfer bound.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    PathReserveDenied,
    PathPushDenied,
    InvalidPath,
    OpenDenied,
    MainReserveDenied,
    ProbeReserveDenied,
    MainEof,
    MainError,
    ProbeData,
    ProbeEof,
    ProbeError,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReadPhase {
    None,
    MainTerminal,
    FullThenProbe,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExitRule {
    pub reason: Reason,
    pub primary: Primary,
    pub open_attempted: bool,
    pub file_opened: bool,
    pub read_phase: ReadPhase,
    pub close_attempts: u8,
    /// Path, main, probe, in that order. Unlike a file token, an empty
    /// logical byte owner must still be consumed.
    pub created: [u8; 3],
    pub dropped: [u8; 3],
    pub classify_only_eof: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CloseRule {
    pub success_preserves_primary: bool,
    pub failure_code: u8,
    pub consumes_on_success: bool,
    pub consumes_on_error: bool,
}

#[derive(Clone, Debug)]
pub struct ValidatorRule {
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
    let (status, actual, probe, cursor_known, primary) = match response {
        ProbeResponse::Data => (
            0,
            1,
            PrefixRelation::AppendFreshProbeByte,
            true,
            Primary::Fixed(4),
        ),
        ProbeResponse::Eof => (1, 0, PrefixRelation::Preserved, true, UTF8),
        ProbeResponse::Error => (2, 0, PrefixRelation::Preserved, false, Primary::Fixed(2)),
    };
    ProbeEdge {
        response,
        status,
        actual,
        main: PrefixRelation::Preserved,
        probe,
        // The same fresh probe byte reaches the input trace and owner.
        acknowledged_probe: probe,
        preserves_capacities_and_identities: true,
        file_live: true,
        cursor_known,
        primary,
    }
}

fn exit_rule(reason: Reason) -> ExitRule {
    let (primary, open_attempted, file_opened, read_phase, created) = match reason {
        Reason::PathReserveDenied | Reason::PathPushDenied => {
            (Primary::Fixed(5), false, false, ReadPhase::None, [1, 0, 0])
        }
        Reason::InvalidPath => (Primary::Fixed(6), false, false, ReadPhase::None, [1, 0, 0]),
        Reason::OpenDenied => (Primary::Fixed(3), true, false, ReadPhase::None, [1, 0, 0]),
        Reason::MainReserveDenied => (Primary::Fixed(5), true, true, ReadPhase::None, [1, 1, 0]),
        Reason::ProbeReserveDenied => (Primary::Fixed(5), true, true, ReadPhase::None, [1, 1, 1]),
        Reason::MainEof => (UTF8, true, true, ReadPhase::MainTerminal, [1, 1, 1]),
        Reason::MainError => (
            Primary::Fixed(2),
            true,
            true,
            ReadPhase::MainTerminal,
            [1, 1, 1],
        ),
        Reason::ProbeData => (
            Primary::Fixed(4),
            true,
            true,
            ReadPhase::FullThenProbe,
            [1, 1, 1],
        ),
        Reason::ProbeEof => (UTF8, true, true, ReadPhase::FullThenProbe, [1, 1, 1]),
        Reason::ProbeError => (
            Primary::Fixed(2),
            true,
            true,
            ReadPhase::FullThenProbe,
            [1, 1, 1],
        ),
    };
    ExitRule {
        reason,
        primary,
        open_attempted,
        file_opened,
        read_phase,
        close_attempts: u8::from(file_opened),
        created,
        dropped: created,
        classify_only_eof: matches!(primary, Primary::StrictMainUtf8 { .. }),
    }
}
const CLOSE: CloseRule = CloseRule {
    success_preserves_primary: true,
    failure_code: 7,
    consumes_on_success: true,
    consumes_on_error: true,
};

pub fn bounded_validator() -> ValidatorRule {
    ValidatorRule {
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
    Arithmetic(bulk_prefix_rule::Failure),
    ProbeShape,
    ProbeResponses,
    ProbeRelation(ProbeResponse),
    ExitCoverage,
    ExitRelation(Reason),
    Close,
}

/// Check the local symbolic rule. This checks exact primitive relations and
/// independently replayed numerical consequences only. All candidate
/// fields, including finite lifecycle/exit cases, are checked; a returned
/// result cannot itself admit source, invoke a host read, or mint a token.
pub fn check_rule(rule: &ValidatorRule) -> Result<(), Failure> {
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
