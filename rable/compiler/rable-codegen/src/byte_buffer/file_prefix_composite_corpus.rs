//! Bounded representative policies for the sealed fixed-file prefix build.
//! They cover transport families and exercise input extents, not exhaustive
//! octets. Source proof remains independent of this finite corpus.
use rable_logic::file_prefix_rule::{CloseOutcome, Reason};
use rable_semantics::{
    FileClosePolicy, FileOpenPolicy, FilePrefixCompositePolicy, FileValidatorRead, OpenFailure,
    ResourceFixtureAllocation as A,
};

pub(super) const MAX_COMPLETE: usize = 96;
pub(super) const MAX_NEGATIVE: usize = 8;
pub(super) const NEGATIVE_CASES: usize = 7;

#[derive(Clone, Debug)]
pub(super) enum Reply {
    Data(Vec<u8>),
    Eof,
    Error,
}
#[derive(Clone, Debug)]
pub(super) struct Case {
    pub(super) n: u64,
    pub(super) reason: Reason,
    pub(super) close: Option<CloseOutcome>,
    pub(super) open: FileOpenPolicy,
    pub(super) reads: Vec<Reply>,
    pub(super) allocations: Vec<A>,
}
impl Case {
    pub(super) fn reads(&self) -> Vec<FileValidatorRead<'_>> {
        self.reads
            .iter()
            .map(|r| match r {
                Reply::Data(bytes) => FileValidatorRead::Data(bytes),
                Reply::Eof => FileValidatorRead::Eof,
                Reply::Error => FileValidatorRead::Error,
            })
            .collect()
    }
    pub(super) fn policy<'a>(
        &'a self,
        reads: &'a [FileValidatorRead<'a>],
    ) -> FilePrefixCompositePolicy<'a> {
        FilePrefixCompositePolicy {
            max_bytes: self.n,
            open: self.open,
            reads,
            close: if self.close == Some(CloseOutcome::Error) {
                FileClosePolicy::Error
            } else {
                FileClosePolicy::Closed
            },
            allocations: &self.allocations,
        }
    }
}
fn k(n: u64) -> usize {
    if n == 0 { 2 } else { 3 }
}
fn opened(n: u64, reason: Reason, close: CloseOutcome, reads: Vec<Reply>) -> Case {
    Case {
        n,
        reason,
        close: Some(close),
        open: FileOpenPolicy::Opened,
        reads,
        allocations: vec![A::Available; k(n)],
    }
}
fn early(n: u64, reason: Reason, open: FileOpenPolicy, allocations: Vec<A>) -> Case {
    Case {
        n,
        reason,
        close: None,
        open,
        reads: vec![],
        allocations,
    }
}
fn pattern(len: usize) -> Vec<u8> {
    const P: [u8; 16] = [
        b'1', 0, 0x80, 0xff, b'X', b'Y', b'Z', 0, b'9', 0xff, 0x80, 0, b'A', b'B', b'C', 10,
    ];
    P[..len].to_vec()
}
fn terminal(bytes: &[u8], unit: usize, last: Reply) -> Vec<Reply> {
    let mut reads: Vec<_> = bytes
        .chunks(unit)
        .map(|p| Reply::Data(p.to_vec()))
        .collect();
    reads.push(last);
    reads
}
fn eof_reason(n: u64, len: usize) -> Reason {
    if len as u64 == n {
        Reason::ProbeEof
    } else {
        Reason::MainEof
    }
}

/// The exact transport family/returned-close representatives, plus a bounded
/// deterministic byte pattern corpus at every permitted extent. Repeated
/// policies are retained; equal statuses never collapse distinct cases.
pub(super) fn complete(n: u64) -> Result<Vec<Case>, String> {
    if n > 16 {
        return Err("file prefix corpus bound outside proof profile".into());
    }
    let mut cases = vec![early(
        n,
        Reason::PathReserveDenied,
        FileOpenPolicy::Opened,
        vec![A::Denied],
    )];
    for stage in OpenFailure::ALL {
        cases.push(early(
            n,
            Reason::OpenDenied,
            FileOpenPolicy::Deny(stage),
            vec![A::Available; k(n)],
        ));
    }
    for close in [CloseOutcome::Closed, CloseOutcome::Error] {
        if n > 0 {
            let mut denied = opened(n, Reason::MainReserveDenied, close, vec![]);
            denied.allocations[1] = A::Denied;
            cases.push(denied);
        }
        let mut denied = opened(n, Reason::ProbeReserveDenied, close, vec![]);
        denied.allocations[k(n) - 1] = A::Denied;
        cases.push(denied);
        if n > 0 {
            let lengths = if n >= 2 { vec![0, n - 1] } else { vec![0] };
            for len in lengths {
                let bytes = pattern(len as usize);
                for (reason, last) in [
                    (Reason::MainEof, Reply::Eof),
                    (Reason::MainError, Reply::Error),
                ] {
                    cases.push(opened(n, reason, close, terminal(&bytes, 16, last)));
                }
            }
        }
        let bytes = pattern(n as usize);
        for (reason, last) in [
            (Reason::ProbeEof, Reply::Eof),
            (Reason::ProbeData, Reply::Data(vec![b'x'])),
            (Reason::ProbeError, Reply::Error),
        ] {
            cases.push(opened(n, reason, close, terminal(&bytes, 16, last)));
        }
    }
    for len in 0..=n as usize {
        let patterns = if len == 0 {
            vec![vec![]]
        } else {
            vec![vec![0; len], pattern(len)]
        };
        for bytes in patterns {
            cases.push(opened(
                n,
                eof_reason(n, len),
                CloseOutcome::Closed,
                terminal(&bytes, 16, Reply::Eof),
            ));
        }
    }
    if n >= 2 {
        cases.push(opened(
            n,
            Reason::ProbeEof,
            CloseOutcome::Closed,
            terminal(&pattern(n as usize), 1, Reply::Eof),
        ));
    }
    if n >= 9 {
        cases.push(opened(
            n,
            Reason::ProbeEof,
            CloseOutcome::Closed,
            terminal(&pattern(n as usize), 8, Reply::Eof),
        ));
    }
    if cases.len() > MAX_COMPLETE {
        return Err("file prefix complete corpus exceeds bound".into());
    }
    Ok(cases)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Negative {
    MissingAllocation,
    MissingRead,
    MalformedEmpty,
    MalformedCount,
    ExcessAllocation,
    WrongBound,
}
pub(super) fn negatives(n: u64) -> Result<Vec<(Negative, Case)>, String> {
    if n > 16 {
        return Err("file prefix negative corpus bound outside profile".into());
    }
    let base = opened(n, eof_reason(n, 0), CloseOutcome::Closed, vec![Reply::Eof]);
    let mut empty = base.clone();
    empty.allocations.clear();
    let mut partial = base.clone();
    partial.allocations.pop();
    let mut missing = base.clone();
    missing.reads.clear();
    let mut malformed = base.clone();
    malformed.reads = vec![Reply::Data(vec![])];
    let mut large = base.clone();
    large.reads = vec![Reply::Data(vec![0; (n.max(1) + 1) as usize])];
    let mut excess = base.clone();
    excess.allocations.push(A::Available);
    let mut wrong = base;
    wrong.n = if n == 16 { 15 } else { n + 1 };
    Ok(vec![
        (Negative::MissingAllocation, empty),
        (Negative::MissingAllocation, partial),
        (Negative::MissingRead, missing),
        (Negative::MalformedEmpty, malformed),
        (Negative::MalformedCount, large),
        (Negative::ExcessAllocation, excess),
        (Negative::WrongBound, wrong),
    ])
}

/// Only test-owned literal scratch contents, never the caller's runtime
/// file. The physical expected application status is obtained separately
/// from the exact sealed source/reference/decoded checked row.
pub(super) fn physical(n: u64) -> Result<Vec<Option<Vec<u8>>>, String> {
    if n > 16 {
        return Err("file prefix physical corpus bound outside profile".into());
    }
    let n = n as usize;
    let mut rows = vec![None, Some(vec![])];
    if n > 0 {
        rows.extend([Some(vec![0; n]), Some(pattern(n))]);
    }
    if n >= 2 {
        rows.push(Some(pattern(n - 1)));
    }
    let mut over = pattern(n);
    over.push(b'x');
    rows.push(Some(over));
    Ok(rows)
}
pub(super) fn for_scratch(n: u64, content: Option<&[u8]>) -> Result<Vec<Case>, String> {
    if n > 16 {
        return Err("file prefix scratch bound outside profile".into());
    }
    let Some(bytes) = content else {
        return Ok(vec![early(
            n,
            Reason::OpenDenied,
            FileOpenPolicy::Deny(OpenFailure::ProbeOpen),
            vec![A::Available; k(n)],
        )]);
    };
    if n > 16 || bytes.len() > n as usize + 1 {
        return Err("file prefix scratch data exceeds fixed bound".into());
    }
    let (main, suffix) = bytes.split_at(bytes.len().min(n as usize));
    let (reason, last) = if suffix.is_empty() {
        (eof_reason(n, main.len()), Reply::Eof)
    } else {
        (Reason::ProbeData, Reply::Data(suffix.to_vec()))
    };
    let mut rows = vec![opened(
        n,
        reason,
        CloseOutcome::Closed,
        terminal(main, 16, last.clone()),
    )];
    if main.len() > 1 {
        rows.push(opened(
            n,
            reason,
            CloseOutcome::Closed,
            terminal(main, 1, last),
        ));
    }
    Ok(rows)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn bounded_corpus_has_every_symbolic_family_and_input_extent() {
        for n in 0..=16 {
            let rows = complete(n).unwrap();
            let mut observed = Vec::new();
            for c in &rows {
                let reads = c.reads();
                let p = c.policy(&reads);
                assert_eq!(p.max_bytes, n);
                assert!(p.reads.len() <= 17 && p.allocations.len() <= k(n));
                assert!(
                    p.reads
                        .iter()
                        .map(|r| if let FileValidatorRead::Data(data) = r {
                            data.len()
                        } else {
                            0
                        })
                        .sum::<usize>()
                        <= 17
                );
                if !observed.contains(&(c.reason, c.close)) {
                    observed.push((c.reason, c.close));
                }
            }
            assert_eq!(observed.len(), if n == 0 { 10 } else { 16 });
            for len in 0..=n {
                assert!(rows.iter().any(|c| {
                    matches!(c.reason, Reason::MainEof | Reason::ProbeEof)
                        && c.close == Some(CloseOutcome::Closed)
                        && c.reads
                            .iter()
                            .filter_map(|r| match r {
                                Reply::Data(data) => Some(data.len() as u64),
                                _ => None,
                            })
                            .sum::<u64>()
                            == len
                }));
            }
            let physical = physical(n).unwrap();
            assert!(physical.len() <= 6);
            let repeated: usize = physical
                .iter()
                .map(|p| for_scratch(n, p.as_deref()).unwrap().len())
                .sum();
            assert!(rows.len() + repeated <= MAX_COMPLETE);
            assert_eq!(negatives(n).unwrap().len(), NEGATIVE_CASES);
        }
        assert_eq!(complete(0).unwrap().len(), 28);
        assert_eq!(complete(16).unwrap().len(), 72);
        assert!(complete(17).is_err());
    }
}
