//! Independent literal expectations for the abstract whole-file fold.
use rable_mir::file_validator::FileValidatorPlan;
use rable_semantics::{
    bounded_file_fold_reference::{self as fold, Chunk, Completion, Stage, Transport},
    file_validator_reference::{
        CloseResponse, OpenResponse, ReadResponse, ReleaseOutcome, ReserveOutcome, Schedule,
    },
};

fn schedule<'a>(reads: &'a [ReadResponse<'a>]) -> Schedule<'a> {
    Schedule {
        path_reserve: ReserveOutcome::Available,
        open: OpenResponse::Opened,
        main_reserve: ReserveOutcome::Available,
        probe_reserve: ReserveOutcome::Available,
        reads,
        close: CloseResponse::Closed,
        release: ReleaseOutcome::Released,
    }
}
fn plan(n: u64) -> FileValidatorPlan {
    FileValidatorPlan::canonical(fold::FIXED_PATH, n).unwrap()
}

type State = (u64, u64);
fn run(n: u64, reads: &[ReadResponse<'_>]) -> fold::Report<State, &'static str> {
    fold::try_observe(
        &plan(n),
        schedule(reads),
        100_000,
        || Ok((0, 0)),
        |&(count, sum), chunk| {
            assert_eq!(chunk.offset, count);
            assert!((1..=16).contains(&chunk.used));
            let bytes = chunk.bytes();
            let used = chunk.used as usize;
            assert!(bytes[used..].iter().all(|&b| b == 0));
            Ok((
                count + chunk.used,
                sum + bytes[..used].iter().map(|&b| u64::from(b)).sum::<u64>(),
            ))
        },
        |&(_, sum)| Ok((sum % 128) as u8),
    )
    .unwrap()
}

fn assert_literal(bytes: &[u8], report: &fold::Report<State, &'static str>) {
    let count = bytes.len() as u64;
    let sum = bytes.iter().map(|&b| u64::from(b)).sum::<u64>();
    assert_eq!(
        report.completion,
        Completion::Application((sum % 128) as u8)
    );
    assert_eq!(report.initial, Some((0, 0)));
    assert_eq!(report.final_state, Some((count, sum)));
    assert_eq!(report.transitions.len(), bytes.len().div_ceil(16));
    let mut before = (0, 0);
    for (index, (got, piece)) in report.transitions.iter().zip(bytes.chunks(16)).enumerate() {
        let mut lo = 0u64;
        let mut hi = 0u64;
        for (i, &byte) in piece.iter().enumerate() {
            if i < 8 {
                lo |= u64::from(byte) << (8 * i);
            } else {
                hi |= u64::from(byte) << (8 * (i - 8));
            }
        }
        let after = (
            before.0 + piece.len() as u64,
            before.1 + piece.iter().map(|&b| u64::from(b)).sum::<u64>(),
        );
        assert_eq!(
            got.chunk,
            Chunk {
                offset: (index * 16) as u64,
                lo,
                hi,
                used: piece.len() as u64
            }
        );
        assert_eq!(got.before, before);
        assert_eq!(got.after, after);
        before = after;
    }
    let mut attempts = vec![Stage::Init];
    attempts.extend((0..count).step_by(16).map(|offset| Stage::Step { offset }));
    attempts.push(Stage::Finish);
    assert_eq!(report.attempted, attempts);
}

#[test]
fn full_file_binary_chunks_and_fragmentation_match_independent_count_sum() {
    // Includes non-UTF8, NUL, high bytes, and exact 4096-byte limit. The fold
    // counts/checksums every acquired byte irrespective of physical read cuts.
    let bytes: Vec<u8> = (0..4096).map(|i| ((i * 73 + 251) % 256) as u8).collect();
    for length in [0, 1, 15, 16, 17, 257, 4096] {
        let file = &bytes[..length];
        for n in [length, 4096] {
            let mut once = Vec::new();
            if !file.is_empty() {
                once.push(ReadResponse::Data(file));
            }
            once.push(ReadResponse::Eof);
            let one = run(n as u64, &once);
            assert_literal(file, &one);
            let mut many: Vec<_> = file.chunks(1).map(ReadResponse::Data).collect();
            many.push(ReadResponse::Eof);
            let split = run(n as u64, &many);
            assert_literal(file, &split);
            assert_eq!(one.initial, split.initial);
            assert_eq!(one.transitions, split.transitions);
            assert_eq!(one.final_state, split.final_state);
            assert_eq!(one.completion, split.completion);
        }
    }
}

fn no_callbacks(n: u64, s: Schedule<'_>, fuel: u64) -> fold::Report<(), &'static str> {
    let r = fold::try_observe(
        &plan(n),
        s,
        fuel,
        || panic!("init on failed acquisition"),
        |_, _| panic!("step on failed acquisition"),
        |_| panic!("finish on failed acquisition"),
    )
    .unwrap();
    assert!(r.initial.is_none());
    assert!(r.final_state.is_none());
    assert!(r.transitions.is_empty());
    assert!(r.attempted.is_empty());
    r
}

#[test]
fn every_normal_transport_failure_closes_before_any_callback() {
    let data = [ReadResponse::Data(&[255, 0]), ReadResponse::Eof];
    let full = [ReadResponse::Data(&[1, 2]), ReadResponse::Data(&[3])];
    let short_error = [ReadResponse::Data(&[255]), ReadResponse::Error];
    let probe_error = [ReadResponse::Data(&[255, 0]), ReadResponse::Error];
    for (s, transport) in [
        (
            Schedule {
                path_reserve: ReserveOutcome::Denied,
                ..schedule(&data)
            },
            Transport::AllocationDenied,
        ),
        (
            Schedule {
                open: OpenResponse::Denied,
                ..schedule(&data)
            },
            Transport::OpenDenied,
        ),
        (
            Schedule {
                main_reserve: ReserveOutcome::Denied,
                ..schedule(&data)
            },
            Transport::AllocationDenied,
        ),
        (
            Schedule {
                probe_reserve: ReserveOutcome::Denied,
                ..schedule(&data)
            },
            Transport::AllocationDenied,
        ),
        (schedule(&full), Transport::TooLong),
        (schedule(&short_error), Transport::ReadError),
        (schedule(&probe_error), Transport::ReadError),
        (
            Schedule {
                close: CloseResponse::Error,
                ..schedule(&data)
            },
            Transport::CloseError,
        ),
        (
            Schedule {
                close: CloseResponse::Error,
                ..schedule(&full)
            },
            Transport::CloseError,
        ),
        (
            Schedule {
                close: CloseResponse::Error,
                ..schedule(&short_error)
            },
            Transport::CloseError,
        ),
        (
            Schedule {
                close: CloseResponse::Error,
                probe_reserve: ReserveOutcome::Denied,
                ..schedule(&data)
            },
            Transport::CloseError,
        ),
    ] {
        let report = no_callbacks(2, s, 100_000);
        assert_eq!(report.completion, Completion::Transport(transport));
        assert_eq!(report.acquisition.live_resources.files, 0);
        assert!(!report.acquisition.live_resources.path);
        assert!(!report.acquisition.live_resources.main);
        assert!(!report.acquisition.live_resources.probe);
    }
    for (s, transport) in [
        (schedule(&[ReadResponse::Data(&[7])]), Transport::TooLong),
        (schedule(&[ReadResponse::Error]), Transport::ReadError),
        (
            Schedule {
                close: CloseResponse::Error,
                ..schedule(&[ReadResponse::Eof])
            },
            Transport::CloseError,
        ),
    ] {
        assert_eq!(
            no_callbacks(0, s, 100_000).completion,
            Completion::Transport(transport)
        );
    }
}

#[test]
fn incomplete_fault_malformed_and_scope_rejection_never_fold() {
    let partial = [ReadResponse::Data(&[1, 2])];
    let unknown = [ReadResponse::Unknown];
    let eof = [ReadResponse::Eof];
    for s in [
        schedule(&[]),
        schedule(&partial),
        schedule(&unknown),
        Schedule {
            close: CloseResponse::Unknown,
            ..schedule(&eof)
        },
        Schedule {
            open: OpenResponse::Unknown,
            ..schedule(&eof)
        },
        Schedule {
            main_reserve: ReserveOutcome::Unknown,
            ..schedule(&eof)
        },
        Schedule {
            release: ReleaseOutcome::Unknown,
            ..schedule(&eof)
        },
    ] {
        assert!(matches!(
            no_callbacks(2, s, 100_000).completion,
            Completion::AcquisitionIncomplete(_)
        ));
    }
    assert!(matches!(
        no_callbacks(2, schedule(&eof), 0).completion,
        Completion::AcquisitionIncomplete(_)
    ));
    for reads in [[ReadResponse::Data(&[])], [ReadResponse::Data(&[1, 2, 3])]] {
        assert!(matches!(
            no_callbacks(2, schedule(&reads), 100_000).completion,
            Completion::AcquisitionFault(_)
        ));
    }
    let mut changed = plan(2);
    changed.path[0] = b'x';
    let reject = |p: &FileValidatorPlan, s| {
        fold::try_observe::<(), ()>(
            p,
            s,
            100_000,
            || panic!("init on rejection"),
            |_, _| panic!("step"),
            |_| panic!("finish"),
        )
    };
    assert_eq!(reject(&changed, schedule(&eof)), Err(fold::Rejected::Path));
    let mut changed = plan(2);
    changed.limit = 4097;
    assert_eq!(reject(&changed, schedule(&eof)), Err(fold::Rejected::Bound));
    let mut changed = plan(2);
    changed.blocks.pop();
    assert!(matches!(
        reject(&changed, schedule(&eof)),
        Err(fold::Rejected::Acquisition(_))
    ));
    let excess = vec![ReadResponse::Eof; 4098];
    assert_eq!(
        reject(&plan(2), schedule(&excess)),
        Err(fold::Rejected::ScheduleBound)
    );
}

#[test]
fn callback_failure_is_not_transport_or_success_and_stops_exactly() {
    let bytes = [42; 33];
    let reads = [ReadResponse::Data(&bytes), ReadResponse::Eof];
    let p = plan(33);
    let r = fold::try_observe::<u64, &str>(
        &p,
        schedule(&reads),
        100_000,
        || Err("init"),
        |_, _| panic!("step after failed init"),
        |_| panic!("finish after failed init"),
    )
    .unwrap();
    assert_eq!(
        r.completion,
        Completion::Callback {
            stage: Stage::Init,
            error: "init"
        }
    );
    assert_eq!(r.attempted, [Stage::Init]);
    assert!(r.final_state.is_none());
    let r = fold::try_observe(
        &p,
        schedule(&reads),
        100_000,
        || Ok(0u64),
        |&count, chunk| {
            if chunk.offset == 16 {
                Err("step")
            } else {
                Ok(count + chunk.used)
            }
        },
        |_| panic!("finish after failed step"),
    )
    .unwrap();
    assert_eq!(
        r.completion,
        Completion::Callback {
            stage: Stage::Step { offset: 16 },
            error: "step"
        }
    );
    assert_eq!(
        r.attempted,
        [
            Stage::Init,
            Stage::Step { offset: 0 },
            Stage::Step { offset: 16 }
        ]
    );
    assert_eq!(r.transitions.len(), 1);
    assert_eq!(r.final_state, Some(16));
    let r = fold::try_observe(
        &p,
        schedule(&reads),
        100_000,
        || Ok(0u64),
        |&count, chunk| Ok(count + chunk.used),
        |_| Err("finish"),
    )
    .unwrap();
    assert_eq!(
        r.completion,
        Completion::Callback {
            stage: Stage::Finish,
            error: "finish"
        }
    );
    assert_eq!(r.final_state, Some(33));
    assert_eq!(r.attempted.last(), Some(&Stage::Finish));
    let r = fold::try_observe::<_, ()>(
        &p,
        schedule(&reads),
        100_000,
        || Ok(0u64),
        |&count, chunk| Ok(count + chunk.used),
        |_| Ok(255),
    )
    .unwrap();
    assert_eq!(r.completion, Completion::InvalidApplicationStatus(255));
    assert_eq!(r.final_state, Some(33));
}
