use rable_logic::{
    file_prefix_composite_reference::{
        CompositeCompletion, CompositeRejected, CompositeReport,
        interpret_staged_prefix_continuation,
    },
    pure_prefix_continuation::{
        TransportStatus, VerifiedPurePrefixContinuation, verify_pure_prefix_continuation,
    },
};
use rable_mir::{
    RawModuleUnit,
    file_prefix::{FilePrefixError, FilePrefixExit, FilePrefixPlan, lower_file_prefix_source},
    pure_prefix_continuation::lower_project,
};
use rable_semantics::file_prefix_reference::{
    CloseResponse, Completion, CopyPrefix, OpenResponse, ReadResponse, ReleaseOutcome,
    ReserveOutcome, Schedule,
};

const DRIVER: &str =
    include_str!("../../rable-mir/tests/fixtures/file-prefix/acquire-prefix-draft.rb.txt");
const HELPERS: &str = r#"
    #[verified] #[total] fn inspect(lo:u64,hi:u64,used:u64)->u8
      requires{used<=16} ensures{result<=3}
    {if used==0{return 0;} if lo==65{return 1;} if lo==66{return 2;} return 3;}
    #[verified] #[total] fn extent(lo:u64,hi:u64,used:u64)->u8
      requires{used<=16} ensures{result<=12}
    {if used==0{return 10;} if used<8{return 11;} return 12;}
"#;
fn actual_plan(n: u64) -> FilePrefixPlan {
    let bound = n.to_string();
    let source = DRIVER
        .replace(
            "vec_try_reserve(&mut main_bytes, 16)",
            &format!("vec_try_reserve(&mut main_bytes, {bound})"),
        )
        .replace("total < 16", &format!("total < {bound}"))
        .replace("total <= 16", &format!("total <= {bound}"))
        .replace(
            "proof_cap(&main_bytes) == 16",
            &format!("proof_cap(&main_bytes) == {bound}"),
        )
        .replace("16 - total", &format!("{bound} - total"))
        .replace("total == 16", &format!("total == {bound}"));
    let ast = rable_syntax::parse(&source).unwrap();
    let plan = lower_file_prefix_source(&ast).unwrap();
    assert_eq!(plan, FilePrefixPlan::canonical(n).unwrap());
    plan
}
fn proof(root: &str, n: u64) -> VerifiedPurePrefixContinuation {
    let p = lower_project(
        vec![RawModuleUnit {
            path: vec![],
            offset: 0,
            file: rable_syntax::parse_project_module(HELPERS).unwrap(),
        }],
        root,
        n,
    )
    .unwrap();
    verify_pure_prefix_continuation(&p).unwrap()
}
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
fn assert_app(r: CompositeReport, expected: CopyPrefix, value: u8) {
    assert_eq!(r.acquisition.completion, Completion::Ready(expected));
    assert_eq!(r.helper_calls, 1);
    assert_eq!(r.helper_input, Some(expected));
    match r.completion {
        CompositeCompletion::Application(status) => assert_eq!(status.value(), value),
        other => panic!("expected actual pure result, got {other:?}"),
    }
}
fn assert_transport(r: CompositeReport, expected: TransportStatus, code: u8) {
    assert_eq!(
        r.acquisition.completion,
        Completion::Failed(expected.tagged_code() - 128)
    );
    assert_eq!(r.helper_calls, 0);
    assert!(r.helper_input.is_none());
    assert_eq!(r.completion, CompositeCompletion::Transport(expected));
    assert_eq!(expected.tagged_code(), code);
}

#[test]
fn actual_acquired_bytes_drive_two_distinct_verified_ordinary_helpers() {
    use ReadResponse::{Data, Eof};
    let plan = actual_plan(16);
    let inspect = proof("inspect", 16);
    let extent = proof("extent", 16);
    for (bytes, expected, value) in [
        (
            &b"A"[..],
            CopyPrefix {
                lo: 65,
                hi: 0,
                used: 1,
            },
            1,
        ),
        (
            &b"B"[..],
            CopyPrefix {
                lo: 66,
                hi: 0,
                used: 1,
            },
            2,
        ),
        (
            &[0xff, 0x80, 0][..],
            CopyPrefix {
                lo: 0x80ff,
                hi: 0,
                used: 3,
            },
            3,
        ),
    ] {
        let reads = [Data(bytes), Eof, Data(b"unused")];
        let r = interpret_staged_prefix_continuation(&plan, schedule(&reads), &inspect, 10_000)
            .unwrap();
        assert_eq!(r.acquisition.unused_reads, 1);
        assert_app(r, expected, value);
        assert_app(
            interpret_staged_prefix_continuation(&plan, schedule(&reads), &extent, 10_000).unwrap(),
            expected,
            11,
        );
    }
    let copy = CopyPrefix {
        lo: 0x6867666564636261,
        hi: 0x6b6a69,
        used: 11,
    };
    for reads in [
        &[Data(b"abcdefghijk"), Eof][..],
        &[Data(b"a"), Data(b"bcdefgh"), Data(b"ijk"), Eof][..],
    ] {
        assert_app(
            interpret_staged_prefix_continuation(&plan, schedule(reads), &extent, 10_000).unwrap(),
            copy,
            12,
        );
    }
}

#[test]
fn zero_bound_needs_positive_probe_and_only_eof_close_success_invokes_helper() {
    use ReadResponse::{Data, Eof, Error};
    let plan = actual_plan(0);
    let pure = proof("inspect", 0);
    let reads = [Eof, Data(b"unused")];
    let r = interpret_staged_prefix_continuation(&plan, schedule(&reads), &pure, 10_000).unwrap();
    assert_eq!(r.acquisition.reads.len(), 1);
    assert_eq!(r.acquisition.reads[0].requested, 1);
    assert_app(
        r,
        CopyPrefix {
            lo: 0,
            hi: 0,
            used: 0,
        },
        0,
    );
    for (reply, expected, code) in [
        (Data(b"x"), TransportStatus::Oversize, 132),
        (Error, TransportStatus::ReadError, 130),
    ] {
        assert_transport(
            interpret_staged_prefix_continuation(&plan, schedule(&[reply]), &pure, 10_000).unwrap(),
            expected,
            code,
        );
    }
    let r = interpret_staged_prefix_continuation(
        &plan,
        Schedule {
            close: CloseResponse::Error,
            ..schedule(&[Eof])
        },
        &pure,
        10_000,
    )
    .unwrap();
    assert!(r.acquisition.copied_before_cleanup);
    assert_transport(r, TransportStatus::CloseError, 135);
}

#[test]
fn ordinary_transport_failures_are_disjoint_and_never_call_the_pure_helper() {
    use ReadResponse::{Data, Eof, Error};
    let plan = actual_plan(4);
    let pure = proof("inspect", 4);
    let base = schedule(&[Eof]);
    for (s, expected, code) in [
        (
            Schedule {
                path_reserve: ReserveOutcome::Denied,
                ..base
            },
            TransportStatus::AllocationDenied,
            133,
        ),
        (
            Schedule {
                open: OpenResponse::Denied,
                ..base
            },
            TransportStatus::OpenDenied,
            131,
        ),
        (
            Schedule {
                main_reserve: ReserveOutcome::Denied,
                ..base
            },
            TransportStatus::AllocationDenied,
            133,
        ),
        (
            Schedule {
                probe_reserve: ReserveOutcome::Denied,
                ..base
            },
            TransportStatus::AllocationDenied,
            133,
        ),
        (
            schedule(&[Data(b"ab"), Error]),
            TransportStatus::ReadError,
            130,
        ),
        (
            schedule(&[Data(b"abcd"), Error]),
            TransportStatus::ReadError,
            130,
        ),
        (
            schedule(&[Data(b"abcd"), Data(b"e")]),
            TransportStatus::Oversize,
            132,
        ),
        (
            Schedule {
                close: CloseResponse::Error,
                ..schedule(&[Data(b"abcd"), Data(b"e")])
            },
            TransportStatus::CloseError,
            135,
        ),
        (
            Schedule {
                main_reserve: ReserveOutcome::Denied,
                close: CloseResponse::Error,
                ..base
            },
            TransportStatus::CloseError,
            135,
        ),
    ] {
        assert_transport(
            interpret_staged_prefix_continuation(&plan, s, &pure, 10_000).unwrap(),
            expected,
            code,
        );
    }
}

#[test]
fn incomplete_faulted_or_mismatched_acquisition_cannot_fabricate_helper_input() {
    use ReadResponse::{Data, Eof, Unknown};
    let plan = actual_plan(4);
    let pure = proof("inspect", 4);
    let base = schedule(&[Eof]);
    for (s, fuel) in [
        (schedule(&[]), 10_000),
        (schedule(&[Unknown]), 10_000),
        (schedule(&[Data(b"abcd")]), 10_000),
        (schedule(&[Data(b"abcde")]), 10_000),
        (
            Schedule {
                open: OpenResponse::Unknown,
                ..base
            },
            10_000,
        ),
        (
            Schedule {
                close: CloseResponse::Unknown,
                ..base
            },
            10_000,
        ),
        (
            Schedule {
                release: ReleaseOutcome::Unknown,
                ..base
            },
            10_000,
        ),
        (base, 1),
    ] {
        let r = interpret_staged_prefix_continuation(&plan, s, &pure, fuel).unwrap();
        assert!(matches!(
            r.completion,
            CompositeCompletion::AcquisitionIncomplete(_)
                | CompositeCompletion::AcquisitionFault(_)
        ));
        assert_eq!(r.helper_calls, 0);
        assert!(r.helper_input.is_none());
    }
    let other_bound = proof("inspect", 16);
    assert_eq!(
        interpret_staged_prefix_continuation(&plan, schedule(&[Unknown]), &other_bound, 0),
        Err(CompositeRejected::BoundMismatch {
            acquisition: 4,
            continuation: 16
        })
    );
    let mut bad = plan;
    bad.blocks[bad.cutpoints.snapshot].exit = FilePrefixExit::Goto(bad.cutpoints.ready);
    assert_eq!(
        interpret_staged_prefix_continuation(&bad, schedule(&[Unknown]), &pure, 0),
        Err(CompositeRejected::TypedPlan(FilePrefixError::Graph))
    );
}
