//! Source-bound file-fold reports: actual ordinary MIR and independent
//! bounded write replies; no host file or generated process is involved.
use rable_logic::file_fold::{FileFoldReportProofError, verify_fixed_file_fold_report};
use rable_mir::pure_file_fold::lower_report_standalone;
use rable_semantics::{
    bounded_file_fold_reference::{Completion as FoldCompletion, Transport},
    bounded_file_report_reference::{Completion, WriteCompletion, WriteReply},
    file_validator_reference::{
        CloseResponse, OpenResponse, ReadResponse, ReleaseOutcome, ReserveOutcome, Schedule,
    },
};

const SOURCE: &str = r#"
struct State {count:u64, check:u64}
struct Report {lo:u64, hi:u64, used:u64}
#[verified] #[total]
fn fold_init()->State {
    return new State {count:0,check:0};
}
#[verified] #[total]
fn fold_step(s:State,lo:u64,hi:u64,used:u64)->State
    requires{s.count<=4096}
    requires{s.check<=127}
    requires{used>=1 && used<=16}
{
    let mut count:u64=s.count+used;
    if count>4096 {count=4096;}
    let check:u64=(s.check+lo%128+hi%128)%128;
    return new State {count:count,check:check};
}
#[verified] #[total]
fn fold_finish(s:State)->u8
    requires{s.check<=127}
    ensures{result<=127}
{
    return cast::<u8>(s.check);
}
#[verified] #[total]
fn fold_report(last:State)->Report
    requires{last.count<=4096}
{
    let a:u64=48+last.count/1000;
    let b:u64=48+(last.count/100)%10;
    let c:u64=48+(last.count/10)%10;
    let d:u64=48+last.count%10;
    let lo:u64=110+61*256+a*65536+b*16777216+c*4294967296+d*1099511627776+10*281474976710656;
    return new Report {lo:lo,hi:18446744073709551615,used:7};
}
"#;
fn plan(source: &str) -> rable_mir::pure_file_fold::PureFileFoldReport {
    lower_report_standalone(&rable_syntax::parse(source).unwrap()).unwrap()
}
fn schedule<'a>(reads: &'a [ReadResponse<'a>]) -> Schedule<'a> {
    Schedule {
        path_reserve: ReserveOutcome::Available,
        main_reserve: ReserveOutcome::Available,
        probe_reserve: ReserveOutcome::Available,
        open: OpenResponse::Opened,
        reads,
        close: CloseResponse::Closed,
        release: ReleaseOutcome::Released,
    }
}
fn source_status(input: &[u8]) -> u8 {
    // Independent literal checksum of first byte of each eight-byte lane.
    input
        .chunks(16)
        .map(|p| u64::from(p[0]) + p.get(8).map_or(0, |v| u64::from(*v)))
        .sum::<u64>() as u8
        % 128
}

#[test]
fn actual_file_fold_final_state_formats_exact_bytes_and_partial_write_suffixes() {
    let proof = verify_fixed_file_fold_report(&plan(SOURCE), 4096).unwrap();
    let data = (0..4096).map(|i| (173 * i + 255) as u8).collect::<Vec<_>>();
    for len in [0, 1, 16, 17, 257, 4096] {
        let mut reads = data[..len]
            .chunks(7)
            .map(ReadResponse::Data)
            .collect::<Vec<_>>();
        reads.push(ReadResponse::Eof);
        let expected = format!("n={len:04}\n");
        let writes = [
            WriteReply::Progress(2),
            WriteReply::Progress(3),
            WriteReply::Progress(2),
            WriteReply::Error,
        ];
        let got = proof.interpret(schedule(&reads), &writes).unwrap();
        assert_eq!(
            got.fold.completion,
            FoldCompletion::Application(source_status(&data[..len]))
        );
        assert!(got.formatter_attempted);
        assert_eq!(got.proposed.unwrap().used, 7);
        assert_eq!(got.proposed.unwrap().hi, u64::MAX);
        assert_eq!(got.completion, Completion::Write(WriteCompletion::Complete));
        assert_eq!(got.delivered, expected.as_bytes());
        assert_eq!(got.events.len(), 3);
        assert_eq!(got.events[0].requested, expected.as_bytes());
        assert_eq!(got.events[1].requested, &expected.as_bytes()[2..]);
        assert_eq!(got.events[2].requested, &expected.as_bytes()[5..]);
        assert_eq!(got.unused, &writes[3..]);
    }
    let reads = [ReadResponse::Data(&data[..17]), ReadResponse::Eof];
    let expected = b"n=0017\n";
    for (reply, want, accepted) in [
        (WriteReply::Error, WriteCompletion::WriteError, true),
        (
            WriteReply::ZeroProgress,
            WriteCompletion::ZeroProgress,
            true,
        ),
        (
            WriteReply::Progress(9),
            WriteCompletion::Malformed {
                requested: 5,
                returned: 9,
            },
            false,
        ),
        (
            WriteReply::Progress(0),
            WriteCompletion::Malformed {
                requested: 5,
                returned: 0,
            },
            false,
        ),
    ] {
        let writes = [WriteReply::Progress(2), reply, WriteReply::Progress(5)];
        let got = proof.interpret(schedule(&reads), &writes).unwrap();
        assert_eq!(got.completion, Completion::Write(want));
        assert_eq!(got.delivered, &expected[..2]);
        assert_eq!(got.events.len(), 1 + usize::from(accepted));
        assert_eq!(got.unused, &writes[1 + usize::from(accepted)..]);
        assert_eq!(
            got.fold.completion,
            FoldCompletion::Application(source_status(&data[..17]))
        );
    }
    let got = proof
        .interpret(schedule(&reads), &[WriteReply::Progress(2)])
        .unwrap();
    assert_eq!(
        got.completion,
        Completion::Write(WriteCompletion::Incomplete)
    );
    assert_eq!(got.delivered, &expected[..2]);
    assert!(got.unused.is_empty());
}

#[test]
fn file_fold_transport_and_inconclusive_cases_do_not_format_or_consume_output() {
    let proof = verify_fixed_file_fold_report(&plan(SOURCE), 17).unwrap();
    let writes = [WriteReply::Progress(7), WriteReply::Error];
    let full = [255; 17];
    let overflow = [ReadResponse::Data(&full), ReadResponse::Data(&[255])];
    let read_error = [ReadResponse::Data(&full[..1]), ReadResponse::Error];
    let eof = [ReadResponse::Eof];
    let mut missing = schedule(&[]);
    missing.open = OpenResponse::Denied;
    let mut close = schedule(&eof);
    close.close = CloseResponse::Error;
    let mut allocation = schedule(&[]);
    allocation.main_reserve = ReserveOutcome::Denied;
    for (schedule, transport) in [
        (missing, Transport::OpenDenied),
        (schedule(&overflow), Transport::TooLong),
        (close, Transport::CloseError),
        (allocation, Transport::AllocationDenied),
        (schedule(&read_error), Transport::ReadError),
    ] {
        let got = proof.interpret(schedule, &writes).unwrap();
        assert_eq!(got.fold.completion, FoldCompletion::Transport(transport));
        assert_eq!(got.completion, Completion::FoldStopped);
        assert!(
            !got.formatter_attempted
                && got.proposed.is_none()
                && got.events.is_empty()
                && got.delivered.is_empty()
        );
        assert_eq!(got.unused, &writes);
    }
    let mut path = schedule(&[]);
    path.path_reserve = ReserveOutcome::Denied;
    let mut probe = schedule(&[]);
    probe.probe_reserve = ReserveOutcome::Denied;
    let mut close_read = schedule(&read_error);
    close_read.close = CloseResponse::Error;
    let mut close_overflow = schedule(&overflow);
    close_overflow.close = CloseResponse::Error;
    for (s, transport) in [
        (path, Transport::AllocationDenied),
        (probe, Transport::AllocationDenied),
        (close_read, Transport::CloseError),
        (close_overflow, Transport::CloseError),
    ] {
        let got = proof.interpret(s, &writes).unwrap();
        assert_eq!(got.fold.completion, FoldCompletion::Transport(transport));
        assert_eq!(got.completion, Completion::FoldStopped);
        assert!(!got.formatter_attempted && got.events.is_empty());
        assert_eq!(got.unused, &writes);
    }
    let malformed = [ReadResponse::Data(&[255; 18])];
    let got = proof.interpret(schedule(&malformed), &writes).unwrap();
    assert!(matches!(
        got.fold.completion,
        FoldCompletion::AcquisitionFault(_)
    ));
    assert_eq!(got.completion, Completion::FoldStopped);
    assert!(!got.formatter_attempted && got.events.is_empty());
    assert_eq!(got.unused, &writes);
    let got = proof.interpret(schedule(&[]), &writes).unwrap();
    assert_eq!(got.completion, Completion::FoldStopped);
    assert!(!got.formatter_attempted && got.events.is_empty());
    assert_eq!(got.unused, &writes);
    assert!(
        proof
            .interpret(schedule(&eof), &[WriteReply::Error; 33])
            .is_err()
    );
}

#[test]
fn file_fold_formatter_requires_exact_state_invariant_and_proved_extent() {
    for bad in [
        SOURCE.replace("requires{last.count<=4096}", "requires{last.count==0}"),
        SOURCE.replace("used:7", "used:17"),
    ] {
        assert_ne!(bad, SOURCE);
        assert!(matches!(
            verify_fixed_file_fold_report(&plan(&bad), 4096),
            Err(FileFoldReportProofError::Ordinary(_))
        ));
    }
    let called = SOURCE.replace(
        "return cast::<u8>(s.check);",
        "let hidden:Report=fold_report(s); return cast::<u8>(s.check);",
    );
    assert_ne!(called, SOURCE);
    assert!(lower_report_standalone(&rable_syntax::parse(&called).unwrap()).is_err());
    let wrong_shape = SOURCE.replace("used:u64}", "used:u8}");
    assert!(lower_report_standalone(&rable_syntax::parse(&wrong_shape).unwrap()).is_err());
}

#[test]
fn verified_empty_report_preserves_source_status_and_unused_write_schedule() {
    let source = SOURCE.replace("used:7", "used:0");
    assert_ne!(source, SOURCE);
    let proof = verify_fixed_file_fold_report(&plan(&source), 17).unwrap();
    let reads = [ReadResponse::Data(&[42]), ReadResponse::Eof];
    let writes = [WriteReply::Error];
    let got = proof.interpret(schedule(&reads), &writes).unwrap();
    assert_eq!(got.fold.completion, FoldCompletion::Application(42));
    assert_eq!(got.completion, Completion::Write(WriteCompletion::Complete));
    assert!(got.formatter_attempted && got.delivered.is_empty() && got.events.is_empty());
    assert_eq!(got.proposed.unwrap().used, 0);
    assert_eq!(got.proposed.unwrap().hi, u64::MAX);
    assert_eq!(got.unused, &writes);
}

#[test]
fn private_file_fold_report_abi_keeps_exact_formatter_closure_and_disjoint_slots() {
    use rable_logic::file_fold::{MAX_REPORT_SLOT_BYTES, WRITE_FAILURE_STATUS};
    let source = plan(SOURCE);
    for limit in [0u64, 17, 4096] {
        let proof = verify_fixed_file_fold_report(&source, limit).unwrap();
        let abi = proof.private_abi().unwrap();
        let s = abi.scratch();
        let n = 2;
        assert_eq!(s.fold.state_words, n);
        assert_eq!(s.fold.snapshot_bytes, limit as u32);
        assert_eq!(s.report_offset, s.fold.slot_bytes);
        assert_eq!(s.report_bytes, 24);
        assert_eq!(s.slot_bytes, s.report_offset + 24);
        assert!(s.slot_bytes <= MAX_REPORT_SLOT_BYTES);
        assert_eq!(abi.formatter_argument_words(), 1 + n);
        assert_eq!(abi.formatter_result_words(), 3);
        assert_eq!(abi.max_report_bytes(), 16);
        assert_eq!(abi.max_write_calls(), 16);
        assert_eq!(abi.write_failure_status(), WRITE_FAILURE_STATUS);
        assert_eq!(
            abi.formatter_program().functions[abi.formatter_index()],
            *abi.formatter()
        );
        assert_eq!(
            abi.formatter_program().functions[abi.original_formatter_index()].name,
            "fold_report"
        );
        assert!(abi.reachable_formatter_function(abi.formatter().name.as_str()));
        assert!(abi.reachable_formatter_function("fold_report"));
        assert!(!abi.reachable_formatter_function("fold_step"));
        assert!(!abi.fold().reachable_function("fold_report"));
        assert!(!abi.formatter_check_proved("fold_step", 0));
        assert!(!abi.formatter_block_unreachable("fold_step", 0));
    }
    let wide = SOURCE
        .replace(
            "struct State {count:u64, check:u64}",
            "struct State {count:u64, check:u64, a:i8,b:i16,c:i32,d:i64,e:u32,f:bool}",
        )
        .replace(
            "count:0,check:0}",
            "count:0,check:0,a:-1,b:-2,c:-3,d:-4,e:5,f:true}",
        )
        .replace(
            "count:count,check:check}",
            "count:count,check:check,a:s.a,b:s.b,c:s.c,d:s.d,e:s.e,f:s.f}",
        );
    let source = plan(&wide);
    let proof = verify_fixed_file_fold_report(&source, 4096).unwrap();
    let abi = proof.private_abi().unwrap();
    assert_eq!(abi.scratch().fold.state_words, 8);
    assert_eq!(abi.scratch().report_offset, 4224);
    assert_eq!(abi.scratch().slot_bytes, MAX_REPORT_SLOT_BYTES);
    assert_eq!(abi.scratch().slot_bytes, 4248);
    assert_eq!(abi.formatter_argument_words(), 9);
}
