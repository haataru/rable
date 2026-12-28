//! Actual ordinary source proof and exact reference transport, no native
//! File/argv implementation, host file access or generated execution.
use rable_logic::file_fold::{PathReportProofError, verify_path_file_report};
use rable_mir::pure_file_fold::{PathFileReport, lower_path_report_standalone};
use rable_semantics::path_file_report_reference::{
    Close, Completion, CreateNew, InputTerminal, Owner, Read, ReadOpen, Schedule, Transport, Write,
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
    requires{s.count<=64}
    requires{s.check<=127}
    requires{used>=1 && used<=16}
{
    let mut count:u64=s.count+used;
    if count>64 {count=64;}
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
    requires{last.count<=64}
{
    let a:u64=48+last.count/10;
    let b:u64=48+last.count%10;
    let lo:u64=110+61*256+a*65536+b*16777216+10*4294967296;
    return new Report {lo:lo,hi:18446744073709551615,used:5};
}
"#;
fn plan(source: &str, limit: usize) -> PathFileReport {
    lower_path_report_standalone(&rable_syntax::parse(source).unwrap(), limit).unwrap()
}
fn schedule<'a>(
    input: &'a [u8],
    output: &'a [u8],
    reads: &'a [Read<'a>],
    writes: &'a [Write],
) -> Schedule<'a> {
    Schedule {
        input_path: input,
        output_path: output,
        open: Some(ReadOpen::Opened),
        reads,
        reader_close: Some(Close::Closed),
        create: Some(CreateNew::Created),
        writes,
        writer_close: Some(Close::Closed),
    }
}
fn expected_status(data: &[u8]) -> u8 {
    // Independent literal checksum of first byte per eight-byte lane.
    (data
        .chunks(16)
        .map(|p| u64::from(p[0]) + p.get(8).map_or(0, |v| u64::from(*v)))
        .sum::<u64>()
        % 128) as u8
}

#[test]
fn one_source_proof_multiple_runtime_path_pairs_and_fragmentation() {
    let source = plan(SOURCE, 64);
    let proof = verify_path_file_report(&source).unwrap();
    let data: Vec<_> = (0..64).map(|i| (i * 173 + 255) as u8).collect();
    for len in [0, 1, 16, 17, 31, 63, 64] {
        let expected = format!("n={len:02}\n");
        for (input, output, partition) in [
            (&b"source.rb"[..], &b"object.bin"[..], 16),
            (&b"module-2.rb"[..], &b"build-2.bin"[..], 7),
            (&b"src3"[..], &b"out3"[..], 1),
        ] {
            let mut reads = data[..len]
                .chunks(partition)
                .map(Read::Data)
                .collect::<Vec<_>>();
            reads.push(Read::Eof);
            let writes = [Write::Progress(2), Write::Progress(3), Write::Error];
            let got = proof
                .interpret(schedule(input, output, &reads, &writes))
                .unwrap();
            let r = got.transport;
            let computation = got.computation.unwrap();
            assert_eq!(r.input_path, input);
            assert_eq!(r.output_path, output);
            assert_eq!(r.acquired, data[..len]);
            assert_eq!(r.proposed, Some(expected.as_bytes().to_vec()));
            assert_eq!(r.delivered, expected.as_bytes());
            assert_eq!(
                r.completion,
                Completion::Returned(expected_status(&data[..len]))
            );
            assert_eq!(r.owner, Owner::None);
            assert!(r.reader_retired && r.writer_retired && r.created);
            assert_eq!(r.consumed_writes, 2);
            assert_eq!(
                computation.application_status,
                expected_status(&data[..len])
            );
            assert_eq!(computation.report.used, 5);
            assert_eq!(computation.report.hi, u64::MAX);
            assert_eq!(computation.transitions.len(), len.div_ceil(16));
            let mut previous = &computation.initial;
            for (i, t) in computation.transitions.iter().enumerate() {
                let active = &data[i * 16..len.min((i + 1) * 16)];
                let mut padded = [0u8; 16];
                padded[..active.len()].copy_from_slice(active);
                assert_eq!(t.chunk.offset, (i * 16) as u64);
                assert_eq!(t.chunk.used, active.len() as u64);
                assert_eq!(t.chunk.bytes(), padded);
                assert_eq!(&t.before, previous);
                previous = &t.after;
            }
            assert_eq!(previous, &computation.final_state);
        }
    }
}

#[test]
fn source_computation_never_runs_before_complete_reader_cleanup() {
    let proof = verify_path_file_report(&plan(SOURCE, 64)).unwrap();
    let base = schedule(b"src", b"out", &[Read::Eof], &[Write::Progress(5)]);
    for (s, expected) in [
        (
            Schedule {
                output_path: b"src",
                ..base
            },
            Completion::Transport(Transport::SamePath),
        ),
        (
            Schedule {
                open: Some(ReadOpen::Denied),
                ..base
            },
            Completion::Transport(Transport::OpenDenied),
        ),
        (
            Schedule {
                reads: &[Read::Data(b"bad"), Read::Error],
                ..base
            },
            Completion::Transport(Transport::ReadError),
        ),
        (
            Schedule {
                reader_close: Some(Close::Error),
                ..base
            },
            Completion::Transport(Transport::ReaderCloseError),
        ),
    ] {
        let got = proof.interpret(s).unwrap();
        assert_eq!(got.transport.completion, expected);
        assert!(got.computation.is_none());
        assert!(!got.transport.computation_attempted && !got.transport.created);
        assert!(got.transport.writes.is_empty() && got.transport.proposed.is_none());
    }
    let bytes = [3; 64];
    let reads = [
        Read::Data(&bytes[..16]),
        Read::Data(&bytes[16..32]),
        Read::Data(&bytes[32..48]),
        Read::Data(&bytes[48..]),
        Read::Data(b"x"),
    ];
    let got = proof
        .interpret(Schedule {
            reads: &reads,
            ..base
        })
        .unwrap();
    assert_eq!(got.transport.input_terminal, Some(InputTerminal::TooLong));
    assert_eq!(
        got.transport.completion,
        Completion::Transport(Transport::TooLong)
    );
    assert!(got.computation.is_none());
}

#[test]
fn actual_source_report_partial_and_refused_output_are_exact() {
    let proof = verify_path_file_report(&plan(SOURCE, 64)).unwrap();
    let reads = [Read::Data(b"abc"), Read::Eof];
    let base = schedule(
        b"src",
        b"out",
        &reads,
        &[Write::Progress(2), Write::Error, Write::Progress(1)],
    );
    let expected = b"n=03\n";
    for close in [Close::Closed, Close::Error] {
        let got = proof
            .interpret(Schedule {
                writer_close: Some(close),
                ..base
            })
            .unwrap();
        assert_eq!(got.transport.proposed, Some(expected.to_vec()));
        assert_eq!(got.transport.delivered, &expected[..2]);
        assert_eq!(
            got.transport.completion,
            Completion::Transport(if close == Close::Error {
                Transport::WriterCloseError
            } else {
                Transport::WriteError
            })
        );
        assert_eq!(got.transport.writes[1].requested, &expected[2..]);
        assert_eq!(got.transport.consumed_writes, 2);
        assert!(got.transport.reader_retired && got.transport.writer_retired);
        assert!(got.computation.is_some());
    }
    let got = proof
        .interpret(Schedule {
            create: Some(CreateNew::Exists),
            ..base
        })
        .unwrap();
    assert_eq!(
        got.transport.completion,
        Completion::Transport(Transport::OutputExists)
    );
    assert!(got.computation.is_some() && !got.transport.created);
    assert_eq!(got.transport.proposed, Some(expected.to_vec()));
    assert!(got.transport.delivered.is_empty() && got.transport.writes.is_empty());
}

#[test]
fn proof_rejects_changed_contract_extent_and_unverified_source() {
    assert!(lower_path_report_standalone(&rable_syntax::parse(SOURCE).unwrap(), 65).is_err());
    let bad_report = SOURCE.replace("used:5", "used:17");
    let projection = plan(&bad_report, 64);
    assert!(matches!(
        verify_path_file_report(&projection),
        Err(PathReportProofError::Ordinary(_))
    ));
    let bad_finish = SOURCE.replace("ensures{result<=127}", "ensures{result==0}");
    let projection = plan(&bad_finish, 64);
    assert!(matches!(
        verify_path_file_report(&projection),
        Err(PathReportProofError::Ordinary(_))
    ));
    let invalid = SOURCE.replace(
        "#[verified] #[total]\nfn fold_report",
        "#[total]\nfn fold_report",
    );
    assert!(lower_path_report_standalone(&rable_syntax::parse(&invalid).unwrap(), 64).is_err());
}
