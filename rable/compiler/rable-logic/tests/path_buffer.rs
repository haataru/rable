//! Pure compiler-shaped source; no native output or host filesystem.
use rable_logic::file_fold::{
    PathBufferEvaluationError, PathReportProofError, VerifiedPathBuffer, verify_path_buffer,
};
use rable_mir::pure_file_fold::lower_path_buffer_standalone;
use rable_semantics::path_file_report_reference::{
    Close, Completion, CreateNew, Owner, Read, ReadOpen, Schedule, Stage, Transport, Write,
};

const SOURCE: &str = r#"
struct Program { words:[u16;16], used:u64, error:u8 }
#[verified] #[total]
fn compile(src:[u64;8], used:u64)->Program
    requires{used<=64}
{
    let low0:u16=cast::<u16>(src[0]%65536);
    let high0:u16=cast::<u16>(src[0]/281474976710656);
    let low1:u16=cast::<u16>(src[1]%65536);
    let high1:u16=cast::<u16>(src[1]/281474976710656);
    let low2:u16=cast::<u16>(src[2]%65536);
    let high2:u16=cast::<u16>(src[2]/281474976710656);
    let low3:u16=cast::<u16>(src[3]%65536);
    let high3:u16=cast::<u16>(src[3]/281474976710656);
    let low4:u16=cast::<u16>(src[4]%65536);
    let high4:u16=cast::<u16>(src[4]/281474976710656);
    let low5:u16=cast::<u16>(src[5]%65536);
    let high5:u16=cast::<u16>(src[5]/281474976710656);
    let low6:u16=cast::<u16>(src[6]%65536);
    let high6:u16=cast::<u16>(src[6]/281474976710656);
    let low7:u16=cast::<u16>(src[7]%65536);
    let high7:u16=cast::<u16>(src[7]/281474976710656);
    let words:[u16;16]=[low0,high0,low1,high1,low2,high2,low3,high3,low4,high4,low5,high5,low6,high6,low7,high7];
    let mut count:u64=used;
    if count>32 {count=32;}
    let mut error:u8=0;
    if used>0 && src[0]%256==255 {error=9;}
    return new Program {words:words, used:count, error:error};
}
"#;
fn proof() -> VerifiedPathBuffer {
    verify_path_buffer(
        &lower_path_buffer_standalone(&rable_syntax::parse(SOURCE).unwrap()).unwrap(),
    )
    .unwrap()
}
fn schedule<'a>(reads: &'a [Read<'a>], writes: &'a [Write]) -> Schedule<'a> {
    Schedule {
        input_path: b"unit.rb",
        output_path: b"result.bin",
        open: Some(ReadOpen::Opened),
        reads,
        reader_close: Some(Close::Closed),
        create: Some(CreateNew::Created),
        writes,
        writer_close: Some(Close::Closed),
    }
}
fn expected(bytes: &[u8]) -> Vec<u8> {
    let mut padded = [0u8; 64];
    padded[..bytes.len()].copy_from_slice(bytes);
    padded
        .as_chunks::<8>()
        .0
        .iter()
        .flat_map(|lane| [lane[0], lane[1], lane[6], lane[7]])
        .take(bytes.len().min(32))
        .collect()
}

#[test]
fn actual_packed_source_all_lanes_active_bytes_and_fragmentation() {
    let proof = proof();
    let data: Vec<_> = (0..64).map(|i| (i * 197 + 19) as u8).collect();
    for used in [0, 1, 7, 8, 15, 16, 17, 31, 32, 33, 56, 63, 64] {
        let expected = expected(&data[..used]);
        for split in [1, 7, 16] {
            let mut reads = data[..used]
                .chunks(split)
                .map(Read::Data)
                .collect::<Vec<_>>();
            reads.push(Read::Eof);
            let writes = vec![Write::Progress(1); expected.len()];
            let result = proof.interpret(schedule(&reads, &writes)).unwrap();
            assert_eq!(result.transport.completion, Completion::Returned(0));
            assert_eq!(result.transport.delivered, expected);
            assert_eq!(result.transport.proposed, Some(expected.clone()));
            assert!(result.transport.reader_retired && result.transport.writer_retired);
            assert_eq!(result.transport.owner, Owner::None);
            let computed = result.computation.unwrap();
            assert_eq!(computed.input_used, used as u64);
            assert_eq!(computed.output_used, expected.len() as u64);
            let unpacked = computed
                .input_words
                .iter()
                .flat_map(|w| w.to_le_bytes())
                .collect::<Vec<_>>();
            assert_eq!(&unpacked[..used], &data[..used]);
            assert!(unpacked[used..].iter().all(|v| *v == 0));
        }
    }
}

#[test]
fn compiler_error_preserves_actual_callback_but_never_creates_destination() {
    let proof = proof();
    let reads = [Read::Data(b"\xffabc"), Read::Eof];
    let result = proof
        .interpret(schedule(&reads, &[Write::Progress(4)]))
        .unwrap();
    assert_eq!(
        result.transport.completion,
        Completion::Computation(PathBufferEvaluationError::Compiler(9))
    );
    let computed = result.computation.unwrap();
    assert_eq!(computed.error, 9);
    assert_eq!(computed.output_used, 4); // source partial bytes retained only for observation
    assert_eq!(computed.output_words[0], 0x61ff);
    assert!(result.transport.reader_retired && !result.transport.created);
    assert_eq!(result.transport.create, None);
    assert_eq!(result.transport.proposed, None);
    assert_eq!(result.transport.consumed_writes, 0);
}

#[test]
fn exact_32_byte_output_all_partial_fault_positions_and_cleanup() {
    let proof = proof();
    let data: Vec<_> = (0..64).map(|i| i as u8).collect();
    let mut reads = data.chunks(16).map(Read::Data).collect::<Vec<_>>();
    reads.push(Read::Eof);
    let expected = expected(&data);
    for position in 0..32 {
        for (fault, reason) in [
            (Write::Error, Transport::WriteError),
            (Write::ZeroProgress, Transport::WriteZeroProgress),
        ] {
            let mut writes = vec![Write::Progress(1); position];
            writes.push(fault);
            for close in [Close::Closed, Close::Error] {
                let mut s = schedule(&reads, &writes);
                s.writer_close = Some(close);
                let r = proof.interpret(s).unwrap().transport;
                assert_eq!(
                    r.completion,
                    Completion::Transport(if close == Close::Error {
                        Transport::WriterCloseError
                    } else {
                        reason
                    })
                );
                assert_eq!(r.delivered, expected[..position]);
                assert_eq!(r.writes.last().unwrap().requested, expected[position..]);
                assert_eq!(r.owner, Owner::None);
            }
        }
        let writes = vec![Write::Progress(1); position];
        let r = proof
            .interpret(schedule(&reads, &writes))
            .unwrap()
            .transport;
        assert_eq!(r.completion, Completion::Missing(Stage::Write));
        assert_eq!(r.owner, Owner::Writer);
        assert_eq!(r.delivered, expected[..position]);
        assert!(!r.writer_retired);
    }
    let mut s = schedule(&reads, &[]);
    s.create = Some(CreateNew::Exists);
    let r = proof.interpret(s).unwrap().transport;
    assert_eq!(r.completion, Completion::Transport(Transport::OutputExists));
    assert!(!r.created && r.delivered.is_empty());
}

#[test]
fn failed_acquisition_and_false_or_unsupported_source_never_admit() {
    let proof = proof();
    let mut s = schedule(&[Read::Data(b"a"), Read::Eof], &[]);
    s.reader_close = Some(Close::Error);
    let r = proof.interpret(s).unwrap();
    assert!(r.computation.is_none() && !r.transport.computation_attempted);
    assert_eq!(r.transport.create, None);
    for source in [
        SOURCE.replace("used:count", "used:33"),
        SOURCE.replace("requires{used<=64}", "requires{used<=63}"),
        SOURCE.replace(
            "requires{used<=64}",
            "requires{used<=64} ensures{result.used==100}",
        ),
    ] {
        let lowered = lower_path_buffer_standalone(&rable_syntax::parse(&source).unwrap()).unwrap();
        assert!(matches!(
            verify_path_buffer(&lowered),
            Err(PathReportProofError::Ordinary(_))
        ));
    }
    let wrong = SOURCE.replace("fn compile(", "fn other(");
    assert!(lower_path_buffer_standalone(&rable_syntax::parse(&wrong).unwrap()).is_err());
}
