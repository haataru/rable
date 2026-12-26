//! Width coverage for the existing private compiled/decoded stream candidate.
//! No production ABI or observer changes, no native process launch.
use rable_logic::{StreamScalar, VerifiedStreamTransition, verify_pure_stream_transition};
use rable_mir::{RawModuleUnit, pure_stream_transition};
use rable_semantics::bounded_multi_line_reference::{ReadOutcome, Stop, WriteReply};
use std::{fs, path::Path};

fn proof(width: usize) -> VerifiedStreamTransition {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let example = root.join("examples/stream-report");
    let source = if width == 2 {
        example.join("main.rb")
    } else {
        root.join(format!(
            "compiler/rable-codegen/tests/fixtures/stream-widths/n{width}.rb"
        ))
    };
    let main = fs::read_to_string(source).unwrap();
    let support = fs::read_to_string(example.join("support.rb")).unwrap();
    let units = vec![
        RawModuleUnit {
            path: vec![],
            offset: 0,
            file: rable_syntax::parse_project_module(&main).unwrap(),
        },
        RawModuleUnit {
            path: vec!["support".into()],
            offset: main.len() + 1,
            file: rable_syntax::parse_project_module(&support).unwrap(),
        },
    ];
    let plan = pure_stream_transition::lower_project(units).unwrap();
    let proof = verify_pure_stream_transition(&plan).unwrap();
    assert_eq!(proof.private_abi().unwrap().state_words(), width);
    proof
}

// Independently selected full-width values, retaining each precise scalar
// type, not a reconstruction from flattened native words or the source AST.
fn expected_state(width: usize, count: u8) -> Vec<StreamScalar> {
    use StreamScalar::*;
    let odd = count % 2 == 1;
    let i8 = I8(if odd { i8::MAX } else { i8::MIN });
    let i16 = I16(if odd { i16::MAX } else { i16::MIN });
    let i32 = I32(if odd { i32::MAX } else { i32::MIN });
    let i64 = I64(if odd { i64::MAX } else { i64::MIN });
    let u16 = U16(if odd { 0 } else { u16::MAX });
    let u32 = U32(if odd { 0 } else { u32::MAX });
    let u64 = U64(if odd { 0 } else { u64::MAX });
    let flag = Bool(odd);
    let mut state = vec![U8(count)];
    state.extend(match width {
        2 => vec![i8],
        3 => vec![i16, flag],
        4 => vec![i32, u32, flag],
        5 => vec![i64, u16, u64, flag],
        6 => vec![i8, i16, i64, u64, flag],
        7 => vec![i8, i16, i32, u16, u64, flag],
        _ => panic!("unsupported fixture width {width}"),
    });
    assert_eq!(state.len(), width);
    state
}

fn reads(data: &[u8]) -> Vec<ReadOutcome> {
    data.iter()
        .copied()
        .map(ReadOutcome::Byte)
        .chain([ReadOutcome::Eof])
        .collect()
}

#[test]
fn every_intermediate_state_width_compiles_and_matches_strict_decoded_frame() {
    let full = [
        0, 1, 2, 3, 4, 5, 6, 7, 128, 129, 130, 131, 252, 253, 254, 255,
    ];
    for width in 2..=7 {
        let proof = proof(width);
        let candidate = super::prepare_candidate(&proof)
            .unwrap_or_else(|e| panic!("private compiled width {width} rejected: {e}"));

        // The zero-length LF commits without a write. A complete binary
        // line and a partial EOF line then exercise odd/even lane values,
        // stack and register calling boundaries, all 16 output bytes and
        // the status value 255 without mistaking it for process status.
        let mut data = b"\n".to_vec();
        data.extend_from_slice(&full);
        data.extend_from_slice(b"\nA");
        let input = reads(&data);
        let writes = vec![WriteReply::Progress(1); 17];
        let expected = proof.interpret(&input, &writes).unwrap();
        let mut output = full.to_vec();
        output.push(b'A');
        assert_eq!(expected.stop, Stop::PartialEof);
        assert_eq!(expected.state.fields(), expected_state(width, 3));
        assert_eq!(expected.read_attempts, 20);
        assert_eq!(expected.consumed_input_bytes, 19);
        assert_eq!(expected.delivered, output);
        assert_eq!(expected.write_attempts, 17);
        assert!(expected.unused_reads.is_empty() && expected.unused_writes.is_empty());
        assert_eq!(expected.lines.len(), 3);
        for (i, (line, raw)) in expected
            .lines
            .iter()
            .zip([&b""[..], &full[..], &b"A"[..]])
            .enumerate()
        {
            let proposal = line.proposed.as_ref().unwrap();
            assert!(line.committed);
            assert_eq!(proposal.next.fields(), expected_state(width, (i + 1) as u8));
            assert_eq!(proposal.used, raw.len() as u64);
            assert_eq!(proposal.status, 255);
            assert!(!proposal.stop);
            let mut padded = [0; 16];
            padded[..raw.len()].copy_from_slice(raw);
            assert_eq!(proposal.bytes(), padded);
            assert_eq!(line.write.as_ref().unwrap().delivered, raw);
        }
        candidate
            .compare(&input, &writes)
            .unwrap_or_else(|e| panic!("width {width}, complete/partial input: {e}"));

        // Source application-stop leaves the next raw line and EOF unread.
        // The source's status255 is still a proposed ordinary data value.
        let input = reads(b"X\nY\n");
        let writes = [WriteReply::Progress(1); 2];
        let expected = proof.interpret(&input, &writes).unwrap();
        assert_eq!(expected.stop, Stop::ApplicationStop);
        assert_eq!(expected.state.fields(), expected_state(width, 1));
        assert_eq!(expected.delivered, b"X");
        assert_eq!(expected.read_attempts, 2);
        assert_eq!(expected.consumed_input_bytes, 2);
        assert_eq!(expected.write_attempts, 1);
        assert_eq!(expected.unused_reads, &input[2..]);
        assert_eq!(expected.unused_writes, &writes[1..]);
        assert_eq!(expected.lines.len(), 1);
        assert!(expected.lines[0].committed && expected.lines[0].proposed.as_ref().unwrap().stop);
        assert_eq!(expected.lines[0].proposed.as_ref().unwrap().status, 255);
        candidate
            .compare(&input, &writes)
            .unwrap_or_else(|e| panic!("width {width}, source application stop: {e}"));

        // Only model the later write error: after a preceding zero-length
        // line commits, retain its state while preserving seven accepted
        // output bytes from the failed next report. Do not execute this
        // schedule natively or claim it is physically reproducible.
        let mut data = b"\n".to_vec();
        data.extend_from_slice(&full);
        data.extend_from_slice(b"\nZ\n");
        let input = reads(&data);
        let mut writes = vec![WriteReply::Progress(1); 7];
        writes.extend([WriteReply::Error, WriteReply::Progress(1)]);
        let expected = proof.interpret(&input, &writes).unwrap();
        assert_eq!(expected.stop, Stop::WriteError);
        assert_eq!(expected.state.fields(), expected_state(width, 1));
        assert_eq!(expected.delivered, &full[..7]);
        assert_eq!(expected.read_attempts, 18);
        assert_eq!(expected.consumed_input_bytes, 18);
        assert_eq!(expected.write_attempts, 8);
        assert_eq!(expected.unused_reads, &input[18..]);
        assert_eq!(expected.unused_writes, &writes[8..]);
        assert_eq!(expected.lines.len(), 2);
        assert!(expected.lines[0].committed && !expected.lines[1].committed);
        let proposal = expected.lines[1].proposed.as_ref().unwrap();
        assert_eq!(proposal.next.fields(), expected_state(width, 2));
        assert_eq!(proposal.status, 255);
        candidate
            .compare(&input, &writes)
            .unwrap_or_else(|e| panic!("width {width}, modeled write rollback: {e}"));
    }
}
