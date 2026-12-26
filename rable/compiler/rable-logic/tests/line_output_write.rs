use rable_logic::{LineOutputObservation, LineOutputProof, verify_pure_line_output};
use rable_mir::{RawModuleUnit, pure_line_output::lower_project};
use rable_semantics::{
    bounded_line_reference::ReadOutcome,
    bounded_report_write::{Completion, WriteReply},
};

fn proof(root: &str, modules: &[(&str, &str)]) -> LineOutputProof {
    let mut offset = 0;
    let mut unit = |name: Option<&str>, source: &str| {
        let result = RawModuleUnit {
            path: name.into_iter().map(str::to_string).collect(),
            file: rable_syntax::parse_project_module(source).unwrap(),
            offset,
        };
        offset += source.len() + 1;
        result
    };
    let mut units = vec![unit(None, root)];
    for (name, source) in modules {
        units.push(unit(Some(name), source));
    }
    verify_pure_line_output(&lower_project(units).unwrap()).unwrap()
}

const ROOT: &str = include_str!("../../../library/temperature_line_output_example.rb");
macro_rules! module {
    ($name:ident) => {
        (
            stringify!($name),
            include_str!(concat!("../../../library/", stringify!($name), ".rb")),
        )
    };
}

fn assert_write(
    observed: &LineOutputObservation<'_>,
    target: &[u8],
    status: u8,
    replies: &[WriteReply],
    completion: Completion,
    delivered: usize,
    attempts: usize,
) {
    let combined = observed.observe_write(replies).unwrap();
    assert_eq!(combined.source_status(), status);
    let write = combined.write();
    assert_eq!(write.completion, completion);
    assert_eq!(write.delivered, target[..delivered]);
    assert_eq!(write.events.len(), attempts);
    assert_eq!(write.unused, &replies[attempts..]);
    let mut offset = 0;
    for (index, event) in write.events.iter().enumerate() {
        assert_eq!(event.offset, offset);
        assert_eq!(event.requested, &target[offset..]);
        assert_eq!(event.reply, replies[index]);
        let count = match event.reply {
            WriteReply::Progress(n) => n,
            WriteReply::ZeroProgress | WriteReply::Error => 0,
        };
        assert_eq!(event.accepted, &target[offset..offset + count]);
        offset += count;
    }
    assert_eq!(offset, delivered);
}

#[test]
fn actual_imported_report_is_the_only_target_for_all_compact_statuses() {
    let proof = proof(
        ROOT,
        &[
            module!(outcome),
            module!(temperature_token),
            module!(temperature_line),
            module!(temperature_line_transport),
            module!(temperature_excursions),
            module!(temperature_line_compact),
            module!(temperature_line_classification),
            module!(temperature_report),
            module!(temperature_line_report),
            module!(temperature_line_presentation),
        ],
    );
    // Independent literal cases for the complete application protocol, not
    // a copy of the output from the ordinary interpreter.
    let cases: &[(&[u8], ReadOutcome, &[u8], u8)] = &[
        (b"20 80\ntrail", ReadOutcome::Error, b"clear\n", 0),
        (b"0 1", ReadOutcome::Eof, b"below 0\n", 1),
        (b"91 92", ReadOutcome::Eof, b"above 0\n", 2),
        (b"20 0 1", ReadOutcome::Eof, b"below 1\n", 3),
        (b"20 91 92", ReadOutcome::Eof, b"above 1\n", 4),
        (b"20 80 0 1", ReadOutcome::Eof, b"below 2\n", 5),
        (b"20 80 91 92", ReadOutcome::Eof, b"above 2\n", 6),
        (b"x", ReadOutcome::Eof, b"malformed\n", 64),
        (b"32768", ReadOutcome::Eof, b"out of range\n", 65),
        (b"1 2 3 4 5", ReadOutcome::Eof, b"invalid count\n", 66),
        (
            b"                 ",
            ReadOutcome::Eof,
            b"line too long\n",
            67,
        ),
        (b"", ReadOutcome::Eof, b"empty eof\n", 80),
        (b"91 92", ReadOutcome::Error, b"read error\n", 81),
    ];
    for &(input, terminal, target, status) in cases {
        let mut schedule = input
            .iter()
            .copied()
            .map(ReadOutcome::Byte)
            .collect::<Vec<_>>();
        schedule.push(terminal);
        let observed = proof.interpret(&schedule).unwrap();
        let output = observed.output();
        assert_eq!(output.used() as usize, target.len());
        assert_eq!(output.status(), status);
        let mut expected = [0; 16];
        expected[..target.len()].copy_from_slice(target);
        assert_eq!(output.bytes(), expected);
        assert_eq!(
            output.lo(),
            u64::from_le_bytes(expected[..8].try_into().unwrap())
        );
        assert_eq!(
            output.hi(),
            u64::from_le_bytes(expected[8..].try_into().unwrap())
        );
        assert_eq!(
            observed.input().unused,
            &schedule[usize::from(observed.input().attempts)..]
        );
        let remaining = target.len() - 2;
        for (replies, completion, delivered, attempts) in [
            (
                vec![
                    WriteReply::Progress(2),
                    WriteReply::Progress(remaining),
                    WriteReply::Error,
                ],
                Completion::Complete,
                target.len(),
                2,
            ),
            (
                vec![
                    WriteReply::Progress(2),
                    WriteReply::ZeroProgress,
                    WriteReply::Progress(remaining),
                ],
                Completion::ZeroProgress,
                2,
                2,
            ),
            (
                vec![
                    WriteReply::Progress(2),
                    WriteReply::Error,
                    WriteReply::Progress(remaining),
                ],
                Completion::WriteError,
                2,
                2,
            ),
            (vec![WriteReply::Progress(2)], Completion::Incomplete, 2, 1),
            (
                vec![WriteReply::Progress(2), WriteReply::Progress(0)],
                Completion::Malformed {
                    requested: remaining,
                    returned: 0,
                },
                2,
                1,
            ),
            (
                vec![WriteReply::Progress(2), WriteReply::Progress(remaining + 1)],
                Completion::Malformed {
                    requested: remaining,
                    returned: remaining + 1,
                },
                2,
                1,
            ),
        ] {
            assert_write(
                &observed, target, status, &replies, completion, delivered, attempts,
            );
        }
        assert_write(&observed, target, status, &[], Completion::Incomplete, 0, 0);
    }
    assert!(proof.interpret(&[ReadOutcome::Byte(b'X')]).is_err());
}

#[test]
fn active_extent_not_backing_padding_and_source_status_is_not_write_result() {
    let source = r#"
        struct Packet {lo:u64, hi:u64, used:u64, status:u8}
        #[verified] fn main()->Packet effects [Io] ensures {result.used <= 1} {
            let mut lo:u64=0; let mut hi:u64=0; let mut used:u64=0;
            let kind:u8=io_read_line16(&mut lo,&mut hi,&mut used);
            let mut n:u64=1; if kind == 2 {n=0;}
            return new Packet {lo:18446744073709551615, hi:18446744073709551615, used:n, status:255};
        }
    "#;
    let proof = proof(source, &[]);
    let empty = proof.interpret(&[ReadOutcome::Eof]).unwrap();
    assert_eq!(empty.output().bytes(), [255; 16]);
    assert_write(
        &empty,
        &[],
        255,
        &[WriteReply::Error],
        Completion::Complete,
        0,
        0,
    );
    let line = proof.interpret(&[ReadOutcome::Byte(b'\n')]).unwrap();
    assert_eq!(line.output().bytes(), [255; 16]);
    assert_write(
        &line,
        &[255],
        255,
        &[WriteReply::Progress(1), WriteReply::Error],
        Completion::Complete,
        1,
        1,
    );
    assert_write(
        &line,
        &[255],
        255,
        &[WriteReply::Error, WriteReply::Progress(1)],
        Completion::WriteError,
        0,
        1,
    );
}
