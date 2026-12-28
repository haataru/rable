use rable_semantics::path_file_report_reference::{
    self as model, Close, Completion, CreateNew, InputTerminal, OutputTerminal, Owner, Read,
    ReadOpen, Rejected, Schedule, Stage, Transport, Write,
};

const INPUT: &[u8] = b"source.rb";
const OUTPUT: &[u8] = b"object.bin";
const PAYLOAD: &[u8] = b"\xff\0\x01\xab\x44\x55\x66";

fn schedule<'a>(reads: &'a [Read<'a>], writes: &'a [Write]) -> Schedule<'a> {
    Schedule {
        input_path: INPUT,
        output_path: OUTPUT,
        open: Some(ReadOpen::Opened),
        reads,
        reader_close: Some(Close::Closed),
        create: Some(CreateNew::Created),
        writes,
        writer_close: Some(Close::Closed),
    }
}
fn stopped(s: Schedule<'_>, limit: usize) -> model::Report<()> {
    model::observe(limit, s, |_| -> Result<(u8, Vec<u8>), ()> {
        panic!("failed acquisition must not compute")
    })
    .unwrap()
}
fn success(s: Schedule<'_>, limit: usize) -> model::Report<()> {
    model::observe(limit, s, |_| Ok((42, PAYLOAD.to_vec()))).unwrap()
}

#[test]
fn runtime_path_validation_precedes_acquisition_and_no_alias_claim() {
    for (input, output, reason) in [
        (&b""[..], OUTPUT, Transport::InvalidInputPath),
        (&b"\xff"[..], OUTPUT, Transport::InvalidInputPath),
        (&b"source\0.rb"[..], OUTPUT, Transport::InvalidInputPath),
        (INPUT, &b""[..], Transport::InvalidOutputPath),
        (INPUT, &b"\xff"[..], Transport::InvalidOutputPath),
        (INPUT, &b"object\0.bin"[..], Transport::InvalidOutputPath),
        (INPUT, INPUT, Transport::SamePath),
        (
            &b"abcdefghijklmnopqrstuvwxyz1234567"[..],
            OUTPUT,
            Transport::InvalidInputPath,
        ),
    ] {
        let r = stopped(
            Schedule {
                input_path: input,
                output_path: output,
                ..schedule(&[], &[])
            },
            64,
        );
        assert_eq!(r.completion, Completion::Transport(reason));
        assert_eq!(r.owner, Owner::None);
        assert_eq!(r.open, None);
        assert_eq!(r.create, None);
        assert_eq!(r.input_path_len, input.len());
        assert_eq!(r.output_path_len, output.len());
        assert!(!r.computation_attempted && !r.created);
    }
    let r = success(
        Schedule {
            input_path: b"./same",
            output_path: b"same",
            create: Some(CreateNew::Exists),
            ..schedule(&[Read::Eof], &[])
        },
        64,
    );
    // Lexically distinct names may still alias. Only create-new's explicit
    // existence outcome guarantees no writer was granted.
    assert_eq!(r.completion, Completion::Transport(Transport::OutputExists));
    assert!(!r.created && r.delivered.is_empty() && r.writes.is_empty());
    assert_eq!(r.owner, Owner::None);
    assert_eq!(
        model::observe(65, schedule(&[], &[]), |_| Ok::<_, ()>((0, vec![]))),
        Err(Rejected::InputBound)
    );
    let long_reads = vec![Read::Eof; model::MAX_READ_REPLIES + 1];
    let long_writes = vec![Write::Error; model::MAX_WRITE_REPLIES + 1];
    assert_eq!(
        model::observe(64, schedule(&long_reads, &[]), |_| Ok::<_, ()>((0, vec![]))),
        Err(Rejected::ReadScheduleBound)
    );
    assert_eq!(
        model::observe(64, schedule(&[], &long_writes), |_| Ok::<_, ()>((
            0,
            vec![]
        ))),
        Err(Rejected::WriteScheduleBound)
    );
}

#[test]
fn exact_positive_chunk_requests_short_reads_and_probe() {
    let data: Vec<u8> = (0..64).map(|i| (i * 173 + 255) as u8).collect();
    for len in [0, 1, 15, 16, 17, 63, 64] {
        let mut reads: Vec<_> = data[..len].chunks(7).map(Read::Data).collect();
        reads.push(Read::Eof);
        // Any suffix left over is unconsumed.
        reads.push(Read::Error);
        let replies = [
            Write::Progress(2),
            Write::Progress(3),
            Write::Progress(2),
            Write::Error,
        ];
        let r = model::observe(64, schedule(&reads, &replies), |input| {
            assert_eq!(input, &data[..len]);
            Ok::<_, ()>((42, PAYLOAD.to_vec()))
        })
        .unwrap();
        assert_eq!(r.completion, Completion::Returned(42));
        assert_eq!(r.acquired, data[..len]);
        assert_eq!(r.input_terminal, Some(InputTerminal::Eof));
        assert!(r.reader_retired && r.writer_retired && r.created && r.computation_attempted);
        assert_eq!(r.owner, Owner::None);
        assert_eq!(r.delivered, PAYLOAD);
        assert_eq!(r.writer_close, Some(Close::Closed));
        assert_eq!(r.consumed_reads, reads.len() - 1);
        assert_eq!(r.consumed_writes, 3);
        assert_eq!(r.writes[0].requested, PAYLOAD);
        assert_eq!(r.writes[1].requested, &PAYLOAD[2..]);
        assert_eq!(r.writes[2].requested, &PAYLOAD[5..]);
        assert_eq!(r.reads.last().unwrap().probe, len == 64);
        for read in &r.reads {
            assert!(read.requested > 0 && read.requested <= 16);
            assert!(read.data.len() <= read.requested);
        }
    }
    let r = success(schedule(&[Read::Eof], &[Write::Progress(7)]), 0);
    assert!(r.reads[0].probe && r.reads[0].requested == 1);
    let r = stopped(schedule(&[Read::Data(b"x")], &[]), 0);
    assert_eq!(r.completion, Completion::Transport(Transport::TooLong));
    assert_eq!(r.acquired, []);
    assert_eq!(r.reads[0].data, b"x");
    assert!(r.reader_retired && !r.created);
}

#[test]
fn read_failure_missing_malformed_and_close_preserve_boundaries() {
    let base = schedule(&[], &[]);
    let denied = stopped(
        Schedule {
            open: Some(ReadOpen::Denied),
            ..base
        },
        64,
    );
    assert_eq!(
        denied.completion,
        Completion::Transport(Transport::OpenDenied)
    );
    assert!(!denied.reader_retired && !denied.created);
    assert_eq!(
        stopped(Schedule { open: None, ..base }, 64).completion,
        Completion::Missing(Stage::ReadOpen)
    );
    let missing = stopped(base, 64);
    assert_eq!(missing.completion, Completion::Missing(Stage::Read));
    assert_eq!(missing.owner, Owner::Reader);
    let malformed = stopped(schedule(&[Read::Data(&[3; 17])], &[]), 64);
    assert_eq!(
        malformed.completion,
        Completion::MalformedRead {
            requested: 16,
            actual: 17
        }
    );
    assert_eq!(malformed.consumed_reads, 0);
    assert_eq!(malformed.owner, Owner::Reader);
    assert!(malformed.reads.is_empty());
    let zero = stopped(schedule(&[Read::Data(&[])], &[]), 64);
    assert_eq!(
        zero.completion,
        Completion::MalformedRead {
            requested: 16,
            actual: 0
        }
    );
    for close in [Close::Closed, Close::Error] {
        let r = stopped(
            Schedule {
                reader_close: Some(close),
                ..schedule(&[Read::Data(b"xyz"), Read::Error], &[])
            },
            64,
        );
        assert_eq!(
            r.completion,
            Completion::Transport(if close == Close::Closed {
                Transport::ReadError
            } else {
                Transport::ReaderCloseError
            })
        );
        assert_eq!(r.acquired, b"xyz");
        assert!(!r.input_offset_known);
        assert_eq!(r.input_terminal, Some(InputTerminal::Error));
        assert!(r.reader_retired && !r.writer_retired && !r.created);
        assert_eq!(r.owner, Owner::None);
    }
    let r = stopped(
        Schedule {
            reader_close: None,
            ..schedule(&[Read::Eof], &[])
        },
        64,
    );
    assert_eq!(r.completion, Completion::Missing(Stage::ReaderClose));
    assert_eq!(r.owner, Owner::Reader);
    let r = stopped(
        Schedule {
            reader_close: Some(Close::Error),
            ..schedule(&[Read::Eof], &[])
        },
        64,
    );
    assert_eq!(
        r.completion,
        Completion::Transport(Transport::ReaderCloseError)
    );
    assert!(r.reader_retired && !r.computation_attempted);
}

#[test]
fn create_new_declines_existing_and_records_post_create_cleanup() {
    let base = schedule(&[Read::Eof], &[Write::Progress(7)]);
    for (create, expected) in [
        (
            Some(CreateNew::Denied),
            Completion::Transport(Transport::CreateDenied),
        ),
        (
            Some(CreateNew::Exists),
            Completion::Transport(Transport::OutputExists),
        ),
        (None, Completion::Missing(Stage::CreateNew)),
    ] {
        let r = success(Schedule { create, ..base }, 64);
        assert_eq!(r.completion, expected);
        assert!(r.reader_retired && r.computation_attempted);
        assert!(!r.created && !r.writer_retired && r.writes.is_empty());
        assert_eq!(r.owner, Owner::None);
        assert_eq!(r.proposed, Some(PAYLOAD.to_vec()));
    }
    for close in [None, Some(Close::Error), Some(Close::Closed)] {
        let r = success(
            Schedule {
                create: Some(CreateNew::CreatedRejected),
                writer_close: close,
                ..base
            },
            64,
        );
        assert!(r.created && r.writes.is_empty() && r.delivered.is_empty());
        assert_eq!(r.writer_retired, close.is_some());
        assert_eq!(
            r.owner,
            if close.is_some() {
                Owner::None
            } else {
                Owner::Writer
            }
        );
        assert_eq!(
            r.completion,
            match close {
                None => Completion::Missing(Stage::WriterClose),
                Some(Close::Error) => Completion::Transport(Transport::WriterCloseError),
                Some(Close::Closed) => Completion::Transport(Transport::CreateRejected),
            }
        );
    }
    for output in [vec![], vec![0; 17]] {
        let r = model::observe(64, base, |_| Ok::<_, ()>((7, output.clone()))).unwrap();
        if output.is_empty() {
            assert_eq!(r.completion, Completion::Returned(7));
            assert!(r.created && r.writer_retired && r.writes.is_empty());
        } else {
            assert_eq!(r.completion, Completion::InvalidOutputExtent(17));
            assert!(!r.created);
        }
    }
    let r = model::observe(64, base, |_| Err::<(u8, Vec<u8>), _>("pure failure")).unwrap();
    assert_eq!(r.completion, Completion::Computation("pure failure"));
    assert!(r.reader_retired && !r.created);
    let r = model::observe(64, base, |_| Ok::<_, ()>((128, vec![1]))).unwrap();
    assert_eq!(r.completion, Completion::InvalidApplicationStatus(128));
    assert!(!r.created);
}

#[test]
fn partial_output_every_failure_position_and_missing_is_not_cleanup() {
    // All possible first failing positions of a seven-byte promised output.
    for prefix in 0..PAYLOAD.len() {
        for failure in [Write::ZeroProgress, Write::Error] {
            for close in [Close::Closed, Close::Error] {
                let mut writes = vec![Write::Progress(1); prefix];
                writes.push(failure);
                writes.push(Write::Progress(1)); // ignored after terminal
                let r = success(
                    Schedule {
                        writer_close: Some(close),
                        ..schedule(&[Read::Eof], &writes)
                    },
                    64,
                );
                let terminal = if failure == Write::Error {
                    OutputTerminal::Error
                } else {
                    OutputTerminal::ZeroProgress
                };
                assert_eq!(r.output_terminal, Some(terminal));
                assert_eq!(
                    r.completion,
                    Completion::Transport(if close == Close::Error {
                        Transport::WriterCloseError
                    } else if failure == Write::Error {
                        Transport::WriteError
                    } else {
                        Transport::WriteZeroProgress
                    })
                );
                assert_eq!(r.delivered, &PAYLOAD[..prefix]);
                assert_eq!(r.consumed_writes, prefix + 1);
                assert!(r.created && r.writer_retired && r.reader_retired);
                assert_eq!(r.owner, Owner::None);
                assert_eq!(r.writes[prefix].requested, &PAYLOAD[prefix..]);
                assert!(r.writes[prefix].accepted.is_empty());
            }
        }
        let writes = vec![Write::Progress(1); prefix];
        let r = success(schedule(&[Read::Eof], &writes), 64);
        assert_eq!(r.completion, Completion::Missing(Stage::Write));
        assert_eq!(r.delivered, &PAYLOAD[..prefix]);
        assert_eq!(r.owner, Owner::Writer);
        assert!(!r.writer_retired);
        for bad in [0, PAYLOAD.len() - prefix + 1] {
            let mut replies = writes.clone();
            replies.push(Write::Progress(bad));
            let r = success(schedule(&[Read::Eof], &replies), 64);
            assert_eq!(
                r.completion,
                Completion::MalformedWrite {
                    requested: PAYLOAD.len() - prefix,
                    actual: bad
                }
            );
            assert_eq!(r.consumed_writes, prefix);
            assert_eq!(r.delivered, &PAYLOAD[..prefix]);
            assert_eq!(r.owner, Owner::Writer);
        }
    }
    let r = success(
        Schedule {
            writer_close: None,
            ..schedule(&[Read::Eof], &[Write::Progress(7)])
        },
        64,
    );
    assert_eq!(r.completion, Completion::Missing(Stage::WriterClose));
    assert_eq!(r.delivered, PAYLOAD);
    assert_eq!(r.owner, Owner::Writer);
    assert!(!r.writer_retired);
}
