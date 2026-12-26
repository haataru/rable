use rable_semantics::bounded_multi_line_reference::{
    LineInput, LineKind, MAX_LINES, MAX_OUTPUT_BYTES, MAX_READS, MAX_WRITES, ReadOutcome,
    ReadTrace, Stop, Transition, WriteCompletion, WriteReply, observe, try_observe,
};

fn bytes(data: &[u8]) -> Vec<ReadOutcome> {
    data.iter().copied().map(ReadOutcome::Byte).collect()
}

fn echo(state: u32, line: LineInput) -> Transition<u32> {
    assert!(usize::from(line.used) <= 16);
    assert!(
        line.stored[usize::from(line.used)..]
            .iter()
            .all(|n| *n == 0)
    );
    assert_eq!(
        line.lo,
        u64::from_le_bytes(line.stored[..8].try_into().unwrap())
    );
    assert_eq!(
        line.hi,
        u64::from_le_bytes(line.stored[8..].try_into().unwrap())
    );
    Transition {
        next: state + 1,
        status: line.kind.code(),
        stop: false,
        lo: line.lo,
        hi: line.hi,
        used: u64::from(line.used),
    }
}

fn kind(trace: &ReadTrace<'_>) -> LineKind {
    match trace {
        ReadTrace::Completed(line) => line.kind,
        _ => panic!("expected completed line"),
    }
}

#[test]
fn lf_empty_line_partial_eof_and_unobserved_suffixes() {
    let mut reads = bytes(b"a\n\nbc");
    reads.push(ReadOutcome::Eof);
    reads.extend(bytes(b"z\n"));
    let writes = [
        WriteReply::Progress(1),
        WriteReply::Progress(1),
        WriteReply::Progress(1),
        WriteReply::Error,
    ];
    let got = observe(0, &reads, &writes, echo);
    assert_eq!(got.stop, Stop::PartialEof);
    assert_eq!(got.state, 3);
    assert_eq!(
        (
            got.lines.len(),
            got.read_attempts,
            got.consumed_input_bytes,
            got.write_attempts
        ),
        (3, 6, 5, 3)
    );
    assert_eq!(got.delivered, b"abc");
    assert_eq!(got.unused_reads, &reads[6..]);
    assert_eq!(got.unused_writes, &writes[3..]);
    assert_eq!(
        got.lines
            .iter()
            .map(|line| kind(&line.read))
            .collect::<Vec<_>>(),
        [LineKind::Lf, LineKind::Lf, LineKind::PartialEof]
    );
    assert!(got.lines.iter().all(|line| line.committed));
    let middle = got.lines[1].write.as_ref().unwrap();
    assert_eq!(middle.completion, WriteCompletion::Complete);
    assert!(middle.events.is_empty());
    let final_write = got.lines[2].write.as_ref().unwrap();
    assert_eq!(final_write.events[0].requested, b"bc");
    assert_eq!(final_write.events[0].accepted, b"b");
    assert_eq!(final_write.events[1].offset, 1);
    assert_eq!(final_write.events[1].requested, b"c");
}

#[test]
fn empty_eof_does_not_invoke_transition_or_write_and_no_extra_report() {
    let reads = [ReadOutcome::Eof, ReadOutcome::Byte(b'X')];
    let writes = [WriteReply::Error];
    let got = observe(7u32, &reads, &writes, |_, _| {
        panic!("empty EOF is not a transition")
    });
    assert_eq!(got.stop, Stop::EmptyEof);
    assert_eq!(got.state, 7);
    assert_eq!(
        (
            got.lines.len(),
            got.read_attempts,
            got.consumed_input_bytes,
            got.write_attempts
        ),
        (1, 1, 0, 0)
    );
    assert!(got.lines[0].proposed.is_none() && got.lines[0].write.is_none());
    assert_eq!(got.unused_reads, &reads[1..]);
    assert_eq!(got.unused_writes, writes);
    let mut line = bytes(b"a\n");
    line.push(ReadOutcome::Eof);
    let got = observe(
        0,
        &line,
        &[WriteReply::Progress(1), WriteReply::Error],
        echo,
    );
    assert_eq!(got.stop, Stop::EmptyEof);
    assert_eq!(got.state, 1);
    assert_eq!(got.delivered, b"a");
    assert_eq!(got.lines.len(), 2);
    assert!(got.lines[1].proposed.is_none());
}

fn terminal_diagnostic(state: u32, line: LineInput) -> Transition<u32> {
    if matches!(line.kind, LineKind::Overflow | LineKind::ReadError) {
        // A terminal diagnostic can preserve application state. Even though
        // the application asks to continue, framing forces a hard stop.
        Transition {
            next: state,
            status: 255,
            stop: false,
            lo: u64::from(b'!'),
            hi: 0,
            used: 1,
        }
    } else {
        echo(state, line)
    }
}

#[test]
fn hard_terminal_report_never_resynchronizes_after_overflow_or_read_error() {
    for (terminal, reason, consumed, attempts) in [
        (LineKind::Overflow, Stop::Overflow, 19, 19),
        (LineKind::ReadError, Stop::ReadError, 4, 5),
    ] {
        let mut reads = bytes(b"a\n");
        if terminal == LineKind::Overflow {
            reads.extend(bytes(&[b'X'; 17]));
        } else {
            reads.extend(bytes(b"XX"));
            reads.push(ReadOutcome::Error);
        }
        reads.extend(bytes(b"\nnext\n"));
        let writes = [
            WriteReply::Progress(1),
            WriteReply::Progress(1),
            WriteReply::Error,
        ];
        let got = observe(0, &reads, &writes, terminal_diagnostic);
        assert_eq!(got.stop, reason);
        assert_eq!(got.state, 1);
        assert_eq!(got.delivered, b"a!");
        assert_eq!(
            (
                got.lines.len(),
                got.read_attempts,
                got.consumed_input_bytes,
                got.write_attempts
            ),
            (2, attempts, consumed, 2)
        );
        assert_eq!(got.unused_reads, &reads[attempts..]);
        assert_eq!(got.unused_writes, &writes[2..]);
        assert_eq!(kind(&got.lines[1].read), terminal);
        assert_eq!(got.lines[1].proposed.unwrap().status, 255); // no process status mapping
        assert!(got.lines[1].committed);
        if let ReadTrace::Completed(read) = got.lines[1].read {
            assert_eq!(
                read.used,
                if terminal == LineKind::Overflow {
                    16
                } else {
                    2
                }
            );
        } else {
            panic!("terminal line data absent")
        }
    }
}

#[test]
fn output_failure_retains_delivered_prefix_but_does_not_commit_state() {
    let reads = bytes(b"a\nbc\nz\n");
    for (schedule, stop, accepted, attempts) in [
        (
            vec![
                WriteReply::Progress(1),
                WriteReply::Progress(1),
                WriteReply::ZeroProgress,
                WriteReply::Progress(1),
            ],
            Stop::ZeroProgress,
            &b"ab"[..],
            3,
        ),
        (
            vec![
                WriteReply::Progress(1),
                WriteReply::Progress(1),
                WriteReply::Error,
                WriteReply::Progress(1),
            ],
            Stop::WriteError,
            &b"ab"[..],
            3,
        ),
        (
            vec![WriteReply::Progress(1), WriteReply::Progress(1)],
            Stop::IncompleteWrite,
            &b"ab"[..],
            2,
        ),
        (
            vec![
                WriteReply::Progress(1),
                WriteReply::Progress(0),
                WriteReply::Progress(1),
            ],
            Stop::MalformedWrite {
                requested: 2,
                returned: 0,
            },
            &b"a"[..],
            1,
        ),
        (
            vec![WriteReply::Progress(1), WriteReply::Progress(3)],
            Stop::MalformedWrite {
                requested: 2,
                returned: 3,
            },
            &b"a"[..],
            1,
        ),
    ] {
        let got = observe(0, &reads, &schedule, echo);
        assert_eq!(got.stop, stop);
        assert_eq!(got.state, 1);
        assert_eq!(got.delivered, accepted);
        assert_eq!(
            (
                got.lines.len(),
                got.read_attempts,
                got.consumed_input_bytes,
                got.write_attempts
            ),
            (2, 5, 5, attempts)
        );
        assert_eq!(got.unused_reads, &reads[5..]);
        assert_eq!(got.unused_writes, &schedule[attempts..]);
        assert!(got.lines[0].committed);
        assert!(!got.lines[1].committed);
        assert_eq!(got.lines[1].proposed.unwrap().next, 2);
        let write = got.lines[1].write.as_ref().unwrap();
        assert_eq!(write.delivered, &accepted[1..]);
        assert_eq!(write.events.len(), attempts - 1);
    }
}

#[test]
fn malformed_extent_incomplete_input_and_application_stop_are_distinct() {
    let reads = bytes(b"a\nz\n");
    let writes = [WriteReply::Progress(1)];
    let got = observe(0, &reads, &writes, |state, line| Transition {
        used: 17,
        ..echo(state, line)
    });
    assert_eq!(got.stop, Stop::InvalidExtent { used: 17 });
    assert_eq!(got.state, 0);
    assert_eq!(got.unused_reads, &reads[2..]);
    assert_eq!(got.unused_writes, writes);
    assert!(got.lines[0].write.is_none() && !got.lines[0].committed);
    let incomplete = bytes(b"x");
    let got = observe(0u32, &incomplete, &writes, |_, _| {
        panic!("incomplete input is not a transition")
    });
    assert_eq!(got.stop, Stop::IncompleteRead);
    assert_eq!(
        (
            got.read_attempts,
            got.consumed_input_bytes,
            got.write_attempts
        ),
        (1, 1, 0)
    );
    assert!(matches!(got.lines[0].read,ReadTrace::Incomplete(partial) if partial.used==1));
    let got = observe(0, &reads, &writes, |state, line| Transition {
        stop: true,
        ..echo(state, line)
    });
    assert_eq!(got.stop, Stop::ApplicationStop);
    assert_eq!(got.state, 1);
    assert_eq!(got.delivered, b"a");
    assert_eq!(got.unused_reads, &reads[2..]);
}

#[test]
fn exactly_32_maximum_lines_bound_reads_writes_and_leave_the_next_line_unused() {
    let mut reads = Vec::new();
    let mut expected = Vec::new();
    for n in 0..MAX_LINES {
        let line = [b'A' + (n % 26) as u8; 16];
        reads.extend(bytes(&line));
        reads.push(ReadOutcome::Byte(b'\n'));
        expected.extend(line);
    }
    reads.extend(bytes(b"next\n"));
    let writes = vec![WriteReply::Progress(1); MAX_WRITES + 1];
    let got = observe(0, &reads, &writes, echo);
    assert_eq!(got.stop, Stop::LineLimit);
    assert_eq!(got.state, MAX_LINES as u32);
    assert_eq!(got.lines.len(), MAX_LINES);
    assert_eq!(
        (
            got.read_attempts,
            got.consumed_input_bytes,
            got.write_attempts,
            got.delivered.len()
        ),
        (MAX_READS, MAX_READS, MAX_WRITES, MAX_OUTPUT_BYTES)
    );
    assert_eq!(got.delivered, expected);
    assert_eq!(got.unused_reads, &reads[MAX_READS..]);
    assert_eq!(got.unused_writes, &writes[MAX_WRITES..]);
    assert!(
        got.lines
            .iter()
            .all(|line| line.committed && line.write.as_ref().unwrap().events.len() == 16)
    );
}

#[derive(Debug, PartialEq, Eq)]
struct EvaluationError {
    previous_state: u32,
    first_byte: u8,
}

#[test]
fn fallible_transition_preserves_exact_error_and_stops_before_later_calls() {
    use std::cell::Cell;

    let reads = bytes(b"a\nb\nc\n");
    let writes = [WriteReply::Progress(1); 3];
    for fail_at in [0, 1] {
        let calls = Cell::new(0);
        let result = try_observe(0, &reads, &writes, |state, line| {
            calls.set(calls.get() + 1);
            assert_eq!(state, calls.get() - 1);
            if state == fail_at {
                Err(EvaluationError {
                    previous_state: state,
                    first_byte: line.stored[0],
                })
            } else {
                Ok(echo(state, line))
            }
        });
        assert_eq!(
            result,
            Err(EvaluationError {
                previous_state: fail_at,
                first_byte: b'a' + fail_at as u8,
            })
        );
        assert_eq!(calls.get(), fail_at + 1);
    }
}

#[test]
fn successful_fallible_transition_matches_infallible_observation() {
    let mut reads = bytes(b"a\n\nbc");
    reads.push(ReadOutcome::Eof);
    reads.extend(bytes(b"unused\n"));
    for writes in [
        vec![WriteReply::Progress(1), WriteReply::Progress(2)],
        vec![
            WriteReply::Progress(1),
            WriteReply::Progress(1),
            WriteReply::Error,
        ],
        vec![WriteReply::ZeroProgress],
        vec![WriteReply::Progress(0)],
        vec![],
    ] {
        let expected = observe(7, &reads, &writes, echo);
        let result = try_observe(7, &reads, &writes, |state, line| {
            Ok::<_, EvaluationError>(echo(state, line))
        });
        assert_eq!(result, Ok(expected));
    }
}

#[test]
fn fallible_callback_not_invoked_on_empty_eof_incomplete_read_or_after_write_failure() {
    let unused_writes = [WriteReply::Error];
    for (reads, stop) in [
        (vec![ReadOutcome::Eof], Stop::EmptyEof),
        (bytes(b"unfinished"), Stop::IncompleteRead),
    ] {
        let result = try_observe(0u32, &reads, &unused_writes, |_, _| {
            panic!("a completed nonempty-EOF observation is required")
        });
        let result: Result<_, EvaluationError> = result;
        assert_eq!(result.unwrap().stop, stop);
    }

    let reads = bytes(b"a\nb\n");
    let result = try_observe(0, &reads, &unused_writes, |state, line| {
        assert_eq!(state, 0);
        assert_eq!(line.stored[0], b'a');
        Ok::<_, EvaluationError>(echo(state, line))
    })
    .unwrap();
    assert_eq!(result.stop, Stop::WriteError);
    assert_eq!(result.state, 0);
    assert_eq!(result.unused_reads, &reads[2..]);
}
