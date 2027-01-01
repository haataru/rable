//! Independent source/model comparison for the private one-byte stream fixture.
//! Included only by the compiler's tests. No executable admission, host I/O,
//! caller-selected state, graph, pointer or trusted expected result.
use rable_logic::{CopyStreamState, StreamScalar, VerifiedStreamTransition};
use rable_mir::Ty;
use rable_semantics::{
    RepeatedStreamFixtureObservation, RepeatedStreamStop, ReportWriteReply, Stdin,
    bounded_multi_line_reference::{
        ReadOutcome, ReadTrace, Stop, Transition, WriteCompletion, WriteReply,
    },
};

// Model words are the existing private 64-bit by-value ABI representation,
// not a new scalar transport. Check each declared type, including signed
// extension and canonical bool, rather than losing width or nominal order.
fn state_words(state: &CopyStreamState, schema: &[(String, Ty)]) -> Result<Vec<u64>, String> {
    if !(1..=8).contains(&schema.len()) || state.fields().len() != schema.len() {
        return Err("reference stream state shape differs from exact proof".into());
    }
    state
        .fields()
        .iter()
        .zip(schema)
        .map(|(&value, (_, ty))| {
            Ok(match (value, ty) {
                (StreamScalar::I8(v), Ty::I8) => i64::from(v) as u64,
                (StreamScalar::I16(v), Ty::I16) => i64::from(v) as u64,
                (StreamScalar::I32(v), Ty::I32) => i64::from(v) as u64,
                (StreamScalar::I64(v), Ty::I64) => v as u64,
                (StreamScalar::U8(v), Ty::U8) => u64::from(v),
                (StreamScalar::U16(v), Ty::U16) => u64::from(v),
                (StreamScalar::U32(v), Ty::U32) => u64::from(v),
                (StreamScalar::U64(v), Ty::U64) => v,
                (StreamScalar::Bool(v), Ty::Bool) => u64::from(v),
                _ => return Err("reference stream scalar type differs from exact proof".into()),
            })
        })
        .collect()
}

fn result_words(
    proposal: &Transition<CopyStreamState>,
    schema: &[(String, Ty)],
) -> Result<Vec<u64>, String> {
    if proposal.used > 16 {
        return Err("reference stream report extent outside one-byte profile".into());
    }
    let mut words = state_words(&proposal.next, schema)?;
    // Compare both full backing words, including inactive bytes, not just
    // the delivered text. Status is ordinary u8 data, including 255.
    words.extend([
        proposal.lo,
        proposal.hi,
        proposal.used,
        u64::from(proposal.status),
        u64::from(proposal.stop),
    ]);
    Ok(words)
}

/// Project an unanswered syscall from the already evaluated *original*
/// repeated source row. Never insert an EOF, accept an unanswered byte or
/// use the next state of an uncommitted proposal as the persistent state.
#[cfg(any(test, feature = "own-o0-stream-report-model"))]
pub(super) fn source_cutpoint(
    proof: &VerifiedStreamTransition,
    reads: &[ReadOutcome],
    reference: &rable_semantics::bounded_multi_line_reference::StreamObservation<
        '_,
        '_,
        CopyStreamState,
    >,
) -> Result<Option<rable_semantics::OwnStreamCutpoint>, String> {
    use rable_semantics::OwnStreamCutpoint;
    if !matches!(reference.stop, Stop::IncompleteRead | Stop::IncompleteWrite) {
        return Ok(None);
    }
    let (line, previous) = reference
        .lines
        .split_last()
        .ok_or("missing source cutpoint line")?;
    if previous.len() >= 32
        || previous.iter().any(|l| !l.committed)
        || line.committed
        || reference.read_attempts > 544
        || reference.write_attempts > 512
        || reference.write_attempts != reference.delivered.len()
    {
        return Err("invalid original incomplete stream chronology".into());
    }
    let abi = proof.private_abi()?;
    let schema = abi.state_fields();
    let (attempts, accepted, pending_output) =
        match (reference.stop, line.read, &line.write, &line.proposed) {
            (Stop::IncompleteRead, ReadTrace::Incomplete(r), None, None)
                if reference.unused_reads.is_empty() =>
            {
                (r.attempts, 0, None)
            }
            (Stop::IncompleteWrite, ReadTrace::Completed(r), Some(w), Some(proposal))
                if w.completion == WriteCompletion::Incomplete
                    && reference.unused_writes.is_empty() =>
            {
                let offset = w.events.len();
                if offset
                    >= usize::try_from(proposal.used)
                        .map_err(|_| "invalid pending output extent")?
                    || w.delivered.len() != offset
                    || proposal.used > 16
                {
                    return Err("original pending report has no next byte".into());
                }
                (
                    r.attempts,
                    offset,
                    Some((result_words(proposal, schema)?, proposal.bytes()[offset])),
                )
            }
            _ => return Err("source suspension does not match read/proposal phase".into()),
        };
    Ok(Some(OwnStreamCutpoint {
        line_index: previous.len(),
        committed_lines: previous.len(),
        line_read_start: reference
            .read_attempts
            .checked_sub(usize::from(attempts))
            .ok_or("line read offset underflow")?,
        line_write_start: reference
            .write_attempts
            .checked_sub(accepted)
            .ok_or("line write offset underflow")?,
        state: state_words(&reference.state, schema)?,
        reads: reads
            .get(..reference.read_attempts)
            .ok_or("source read prefix out of bounds")?
            .iter()
            .copied()
            .map(model_read)
            .collect(),
        delivered: reference.delivered.clone(),
        pending_output,
    }))
}

pub(super) fn model_read(reply: ReadOutcome) -> Stdin {
    match reply {
        ReadOutcome::Byte(byte) => Stdin::Byte(byte),
        ReadOutcome::Eof => Stdin::Eof,
        ReadOutcome::Error => Stdin::Error,
    }
}

pub(super) fn model_write(reply: WriteReply) -> Result<ReportWriteReply, String> {
    // The abstract writer supports positive progress across a remaining
    // suffix. This native-shaped decoder is exactly one byte per reply.
    match reply {
        WriteReply::Progress(1) => Ok(ReportWriteReply::Success),
        WriteReply::ZeroProgress => Ok(ReportWriteReply::ZeroProgress),
        WriteReply::Error => Ok(ReportWriteReply::Error),
        WriteReply::Progress(_) => Err("reply outside exact one-byte write profile".into()),
    }
}

fn equal<T: PartialEq + std::fmt::Debug>(what: &str, actual: T, expected: T) -> Result<(), String> {
    if actual != expected {
        return Err(format!(
            "{what}: decoded {actual:?}, reference {expected:?}"
        ));
    }
    Ok(())
}

// Only the internal fixture process code expresses the terminal reason;
// source status is never reserved, truncated or substituted for it. The
// actual one-byte runtime maps zero and error to the same failure word;
// the independent modeled reply still distinguishes those two reasons.
pub(super) fn terminal(stop: Stop) -> Result<(RepeatedStreamStop, u64), String> {
    Ok(match stop {
        Stop::EmptyEof => (RepeatedStreamStop::EmptyEof, 0),
        Stop::PartialEof => (RepeatedStreamStop::PartialEof, 1),
        Stop::Overflow => (RepeatedStreamStop::Overflow, 2),
        Stop::ReadError => (RepeatedStreamStop::ReadError, 3),
        Stop::ApplicationStop => (RepeatedStreamStop::ApplicationStop, 4),
        Stop::LineLimit => (RepeatedStreamStop::LineLimit, 5),
        Stop::ZeroProgress | Stop::WriteError => (RepeatedStreamStop::WriteFailure, 6),
        _ => {
            return Err(format!(
                "reference termination {stop:?} is not successful machine completion"
            ));
        }
    })
}
/// The sole successful comparison accepts actual decoded observations, not
/// an expected state or a precomputed source result supplied by codegen. All
/// expectations are independently interpreted from the sealed source proof.
/// No result here admits the candidate for host execution or public build.
pub(super) fn compare_stream_model(
    proof: &VerifiedStreamTransition,
    reads: &[ReadOutcome],
    writes: &[WriteReply],
    actual: &RepeatedStreamFixtureObservation,
) -> Result<(), String> {
    let abi = proof.private_abi()?;
    let schema = abi.state_fields();
    // Reject bulk/malformed schedules rather than interpreting their positive
    // count as a successful one-byte machine operation or truncating it.
    let write_replies = writes
        .iter()
        .copied()
        .map(model_write)
        .collect::<Result<Vec<_>, _>>()?;
    let reference = proof
        .interpret(reads, writes)
        .map_err(|why| format!("source stream reference: {why:?}"))?;
    let (expected_stop, expected_code) = terminal(reference.stop)?;
    equal("terminal kind", actual.stop, expected_stop)?;
    equal(
        "full internal terminal code",
        actual.elf.exit_arg,
        expected_code,
    )?;
    equal(
        "exit byte",
        actual.elf.exit,
        u8::try_from(expected_code).map_err(|_| "internal status outside byte")?,
    )?;
    if reference.lines.len() > 32
        || reference.read_attempts > 544
        || reference.write_attempts > 512
        || reference.delivered.len() > 512
    {
        return Err("source stream observation exceeds fixed model profile".into());
    }
    equal(
        "line attempt count",
        actual.lines.len(),
        reference.lines.len(),
    )?;
    equal("read attempts", actual.reads.len(), reference.read_attempts)?;
    equal(
        "write attempts",
        actual.writes.len(),
        reference.write_attempts,
    )?;
    let prefix = reads
        .get(..reference.read_attempts)
        .ok_or("reference read prefix outside supplied schedule")?;
    let expected_reads = prefix.iter().copied().map(model_read).collect::<Vec<_>>();
    equal(
        "all actual completed read replies",
        actual.reads.as_slice(),
        expected_reads.as_slice(),
    )?;
    let unused_reads = reads
        .get(reference.read_attempts..)
        .ok_or("reference remaining reads outside schedule")?;
    let unused_writes = writes
        .get(reference.write_attempts..)
        .ok_or("reference remaining writes outside schedule")?;
    equal(
        "reference exact unused read suffix",
        reference.unused_reads,
        unused_reads,
    )?;
    equal(
        "reference exact unused write suffix",
        reference.unused_writes,
        unused_writes,
    )?;
    equal(
        "decoded unused read count",
        actual.unused_reads,
        unused_reads.len(),
    )?;
    equal(
        "decoded unused write count",
        actual.unused_writes,
        unused_writes.len(),
    )?;

    // Independently interpret the exact initializer with empty EOF; this
    // invokes no transition and exposes no caller-provided starting value.
    let empty = proof
        .interpret(&[ReadOutcome::Eof], &[])
        .map_err(|why| format!("source initializer reference: {why:?}"))?;
    if empty.stop != Stop::EmptyEof
        || empty.lines.len() != 1
        || empty.lines[0].proposed.is_some()
        || !empty.delivered.is_empty()
    {
        return Err("source initializer observation is not empty EOF".into());
    }
    let mut state = state_words(&empty.state, schema)?;
    equal(
        "actual initialized state",
        actual.initial.as_slice(),
        state.as_slice(),
    )?;
    let mut read_at = 0usize;
    let mut write_at = 0usize;
    let mut consumed = 0usize;
    let mut delivered = Vec::new();
    for (i, (line, decoded)) in reference.lines.iter().zip(&actual.lines).enumerate() {
        let prefix = format!("line {i}");
        let contextual = |field: &str| format!("{prefix} {field}");
        let ReadTrace::Completed(read) = line.read else {
            return Err(format!("{prefix} did not complete a source read"));
        };
        let read_end = read_at
            .checked_add(usize::from(read.attempts))
            .ok_or("reference read offset overflow")?;
        equal(&contextual("read start"), decoded.read_start, read_at)?;
        equal(&contextual("read end"), decoded.read_end, read_end)?;
        equal(
            &contextual("consumed bytes"),
            decoded.consumed,
            usize::from(read.consumed),
        )?;
        equal(
            &contextual("complete framing tuple"),
            decoded.input,
            [
                read.lo,
                read.hi,
                u64::from(read.used),
                u64::from(read.kind.code()),
            ],
        )?;
        equal(
            &contextual("exact unread suffix"),
            read.unused,
            reads
                .get(read_end..)
                .ok_or("line reference read suffix outside schedule")?,
        )?;
        equal(&contextual("write start"), decoded.write_start, write_at)?;
        equal(
            &contextual("commit/rollback"),
            decoded.committed,
            line.committed,
        )?;
        consumed = consumed
            .checked_add(decoded.consumed)
            .ok_or("decoded consumed count overflow")?;
        read_at = read_end;
        match (&line.proposed, &line.write) {
            (None, None) => {
                // Only an empty EOF completed attempt has no callback.
                if read.kind != rable_semantics::bounded_multi_line_reference::LineKind::EmptyEof
                    || line.committed
                {
                    return Err(format!("{prefix} unexpectedly omitted source transition"));
                }
                equal(
                    &contextual("no helper state"),
                    decoded.state.as_deref(),
                    None,
                )?;
                equal(
                    &contextual("no helper result"),
                    decoded.result.as_deref(),
                    None,
                )?;
                equal(
                    &contextual("no write attempts"),
                    decoded.write_end,
                    write_at,
                )?;
            }
            (Some(proposal), Some(written)) => {
                equal(
                    &contextual("actual prior committed state"),
                    decoded.state.as_deref(),
                    Some(state.as_slice()),
                )?;
                let expected_words = result_words(proposal, schema)?;
                equal(
                    &contextual("all returned state/report/status/stop words"),
                    decoded.result.as_deref(),
                    Some(expected_words.as_slice()),
                )?;
                let write_end = write_at
                    .checked_add(written.events.len())
                    .ok_or("source write offset overflow")?;
                equal(&contextual("write end"), decoded.write_end, write_end)?;
                let events = actual
                    .writes
                    .get(write_at..write_end)
                    .ok_or("decoded line write range outside actual observations")?;
                let bytes = proposal.bytes();
                let active = bytes
                    .get(..usize::try_from(proposal.used).map_err(|_| "reference extent invalid")?)
                    .ok_or("reference extent outside bounded backing")?;
                let mut line_delivered = Vec::new();
                for (j, (event, written_event)) in events.iter().zip(&written.events).enumerate() {
                    let offset = line_delivered.len();
                    let suffix = active
                        .get(offset..)
                        .ok_or("reference active-byte prefix exceeded")?;
                    let byte = *suffix.first().ok_or("decoded write beyond active prefix")?;
                    equal(&contextual("write offset"), written_event.offset, offset)?;
                    // The independent writer's abstraction offers the whole
                    // remaining suffix; the fixed machine operation requests
                    // precisely its first byte, never inactive padding.
                    equal(
                        &contextual("reference requested suffix"),
                        written_event.requested.as_slice(),
                        suffix,
                    )?;
                    let reply = model_write(written_event.reply)?;
                    equal(&contextual("actual write response"), event.reply, reply)?;
                    equal(
                        &contextual("supplied write response"),
                        event.reply,
                        *write_replies
                            .get(write_at + j)
                            .ok_or("decoded reply outside supplied write schedule")?,
                    )?;
                    equal(&contextual("actual attempted byte"), event.byte, byte)?;
                    let accepted = if reply == ReportWriteReply::Success {
                        &suffix[..1]
                    } else {
                        &suffix[..0]
                    };
                    equal(
                        &contextual("accepted response prefix"),
                        written_event.accepted.as_slice(),
                        accepted,
                    )?;
                    if event.reply == ReportWriteReply::Success {
                        line_delivered.push(event.byte);
                    }
                }
                equal(
                    &contextual("complete accepted line prefix"),
                    line_delivered.as_slice(),
                    written.delivered.as_slice(),
                )?;
                let completion = if line_delivered.len() == active.len() {
                    WriteCompletion::Complete
                } else {
                    match events.last().map(|event| event.reply) {
                        Some(ReportWriteReply::ZeroProgress) => WriteCompletion::ZeroProgress,
                        Some(ReportWriteReply::Error) => WriteCompletion::WriteError,
                        _ => {
                            return Err(format!(
                                "{prefix} decoded output lacks a complete or terminal response"
                            ));
                        }
                    }
                };
                equal(
                    &contextual("write completion"),
                    completion,
                    written.completion,
                )?;
                delivered.extend_from_slice(&line_delivered);
                write_at = write_end;
                if line.committed {
                    state = state_words(&proposal.next, schema)?;
                }
            }
            _ => {
                return Err(format!(
                    "{prefix} inconsistent source proposal/write observation"
                ));
            }
        }
    }
    equal("final read attempts", read_at, reference.read_attempts)?;
    equal(
        "final consumed input bytes",
        consumed,
        reference.consumed_input_bytes,
    )?;
    equal("final write attempts", write_at, reference.write_attempts)?;
    equal(
        "all accepted output bytes",
        delivered.as_slice(),
        reference.delivered.as_slice(),
    )?;
    equal(
        "committed source state",
        state.as_slice(),
        state_words(&reference.state, schema)?.as_slice(),
    )?;
    equal(
        "actual committed final state",
        actual.final_state.as_slice(),
        state.as_slice(),
    )?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_mir::RawModuleUnit;
    use rable_semantics::{ElfObservation, RepeatedStreamLineObservation, ReportWriteObservation};

    fn proof() -> VerifiedStreamTransition {
        let source = r#"
            struct State { count:u8 }
            struct Report { lo:u64,hi:u64,used:u64 }
            struct Step { next:State,report:Report,status:u8,stop:bool }
            #[verified] #[total] fn stream_init()->State {return new State {count:1};}
            #[verified] #[total] fn stream_step(s:State,lo:u64,hi:u64,used:u64,kind:u8)->Step
                requires{s.count<=10}
                requires{used<=16 && kind<=4} {
                let mut count:u8=s.count;
                if count<10 {count=count+1;}
                return new Step {next:new State {count},report:new Report {lo,hi,used},status:255,stop:false};
            }
        "#;
        let plan = rable_mir::pure_stream_transition::lower_project(vec![RawModuleUnit {
            path: vec![],
            offset: 0,
            file: rable_syntax::parse_project_module(source).unwrap(),
        }])
        .unwrap();
        rable_logic::verify_pure_stream_transition(&plan).unwrap()
    }

    const READS: [ReadOutcome; 4] = [
        ReadOutcome::Byte(b'A'),
        ReadOutcome::Byte(b'\n'),
        ReadOutcome::Eof,
        ReadOutcome::Byte(b'Z'),
    ];
    const WRITES: [WriteReply; 2] = [WriteReply::Progress(1), WriteReply::Error];

    // Deliberately literal synthetic comparator fixture, NOT a compiled
    // image or a native/model observation. Actual emitted machine bytes are
    // independently exercised by the caller's separate integration test.
    fn synthetic() -> RepeatedStreamFixtureObservation {
        RepeatedStreamFixtureObservation {
            elf: ElfObservation {
                exit: 0,
                exit_arg: 0,
                instructions: 1,
            },
            initial: vec![1],
            lines: vec![
                RepeatedStreamLineObservation {
                    input: [65, 0, 1, 0],
                    read_start: 0,
                    read_end: 2,
                    consumed: 2,
                    state: Some(vec![1]),
                    result: Some(vec![2, 65, 0, 1, 255, 0]),
                    write_start: 0,
                    write_end: 1,
                    committed: true,
                },
                RepeatedStreamLineObservation {
                    input: [0, 0, 0, 2],
                    read_start: 2,
                    read_end: 3,
                    consumed: 0,
                    state: None,
                    result: None,
                    write_start: 1,
                    write_end: 1,
                    committed: false,
                },
            ],
            final_state: vec![2],
            stop: RepeatedStreamStop::EmptyEof,
            reads: vec![Stdin::Byte(b'A'), Stdin::Byte(b'\n'), Stdin::Eof],
            writes: vec![ReportWriteObservation {
                byte: b'A',
                reply: ReportWriteReply::Success,
            }],
            unused_reads: 1,
            unused_writes: 1,
        }
    }

    #[test]
    fn literal_comparison_rejects_each_changed_observation_class() {
        let proof = proof();
        let compare = |actual: &RepeatedStreamFixtureObservation| {
            compare_stream_model(&proof, &READS, &WRITES, actual)
        };
        compare(&synthetic()).unwrap();
        // Both numerical and inactive backing words, all state and transport
        // observations, and the per-line status (255 is valid) matter.
        for mutate in [
            (|o: &mut RepeatedStreamFixtureObservation| o.initial[0] = 0)
                as fn(&mut RepeatedStreamFixtureObservation),
            |o| o.lines[0].state = Some(vec![0]),
            |o| o.lines[0].result.as_mut().unwrap()[0] = 3,
            |o| o.lines[0].result.as_mut().unwrap()[2] = 1,
            |o| o.lines[0].result.as_mut().unwrap()[4] = 0,
            |o| o.lines[0].result.as_mut().unwrap()[5] = 1,
            |o| o.lines[0].input[3] = 3,
            |o| o.lines[0].read_end = 1,
            |o| o.lines[0].consumed = 1,
            |o| o.lines[0].write_end = 0,
            |o| o.lines[0].committed = false,
            |o| o.lines[1].state = Some(vec![2]),
            |o| o.lines[1].result = Some(vec![2, 0, 0, 0, 0, 0]),
            |o| o.writes[0].byte = b'B',
            |o| o.writes[0].reply = ReportWriteReply::Error,
            |o| o.reads[0] = Stdin::Byte(b'B'),
            |o| o.unused_reads = 0,
            |o| o.unused_writes = 0,
            |o| o.final_state[0] = 1,
            |o| o.stop = RepeatedStreamStop::ApplicationStop,
            |o| o.elf.exit_arg = 255,
        ] {
            let mut changed = synthetic();
            mutate(&mut changed);
            assert!(compare(&changed).is_err());
        }
        // Unfinished reads/writes and non-one-byte replies cannot achieve a
        // successful machine comparison even if proposed output is known.
        for (reads, writes) in [
            (&READS[..1], &WRITES[..]),
            (&READS[..], &WRITES[..0]),
            (&READS[..], &[WriteReply::Progress(0)][..]),
            (&READS[..], &[WriteReply::Progress(2)][..]),
        ] {
            assert!(compare_stream_model(&proof, reads, writes, &synthetic()).is_err());
        }
    }

    #[test]
    fn literal_comparison_retains_write_failure_prefix_and_rolls_back() {
        let proof = proof();
        let reads = [
            ReadOutcome::Byte(b'A'),
            ReadOutcome::Byte(b'B'),
            ReadOutcome::Byte(b'\n'),
            ReadOutcome::Eof,
        ];
        let writes = [
            WriteReply::Progress(1),
            WriteReply::ZeroProgress,
            WriteReply::Progress(1),
        ];
        let actual = RepeatedStreamFixtureObservation {
            elf: ElfObservation {
                exit: 6,
                exit_arg: 6,
                instructions: 1,
            },
            initial: vec![1],
            lines: vec![RepeatedStreamLineObservation {
                input: [0x4241, 0, 2, 0],
                read_start: 0,
                read_end: 3,
                consumed: 3,
                state: Some(vec![1]),
                result: Some(vec![2, 0x4241, 0, 2, 255, 0]),
                write_start: 0,
                write_end: 2,
                committed: false,
            }],
            final_state: vec![1],
            stop: RepeatedStreamStop::WriteFailure,
            reads: vec![Stdin::Byte(b'A'), Stdin::Byte(b'B'), Stdin::Byte(b'\n')],
            writes: vec![
                ReportWriteObservation {
                    byte: b'A',
                    reply: ReportWriteReply::Success,
                },
                ReportWriteObservation {
                    byte: b'B',
                    reply: ReportWriteReply::ZeroProgress,
                },
            ],
            unused_reads: 1,
            unused_writes: 1,
        };
        compare_stream_model(&proof, &reads, &writes, &actual).unwrap();
        let mut bad = actual;
        bad.final_state = vec![2];
        assert!(compare_stream_model(&proof, &reads, &writes, &bad).is_err());
        bad.final_state = vec![1];
        bad.writes[1].reply = ReportWriteReply::Error;
        assert!(compare_stream_model(&proof, &reads, &writes, &bad).is_err());
    }
}
