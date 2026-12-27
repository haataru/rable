//! Actual ordinary verified source composed with independent abstract file
//! acquisition and chunk traversal. No generated code or host file I/O.
use rable_logic::{
    Verdict,
    file_fold::{FileFoldProofError, VerifiedFileFold, verify_file_fold},
};
use rable_mir::{
    file_validator::FileValidatorPlan,
    pure_file_fold::{PureFileFold, lower_standalone},
};
use rable_semantics::{
    Value,
    bounded_file_fold_reference::{self as reference, Completion, Stage, Transport},
    file_validator_reference::{
        CloseResponse, OpenResponse, ReadResponse, ReleaseOutcome, ReserveOutcome, Schedule,
    },
};

const SOURCE: &str = r#"
struct State { count:u64, check:u64 }

#[verified] #[total]
fn add_word(start:u64, word:u64, used:u64)->u64
    requires{start<=127}
    requires{used<=8}
    ensures{result<=127}
{
    let mut sum:u64=start;
    let mut value:u64=word;
    for i:u64 in 0..used invariant{sum<=127} {
        sum=(sum+value%256)%128;
        value=value/256;
    }
    return sum;
}

#[verified] #[total]
fn fold_init()->State {
    return new State{count:0,check:0};
}

#[verified] #[total]
fn fold_step(s:State,lo:u64,hi:u64,used:u64)->State
    requires{s.count<=4096}
    requires{s.check<=127}
    requires{used>=1 && used<=16}
{
    let mut count:u64=s.count+used;
    if count>4096 {count=4096;}
    let mut sum:u64=s.check;
    if used<=8 {
        sum=add_word(sum,lo,used);
    } else {
        sum=add_word(sum,lo,8);
        sum=add_word(sum,hi,used-8);
    }
    return new State{count:count,check:sum};
}

#[verified] #[total]
fn fold_finish(last:State)->u8
    requires{last.check<=127}
    ensures{result<=127}
{
    return cast::<u8>(last.check);
}
"#;

fn pure(source: &str) -> PureFileFold {
    lower_standalone(&rable_syntax::parse(source).unwrap()).unwrap()
}
fn plan(n: u64) -> FileValidatorPlan {
    FileValidatorPlan::canonical(reference::FIXED_PATH, n).unwrap()
}
fn proof(n: u64) -> VerifiedFileFold {
    verify_file_fold(&pure(SOURCE), &plan(n)).expect("source fold proof")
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

fn assert_literal(file: &[u8], report: &rable_logic::file_fold::FileFoldReport) {
    let count = file.len() as u64;
    let check = file.iter().map(|&b| u64::from(b)).sum::<u64>() % 128;
    assert_eq!(report.completion, Completion::Application(check as u8));
    let initial = report.initial.as_ref().unwrap();
    let final_state = report.final_state.as_ref().unwrap();
    assert_eq!(initial.fields(), &[Value::U64(0), Value::U64(0)]);
    assert_eq!(
        final_state.fields(),
        &[Value::U64(count), Value::U64(check)]
    );
    assert_eq!(initial.nominal(), final_state.nominal());
    assert_eq!(report.transitions.len(), file.len().div_ceil(16));
    let mut n = 0u64;
    let mut sum = 0u64;
    for (chunk, expected) in report.transitions.iter().zip(file.chunks(16)) {
        let mut words = [0u64; 2];
        for (i, &byte) in expected.iter().enumerate() {
            words[i / 8] |= u64::from(byte) << ((i % 8) * 8);
        }
        assert_eq!(chunk.chunk.offset, n);
        assert_eq!(chunk.chunk.used, expected.len() as u64);
        assert_eq!([chunk.chunk.lo, chunk.chunk.hi], words);
        assert_eq!(chunk.before.fields(), &[Value::U64(n), Value::U64(sum)]);
        n += expected.len() as u64;
        sum = (sum + expected.iter().map(|&b| u64::from(b)).sum::<u64>()) % 128;
        assert_eq!(chunk.after.fields(), &[Value::U64(n), Value::U64(sum)]);
        assert_eq!(chunk.after.nominal(), initial.nominal());
    }
    assert_eq!(report.attempted.len(), report.transitions.len() + 2);
    assert_eq!(report.attempted.first(), Some(&Stage::Init));
    assert_eq!(report.attempted.last(), Some(&Stage::Finish));
}

#[test]
fn actual_ordinary_fold_counts_and_checksums_every_binary_byte() {
    let proof = proof(4096);
    assert_eq!(proof.acquisition().max_read_requests(), 4097);
    assert!(
        proof
            .findings()
            .iter()
            .all(|finding| finding.verdict == Verdict::Proved)
    );
    let entries = proof.checked_entries().unwrap();
    assert_ne!(entries.step.name, entries.original_step.name);
    assert_ne!(entries.finish.name, entries.original_finish.name);
    let bytes: Vec<u8> = (0..4096).map(|i| ((i * 19 + 211) % 256) as u8).collect();
    for length in [0, 1, 15, 16, 17, 257, 4096] {
        let file = &bytes[..length];
        let mut reads: Vec<_> = file.chunks(71).map(ReadResponse::Data).collect();
        reads.push(ReadResponse::Eof);
        let one = proof.interpret(schedule(&reads)).unwrap();
        assert_literal(file, &one);
        let mut fragmented: Vec<_> = file.chunks(3).map(ReadResponse::Data).collect();
        fragmented.push(ReadResponse::Eof);
        let many = proof.interpret(schedule(&fragmented)).unwrap();
        assert_literal(file, &many);
        assert_eq!(one.initial, many.initial);
        assert_eq!(one.transitions, many.transitions);
        assert_eq!(one.final_state, many.final_state);
        assert_eq!(one.completion, many.completion);
    }
}

#[test]
fn exact_zero_bound_and_transport_failures_do_not_invoke_actual_source() {
    let proof_zero = proof(0);
    let empty = proof_zero
        .interpret(schedule(&[ReadResponse::Eof]))
        .unwrap();
    assert_literal(&[], &empty);
    assert_eq!(empty.attempted, [Stage::Init, Stage::Finish]);
    let too_long = proof_zero
        .interpret(schedule(&[ReadResponse::Data(&[255])]))
        .unwrap();
    assert_eq!(
        too_long.completion,
        Completion::Transport(Transport::TooLong)
    );
    assert!(too_long.attempted.is_empty());
    let proof = proof(17);
    let bytes = [42; 17];
    let full = [ReadResponse::Data(&bytes), ReadResponse::Eof];
    let probe_data = [ReadResponse::Data(&bytes), ReadResponse::Data(&[7])];
    let short_error = [ReadResponse::Data(&[1, 2]), ReadResponse::Error];
    for (s, expected) in [
        (
            Schedule {
                path_reserve: ReserveOutcome::Denied,
                ..schedule(&full)
            },
            Transport::AllocationDenied,
        ),
        (
            Schedule {
                open: OpenResponse::Denied,
                ..schedule(&full)
            },
            Transport::OpenDenied,
        ),
        (
            Schedule {
                main_reserve: ReserveOutcome::Denied,
                ..schedule(&full)
            },
            Transport::AllocationDenied,
        ),
        (
            Schedule {
                probe_reserve: ReserveOutcome::Denied,
                ..schedule(&full)
            },
            Transport::AllocationDenied,
        ),
        (schedule(&probe_data), Transport::TooLong),
        (schedule(&short_error), Transport::ReadError),
        (
            Schedule {
                close: CloseResponse::Error,
                ..schedule(&full)
            },
            Transport::CloseError,
        ),
    ] {
        let r = proof.interpret(s).unwrap();
        assert_eq!(r.completion, Completion::Transport(expected));
        assert!(r.initial.is_none() && r.final_state.is_none());
        assert!(r.transitions.is_empty() && r.attempted.is_empty());
    }
    let missing = proof
        .interpret(schedule(&[ReadResponse::Data(&bytes)]))
        .unwrap();
    assert!(matches!(
        missing.completion,
        Completion::AcquisitionIncomplete(_)
    ));
    assert!(missing.attempted.is_empty());
    let malformed = proof
        .interpret(schedule(&[ReadResponse::Data(&[])]))
        .unwrap();
    assert!(matches!(
        malformed.completion,
        Completion::AcquisitionFault(_)
    ));
    assert!(malformed.attempted.is_empty());
}

#[test]
fn false_induction_and_unproved_actual_call_contracts_issue_no_token() {
    for source in [
        SOURCE.replace("count:0,check:0", "count:4097,check:0"),
        SOURCE.replace("count:count,check:sum", "count:4097,check:sum"),
        SOURCE.replace(
            "requires{used>=1 && used<=16}",
            "requires{used>=1 && used<=16}\nrequires{s.count==0 || used==1}",
        ),
        SOURCE.replace(
            "requires{last.check<=127}",
            "requires{last.check<=127}\nrequires{last.count==0}",
        ),
        SOURCE.replace("return cast::<u8>(last.check);", "return 255;"),
        format!("{SOURCE}\n#[verified] #[total] fn unused()->u8 ensures{{result==0}}{{return 1;}}"),
    ] {
        assert_ne!(source, SOURCE);
        match verify_file_fold(&pure(&source), &plan(17)) {
            Err(FileFoldProofError::Ordinary(findings)) => {
                assert!(
                    findings
                        .iter()
                        .any(|finding| finding.verdict != Verdict::Proved)
                );
            }
            other => panic!("missing ordinary rejection: {other:?}"),
        }
    }
}

#[test]
fn acquisition_scope_and_actual_graph_are_checked_before_composition() {
    let pure = pure(SOURCE);
    let wrong = FileValidatorPlan::canonical(b"other.txt", 17).unwrap();
    assert!(matches!(
        verify_file_fold(&pure, &wrong),
        Err(FileFoldProofError::Shape(_))
    ));
    let mut changed = plan(17);
    changed.limit = 4097;
    assert!(matches!(
        verify_file_fold(&pure, &changed),
        Err(FileFoldProofError::Shape(_))
    ));
    let mut changed = plan(17);
    changed.blocks.pop();
    assert!(matches!(
        verify_file_fold(&pure, &changed),
        Err(FileFoldProofError::Acquisition(_))
    ));
}

#[test]
fn exact_eight_scalar_nominal_state_and_nonzero_high_lane() {
    let source = r#"
struct Wide { a:i8,b:i16,c:i32,d:i64,e:u8,f:u16,n:u64,flag:bool }
#[verified] #[total] fn fold_init()->Wide {
    return new Wide{a:-128,b:-32768,c:-2147483648,d:-9223372036854775808,e:17,f:65535,n:0,flag:true};
}
#[verified] #[total] fn fold_step(s:Wide,lo:u64,hi:u64,used:u64)->Wide
    requires{s.n<=4096}
    requires{s.e<=127}
    requires{s.flag==true}
    requires{used>=1 && used<=16}
{
    let mut n:u64=s.n+used;
    if n>4096 {n=4096;}
    return new Wide{a:s.a,b:s.b,c:s.c,d:s.d,e:s.e,f:s.f,n:n,flag:s.flag};
}
#[verified] #[total] fn fold_finish(last:Wide)->u8
    requires{last.e<=127}
    ensures{result<=127}
{return last.e;}
"#;
    let proof = verify_file_fold(&pure(source), &plan(17)).unwrap();
    let data = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 255];
    let report = proof
        .interpret(schedule(&[ReadResponse::Data(&data), ReadResponse::Eof]))
        .unwrap();
    assert_eq!(report.completion, Completion::Application(17));
    assert_eq!(report.transitions[0].chunk.hi, 0x100f0e0d0c0b0a09);
    assert_eq!(report.transitions[1].chunk.lo, 255);
    assert_eq!(report.transitions[1].chunk.hi, 0);
    assert_eq!(
        report.final_state.unwrap().fields(),
        &[
            Value::I8(i8::MIN),
            Value::I16(i16::MIN),
            Value::I32(i32::MIN),
            Value::I64(i64::MIN),
            Value::U8(17),
            Value::U16(u16::MAX),
            Value::U64(17),
            Value::Bool(true),
        ]
    );
}

#[test]
fn private_file_fold_abi_binds_exact_closure_and_aligned_snapshot_bounds() {
    use rable_mir::Ty;
    let with_dead = format!(
        "{SOURCE}\n#[verified] #[total] fn unused(n:u8)->u8 ensures{{result==n}}{{return n;}}"
    );
    let pure = pure(&with_dead);
    for n in [0u64, 1, 16, 17, 4096] {
        let p = verify_file_fold(&pure, &plan(n)).unwrap();
        let abi = p.private_abi().unwrap();
        let entries = abi.entries();
        let roots = abi.roots();
        assert_eq!(abi.program().functions.get(roots.init), Some(entries.init));
        assert_eq!(abi.program().functions.get(roots.step), Some(entries.step));
        assert_eq!(
            abi.program().functions.get(roots.finish),
            Some(entries.finish)
        );
        assert_ne!(roots.init, roots.step);
        assert_ne!(roots.step, roots.finish);
        assert_ne!(roots.init, roots.finish);
        assert_eq!(
            abi.state_fields(),
            &[("count".into(), Ty::U64), ("check".into(), Ty::U64)]
        );
        assert_eq!(abi.init_argument_words(), 1);
        assert_eq!(abi.step_argument_words(), 6);
        assert_eq!(abi.state_result_words(), 2);
        assert_eq!(abi.finish_argument_words(), 2);
        assert_eq!(abi.finish_result_words(), 1);
        let scratch = abi.scratch();
        let aligned = (n as u32).div_ceil(8) * 8;
        assert_eq!(scratch.snapshot_bytes, n as u32);
        assert_eq!(scratch.snapshot_storage_bytes, aligned);
        assert_eq!(scratch.committed_offset, aligned);
        assert_eq!(scratch.proposal_offset, aligned + 16);
        assert_eq!(scratch.slot_bytes, aligned + 32);
        assert_eq!(scratch.state_words, 2);
        let bounds = abi.bounds();
        assert_eq!(bounds.max_file_reads, n + 1);
        assert_eq!(bounds.max_snapshot_reads, n);
        assert_eq!(bounds.max_chunks, n.div_ceil(16));
        assert_eq!(bounds.max_helper_calls, n.div_ceil(16) + 2);
        assert_eq!(bounds.max_positive_allocations, if n == 0 { 2 } else { 3 });
        for f in [
            entries.init,
            entries.step,
            entries.finish,
            entries.original_step,
            entries.original_finish,
        ] {
            assert!(abi.reachable_function(&f.name));
        }
        assert!(abi.reachable_function("add_word"));
        assert!(!abi.reachable_function("unused"));
        assert!(!abi.check_proved("unused", 0));
        assert!(!abi.block_unreachable("unused", 0));
        assert!(!abi.check_proved(&entries.step.name, u32::MAX));
    }
}

#[test]
fn private_file_fold_abi_maximum_snapshot_and_state_are_disjoint() {
    let source = r#"
struct Wide { a:i8,b:i16,c:i32,d:i64,e:u8,f:u16,g:u64,h:bool }
#[verified] #[total] fn fold_init()->Wide {
    return new Wide{a:-128,b:-32768,c:-2147483648,d:-9223372036854775808,e:17,f:65535,g:0,h:true};
}
#[verified] #[total] fn fold_step(s:Wide,lo:u64,hi:u64,used:u64)->Wide
    requires{s.e<=127}
    requires{used>=1 && used<=16}
{return s;}
#[verified] #[total] fn fold_finish(last:Wide)->u8
    requires{last.e<=127}
    ensures{result<=127}
{return last.e;}
"#;
    let proof = verify_file_fold(&pure(source), &plan(4096)).unwrap();
    let abi = proof.private_abi().unwrap();
    let scratch = abi.scratch();
    assert_eq!(scratch.snapshot_bytes, 4096);
    assert_eq!(scratch.committed_offset, 4096);
    assert_eq!(scratch.proposal_offset, 4160);
    assert_eq!(scratch.slot_bytes, 4224);
    assert_eq!(
        scratch.slot_bytes,
        rable_logic::file_fold::MAX_FOLD_EXPLICIT_SLOT_BYTES
    );
    assert_eq!(abi.init_argument_words(), 1);
    assert_eq!(abi.step_argument_words(), 12);
    assert_eq!(abi.state_result_words(), 8);
    assert_eq!(abi.finish_argument_words(), 8);
    assert_eq!(abi.bounds().max_chunks, 256);
    assert_eq!(abi.bounds().max_snapshot_reads, 4096);
    assert_eq!(abi.bounds().max_helper_calls, 258);
}
