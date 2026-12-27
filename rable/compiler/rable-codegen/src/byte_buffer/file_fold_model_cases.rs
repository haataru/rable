//! Same bytes compared against verified MIR, independent acquisition and
//! literal arithmetic, with no executable permission or process launch.
use super::*;
use rable_logic::file_fold::{CopyFileFoldState, verify_file_fold};
use rable_mir::pure_file_fold::lower_standalone;
use rable_semantics::{
    FileClosePolicy, FileFoldFrame, FileOpenOutcome, FileOpenPolicy, FileValidatorPolicy,
    FileValidatorRead, FileValidatorReadRole, FileValidatorResponseKind, OpenFailure, Value,
    bounded_file_fold_reference::{Completion, Stage, Transport},
    file_validator_reference::{
        CloseResponse, CloseStatus, LiveResources, OpenOutcome, OpenResponse, ReadResponse, Region,
        ReleaseOutcome, ReserveOutcome, Schedule,
    },
    model_closed_file_fold_elf,
};
pub(super) const SOURCE: &str = r#"
struct State {count:u64, check:u64, tag:i8, small:i16, medium:i32, wide:i64, top:u32, flag:bool}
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
    return new State {count:0,check:0,tag:-128,small:-32768,medium:-2147483648,
        wide:-9223372036854775808,top:4294967295,flag:true};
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
    return new State {count:count,check:sum,tag:s.tag,small:s.small,medium:s.medium,
        wide:s.wide,top:s.top,flag:!s.flag};
}
#[verified] #[total]
fn fold_finish(last:State)->u8
    requires{last.check<=127}
    ensures{result<=127}
{
    return cast::<u8>(last.check);
}
"#;

fn words(state: &CopyFileFoldState) -> Vec<u64> {
    state
        .fields()
        .iter()
        .map(|value| match value {
            Value::U64(v) => *v,
            Value::U32(v) => u64::from(*v),
            Value::U16(v) => u64::from(*v),
            Value::U8(v) => u64::from(*v),
            Value::I64(v) => *v as u64,
            Value::I32(v) => i64::from(*v) as u64,
            Value::I16(v) => i64::from(*v) as u64,
            Value::I8(v) => i64::from(*v) as u64,
            Value::Bool(v) => u64::from(*v),
            other => panic!("unsupported fold word {other:?}"),
        })
        .collect()
}
fn literal_state(bytes: &[u8], chunks: usize) -> Vec<u64> {
    vec![
        bytes.len() as u64,
        bytes.iter().map(|b| u64::from(*b)).sum::<u64>() % 128,
        i64::from(i8::MIN) as u64,
        i64::from(i16::MIN) as u64,
        i64::from(i32::MIN) as u64,
        i64::MIN as u64,
        u64::from(u32::MAX),
        u64::from(chunks.is_multiple_of(2)),
    ]
}
fn compare(
    proof: &VerifiedFileFold,
    image: &[u8],
    frame: &FileFoldFrame,
    p: FileValidatorPolicy<'_>,
    expected: Result<&[u8], Transport>,
) {
    let reads = p
        .reads
        .iter()
        .map(|r| match r {
            FileValidatorRead::Data(b) => ReadResponse::Data(b),
            FileValidatorRead::Eof => ReadResponse::Eof,
            FileValidatorRead::Error => ReadResponse::Error,
        })
        .collect::<Vec<_>>();
    let reserve = |cap| {
        if cap <= p.allow_mmap_at_most {
            ReserveOutcome::Available
        } else {
            ReserveOutcome::Denied
        }
    };
    let schedule = Schedule {
        path_reserve: reserve(9),
        main_reserve: reserve(p.max_bytes),
        probe_reserve: reserve(1),
        open: match p.open {
            FileOpenPolicy::Opened => OpenResponse::Opened,
            FileOpenPolicy::Deny(_) => OpenResponse::Denied,
        },
        reads: &reads,
        close: match p.close {
            FileClosePolicy::Closed => CloseResponse::Closed,
            FileClosePolicy::Error => CloseResponse::Error,
        },
        release: ReleaseOutcome::Released,
    };
    let reference = proof.interpret(schedule).unwrap();
    let actual = model_closed_file_fold_elf(image, 5_000_000, p, frame).unwrap_or_else(|e| {
        panic!(
            "fold observation N={} reads={} expected={:?}: {e}",
            p.max_bytes,
            p.reads.len(),
            expected.as_ref().map(|b| b.len())
        )
    });
    assert_eq!(
        reference.acquisition.live_resources,
        LiveResources {
            path: false,
            main: false,
            probe: false,
            files: 0
        }
    );
    assert_eq!(
        actual.file.close,
        reference.acquisition.close.map(|c| match c {
            CloseStatus::Closed => FileClosePolicy::Closed,
            CloseStatus::Error => FileClosePolicy::Error,
        })
    );
    match (&reference.acquisition.open, &actual.file.open) {
        (None, None) => (),
        (Some(r), Some(a)) => {
            assert_eq!(r.path, a.path);
            assert_eq!(
                a.outcome,
                match (r.outcome, p.open) {
                    (OpenOutcome::Opened, FileOpenPolicy::Opened) => FileOpenOutcome::Opened,
                    (OpenOutcome::Denied, FileOpenPolicy::Deny(stage)) =>
                        FileOpenOutcome::Denied(stage),
                    _ => panic!("file fold inconsistent reference open"),
                }
            );
        }
        _ => panic!("file fold open occurrence differs"),
    }
    assert_eq!(actual.file.reads.len(), reference.acquisition.reads.len());
    assert_eq!(
        actual.file.reads_consumed,
        reference.acquisition.reads.len()
    );
    assert_eq!(
        actual.file.unused_reads,
        p.reads.len() - reference.acquisition.reads.len()
    );
    let mut main = Vec::new();
    let mut probe = Vec::new();
    for (got, want) in actual.file.reads.iter().zip(&reference.acquisition.reads) {
        let prefix = match want.region {
            Region::Main => {
                assert_eq!(got.role, FileValidatorReadRole::Main);
                &mut main
            }
            Region::Probe => {
                assert_eq!(got.role, FileValidatorReadRole::Probe);
                &mut probe
            }
        };
        assert_eq!(got.offset, prefix.len() as u64);
        assert_eq!(got.requested, want.requested);
        assert_eq!(got.actual, want.actual);
        assert_eq!(
            got.response,
            match want.status {
                0 => FileValidatorResponseKind::Data,
                1 => FileValidatorResponseKind::Eof,
                2 => FileValidatorResponseKind::Error,
                _ => panic!("unexpected read status"),
            }
        );
        prefix.extend_from_slice(&want.bytes);
        assert_eq!(got.prefix_after.as_slice(), prefix.as_slice());
    }
    match expected {
        Ok(content) => {
            let sum = content.iter().map(|b| u64::from(*b)).sum::<u64>() % 128;
            assert_eq!(actual.file.elf.exit_arg, sum);
            assert_eq!(actual.file.elf.exit, sum as u8);
            assert_eq!(actual.value, Some(sum as u8));
            assert_eq!(reference.completion, Completion::Application(sum as u8));
            assert_eq!(actual.snapshot, content);
            assert_eq!(actual.initial, Some(literal_state(&[], 0)));
            assert_eq!(reference.initial.as_ref().map(words), actual.initial);
            let chunks = content.chunks(16);
            assert_eq!(reference.transitions.len(), chunks.len());
            assert_eq!(actual.steps.len(), chunks.len());
            for (index, ((step, reference_step), chunk)) in actual
                .steps
                .iter()
                .zip(&reference.transitions)
                .zip(chunks)
                .enumerate()
            {
                let offset = index * 16;
                let mut padded = [0u8; 16];
                padded[..chunk.len()].copy_from_slice(chunk);
                let lo = u64::from_le_bytes(padded[..8].try_into().unwrap());
                let hi = u64::from_le_bytes(padded[8..].try_into().unwrap());
                assert_eq!(
                    (step.offset, step.lo, step.hi, step.used),
                    (offset, lo, hi, chunk.len() as u64)
                );
                assert_eq!(
                    (step.offset as u64, step.lo, step.hi, step.used),
                    (
                        reference_step.chunk.offset,
                        reference_step.chunk.lo,
                        reference_step.chunk.hi,
                        reference_step.chunk.used
                    )
                );
                assert_eq!(step.before, literal_state(&content[..offset], index));
                assert_eq!(
                    step.after,
                    literal_state(&content[..offset + chunk.len()], index + 1)
                );
                assert_eq!(step.before, words(&reference_step.before));
                assert_eq!(step.after, words(&reference_step.after));
            }
            assert_eq!(
                actual.final_state,
                Some(literal_state(content, actual.steps.len()))
            );
            assert_eq!(
                reference.final_state.as_ref().map(words),
                actual.final_state
            );
            let mut attempted = vec![Stage::Init];
            attempted.extend(actual.steps.iter().map(|s| Stage::Step {
                offset: s.offset as u64,
            }));
            attempted.push(Stage::Finish);
            assert_eq!(reference.attempted, attempted);
        }
        Err(transport) => {
            assert_eq!(reference.completion, Completion::Transport(transport));
            assert_eq!(actual.file.elf.exit_arg, u64::from(transport.code()));
            assert_eq!(actual.file.elf.exit, transport.code());
            assert!(
                reference.attempted.is_empty()
                    && reference.initial.is_none()
                    && reference.transitions.is_empty()
                    && reference.final_state.is_none()
            );
            assert!(
                actual.snapshot.is_empty()
                    && actual.initial.is_none()
                    && actual.steps.is_empty()
                    && actual.final_state.is_none()
                    && actual.value.is_none()
            );
        }
    }
}
fn policy<'a>(n: u64, reads: &'a [FileValidatorRead<'a>]) -> FileValidatorPolicy<'a> {
    FileValidatorPolicy {
        max_bytes: n,
        open: FileOpenPolicy::Opened,
        reads,
        close: FileClosePolicy::Closed,
        allow_mmap_at_most: 4096,
    }
}

#[test]
fn bounded_file_fold_private_same_image_source_reference_and_decoded_machine() {
    let pure = lower_standalone(&rable_syntax::parse(SOURCE).unwrap()).unwrap();
    let mut cases = 0;
    for n in [0u64, 17, 257, 4096] {
        let plan = FileValidatorPlan::canonical(file_acquisition_lower::PATH, n).unwrap();
        let proof = verify_file_fold(&pure, &plan).unwrap();
        let (image, frame) = object::image(&proof).unwrap();
        let frame = FileFoldFrame {
            frame_size: frame.frame_size,
            slot_offset: frame.slot_offset,
            state_types: frame.state_types,
            read_site: frame.read_site,
            init_site: frame.init_site,
            step_site: frame.step_site,
            finish_site: frame.finish_site,
        };
        let empty = [FileValidatorRead::Eof];
        compare(&proof, &image, &frame, policy(n, &empty), Ok(&[]));
        cases += 1;
        let data = (0..n)
            .map(|i| (i.wrapping_mul(173).wrapping_add(255)) as u8)
            .collect::<Vec<_>>();
        let mut oversize = Vec::new();
        if !data.is_empty() {
            oversize.push(FileValidatorRead::Data(&data));
        }
        oversize.push(FileValidatorRead::Data(&[255]));
        compare(
            &proof,
            &image,
            &frame,
            policy(n, &oversize),
            Err(Transport::TooLong),
        );
        cases += 1;
        for len in [n as usize, n.saturating_sub(1) as usize] {
            for part in [4096usize, 7] {
                let mut reads = data[..len]
                    .chunks(part)
                    .map(FileValidatorRead::Data)
                    .collect::<Vec<_>>();
                reads.push(FileValidatorRead::Eof);
                compare(&proof, &image, &frame, policy(n, &reads), Ok(&data[..len]));
                cases += 1;
                // Consuming close denial must suppress both snapshot and pure calls.
                let mut denied = policy(n, &reads);
                denied.close = FileClosePolicy::Error;
                compare(&proof, &image, &frame, denied, Err(Transport::CloseError));
                cases += 1;
            }
        }
        let mut bad = Vec::new();
        if n > 1 {
            bad.push(FileValidatorRead::Data(&data[..1]));
        }
        bad.push(FileValidatorRead::Error);
        compare(
            &proof,
            &image,
            &frame,
            policy(n, &bad),
            Err(Transport::ReadError),
        );
        cases += 1;
        let mut probe_error = oversize.clone();
        *probe_error.last_mut().unwrap() = FileValidatorRead::Error;
        compare(
            &proof,
            &image,
            &frame,
            policy(n, &probe_error),
            Err(Transport::ReadError),
        );
        cases += 1;
        for reads in [&bad, &oversize] {
            let mut denied = policy(n, reads);
            denied.close = FileClosePolicy::Error;
            compare(&proof, &image, &frame, denied, Err(Transport::CloseError));
            cases += 1;
        }
        let mut unopened = policy(n, &[]);
        unopened.open = FileOpenPolicy::Deny(OpenFailure::ProbeOpen);
        compare(&proof, &image, &frame, unopened, Err(Transport::OpenDenied));
        cases += 1;
        let mut alloc = policy(n, &[]);
        alloc.allow_mmap_at_most = 0;
        compare(
            &proof,
            &image,
            &frame,
            alloc,
            Err(Transport::AllocationDenied),
        );
        cases += 1;
        if n > 9 {
            alloc.allow_mmap_at_most = 9;
            compare(
                &proof,
                &image,
                &frame,
                alloc,
                Err(Transport::AllocationDenied),
            );
            cases += 1;
        }
        // Incomplete and malformed read schedules are not application results.
        assert!(model_closed_file_fold_elf(&image, 5_000_000, policy(n, &[]), &frame).is_err());
        let malformed = vec![0u8; n.max(1) as usize + 1];
        for reads in [
            [FileValidatorRead::Data(&[])],
            [FileValidatorRead::Data(&malformed)],
        ] {
            assert!(
                model_closed_file_fold_elf(&image, 5_000_000, policy(n, &reads), &frame).is_err()
            );
        }
        if n > 0 {
            let mut wrong = frame.clone();
            wrong.step_site = wrong.step_site.map(|s| s + 1);
            let reads = [FileValidatorRead::Data(&data), FileValidatorRead::Eof];
            assert!(
                model_closed_file_fold_elf(&image, 5_000_000, policy(n, &reads), &wrong).is_err()
            );
        }
        let mut wrong = frame.clone();
        wrong.init_site = wrong.init_site.checked_add(1).unwrap();
        assert!(model_closed_file_fold_elf(&image, 5_000_000, policy(n, &empty), &wrong).is_err());
    }
    assert_eq!(cases, 67);
}

#[path = "file_fold_physical.rs"]
mod physical;
