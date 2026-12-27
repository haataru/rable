//! Actual emitted, mode-0400 same-image report comparisons. No host files
//! used as input or generated ELF invocation. All acquisition and stdout
//! schedules are values for the private CPU model.
use super::*;
use rable_logic::file_fold::{VerifiedFileFoldReport, verify_fixed_file_fold_report};
use rable_mir::pure_file_fold::lower_report_standalone;
use rable_semantics::{
    FileClosePolicy, FileFoldReportFrame, FileOpenPolicy, FileValidatorPolicy, FileValidatorRead,
    OpenFailure, ReportWriteReply,
    bounded_file_report_reference::WriteReply,
    file_validator_reference::{
        CloseResponse, OpenResponse, ReadResponse, ReleaseOutcome, ReserveOutcome, Schedule,
    },
    model_closed_file_fold_report_elf,
};

const FORMATTER: &str = r#"
struct Report{lo:u64,hi:u64,used:u64}
#[verified] #[total]
fn report_digit(check:u64)->u64 ensures{result<=9} {return check%10;}
#[verified] #[total]
fn fold_report(s:State)->Report {
    let lo:u64=2322221545502373235;
    let hi:u64=729628681037160496+report_digit(s.check);
    if s.count==0 {return new Report{lo:lo,hi:hi,used:0};}
    if s.count>256 {return new Report{lo:lo,hi:hi,used:9};}
    return new Report{lo:lo,hi:hi,used:16};
}
"#;

fn expected(data: &[u8]) -> ([u64; 3], Vec<u8>, u8) {
    let sum = data.iter().map(|&v| u64::from(v)).sum::<u64>() % 128;
    let mut bytes = *b"sum%10: 0 (ok) \n";
    bytes[8] += (sum % 10) as u8;
    let used = if data.is_empty() {
        0
    } else if data.len() > 256 {
        9
    } else {
        16
    };
    let lo = u64::from_le_bytes(bytes[..8].try_into().unwrap());
    let hi = u64::from_le_bytes(bytes[8..].try_into().unwrap());
    ([lo, hi, used as u64], bytes[..used].to_vec(), sum as u8)
}

fn check(
    proof: &VerifiedFileFoldReport,
    image: &[u8],
    frame: &FileFoldReportFrame,
    policy: FileValidatorPolicy<'_>,
    writes: &[ReportWriteReply],
    data: Option<&[u8]>,
) -> u8 {
    let reads = policy
        .reads
        .iter()
        .map(|r| match r {
            FileValidatorRead::Data(b) => ReadResponse::Data(b),
            FileValidatorRead::Eof => ReadResponse::Eof,
            FileValidatorRead::Error => ReadResponse::Error,
        })
        .collect::<Vec<_>>();
    let reserve = |cap| {
        if cap <= policy.allow_mmap_at_most {
            ReserveOutcome::Available
        } else {
            ReserveOutcome::Denied
        }
    };
    let schedule = Schedule {
        path_reserve: reserve(9),
        main_reserve: reserve(policy.max_bytes),
        probe_reserve: reserve(1),
        open: match policy.open {
            FileOpenPolicy::Opened => OpenResponse::Opened,
            FileOpenPolicy::Deny(_) => OpenResponse::Denied,
        },
        reads: &reads,
        close: match policy.close {
            FileClosePolicy::Closed => CloseResponse::Closed,
            FileClosePolicy::Error => CloseResponse::Error,
        },
        release: ReleaseOutcome::Released,
    };
    let write_ref = writes
        .iter()
        .map(|r| match r {
            ReportWriteReply::Success => WriteReply::Progress(1),
            ReportWriteReply::ZeroProgress => WriteReply::ZeroProgress,
            ReportWriteReply::Error => WriteReply::Error,
        })
        .collect::<Vec<_>>();
    let reference = proof.interpret(schedule, &write_ref).unwrap();
    let actual =
        model_closed_file_fold_report_elf(image, 5_000_000, policy, frame, writes).unwrap();
    report_compare::compare_report(policy, &reference, &actual).unwrap();
    if let Some(data) = data {
        let (words, bytes, status) = expected(data);
        assert_eq!(actual.words, Some(words));
        assert_eq!(actual.fold.value, Some(status));
        let success = writes
            .iter()
            .take_while(|&&r| r == ReportWriteReply::Success)
            .count()
            .min(bytes.len());
        let attempted = if success < bytes.len() {
            success + 1
        } else {
            success
        };
        assert_eq!(
            actual.writes.iter().map(|w| w.byte).collect::<Vec<_>>(),
            bytes[..attempted]
        );
        assert_eq!(reference.delivered, bytes[..success]);
        assert_eq!(
            actual.fold.file.elf.exit,
            if success == bytes.len() { status } else { 136 }
        );
    } else {
        assert!(actual.words.is_none());
        assert!(actual.fold.value.is_none());
        assert!(actual.writes.is_empty());
        assert_eq!(actual.unused_writes, writes.len());
    }
    actual.fold.file.elf.exit
}

// Negative copies are exclusively in-memory model inputs. Replace the exact
// captured caller's direct call with NOPs: a skipped formatter or skipped
// writer must not be accepted as completed output.
fn without_call(image: &[u8], site: u32) -> Vec<u8> {
    use cranelift_object::object::{Object, ObjectSection, ObjectSymbol, read::elf::ElfFile64};
    let obj = ElfFile64::<cranelift_object::object::Endianness>::parse(image).unwrap();
    let main = obj
        .symbols()
        .find(|s| s.name() == Ok("rable_main"))
        .unwrap();
    assert!(u64::from(site) + 5 <= main.size());
    let section = obj.section_by_index(main.section_index().unwrap()).unwrap();
    let (offset, section_len) = section.file_range().unwrap();
    let sub = main.address().checked_sub(section.address()).unwrap() + u64::from(site);
    assert!(sub + 5 <= section_len);
    let at = (offset + sub) as usize;
    assert_eq!(image[at], 0xe8);
    let mut skipped = image.to_vec();
    skipped[at..at + 5].fill(0x90);
    skipped
}

#[test]
fn bounded_file_fold_private_emitted_report_same_image_all_write_positions() {
    let source = format!("{}\n{FORMATTER}", model_cases::SOURCE);
    let pure = lower_report_standalone(&rable_syntax::parse(&source).unwrap()).unwrap();
    for limit in [0u64, 17, 257, 4096] {
        let proof = verify_fixed_file_fold_report(&pure, limit).unwrap();
        let (image, frame) = object::report_image(&proof).unwrap();
        let data = (0..limit)
            .map(|i| (i.wrapping_mul(31).wrapping_add(127) % 256) as u8)
            .collect::<Vec<_>>();
        let mut reads = data
            .chunks(37)
            .map(FileValidatorRead::Data)
            .collect::<Vec<_>>();
        reads.push(FileValidatorRead::Eof);
        let policy = FileValidatorPolicy {
            max_bytes: limit,
            open: FileOpenPolicy::Opened,
            reads: &reads,
            close: FileClosePolicy::Closed,
            allow_mmap_at_most: 4096,
        };
        let (_, expected_bytes, _) = expected(&data);
        let n = expected_bytes.len();
        let mut full = vec![ReportWriteReply::Success; n];
        // Unused prefix response remains unused on empty or complete output.
        full.push(ReportWriteReply::Error);
        check(&proof, &image, &frame, policy, &full, Some(&data));
        if limit == 17 {
            for i in 0..n {
                for terminal in [ReportWriteReply::ZeroProgress, ReportWriteReply::Error] {
                    let mut writes = vec![ReportWriteReply::Success; i];
                    writes.extend([terminal, ReportWriteReply::Success]);
                    check(&proof, &image, &frame, policy, &writes, Some(&data));
                }
            }
            // Short, incomplete file input is a distinct valid acquisition.
            let short = &data[..7];
            let fragmented = [
                FileValidatorRead::Data(&short[..3]),
                FileValidatorRead::Data(&short[3..]),
                FileValidatorRead::Eof,
            ];
            check(
                &proof,
                &image,
                &frame,
                FileValidatorPolicy {
                    reads: &fragmented,
                    ..policy
                },
                &full,
                Some(short),
            );
            // No formatter/byte-write on any transport error, including close
            // precedence after the full read or probe overflow.
            let error = [FileValidatorRead::Error];
            let probe_error = [FileValidatorRead::Data(&data), FileValidatorRead::Error];
            let overflow = [
                FileValidatorRead::Data(&data),
                FileValidatorRead::Data(&[77]),
            ];
            for read_err in [&error[..], &probe_error[..], &overflow[..]] {
                for close in [FileClosePolicy::Closed, FileClosePolicy::Error] {
                    check(
                        &proof,
                        &image,
                        &frame,
                        FileValidatorPolicy {
                            reads: read_err,
                            close,
                            ..policy
                        },
                        &full,
                        None,
                    );
                }
            }
            check(
                &proof,
                &image,
                &frame,
                FileValidatorPolicy {
                    close: FileClosePolicy::Error,
                    ..policy
                },
                &full,
                None,
            );
            for why in OpenFailure::ALL {
                check(
                    &proof,
                    &image,
                    &frame,
                    FileValidatorPolicy {
                        open: FileOpenPolicy::Deny(why),
                        ..policy
                    },
                    &full,
                    None,
                );
            }
            for cap in [0, 9] {
                check(
                    &proof,
                    &image,
                    &frame,
                    FileValidatorPolicy {
                        allow_mmap_at_most: cap,
                        ..policy
                    },
                    &full,
                    None,
                );
            }
            // Missing output response is inconclusive, never an application
            // status. The exact model is not authorized by synthetic reports.
            assert!(
                model_closed_file_fold_report_elf(&image, 5_000_000, policy, &frame, &[]).is_err()
            );
            let mut changed = frame.clone();
            changed.formatter_site = frame.write_site;
            assert!(
                model_closed_file_fold_report_elf(&image, 5_000_000, policy, &changed, &full)
                    .is_err()
            );
            for site in [frame.formatter_site, frame.write_site] {
                let skipped = without_call(&image, site);
                assert!(
                    model_closed_file_fold_report_elf(&skipped, 5_000_000, policy, &frame, &full)
                        .is_err()
                );
            }
        }
    }
}

#[path = "file_fold_report_physical.rs"]
mod physical;
