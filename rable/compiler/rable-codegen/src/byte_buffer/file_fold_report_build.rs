//! Sampled model-only admission for the distinct fixed-file, pure report profile.
//! Generated code is not executed and the runtime input is not consulted.
use super::*;
use rable_logic::file_fold::{FileFoldOutputObservation, VerifiedFileFoldReport};
use rable_semantics::{
    FileClosePolicy, FileFoldReportObservation, FileOpenPolicy, FileValidatorPolicy,
    FileValidatorRead, OpenFailure, ReportWriteReply,
    bounded_file_fold_reference::Completion as FoldCompletion,
    bounded_file_report_reference::{Completion as ReportCompletion, WriteCompletion, WriteReply},
    file_validator_reference::{
        CloseResponse, Fault, Incomplete, OpenResponse, ReadResponse, ReleaseOutcome,
        ReserveOutcome, Schedule,
    },
    model_closed_file_fold_report_elf,
};

const MAX_FUEL: u64 = 5_000_000;
const MAX_AGGREGATE: u64 = 192_000_000;
const MAX_CASES: usize = 96;
// Three separately capped model-negative schedules (two if all sampled
// outputs are empty); reserve their upper fuel bound even when not needed.
const NEGATIVE_BUDGET: u64 = 3 * MAX_FUEL;
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FileFoldReportArtifact {
    pub limit: u64,
    pub modeled_application_cases: usize,
    pub modeled_transport_cases: usize,
    pub modeled_write_failure_cases: usize,
    pub modeled_negative_cases: usize,
    pub max_observed_output_bytes: usize,
    pub modeled_instructions: u64,
    pub modeled_exit_codes: Vec<u8>,
}
fn reference<'w>(
    proof: &VerifiedFileFoldReport,
    p: FileValidatorPolicy<'_>,
    writes: &'w [WriteReply],
) -> Result<FileFoldOutputObservation<'w>, String> {
    let abi = proof.private_abi()?;
    if abi.fold().acquisition().limit != p.max_bytes || p.allow_mmap_at_most > 4096 {
        return Err("file report sampled acquisition differs from proof".into());
    }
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
    proof
        .interpret(
            Schedule {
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
            },
            writes,
        )
        .map_err(|why| format!("file report independent interpretation: {why:?}"))
}
fn observe(
    c: &object::ReportOriginal<'_>,
    p: FileValidatorPolicy<'_>,
    writes: &[ReportWriteReply],
    fuel: u64,
) -> Result<FileFoldReportObservation, String> {
    c.check()?;
    if !(1..=MAX_FUEL).contains(&fuel) {
        return Err("file report fuel outside bounds".into());
    }
    let actual = model_closed_file_fold_report_elf(&c.image, fuel, p, &c.frame, writes);
    c.check()?;
    actual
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
fn exact_negative(
    c: &object::ReportOriginal<'_>,
    p: FileValidatorPolicy<'_>,
    writes: &[ReportWriteReply],
    expected: &str,
) -> Result<(), String> {
    let error = observe(c, p, writes, MAX_FUEL)
        .err()
        .ok_or("file report negative model accepted")?;
    let suffix = error
        .strip_prefix(expected)
        .and_then(|s| s.strip_prefix(" at 0x"))
        .and_then(|s| s.strip_suffix(" (Syscall)"));
    if error == expected
        || suffix.is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_hexdigit()))
    {
        Ok(())
    } else {
        Err(format!(
            "file report negative model failed for unintended reason: {error}"
        ))
    }
}

struct Ready<'p> {
    candidate: object::ReportOriginal<'p>,
    report: FileFoldReportArtifact,
}
impl<'p> Ready<'p> {
    fn new(candidate: object::ReportOriginal<'p>) -> Result<Self, String> {
        let c = &candidate;
        c.check()?;
        let n = c.proof.private_abi()?.fold().acquisition().limit;
        let mut report = FileFoldReportArtifact {
            limit: n,
            modeled_application_cases: 0,
            modeled_transport_cases: 0,
            modeled_write_failure_cases: 0,
            modeled_negative_cases: 0,
            max_observed_output_bytes: 0,
            modeled_instructions: 0,
            modeled_exit_codes: vec![],
        };
        let mut exits = BTreeSet::new();
        let data = (0..n)
            .map(|i| (i.wrapping_mul(173).wrapping_add(255)) as u8)
            .collect::<Vec<_>>();
        let mut run = |p: FileValidatorPolicy<'_>,
                       writes: &[ReportWriteReply]|
         -> Result<Option<usize>, String> {
            if report.modeled_application_cases
                + report.modeled_transport_cases
                + report.modeled_write_failure_cases
                >= MAX_CASES
            {
                return Err("file report corpus case budget".into());
            }
            let fuel = MAX_AGGREGATE
                .checked_sub(NEGATIVE_BUDGET + report.modeled_instructions)
                .ok_or("file report aggregate budget")?
                .min(MAX_FUEL);
            let ref_writes = writes
                .iter()
                .map(|w| match w {
                    ReportWriteReply::Success => WriteReply::Progress(1),
                    ReportWriteReply::ZeroProgress => WriteReply::ZeroProgress,
                    ReportWriteReply::Error => WriteReply::Error,
                })
                .collect::<Vec<_>>();
            let source = reference(c.proof, p, &ref_writes)?;
            let actual = observe(c, p, writes, fuel)?;
            report_compare::compare_report(p, &source, &actual)?;
            match source.completion {
                ReportCompletion::FoldStopped => report.modeled_transport_cases += 1,
                ReportCompletion::Write(WriteCompletion::Complete) => {
                    report.modeled_application_cases += 1
                }
                ReportCompletion::Write(
                    WriteCompletion::ZeroProgress | WriteCompletion::WriteError,
                ) => report.modeled_write_failure_cases += 1,
                _ => return Err("file report incomplete source history".into()),
            }
            let count = actual.fold.file.elf.instructions;
            if count == 0 || count > fuel {
                return Err("file report model instruction budget differs".into());
            }
            report.modeled_instructions += count;
            exits.insert(actual.fold.file.elf.exit);
            let length = actual.words.map(|w| w[2] as usize);
            if let Some(len) = length {
                report.max_observed_output_bytes = report.max_observed_output_bytes.max(len);
            }
            Ok(length)
        };
        let success = [ReportWriteReply::Success; 16];
        let mut longest = None::<(usize, Vec<u8>)>;
        // The entire retained corpus uses invented file bytes, never host I/O.
        for len in BTreeSet::from([
            0,
            1.min(n),
            15.min(n),
            16.min(n),
            17.min(n),
            257.min(n),
            n.saturating_sub(1),
            n,
        ]) {
            for partition in [4096, 7] {
                let b = &data[..len as usize];
                let mut reads = b
                    .chunks(partition)
                    .map(FileValidatorRead::Data)
                    .collect::<Vec<_>>();
                reads.push(FileValidatorRead::Eof);
                let used = run(policy(n, &reads), &success)?
                    .ok_or("file report expected successful acquisition")?;
                if longest.as_ref().is_none_or(|(old, _)| used > *old) {
                    longest = Some((used, b.to_vec()));
                }
                if len == n {
                    run(
                        FileValidatorPolicy {
                            close: FileClosePolicy::Error,
                            ..policy(n, &reads)
                        },
                        &success,
                    )?;
                }
            }
        }
        if n > 0 {
            for octet in [0u8, b'A'] {
                let b = vec![octet; n as usize];
                let reads = [FileValidatorRead::Data(&b), FileValidatorRead::Eof];
                let used = run(policy(n, &reads), &success)?
                    .ok_or("file report expected successful alternate input")?;
                if longest.as_ref().is_none_or(|(old, _)| used > *old) {
                    longest = Some((used, b));
                }
            }
        }
        let mut overflow = vec![];
        if n > 0 {
            overflow.push(FileValidatorRead::Data(&data));
        }
        overflow.push(FileValidatorRead::Data(&[255]));
        for close in [FileClosePolicy::Closed, FileClosePolicy::Error] {
            run(
                FileValidatorPolicy {
                    close,
                    ..policy(n, &overflow)
                },
                &success,
            )?;
        }
        for len in BTreeSet::from([0, n.saturating_sub(1), n]) {
            let mut reads = vec![];
            if len > 0 {
                reads.push(FileValidatorRead::Data(&data[..len as usize]));
            }
            reads.push(FileValidatorRead::Error);
            for close in [FileClosePolicy::Closed, FileClosePolicy::Error] {
                run(
                    FileValidatorPolicy {
                        close,
                        ..policy(n, &reads)
                    },
                    &success,
                )?;
            }
        }
        for why in OpenFailure::ALL {
            run(
                FileValidatorPolicy {
                    open: FileOpenPolicy::Deny(why),
                    ..policy(n, &[])
                },
                &success,
            )?;
        }
        for limit in [0, 9] {
            if limit == 9 && n <= 9 {
                continue;
            }
            run(
                FileValidatorPolicy {
                    allow_mmap_at_most: limit,
                    ..policy(n, &[])
                },
                &success,
            )?;
        }
        // Every possible first failed byte for the largest report extent
        // sampled on this exact verified source/image. Empty output may
        // legitimately use no write replies; don't fabricate a failure.
        let (used, chosen) = longest.ok_or("file report has no completed acquisition sample")?;
        let mut reads = chosen
            .chunks(4096)
            .map(FileValidatorRead::Data)
            .collect::<Vec<_>>();
        reads.push(FileValidatorRead::Eof);
        let selected = policy(n, &reads);
        for i in 0..used {
            for terminal in [ReportWriteReply::ZeroProgress, ReportWriteReply::Error] {
                let mut writes = vec![ReportWriteReply::Success; i];
                writes.extend([terminal, ReportWriteReply::Success]);
                run(selected, &writes)?;
            }
        }
        // Independent source interpretation must agree with exact negative
        // reasons, not merely fail for fuel or an unsupported instruction.
        if used > 0 {
            let r = reference(c.proof, selected, &[])?;
            if r.completion != ReportCompletion::Write(WriteCompletion::Incomplete)
                || !r.formatter_attempted
                || !r.events.is_empty()
            {
                return Err("file report missing-write reference differs".into());
            }
            exact_negative(
                c,
                selected,
                &[],
                "report write schedule exhausted (inconclusive)",
            )?;
            report.modeled_negative_cases += 1;
        }
        for (i, reads) in [&[][..], &[FileValidatorRead::Data(&[])][..]]
            .into_iter()
            .enumerate()
        {
            let p = policy(n, reads);
            let r = reference(c.proof, p, &[WriteReply::Progress(1)])?;
            let reason = match (i, r.fold.completion) {
                (0, FoldCompletion::AcquisitionIncomplete(Incomplete::MissingReadResponse)) => {
                    "file validator read schedule exhausted (inconclusive)"
                }
                (
                    1,
                    FoldCompletion::AcquisitionFault(Fault::MalformedData {
                        requested,
                        actual: 0,
                    }),
                ) if requested == n.max(1) => {
                    "file validator supplied data outside bounds (inconclusive)"
                }
                _ => return Err("file report malformed-read reference differs".into()),
            };
            if r.formatter_attempted || !r.events.is_empty() || !r.fold.attempted.is_empty() {
                return Err("negative file report reference called application".into());
            }
            exact_negative(c, p, &success, reason)?;
            report.modeled_negative_cases += 1;
        }
        if report.modeled_application_cases == 0
            || report.modeled_transport_cases == 0
            || report.modeled_write_failure_cases != 2 * used
            || report.modeled_negative_cases != 2 + usize::from(used > 0)
        {
            return Err("file report sampled coverage incomplete".into());
        }
        report.modeled_exit_codes = exits.into_iter().collect();
        c.check()?;
        Ok(Self { candidate, report })
    }
    fn publish(self, output: &Path) -> Result<FileFoldReportArtifact, String> {
        self.candidate.publish(output)?;
        Ok(self.report)
    }
}

/// Strict standalone report admission; no generated process or access to
/// runtime input.txt during compilation. Finite sampled translation validation
/// is separate from the proven abstract acquisition/source contracts.
pub fn build_file_report_elf(
    proof: &VerifiedFileFoldReport,
    output: &Path,
) -> Result<FileFoldReportArtifact, String> {
    let name = output
        .file_name()
        .ok_or("file report output must name a file")?;
    if name == "input.txt" {
        return Err("file report output must differ from fixed runtime input.txt".into());
    }
    let parent = output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let parent = fs::canonicalize(parent).map_err(|e| e.to_string())?;
    let output = parent.join(name);
    match fs::symlink_metadata(&output) {
        Ok(_) => return Err("file report output already exists".into()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
        Err(e) => return Err(format!("cannot inspect file report output: {e}")),
    }
    Ready::new(object::ReportOriginal::for_build(proof, &parent)?)?.publish(&output)
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::file_fold::verify_fixed_file_fold_report;
    use rable_mir::pure_file_fold::lower_report_standalone;
    fn source() -> String {
        format!(
            "{}\nstruct Report{{lo:u64,hi:u64,used:u64}}\n#[verified] #[total] fn fold_report(s:State)->Report{{return new Report{{lo:0,hi:0,used:0}};}}",
            super::super::model_cases::SOURCE
        )
    }
    #[test]
    fn reusable_file_report_empty_output_and_no_clobber_without_child() {
        let src = source();
        let pure = lower_report_standalone(&rable_syntax::parse(&src).unwrap()).unwrap();
        let proof = verify_fixed_file_fold_report(&pure, 17).unwrap();
        let dir = tempfile::tempdir().unwrap();
        let output = dir.path().join("report");
        assert!(!dir.path().join("input.txt").exists());
        let report = build_file_report_elf(&proof, &output).unwrap();
        assert_eq!(report.max_observed_output_bytes, 0);
        assert_eq!(report.modeled_write_failure_cases, 0);
        assert_eq!(report.modeled_negative_cases, 2);
        assert!(report.modeled_application_cases > 0 && report.modeled_transport_cases > 0);
        assert!(!dir.path().join("input.txt").exists());
        let bytes = fs::read(&output).unwrap();
        assert!(bytes.starts_with(b"\x7fELF"));
        assert!(
            build_file_report_elf(&proof, &output)
                .unwrap_err()
                .contains("already exists")
        );
        assert_eq!(fs::read(&output).unwrap(), bytes);
        let candidate = object::ReportOriginal::for_build(&proof, dir.path()).unwrap();
        let ready = Ready::new(candidate).unwrap();
        let race = dir.path().join("race");
        fs::write(&race, b"existing").unwrap();
        assert!(ready.publish(&race).is_err());
        assert_eq!(fs::read(&race).unwrap(), b"existing");
        let candidate = object::ReportOriginal::for_build(&proof, dir.path()).unwrap();
        fs::set_permissions(&candidate.path, fs::Permissions::from_mode(0o500)).unwrap();
        assert!(Ready::new(candidate).is_err());
    }
}
